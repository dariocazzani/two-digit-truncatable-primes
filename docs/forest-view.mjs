import { makeTruncationForest } from "./truncation-forest.mjs";

const TAU = 2 * Math.PI;
const MAX_DRAWN_PRIMES = 2500;
const ROOT_COLORS = ["#9ce9b4", "#efd186", "#99c8ec", "#d5adea", "#f3aa92", "#8fe1d7"];
const DEFAULT_VIEW = { yaw: -0.44, pitch: 0.31 };

function radius(level) {
  return 0.48 + level * 0.47;
}

function layoutForest(levels) {
  const nodes = new Map();
  const children = new Map();
  const center = (levels.length - 1) / 2;

  for (const level of levels) {
    for (const prime of level) {
      if (!children.has(prime.parent)) children.set(prime.parent, []);
      children.get(prime.parent).push(prime);
    }
  }

  function place(prime, level, angle, sector, color) {
    const ring = radius(level);
    nodes.set(prime.value, {
      ...prime, level, color,
      x: Math.cos(angle) * ring,
      y: (level - center) * 0.83,
      z: Math.sin(angle) * ring,
    });
    const branches = children.get(prime.value) ?? [];
    branches.forEach((child, index) => {
      const offset = ((index + 0.5) / branches.length - 0.5) * sector;
      place(child, level + 1, angle + offset, sector / branches.length, color);
    });
  }

  const roots = levels[0];
  roots.forEach((root, index) => {
    const sector = TAU / roots.length;
    const angle = index * sector + 0.2;
    place(root, 0, angle, sector * 0.88, ROOT_COLORS[index % ROOT_COLORS.length]);
  });
  return nodes;
}

function project(point, frame) {
  const { cosY, sinY, cosP, sinP } = frame;
  const x = point.x * cosY - point.z * sinY;
  const z = point.x * sinY + point.z * cosY;
  const y = point.y * cosP - z * sinP;
  const depth = point.y * sinP + z * cosP;
  const perspective = 8 / (8 - depth);
  return {
    x: frame.width * 0.5 + x * perspective * frame.scale,
    y: frame.height * 0.52 - y * perspective * frame.scale,
    depth,
    perspective,
  };
}

function strokeSegment(context, from, to) {
  context.beginPath();
  context.moveTo(from.x, from.y);
  context.lineTo(to.x, to.y);
  context.stroke();
}

export function mountForest(section) {
  const canvas = section.querySelector("canvas");
  const context = canvas.getContext("2d");
  const mode = section.querySelector("#forest-modes");
  const depthSelect = section.querySelector("#forest-depth");
  const primeSelect = section.querySelector("#forest-prime");
  const status = section.querySelector("#forest-status");
  const chain = section.querySelector("#forest-chain");
  const layers = section.querySelector("#forest-layers");
  const viewButtons = section.querySelector("#forest-view-controls");

  let base = 10;
  let direction = "right";
  let levels = [];
  let nodes = new Map();
  let projected = [];
  let selected = null;
  let drag = null;
  let view = { ...DEFAULT_VIEW };
  let painting = false;

  function schedulePaint() {
    if (!context || painting) return;
    painting = true;
    requestAnimationFrame(() => {
      painting = false;
      paint();
    });
  }

  function paint() {
    const { width, height } = canvas.getBoundingClientRect();
    if (width === 0 || height === 0) return;
    const density = Math.min(window.devicePixelRatio || 1, 2);
    const pixelWidth = Math.round(width * density);
    const pixelHeight = Math.round(height * density);
    if (canvas.width !== pixelWidth || canvas.height !== pixelHeight) {
      canvas.width = pixelWidth;
      canvas.height = pixelHeight;
    }
    context.setTransform(density, 0, 0, density, 0, 0);
    context.clearRect(0, 0, width, height);
    if (nodes.size === 0) {
      context.font = "600 15px system-ui, sans-serif";
      context.textAlign = "center";
      context.fillStyle = "#c9e6d7";
      context.fillText("No one-digit prime roots", width / 2, height / 2);
      return;
    }
    // The vertical projection widens as the view tilts away from its default.
    const verticalSpan = 4.9 + 2.6 * Math.abs(view.pitch - DEFAULT_VIEW.pitch);
    const frame = {
      width, height, scale: Math.min(width / 6.8, height / verticalSpan),
      cosY: Math.cos(view.yaw), sinY: Math.sin(view.yaw),
      cosP: Math.cos(view.pitch), sinP: Math.sin(view.pitch),
    };

    context.lineWidth = 1;
    context.strokeStyle = "rgba(173,225,204,.20)";
    context.setLineDash([2, 6]);
    levels.forEach((_, level) => {
      const ring = radius(level);
      const y = (level - (levels.length - 1) / 2) * 0.83;
      context.beginPath();
      for (let step = 0; step <= 64; step += 1) {
        const angle = step / 64 * TAU;
        const point = project({ x: Math.cos(angle) * ring, y, z: Math.sin(angle) * ring }, frame);
        if (step === 0) context.moveTo(point.x, point.y);
        else context.lineTo(point.x, point.y);
      }
      context.stroke();
    });
    context.setLineDash([]);

    const selectedPath = new Set();
    for (let item = nodes.get(selected); item; item = nodes.get(item.parent)) selectedPath.add(item.value);
    const points = new Map();
    for (const prime of nodes.values()) points.set(prime.value, { ...prime, ...project(prime, frame) });
    projected = [...points.values()].sort((a, b) => a.depth - b.depth);

    context.lineWidth = Math.max(0.65, Math.min(1.45, 14 / Math.sqrt(projected.length)));
    context.globalAlpha = projected.length > 300 ? 0.25 : 0.45;
    for (const point of projected) {
      const parent = points.get(point.parent);
      if (parent && !selectedPath.has(point.value)) {
        context.strokeStyle = point.color;
        strokeSegment(context, parent, point);
      }
    }
    context.globalAlpha = 1;
    context.lineWidth = 2.4;
    context.strokeStyle = "#ffe29b";
    for (const value of selectedPath) {
      const point = points.get(value);
      const parent = points.get(point.parent);
      if (parent) strokeSegment(context, parent, point);
    }

    for (const point of projected) {
      const selectedNode = point.value === selected;
      const isPath = selectedPath.has(point.value);
      const size = point.parent === null ? 6.2 : projected.length > 300 ? 2.1 : 3.1;
      context.beginPath();
      context.arc(point.x, point.y, size * point.perspective + (selectedNode ? 3 : 0), 0, TAU);
      context.fillStyle = isPath ? "#ffe29b" : point.color;
      context.globalAlpha = isPath ? 1 : 0.87;
      context.fill();
      if (selectedNode) {
        context.beginPath();
        context.arc(point.x, point.y, 11, 0, TAU);
        context.strokeStyle = "#ffe29b";
        context.stroke();
      }
    }

    context.globalAlpha = 1;
    context.font = "650 13px system-ui, sans-serif";
    context.textAlign = "center";
    context.lineWidth = 4;
    context.strokeStyle = "#101f1c";
    for (const point of projected) {
      if (point.parent !== null && point.value !== selected) continue;
      const y = point.y - (point.value === selected ? 16 : 12);
      context.strokeText(point.label, point.x, y);
      context.fillStyle = point.value === selected ? "#ffe29b" : "#e1f2e8";
      context.fillText(point.label, point.x, y);
    }
  }

  function selectPrime(value) {
    selected = value;
    primeSelect.value = value === null ? "" : String(value);
    const path = [];
    for (let item = nodes.get(value); item; item = nodes.get(item.parent)) path.push(item.label);
    const list = document.createDocumentFragment();
    path.forEach((label) => {
      const step = document.createElement("li");
      step.textContent = label;
      list.append(step);
    });
    chain.replaceChildren(list);
    schedulePaint();
  }

  function render() {
    const requestedDepth = Number(depthSelect.value);
    levels = makeTruncationForest(base, direction, requestedDepth, MAX_DRAWN_PRIMES);
    nodes = layoutForest(levels);
    projected = [];
    const groups = document.createDocumentFragment();
    const stats = document.createDocumentFragment();
    levels.forEach((level, index) => {
      if (level.length) {
        const group = document.createElement("optgroup");
        group.label = index === 0 ? "1 digit" : String(index + 1) + " digits";
        for (const prime of level) group.append(new Option(prime.label, String(prime.value)));
        groups.append(group);
      }
      const item = document.createElement("div");
      const label = document.createElement("dt");
      const count = document.createElement("dd");
      label.textContent = index === 0 ? "1 digit" : String(index + 1) + " digits";
      count.textContent = String(level.length);
      item.append(label, count);
      stats.append(item);
    });
    primeSelect.replaceChildren(groups);
    layers.replaceChildren(stats);
    primeSelect.disabled = nodes.size === 0;
    canvas.setAttribute("aria-label", direction + " truncation forest, base " + base
      + ", " + nodes.size + " primes across " + levels.length + " digit levels.");
    status.textContent = nodes.size === 0 ? "This base has no one-digit prime roots."
      : "Base " + base + " · " + nodes.size + " primes";
    if (levels.length < requestedDepth) {
      status.textContent += " · Showing " + levels.length + " of " + requestedDepth + " levels";
    }
    const last = levels.findLast((level) => level.length);
    selectPrime(nodes.has(selected) ? selected : last?.[0].value ?? null);
  }

  mode.addEventListener("click", (event) => {
    const button = event.target.closest("button[data-direction]");
    if (!button || button.dataset.direction === direction) return;
    direction = button.dataset.direction;
    for (const option of mode.querySelectorAll("button")) {
      option.setAttribute("aria-pressed", String(option === button));
    }
    render();
  });
  depthSelect.addEventListener("change", render);
  primeSelect.addEventListener("change", () => selectPrime(Number(primeSelect.value)));

  viewButtons.addEventListener("click", (event) => {
    const action = event.target.closest("button[data-rotate]")?.dataset.rotate;
    if (!action) return;
    if (action === "reset") view = { ...DEFAULT_VIEW };
    else view.yaw += Number(action) * 0.24;
    schedulePaint();
  });

  canvas.addEventListener("pointerdown", (event) => {
    if (event.button !== 0 || drag) return;
    drag = { id: event.pointerId, x: event.clientX, y: event.clientY, ...view, moved: false };
    canvas.setPointerCapture(event.pointerId);
  });
  canvas.addEventListener("pointermove", (event) => {
    if (drag?.id !== event.pointerId) return;
    const dx = event.clientX - drag.x;
    const dy = event.clientY - drag.y;
    if (!drag.moved && Math.hypot(dx, dy) < 4) return;
    drag.moved = true;
    view.yaw = drag.yaw + dx * 0.009;
    view.pitch = Math.max(-0.45, Math.min(0.83, drag.pitch + dy * 0.006));
    schedulePaint();
  });
  canvas.addEventListener("pointerup", (event) => {
    if (drag?.id !== event.pointerId) return;
    if (!drag.moved) {
      const bounds = canvas.getBoundingClientRect();
      let closest = null;
      let distance = 13;
      for (const prime of projected) {
        const delta = Math.hypot(event.clientX - bounds.left - prime.x, event.clientY - bounds.top - prime.y);
        if (delta <= distance) {
          distance = delta;
          closest = prime;
        }
      }
      if (closest) selectPrime(closest.value);
    }
    drag = null;
  });
  canvas.addEventListener("lostpointercapture", () => { drag = null; });
  new ResizeObserver(schedulePaint).observe(canvas);

  return (nextBase) => {
    base = nextBase;
    render();
  };
}
