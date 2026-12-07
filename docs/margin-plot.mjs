import { MAX_BASE, MIN_BASE, makePrimeGrid } from "./prime-grid.mjs";

function outcome(margin) {
  if (margin === 0) return "Tie";
  return margin > 0 ? "Right by " + margin : "Left by " + -margin;
}

function axisLabel(value) {
  if (value === 0) return "0";
  return value > 0 ? "+" + value : "−" + -value;
}

export function mountMarginPlot(container, onBaseSelect) {
  const bases = Array.from({ length: MAX_BASE - MIN_BASE + 1 }, (_, offset) => {
    const { base, rightCount, leftCount } = makePrimeGrid(MIN_BASE + offset);
    return { base, rightCount, leftCount, margin: rightCount - leftCount };
  });
  const top = Math.max(10, Math.ceil(Math.max(...bases.map(({ margin }) => margin)) / 10) * 10);
  const bottom = Math.max(30, Math.ceil(-Math.min(...bases.map(({ margin }) => margin)) / 30) * 30);
  const position = (value) => (top - value) / (top + bottom);

  container.classList.add("margin-panel");
  container.innerHTML = [
    '<div class="margin-summary">',
    '  <ul class="margin-legend" aria-label="Plot legend">',
    '    <li class="margin-legend-right">Right wins</li>',
    '    <li class="margin-legend-left">Left wins</li>',
    '    <li class="margin-legend-tie">Tie</li>',
    '  </ul>',
    '  <p class="margin-readout"><strong class="margin-view-base"></strong>',
    '    <span class="margin-view-outcome"></span><span class="margin-view-counts"></span></p>',
    '</div>',
    '<div class="margin-chart">',
    '  <div class="margin-axis" aria-hidden="true"></div>',
    '  <div class="margin-scroll">',
    '    <div class="margin-bars" role="group" aria-label="Right count minus left count by base"></div>',
    '  </div>',
    '</div>',
  ].join("");
  const axis = container.querySelector(".margin-axis");
  const scroll = container.querySelector(".margin-scroll");
  const bars = container.querySelector(".margin-bars");
  const viewBase = container.querySelector(".margin-view-base");
  const viewOutcome = container.querySelector(".margin-view-outcome");
  const viewCounts = container.querySelector(".margin-view-counts");

  const ticks = [top, 0];
  for (let tick = -30; tick >= -bottom; tick -= 30) ticks.push(tick);
  for (const tick of ticks) {
    const marker = document.createElement("span");
    marker.className = "margin-tick";
    marker.style.top = position(tick) * 100 + "%";
    marker.textContent = axisLabel(tick);
    axis.append(marker);

    const line = document.createElement("span");
    line.className = tick === 0 ? "margin-guide margin-zero" : "margin-guide";
    line.style.setProperty("--margin-offset", position(tick));
    line.setAttribute("aria-hidden", "true");
    bars.append(line);
  }

  let activeIndex = -1;
  let tabIndex = -1;
  const showCounts = (index) => {
    const { base, rightCount, leftCount, margin } = bases[index];
    viewBase.textContent = "Base " + base;
    viewOutcome.textContent = outcome(margin);
    viewCounts.textContent = rightCount + " right · " + leftCount + " left";
  };

  const buttons = bases.map(({ base, margin, rightCount, leftCount }, index) => {
    const button = document.createElement("button");
    const mark = document.createElement("span");
    const label = document.createElement("span");
    button.type = "button";
    button.className = "margin-bar";
    button.tabIndex = -1;
    button.setAttribute("aria-label", "Base " + base + ". " + rightCount + " right, "
      + leftCount + " left. " + outcome(margin) + ".");
    button.setAttribute("aria-pressed", "false");

    mark.className = "margin-mark margin-mark-" + (margin > 0 ? "right" : margin < 0 ? "left" : "tie");
    mark.style.setProperty("--margin-start-fraction", position(Math.max(0, margin)));
    mark.style.setProperty("--margin-size-fraction", Math.abs(margin) / (top + bottom));
    mark.setAttribute("aria-hidden", "true");

    label.className = "margin-base";
    label.textContent = base;
    label.setAttribute("aria-hidden", "true");
    button.append(mark, label);
    bars.append(button);

    button.addEventListener("click", () => onBaseSelect(base));
    button.addEventListener("focus", () => {
      moveTabStop(index);
      showCounts(index);
    });
    button.addEventListener("blur", () => showCounts(activeIndex));
    button.addEventListener("pointerenter", ({ pointerType }) => {
      if (pointerType !== "touch") showCounts(index);
    });
    button.addEventListener("pointerleave", () => {
      const focusedIndex = buttons.indexOf(document.activeElement);
      showCounts(focusedIndex === -1 ? activeIndex : focusedIndex);
    });
    button.addEventListener("keydown", (event) => {
      if (event.altKey || event.ctrlKey || event.metaKey) return;
      const last = buttons.length - 1;
      let nextIndex;
      switch (event.key) {
        case "ArrowLeft": nextIndex = Math.max(0, index - 1); break;
        case "ArrowRight": nextIndex = Math.min(last, index + 1); break;
        case "Home": nextIndex = 0; break;
        case "End": nextIndex = last; break;
        default: return;
      }
      event.preventDefault();
      buttons[nextIndex].focus();
    });
    return button;
  });

  function moveTabStop(index) {
    if (tabIndex !== -1) buttons[tabIndex].tabIndex = -1;
    tabIndex = index;
    buttons[index].tabIndex = 0;
  }

  function setActiveBase(base) {
    if (!Number.isInteger(base) || base < MIN_BASE || base > MAX_BASE) {
      throw new RangeError("Base is outside the plot.");
    }
    const index = base - MIN_BASE;
    const button = buttons[index];
    if (activeIndex !== -1) buttons[activeIndex].setAttribute("aria-pressed", "false");
    activeIndex = index;
    moveTabStop(index);
    button.setAttribute("aria-pressed", "true");
    showCounts(index);

    if (button.offsetLeft < scroll.scrollLeft) scroll.scrollLeft = button.offsetLeft;
    const rightEdge = button.offsetLeft + button.offsetWidth;
    if (rightEdge > scroll.scrollLeft + scroll.clientWidth) {
      scroll.scrollLeft = rightEdge - scroll.clientWidth;
    }
  }

  setActiveBase(10);
  return setActiveBase;
}
