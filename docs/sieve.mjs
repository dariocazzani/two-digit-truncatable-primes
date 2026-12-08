import { digitLabel } from "./prime-grid.mjs";
import { makeSieveStages } from "./sieve-counts.mjs";

const baseSelect = document.getElementById("sieve-base");
const lengthSelect = document.getElementById("sieve-length");
const parentControls = document.getElementById("sieve-parents");
const fullChoice = parentControls.querySelector('input[value="full"]');
const linkedChoice = document.getElementById("sieve-linked-choice");
const linkedRadio = linkedChoice.querySelector("input");
const linkedSummary = document.getElementById("sieve-linked-summary");
const explorerLink = document.getElementById("sieve-explorer-link");
const steps = document.getElementById("sieve-steps");
const play = document.getElementById("sieve-play");
const insightTitle = document.getElementById("sieve-insight-title");
const insightBody = document.getElementById("sieve-insight-body");

const labels = ["All legal digits", "Pass base factors", "Pass primes ≤13", "Actually prime"];
const directions = ["left", "right"].map((name) => ({
  name,
  parentLabel: document.getElementById("sieve-" + name + "-parents"),
  flow: document.getElementById("sieve-flow-" + name),
}));
const formatAverage = new Intl.NumberFormat("en", { maximumFractionDigits: 2 });
const formatList = new Intl.ListFormat("en");

const rows = labels.map((label, index) => {
  const button = document.createElement("button");
  button.type = "button";
  button.className = "sieve-stage";
  button.style.gridRow = index + 1;
  button.textContent = label;
  button.addEventListener("click", () => {
    stop();
    active = index;
    render();
  });
  steps.append(button);
  const marks = directions.map(({ name }) => {
    const value = document.createElement("div");
    value.className = "sieve-value series-" + name;
    value.style.gridRow = index + 1;
    const line = document.createElement("i");
    line.setAttribute("aria-hidden", "true");
    const number = document.createElement("span");
    value.append(line, number);
    steps.append(value);
    return { value, number };
  });
  return { button, marks };
});

function readLinkedPrime() {
  const params = new URLSearchParams(window.location.search);
  const requestedBase = params.get("base") ?? baseSelect.value;
  if (![...baseSelect.options].some(({ value }) => value === requestedBase)) return null;
  baseSelect.value = requestedBase;

  const rawPrime = params.get("prime");
  if (!rawPrime || !/^[1-9][0-9]*$/.test(rawPrime)) return null;
  const prime = Number(rawPrime);
  const base = Number(requestedBase);
  // The explorer link returns to a two-digit number in the grid and forest.
  if (!Number.isSafeInteger(prime) || prime < base || prime >= base ** 2) return null;
  const digits = prime.toString(base).toUpperCase();
  const data = makeSieveStages(base, 2, "linked", prime);
  if (!data.sides.some(({ parents }) => parents > 0)) return null;

  const subscript = String(base).replace(/[0-9]/g, (digit) => "₀₁₂₃₄₅₆₇₈₉"[Number(digit)]);
  return { base, prime, label: digits + subscript, data };
}

const linked = readLinkedPrime();
if (linked) {
  lengthSelect.value = "2";
  linkedChoice.querySelector("span").textContent = "Follow " + linked.label;
  linkedRadio.checked = true;
}
let selection;
let active = 1;
let timer;

function updateSelection() {
  const base = Number(baseSelect.value);
  const length = Number(lengthSelect.value);
  const matchesLink = linked?.base === base && length === 2;
  linkedChoice.hidden = !matchesLink;
  linkedRadio.disabled = !matchesLink;
  if (!matchesLink && linkedRadio.checked) fullChoice.checked = true;

  const mode = parentControls.querySelector(":checked").value;
  const data = mode === "linked" ? linked.data : makeSieveStages(base, length, mode);
  selection = { base, length, mode, ...data };

  linkedSummary.hidden = mode !== "linked";
  if (mode === "linked") {
    const sides = directions.filter((_, index) => data.sides[index].parents > 0).map(({ name }) => name);
    const description = sides.length === 2 ? "belongs to both forests" : "belongs to the " + sides[0] + " forest";
    linkedSummary.textContent = "Starting prime " + linked.label + " " + description + ".";
  }
  const query = new URLSearchParams({ base });
  if (mode === "linked") query.set("prime", linked.prime);
  explorerLink.href = "./?" + query + "#forest";
}

function stop() {
  clearInterval(timer);
  timer = undefined;
  play.textContent = "Run filters ▷";
}

function explain() {
  const { base, length, mode, sides, rightDigits } = selection;
  if (mode === "shared" && sides[0].parents === 0) {
    insightTitle.textContent = "No starting primes in common";
    insightBody.textContent = "At this length no prime belongs to both forests. Choose Full forests to compare their actual growth.";
    return;
  }

  if (active === 0) {
    insightTitle.textContent = "Start with every legal digit";
    insightBody.textContent = "Adding on the right allows zero. Adding on the left requires a nonzero digit so the number gains a digit.";
  } else if (active === 1) {
    insightTitle.textContent = "Filter by the prime factors of the base";
    insightBody.textContent = length === 1
      ? "Adding on the left preserves the starting prime’s remainder modulo the base. A starting prime that divides the base loses every extension. Adding on the right makes the added digit determine the remainder."
      : "Adding on the left preserves the starting prime’s remainder modulo the base, so all " + (base - 1)
        + " nonzero digits pass. On the right, the eligible digits are " + formatList.format(rightDigits.map(digitLabel)) + ".";
  } else if (active === 2) {
    insightTitle.textContent = "Test divisibility through 13";
    insightBody.textContent = "The sieve also checks 2, 3, 5, 7, 11 and 13. "
      + (sides.some(({ stages }) => stages[2] > stages[3])
        ? "Some composites still survive here."
        : "In this selection, every survivor is prime.");
  } else {
    const [left, right] = sides;
    insightTitle.textContent = left.stages[3] + " left primes · " + right.stages[3] + " right primes";
    const rates = sides.map(({ stages }) => stages[1] ? formatAverage.format(100 * stages[3] / stages[1]) + "%" : "no survivors");
    insightBody.textContent = "Of the extensions that pass the base factors, the shares that are prime are left "
      + rates[0] + " and right " + rates[1] + "."
      + (mode === "shared" ? " These counts use only the starting primes in both forests." : "");
  }
}

function render() {
  const { base, sides } = selection;
  const lastRevealed = timer === undefined ? labels.length - 1 : active;
  const revealEdge = (lastRevealed * 25 + 12.5) + "%";
  rows.forEach(({ button }, index) => {
    button.setAttribute("aria-pressed", String(active === index));
    button.dataset.revealed = index <= lastRevealed;
  });
  directions.forEach(({ name, parentLabel, flow }, column) => {
    const { parents: count, stages } = sides[column];
    const parentText = count + (count === 1 ? " starting prime" : " starting primes");
    parentLabel.textContent = parentText;
    flow.style.maskImage = timer === undefined ? "" : "linear-gradient(black " + revealEdge + ", transparent " + revealEdge + ")";
    rows.forEach(({ marks }, index) => {
      const { value, number } = marks[column];
      const average = count ? stages[index] / count : 0;
      const span = (100 * average / base) + "%";
      flow.style.setProperty("--s" + index, span);
      value.style.setProperty("--bar", span);
      value.dataset.active = active === index;
      value.hidden = index > lastRevealed;
      number.textContent = count ? formatAverage.format(average) : "—";
      const extensions = stages[index];
      value.title = extensions + (extensions === 1 ? " extension from " : " extensions from ") + parentText;
      value.setAttribute("aria-label", name + ", " + labels[index] + ": " + value.title);
    });
  });
  explain();
}

for (const control of [baseSelect, lengthSelect, parentControls]) {
  control.addEventListener("change", () => {
    stop();
    updateSelection();
    render();
  });
}
play.addEventListener("click", () => {
  if (timer !== undefined) {
    stop();
    render();
    return;
  }
  active = 0;
  play.textContent = "Show all stages";
  timer = setInterval(() => {
    active += 1;
    if (active === labels.length - 1) stop();
    render();
  }, 1000);
  render();
});

updateSelection();
render();
