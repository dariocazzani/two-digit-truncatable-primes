import { MIN_BASE, MAX_BASE, digitLabel, makePrimeGrid } from "./prime-grid.mjs";
import { mountForest } from "./forest-view.mjs";
import { mountMarginPlot } from "./margin-plot.mjs";

const baseSelect = document.getElementById("base");
const presets = document.getElementById("presets");
const table = document.getElementById("grid");
const setForestBase = mountForest(document.getElementById("forest"));
const setPlotBase = mountMarginPlot(document.getElementById("margin-plot"), chooseBase);
const fields = Object.fromEntries(
  ["result", "left-count", "right-count", "digits", "number-base", "equation",
    "classification", "grid-selection", "left-detail", "right-detail"].map((id) => [id, document.getElementById(id)]),
);

const descriptions = {
  both: "Prime · Both truncations stay prime",
  right: "Prime · Only right truncation stays prime",
  left: "Prime · Only left truncation stays prime",
  prime: "Prime · Neither truncation stays prime",
  composite: "Composite",
};

const marks = { right: "R", left: "L", both: "LR", prime: "P" };

let grid;
let buttons;
let selectedIndex = -1;

function kind(cell) {
  if (!cell.prime) return "composite";
  if (cell.right && cell.left) return "both";
  if (cell.right) return "right";
  if (cell.left) return "left";
  return "prime";
}

function appendHeader(row, label, scope) {
  const header = document.createElement("th");
  header.textContent = label;
  header.scope = scope;
  row.append(header);
}

function renderGrid() {
  const head = document.createElement("thead");
  const columnLabels = head.insertRow();
  appendHeader(columnLabels, "", "col");
  for (let digit = 0; digit < grid.base; digit += 1) {
    appendHeader(columnLabels, digitLabel(digit), "col");
  }

  const body = document.createElement("tbody");
  buttons = [];
  for (const [index, cell] of grid.cells.entries()) {
    if (cell.trailing === 0) {
      appendHeader(body.insertRow(), digitLabel(cell.leading), "row");
    }
    const row = body.rows[cell.leading - 1];
    const button = document.createElement("button");
    const number = digitLabel(cell.leading) + digitLabel(cell.trailing);
    button.type = "button";
    const category = kind(cell);
    button.className = "cell " + category;
    button.textContent = number;
    if (marks[category]) {
      const mark = document.createElement("span");
      mark.className = "cell-mark";
      mark.setAttribute("aria-hidden", "true");
      mark.textContent = marks[category];
      button.append(mark);
    }
    button.dataset.index = String(index);
    button.tabIndex = -1;
    button.setAttribute("aria-pressed", "false");
    button.setAttribute("aria-label", number + " in base " + grid.base + ". " + descriptions[category]);
    row.insertCell().append(button);
    buttons.push(button);
  }
  table.replaceChildren(head, body);
}

function showTruncation(field, digit, qualifies, wholeIsPrime) {
  const verdict = qualifies ? "Counts" : wholeIsPrime ? "Doesn’t count" : "Whole number is composite";
  field.textContent = digitLabel(digit) + " · " + verdict;
  field.classList.toggle("qualifies", qualifies);
}

function selectNumber(index, focus = false) {
  if (selectedIndex >= 0) {
    buttons[selectedIndex].tabIndex = -1;
    buttons[selectedIndex].setAttribute("aria-pressed", "false");
  }
  selectedIndex = index;
  const currentButton = buttons[index];
  const cell = grid.cells[index];
  currentButton.tabIndex = 0;
  currentButton.setAttribute("aria-pressed", "true");
  if (focus) currentButton.focus();

  fields.digits.textContent = digitLabel(cell.leading) + digitLabel(cell.trailing);
  fields["number-base"].textContent = grid.base;
  fields.equation.textContent = cell.leading + " × " + grid.base + " + " + cell.trailing
    + " = " + cell.value + " in decimal";
  fields.classification.textContent = descriptions[kind(cell)];
  fields["grid-selection"].textContent = fields.digits.textContent + " · " + fields.classification.textContent;
  showTruncation(fields["left-detail"], cell.trailing, cell.left, cell.prime);
  showTruncation(fields["right-detail"], cell.leading, cell.right, cell.prime);
}

function chooseBase(base, requestedPrime) {
  const previous = grid?.cells[selectedIndex];
  grid = makePrimeGrid(base);
  const linkedIndex = grid.cells.findIndex((cell) => cell.prime && cell.value === requestedPrime);
  selectedIndex = -1;
  baseSelect.value = String(base);
  for (const preset of presets.querySelectorAll("button")) {
    preset.setAttribute("aria-pressed", String(Number(preset.dataset.base) === base));
  }
  fields["left-count"].textContent = grid.leftCount;
  fields["right-count"].textContent = grid.rightCount;
  if (grid.leftCount === grid.rightCount) {
    fields.result.textContent = "Tie · " + grid.leftCount + " each";
  } else {
    const winner = grid.leftCount > grid.rightCount ? "Left" : "Right";
    fields.result.textContent = winner + " wins · " + Math.max(grid.leftCount, grid.rightCount)
      + "–" + Math.min(grid.leftCount, grid.rightCount);
  }
  setForestBase(base, grid.cells[linkedIndex]);
  setPlotBase(base);
  renderGrid();
  const number = previous ?? { leading: 2, trailing: 9 };
  const carriedIndex = linkedIndex >= 0 ? linkedIndex : grid.cells.findIndex((cell) => cell.leading === number.leading
    && cell.trailing === number.trailing);
  const exampleIndex = grid.cells.findIndex((cell) => cell.right !== cell.left);
  selectNumber(Math.max(0, carriedIndex < 0 ? exampleIndex : carriedIndex));
}

baseSelect.replaceChildren();
for (let base = MIN_BASE; base <= MAX_BASE; base += 1) {
  baseSelect.add(new Option(String(base), String(base)));
}
baseSelect.addEventListener("change", () => chooseBase(Number(baseSelect.value)));

presets.addEventListener("click", (event) => {
  const preset = event.target.closest("button[data-base]");
  if (preset) chooseBase(Number(preset.dataset.base));
});

table.addEventListener("click", (event) => {
  const cell = event.target.closest("button[data-index]");
  if (cell) selectNumber(Number(cell.dataset.index));
});

table.addEventListener("keydown", (event) => {
  if (!event.target.matches("button[data-index]")) return;
  const { leading, trailing } = grid.cells[selectedIndex];
  const rowStart = (leading - 1) * grid.base;
  let index = selectedIndex;
  switch (event.key) {
    case "ArrowLeft": index = rowStart + Math.max(0, trailing - 1); break;
    case "ArrowRight": index = rowStart + Math.min(grid.base - 1, trailing + 1); break;
    case "ArrowUp": index = Math.max(trailing, index - grid.base); break;
    case "ArrowDown": index = Math.min(grid.cells.length - grid.base + trailing, index + grid.base); break;
    case "Home": index = rowStart; break;
    case "End": index = rowStart + grid.base - 1; break;
    default: return;
  }
  event.preventDefault();
  if (index !== selectedIndex) selectNumber(index, true);
});

const parameters = new URLSearchParams(window.location.search);
function decimalParameter(name) {
  const value = parameters.get(name);
  return /^\d+$/.test(value ?? "") ? Number(value) : undefined;
}

const linkedBase = decimalParameter("base");
if (linkedBase >= MIN_BASE && linkedBase <= MAX_BASE) {
  chooseBase(linkedBase, decimalParameter("prime"));
} else {
  chooseBase(10);
}
