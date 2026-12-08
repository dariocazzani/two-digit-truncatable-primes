import { digitLabel, isPrime, makePrimeGrid } from "./prime-grid.mjs";

const base = 6;
const startingPrime = 17;
const addedDigit = 2;
const { cells, leftCount, rightCount } = makePrimeGrid(base);
const root = document.getElementById("prime-proof-walkthrough");
const choiceBox = root.querySelector(".proof-choices");
const choices = [...choiceBox.querySelectorAll("button")];
const reveal = document.getElementById("proof-reveal");
const sideButtons = [...root.querySelectorAll("#proof-side button")];
const digitButtons = [...root.querySelectorAll("#proof-kept button")];
const formulaTitle = document.getElementById("proof-count-label");
const example = document.getElementById("proof-count-example");
const contribution = document.getElementById("proof-count-value");
const total = document.getElementById("proof-count-total");
const rightFormula = document.getElementById("proof-right-formula");
const leftFormula = document.getElementById("proof-left-formula");
const addedValues = {
  left: addedDigit * base ** 2 + startingPrime,
  right: startingPrime * base + addedDigit,
};
const rightGroups = Array(base).fill(0);
const leftGroups = Array(base).fill(0);
const marks = [];
let side = "right";
let digit = 2;

for (const button of choices) {
  button.addEventListener("click", () => {
    const pickedPrime = isPrime(addedValues[button.dataset.answer]);
    for (const choice of choices) {
      choice.setAttribute("aria-pressed", String(choice === button));
      const value = addedValues[choice.dataset.answer];
      choice.querySelector(".choice-result").textContent = value + " in decimal · " + (isPrime(value) ? "prime" : "even");
    }
    choiceBox.dataset.revealed = "";
    reveal.hidden = false;
    reveal.textContent = (pickedPrime ? "Yes. " : "") + "Adding on the left gives " + addedValues.left
      + " in decimal. It is prime because none of 2, 3, 5 or 7 divides it, and √89 is less than 10. "
      + "Adding on the right gives " + addedValues.right + " in decimal, an even number. "
      + "The last digit stays 5 when you add on the left and changes to 2 when you add on the right. Every higher place is a multiple of 6.";
  });
}

function addHeader(row, text, scope) {
  const item = document.createElement("th");
  item.scope = scope;
  item.textContent = text;
  row.append(item);
}

const grid = document.getElementById("proof-grid");
const head = grid.createTHead().insertRow();
addHeader(head, "↓ →", "col");
for (let trailing = 0; trailing < base; trailing += 1) addHeader(head, digitLabel(trailing), "col");
const body = grid.createTBody();
for (const cell of cells) {
  const { leading, trailing, value, prime } = cell;
  if (trailing === 0) {
    addHeader(body.insertRow(), digitLabel(leading), "row");
  }
  const label = digitLabel(leading) + digitLabel(trailing);
  const element = body.rows[leading - 1].insertCell();
  element.textContent = label;
  element.setAttribute("aria-label", label + " in base " + base + ", " + value + " in decimal, "
    + (prime ? "prime" : "composite"));
  element.classList.toggle("prime", prime);
  element.classList.toggle("anchor", value === startingPrime);
  marks.push({ leading, trailing, element });
  if (cell.right) rightGroups[leading] += 1;
  if (cell.left) leftGroups[trailing] += 1;
}

// The right-count identity uses π at both ends of each interval.
const primeCounts = [0];
for (let value = 1; value <= base ** 2; value += 1) {
  primeCounts.push(primeCounts[value - 1] + Number(isPrime(value)));
}

function render() {
  const right = side === "right";
  const group = right ? rightGroups : leftGroups;
  sideButtons.forEach((button) => button.setAttribute("aria-pressed", String(button.dataset.side === side)));
  digitButtons.forEach((button) => button.setAttribute("aria-pressed", String(Number(button.dataset.digit) === digit)));
  for (const { leading, trailing, element } of marks) {
    element.classList.toggle("group", (right ? leading : trailing) === digit);
  }
  if (right) {
    const start = base * digit;
    const stop = start + base;
    formulaTitle.textContent = "Leading " + digit + " means one interval";
    example.textContent = "The highlighted row runs from " + start + " to " + (stop - 1) + " in decimal.";
    contribution.textContent = "π(" + stop + ") − π(" + start + ") = " + primeCounts[stop] + " − "
      + primeCounts[start] + " = " + group[digit];
  } else {
    formulaTitle.textContent = "Trailing " + digit + " means one remainder";
    example.textContent = "Each highlighted number leaves remainder " + digit + " upon division by " + base + ".";
    contribution.textContent = group[digit] + (group[digit] === 1 ? " prime" : " primes") + " in this column";
  }
  const counts = digitButtons.map((button) => group[Number(button.dataset.digit)]);
  total.textContent = "Sum the counts for prime digits 2, 3 and 5. "
    + (right ? "R" : "L") + "(" + base + ") = " + counts.join(" + ") + " = " + (right ? rightCount : leftCount) + ".";
  rightFormula.hidden = !right;
  leftFormula.hidden = right;
}

for (const button of sideButtons) {
  button.addEventListener("click", () => {
    side = button.dataset.side;
    digit = side === "right" ? 2 : 5;
    render();
  });
}
for (const button of digitButtons) {
  button.addEventListener("click", () => {
    digit = Number(button.dataset.digit);
    render();
  });
}
render();
