import { digitLabel, isPrime, MAX_BASE, MIN_BASE } from "./prime-grid.mjs";

// Even in base 36, nine-digit values fit in JavaScript's safe integer range.
export const MAX_DIGITS = 9;

export function makeTruncationForest(base, direction, depth = MAX_DIGITS, nodeLimit = Infinity) {
  if (!Number.isInteger(base) || base < MIN_BASE || base > MAX_BASE) {
    throw new RangeError(`Base must be an integer from ${MIN_BASE} to ${MAX_BASE}.`);
  }
  if (direction !== "left" && direction !== "right") {
    throw new RangeError('Direction must be "left" or "right".');
  }
  if (!Number.isInteger(depth) || depth < 1 || depth > MAX_DIGITS) {
    throw new RangeError(`Depth must be an integer from 1 to ${MAX_DIGITS}.`);
  }

  if (nodeLimit !== Infinity && (!Number.isInteger(nodeLimit) || nodeLimit < 1)) {
    throw new RangeError("Node limit must be a positive integer or Infinity.");
  }

  const roots = [];
  for (let value = 2; value < base; value += 1) {
    if (isPrime(value)) roots.push({ value, label: digitLabel(value), parent: null });
  }

  if (roots.length > nodeLimit) return [];
  let nodeCount = roots.length;
  const levels = [roots];
  const removingLeft = direction === "left";
  const firstDigit = removingLeft ? 1 : 0;
  completeLevels: while (levels.length < depth) {
    const place = base ** levels.length;
    const next = [];
    for (const parent of levels.at(-1)) {
      for (let digit = firstDigit; digit < base; digit += 1) {
        const value = removingLeft ? digit * place + parent.value : parent.value * base + digit;
        if (!isPrime(value)) continue;
        // Discard the unfinished level when it would exceed the limit.
        if (nodeCount === nodeLimit) break completeLevels;
        nodeCount += 1;
        const symbol = digitLabel(digit);
        const label = removingLeft ? symbol + parent.label : parent.label + symbol;
        next.push({ value, label, parent: parent.value });
      }
    }
    levels.push(next);
  }
  return levels;
}
