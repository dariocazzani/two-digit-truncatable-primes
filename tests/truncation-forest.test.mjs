import assert from "node:assert/strict";
import test from "node:test";
import { makePrimeGrid, MAX_BASE, MIN_BASE } from "../docs/prime-grid.mjs";
import { makeTruncationForest, MAX_DIGITS } from "../docs/truncation-forest.mjs";

test("counts each displayed level in base ten", () => {
  const left = makeTruncationForest(10, "left");
  const right = makeTruncationForest(10, "right");
  assert.deepEqual(left.map((level) => level.length), [4, 11, 39, 99, 192, 326, 429, 521, 545]);
  assert.deepEqual(right.map((level) => level.length), [4, 9, 14, 16, 15, 12, 8, 5, 0]);
  assert.deepEqual(left[0], [2, 3, 5, 7].map((value) => ({ value, label: String(value), parent: null })));
  assert.ok(left.flat().every(({ label }) => !label.includes("0")));
});

test("follows the selected truncation and renders higher digits", () => {
  const left = makeTruncationForest(10, "left", 3);
  const right = makeTruncationForest(10, "right", 3);
  assert.deepEqual(left[2].find(({ value }) => value === 113), { value: 113, label: "113", parent: 13 });
  assert.deepEqual(right[2].find(({ value }) => value === 233), { value: 233, label: "233", parent: 23 });
  assert.deepEqual(
    makeTruncationForest(11, "right", 2)[1].find(({ value }) => value === 43),
    { value: 43, label: "3A", parent: 3 },
  );
  const decimalRight = makeTruncationForest(10, "right", 9);
  const chain = [73939133, 7393913, 739391, 73939, 7393, 739, 73, 7];
  for (const [index, value] of chain.entries()) {
    assert.deepEqual(decimalRight[7 - index].find((item) => item.value === value), {
      value,
      label: String(value),
      parent: chain[index + 1] ?? null,
    });
  }
});

test("matches the existing two-digit grid in both directions on every base", () => {
  for (let base = MIN_BASE; base <= MAX_BASE; base += 1) {
    const { cells } = makePrimeGrid(base);
    for (const direction of ["left", "right"]) {
      const expected = cells.filter((cell) => cell[direction]).map(({ value }) => value);
      const actual = makeTruncationForest(base, direction, 2)[1].map(({ value }) => value).sort((a, b) => a - b);
      assert.deepEqual(actual, expected, `${direction}, base ${base}`);
    }
  }
});

test("supports empty forests and rejects invalid inputs", () => {
  for (const direction of ["left", "right"]) {
    assert.deepEqual(makeTruncationForest(MIN_BASE, direction), Array.from({ length: MAX_DIGITS }, () => []));
  }
  for (const base of [MIN_BASE - 1, MAX_BASE + 1, 2.5, "10"]) {
    assert.throws(() => makeTruncationForest(base, "left"), RangeError);
  }
  for (const depth of [0, MAX_DIGITS + 1, 2.5, "3"]) {
    assert.throws(() => makeTruncationForest(10, "right", depth), RangeError);
  }
  assert.throws(() => makeTruncationForest(10, "both"), RangeError);
});

test("enforces the node limit at complete levels", () => {
  const full = makeTruncationForest(10, "left", 5, Infinity);
  assert.deepEqual(makeTruncationForest(10, "left", 5, 54), full.slice(0, 3));
  assert.deepEqual(makeTruncationForest(10, "left", 5, 53), full.slice(0, 2));
  assert.deepEqual(makeTruncationForest(10, "left", 5, 3), []);
  assert.deepEqual(makeTruncationForest(36, "left", 9, 2500).map((level) => level.length), [11, 149, 1593]);
  for (const limit of [0, -1, 2.5, "15", NaN, -Infinity]) {
    assert.throws(() => makeTruncationForest(10, "left", 5, limit), RangeError);
  }
});
