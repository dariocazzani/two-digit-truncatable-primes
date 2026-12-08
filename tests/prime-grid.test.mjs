import assert from "node:assert/strict";
import test from "node:test";
import { digitLabel, isPrime, makePrimeGrid, MAX_BASE, MIN_BASE } from "../docs/prime-grid.mjs";

test("counts left wins, right wins, and ties", () => {
  for (const [base, right, left] of [[3, 1, 1], [10, 9, 11], [11, 10, 8]]) {
    const { rightCount, leftCount } = makePrimeGrid(base);
    assert.deepEqual([rightCount, leftCount], [right, left], `base ${base}`);
  }
});

test("checks the whole number and the correct surviving digit", () => {
  const { cells } = makePrimeGrid(10);
  assert.deepEqual(cells[3], { leading: 1, trailing: 3, value: 13, prime: true, right: false, left: true });
  assert.deepEqual(cells[19], { leading: 2, trailing: 9, value: 29, prime: true, right: true, left: false });
  assert.deepEqual(cells[15], { leading: 2, trailing: 5, value: 25, prime: false, right: false, left: false });
});

test("checks large primes and strong pseudoprimes exactly", () => {
  for (const value of [999_983, 1_000_003, 2_147_483_647]) {
    assert.equal(isPrime(value), true, String(value));
  }
  for (const value of [1_000_003 ** 2, 3_215_031_751, 341_550_071_728_321]) {
    assert.equal(isPrime(value), false, String(value));
  }
  assert.equal(isPrime(Number.MAX_SAFE_INTEGER + 2), false);
});

test("covers both supported boundaries and rejects invalid bases", () => {
  for (const base of [MIN_BASE, MAX_BASE]) {
    const { cells } = makePrimeGrid(base);
    assert.equal(cells.length, base * (base - 1));
    assert.equal(cells[0].value, base);
    assert.equal(cells.at(-1).value, base * base - 1);
  }
  assert.deepEqual([0, 9, 10, 35].map(digitLabel), ["0", "9", "A", "Z"]);
  for (const base of [MIN_BASE - 1, MAX_BASE + 1, 2.5, "10"]) {
    assert.throws(() => makePrimeGrid(base), RangeError);
  }
});
