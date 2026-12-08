import assert from "node:assert/strict";
import test from "node:test";
import { makeSieveStages } from "../docs/sieve-counts.mjs";

test("counts base-six extensions for the full, common and selected parents", () => {
  const full = makeSieveStages(6, 2, "full");
  assert.deepEqual(full.rightDigits, [1, 5]);
  assert.deepEqual(full.sides, [
    { parents: 4, stages: [20, 20, 12, 12] },
    { parents: 5, stages: [30, 10, 6, 6] },
  ]);
  assert.deepEqual(makeSieveStages(6, 2, "shared").sides, [
    { parents: 2, stages: [10, 10, 6, 6] },
    { parents: 2, stages: [12, 4, 3, 3] },
  ]);
  assert.deepEqual(makeSieveStages(6, 2, "linked", 17).sides, [
    { parents: 1, stages: [5, 5, 3, 3] },
    { parents: 1, stages: [6, 2, 2, 2] },
  ]);
});

test("keeps linked parents on their eligible sides", () => {
  const empty = { parents: 0, stages: [0, 0, 0, 0] };
  assert.deepEqual(makeSieveStages(6, 2, "linked", 13).sides, [
    empty,
    { parents: 1, stages: [6, 2, 2, 2] },
  ]);
  assert.deepEqual(makeSieveStages(6, 2, "linked", 21).sides, [empty, empty]);
  assert.deepEqual(makeSieveStages(11, 3, "shared").sides, [empty, empty]);
});
