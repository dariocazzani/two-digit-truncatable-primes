import { isPrime } from "./prime-grid.mjs";
import { makeTruncationForest } from "./truncation-forest.mjs";

const SIDES = ["left", "right"];
const SMALL_PRIMES = [2, 3, 5, 7, 11, 13];

function countSide(base, length, side, parents, baseFactors) {
  const stages = [0, 0, 0, 0];
  const addOnLeft = side === "left";
  const place = base ** length;
  for (const parent of parents) {
    for (let digit = addOnLeft ? 1 : 0; digit < base; digit += 1) {
      const value = addOnLeft ? digit * place + parent : parent * base + digit;
      stages[0] += 1;
      if (baseFactors.some((factor) => value % factor === 0)) continue;
      stages[1] += 1;
      if (SMALL_PRIMES.some((prime) => value !== prime && value % prime === 0)) continue;
      stages[2] += 1;
      if (isPrime(value)) stages[3] += 1;
    }
  }
  return { parents: parents.length, stages };
}

export function makeSieveStages(base, length, mode, prime) {
  let parentSets = SIDES.map((side) => makeTruncationForest(base, side, length)
    .at(-1).map(({ value }) => value));
  if (mode === "shared") {
    const [left, right] = parentSets;
    const common = left.filter((value) => right.includes(value));
    parentSets = [common, common];
  } else if (mode === "linked") {
    parentSets = parentSets.map((values) => values.includes(prime) ? [prime] : []);
  }

  const baseFactors = [];
  for (let factor = 2; factor <= base; factor += 1) {
    if (base % factor === 0 && isPrime(factor)) baseFactors.push(factor);
  }
  const rightDigits = Array.from({ length: base }, (_, digit) => digit)
    .filter((digit) => baseFactors.every((factor) => digit % factor !== 0));
  const sides = SIDES.map((side, index) => countSide(base, length, side, parentSets[index], baseFactors));
  return { sides, rightDigits };
}
