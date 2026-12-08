const DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
const MILLER_RABIN_BASES = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];

export const MIN_BASE = 2;
export const MAX_BASE = DIGITS.length;

export function digitLabel(digit) {
  return DIGITS[digit];
}

export function isPrime(value) {
  if (!Number.isSafeInteger(value) || value < 2) return false;
  if (value % 2 === 0 || value % 3 === 0) return value === 2 || value === 3;
  if (value > 1_000_000) return passesMillerRabin(BigInt(value));
  // The remaining possible prime divisors are 1 or 5 modulo 6.
  for (let divisor = 5; divisor * divisor <= value; divisor += 6) {
    if (value % divisor === 0 || value % (divisor + 2) === 0) return false;
  }
  return true;
}

function passesMillerRabin(value) {
  // The first twelve prime bases suffice throughout the safe integer range.
  // Sorenson and Webster, Theorem 1.1: https://arxiv.org/abs/1509.00864
  const minusOne = value - 1n;
  let oddPart = minusOne;
  let squarings = 0;
  while (oddPart % 2n === 0n) {
    oddPart /= 2n;
    squarings += 1;
  }

  return MILLER_RABIN_BASES.every((base) => {
    let power = 1n;
    let factor = base;
    for (let exponent = oddPart; exponent > 0n; exponent >>= 1n) {
      if ((exponent & 1n) !== 0n) power = power * factor % value;
      factor = factor * factor % value;
    }
    if (power === 1n || power === minusOne) return true;
    for (let step = 1; step < squarings; step += 1) {
      power = power * power % value;
      if (power === minusOne) return true;
    }
    return false;
  });
}

export function makePrimeGrid(base) {
  if (!Number.isInteger(base) || base < MIN_BASE || base > MAX_BASE) {
    throw new RangeError(`Base must be an integer from ${MIN_BASE} to ${MAX_BASE}.`);
  }

  const primes = Array.from({ length: base * base }, (_, value) => isPrime(value));
  const cells = [];
  let rightCount = 0;
  let leftCount = 0;

  for (let leading = 1; leading < base; leading += 1) {
    for (let trailing = 0; trailing < base; trailing += 1) {
      const value = base * leading + trailing;
      const prime = primes[value];
      const right = prime && primes[leading];
      const left = prime && primes[trailing];
      if (right) rightCount += 1;
      if (left) leftCount += 1;
      cells.push({ leading, trailing, value, prime, right, left });
    }
  }

  return { base, cells, rightCount, leftCount };
}
