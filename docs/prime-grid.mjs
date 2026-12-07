const DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";

export const MIN_BASE = 2;
export const MAX_BASE = DIGITS.length;

export function digitLabel(digit) {
  return DIGITS[digit];
}

export function isPrime(value) {
  if (value < 2) return false;
  if (value % 2 === 0 || value % 3 === 0) return value === 2 || value === 3;
  // The remaining possible prime divisors are 1 or 5 modulo 6.
  for (let divisor = 5; divisor * divisor <= value; divisor += 6) {
    if (value % divisor === 0 || value % (divisor + 2) === 0) return false;
  }
  return true;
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
