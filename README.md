# Truncatable primes in Lean

**TL;DR.** In infinitely many integer bases, more two-digit primes stay prime when you delete the right digit than when you delete the left. The proportion of bases where this happens tends to zero.

The Lean 4 companion to Dario Cazzani’s [*Left and right truncation of two-digit primes*](https://www.alphaxiv.org/abs/2612.two-digit-truncatable-primes).

[![Read the preprint on alphaXiv](https://img.shields.io/badge/Preprint-alphaXiv-5B43A3)](https://www.alphaxiv.org/abs/2612.two-digit-truncatable-primes)
[![Open the interactive explorer](https://img.shields.io/badge/Interactive-Explorer-23604B)](https://dariocazzani.github.io/two-digit-truncatable-primes/)
[![See what Lean 4.24.0 checks](https://img.shields.io/badge/Lean-4.24.0-245D8A)](lean/README.md)
[![Read the MIT license](https://img.shields.io/badge/License-MIT-64704F)](LICENSE)

[![Two copies of the base-six digit grid. The prime 25₆ is outlined in leading-digit row 2 on the left and trailing-digit column 5 on the right.](docs/images/row-column-walkthrough.png)](https://dariocazzani.github.io/two-digit-truncatable-primes/walkthrough.html#proof-count)

In base 6, $25_6=17$ is prime, and both of its digits are prime. It counts once in row 2 when you keep the leading digit, and once in column 5 when you keep the trailing digit. Open the image to try both views in the walkthrough.

## Two main results

For an integer base $b\ge 2$, let $R(b)$ count the two-digit primes that leave a prime after deleting the rightmost digit. Let $L(b)$ count those that leave a prime after deleting the leftmost digit.

### How often does right truncation win?

As $X\to\infty$, the number of bases through $X$ where $R(b)>L(b)$ is

$$
\begin{gathered}
\#\{b\in\mathbb Z\mid 2\le b\le X,\ R(b)>L(b)\} \\
=\frac{e^{-\gamma}}{2}\frac{X}{\log\log X}
+O\!\left(\frac{X}{(\log\log X)^2}\right).
\end{gathered}
$$

Here $\gamma$ is Euler’s constant. The count grows without bound. Dividing by $X$ shows that the proportion of winning bases tends to zero at the rate $1/\log\log X$.

### What decides which side wins?

For every fixed $M>0$ and sufficiently large $B$, both counts are positive and the following holds for integer bases $b\in[B,2B)$ with at most $O_M(B/(\log B)^M)$ exceptions. Write $h=\log b$.

$$
\log\frac{R(b)}{L(b)}
=-\log\frac{b}{\varphi(b)}
+\frac{1}{2h^2}+\frac{9}{4h^3}+O_M(h^{-4}).
$$

Euler’s totient $\varphi(b)$ counts the residue classes coprime to $b$. The totient term favors left truncation. The positive corrections favor right truncation. The sign of the log ratio tells you which side wins.

## What Lean checks

Lean verifies the finite digit-counting identities and selected deductions from the paper’s analytic estimates, including the signed comparison from bounds on the two prime counts. The manuscript proves the prime-distribution estimates, the full frequency asymptotic, and the semiprime construction.

- [Reproduce the checks](REPRODUCE.md)
- [Match the Lean theorems to the paper](lean/README.md)
- [Cite the software](CITATION.cff)
