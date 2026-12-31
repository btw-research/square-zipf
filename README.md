# Square Zipf

Measure the extra log loss from predicting a word's row and column independently. Use Python to compare square dictionaries with Zipf frequencies.

## Where should the rarest word go?

Suppose you want two small predictions in place of one large vocabulary prediction. With four words and frequencies proportional to 1, 1/2, 1/3 and 1/4, all eight best layouts put the rarest word diagonally opposite the most common one. Swap just two entries and the extra loss can grow more than twentyfold.

## What's inside

- [Python library and command](src/square.py) to fit a layout, compare all four-word layouts exactly and score individual layouts up to 1,024 words.
- [Sixteen-word comparison](examples/compare.py) and [tests](tests/test_square.py) for the probabilities, rankings and invalid inputs.
- [Lean proof](formal/README.md) of how the best possible loss scales with side length. [Applications](APPLICATIONS.md) cover layout choice and the limits of further search.

## What independence costs

The numbers in this dictionary are frequencies out of 25. Rank 1 sits in the top left.

| | Left | Right | Row total |
| --- | ---: | ---: | ---: |
| Top | 12 | 6 | 18 |
| Bottom | 4 | 3 | 7 |
| Column total | 16 | 9 | 25 |

A predictor that learns the row and column frequencies perfectly assigns rank 1 a probability of $(18/25)(16/25)=288/625$. Its true probability is $12/25=300/625$. Even the best placement leaves a gap. The program averages the natural log of true probability divided by predicted probability over all words, weighted by their frequencies.

## Quick start

From the checkout with Python 3.11 or later, using only the standard library, run

```sh
python3 -BS src/square.py
```

```text
24 placements, 8 exact minimizers
grid [[1, 2], [3, 4]]
rows 18/25 7/25
columns 16/25 9/25
fitted loss in nats (approx) 0.00391372430530
```

The grid contains **ranks**. It shows the first winner in dictionary order. The row and column predictions are fractions. The final line is the expected extra log loss in nats per word. Lower is better.

## Compare layouts

[Choose among four-word layouts](APPLICATIONS.md#choose-a-four-word-layout) by changing the grid. Swapping ranks 2 and 4 keeps the column totals fixed but changes the row totals to 15 and 10.

```sh
python3 -BS src/square.py --grid '[[1,4],[3,2]]'
PYTHONPATH=src python3 -BS examples/compare.py
```

For sixteen words, [compare two larger dictionaries](APPLICATIONS.md#compare-larger-layouts). One puts the top four ranks in the first column, then fills the gaps row by row. The baseline fills consecutive rows. Both refit the two predictors after each change.

| Words | Layout | Extra nats per word, rounded |
| ---: | --- | ---: |
| 4 | Ranks 1 and 4 opposite | 0.00391372 |
| 4 | Swapped ranks 2 and 4 | 0.08397207 |
| 16 | First column | 0.00424050 |
| 16 | Consecutive rows | 0.01940690 |

The sixteen-word comparison settles only this choice. [How far can search help?](APPLICATIONS.md#decide-whether-to-keep-searching) The proof gives bounds for all square sizes.

## What the fit minimizes

Write $H_N=\sum_{r=1}^N 1/r$. For a placement $r_{ij}$ the true cell
probability is $P_{ij}=1/(r_{ij}H_{m^2})$. Predicting the row with
probabilities $u$ and the column with probabilities $v$ gives
$Q_{ij}=u_i v_j$. Both vectors must be positive and sum to one.
A zero would assign infinite log loss to a possible word.

The expected extra loss relative to predicting $P$ is

$$
D(P\|Q)=\sum_{ij} P_{ij}\ln\frac{P_{ij}}{Q_{ij}}.
$$

Let $a,b$ be the row and column sums of $P$. Split each log ratio at
$a_i b_j$ and sum the row and column terms separately to get

$$
D(P\|uv^\top)=D(P\|ab^\top)+D(a\|u)+D(b\|v).
$$

The last two divergences are nonnegative and both vanish at $u=a,v=b$.
This gives the **best independent prediction for a fixed placement**.
The remaining loss is the mutual information between row and column.

For four words, $25P_{ij}$ takes the integer values 12, 6, 4 and 3.
So `key_two` can compare the fitted losses exactly by comparing

$$
\exp(25D)=\prod_{ij}\left(\frac{P_{ij}}{a_i b_j}\right)^{25P_{ij}}
$$

as rational numbers. The exponential is strictly increasing.
`exhaustive_two()` returns all 24 fits sorted by this key, breaking ties
by grid in lexicographic order. The eight minimum keys coincide exactly.
In every winner ranks 1 and 4 sit diagonally opposite each other.

You can see why without running the search. The joint entropy is fixed,
so minimize the sum of the two marginal entropies. Up to order, each axis
splits the 25 units of mass into one of three pairs, $(18,7)$, $(16,9)$
or $(15,10)$. The axes use different splits. Binary entropy increases
as the smaller share approaches half. The first two splits win, forcing
rank 4 opposite rank 1. Choose one of four cells for rank 1 and one of
the two remaining orders for ranks 2 and 3.

## What holds for every square size

Let $B_m$ be the infimum over **all** bijective placements and positive
independent predictors for this Zipf law. For every integer $m\ge 2$,
`Arithmetica.BestSquare.interval` gives

$$
\frac{1}{7056\ln m}\le B_m\le\frac{1}{\ln m}.
$$

The lower bound applies to every candidate. The upper bound needs just
one. The proof uses the first-column placement with row probabilities
$1/(iH_m)$ and column probabilities $1/2$ followed by $m-1$ copies of
$1/(2(m-1))$. The tool refits both marginals on that grid, which can
only improve or preserve the loss. The theorem leaves the optimal
placement open.

See [the Lean guide](formal/README.md) for the exact statement and replay. It covers the two bounds on the infimum. The marginal identity above, the Python implementation and the finite search are checked separately.

## Limits

The frequencies must be exactly proportional to inverse rank. The theorem covers a full square and independent predictions at one state. Real text, different exponents, missing cells and a column prediction conditioned on the row change the problem. The Python limit is side length 32. Exact probabilities can have large denominators. Losses use 50 working decimal digits, so equal printed values alone cannot establish a tie.

## Reproduce and adapt

```sh
PYTHONPATH=src python3 -BS -m unittest discover -s tests -v
python3 -BS src/square.py --size 4
```

Expect six tests to pass. The second command prints the first-column grid and its fit. Pass `fit(grid)` a list or tuple of rows, each a list or tuple containing integer ranks. Use every rank from 1 through $m^2$ once. Read `joint`, `rows`, `columns` and `nats` from its result. Invalid sizes, shapes or ranks raise `ValueError`. Malformed CLI input exits with status 2. The [caller guide](AGENTS.md) shows how to import `fit` elsewhere, validate a changed input and replay the proof.

## Related work

[Jevtic, Jennings and Rudolph](https://arxiv.org/pdf/1112.3372#page=15) relate ordered probability tables to the problem of minimizing correlations.
[Painsky, Rosset and Feder](https://arxiv.org/abs/1508.04934) study
invertible transformations that minimize total correlation. Their
[coding experiments](https://arxiv.org/pdf/1607.07003#page=10) include
Zipf sources. [Van Dam and Hayden](https://arxiv.org/pdf/quant-ph/0201041#page=2)
use an inverse-rank spectrum for a different approximation problem.
[LightRNN](https://arxiv.org/pdf/1610.09893#page=4) allows the row to
inform the column prediction, outside the independence assumption here.
This release makes no priority claim.

## Credits

Nick Oak, with assistance from OpenAI Codex on the mathematics,
formalization, software and writing. This work has not been
peer reviewed. See [citation details](CITATION.cff) and [NOTICE](NOTICE).

Original software, Lean proofs and code examples use the
[PolyForm Noncommercial License 1.0.0](LICENSE). Original writing uses
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
For commercial software requests, open a
[public issue](https://github.com/btw-research/square-zipf/issues)
with non-confidential details only.
