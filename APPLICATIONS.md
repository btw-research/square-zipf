# When to use Square Zipf

Start with a vocabulary of exactly $m^2$ ranks. Assume probability proportional to inverse rank and a product of two predictions. A code that predicts the column after seeing the row needs a different calculation.

## Choose a four-word layout

Use [`exhaustive_two`](src/square.py) when you can assign four ranks freely. Read the first grid and its [exact key](README.md#what-the-fit-minimizes), then compare any ties with that key. [All 24 layouts](tests/test_square.py) give three distinct losses and eight equal winners. Choose a winner that fits your other constraints. If access time matters, measure it separately. It never enters the loss.

## Compare larger layouts

Use [`fit`](src/square.py) to compare two existing rank tables up to side length 32. The [sixteen-word example](examples/compare.py) puts the top four words in the first column. It costs about 0.00424 extra nats per word compared with 0.01941 for consecutive ranks across rows. This favors the first layout under equal costs elsewhere. Neither the example nor a close decimal comparison certifies a global optimum.

## Decide whether to keep searching

If the goal is to improve the **rate** at which the best extra loss falls as the vocabulary grows, [`BestSquare.interval`](formal/Arithmetica/BestSquare.lean) bounds that loss above and below by positive constants divided by the natural logarithm of the side length. See [the assumptions and constants](formal/README.md). Rearranging ranks alone cannot improve that rate. The constants are far apart. A fixed-size search may still be worthwhile.

For a corpus with empirical word counts, a different power law or a conditional model, stop here. Ranks alone cannot tell you the loss in those settings.
