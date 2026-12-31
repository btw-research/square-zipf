"""Compare two placements of sixteen words. Run with PYTHONPATH=src."""

from square import fit, zipf_grid


def main():
    consecutive = [list(range(i, i + 4)) for i in (1, 5, 9, 13)]
    for name, grid in (("first column", zipf_grid(4)), ("consecutive", consecutive)):
        result = fit(grid)
        print(f"{name}: {result.nats:.8f} nats per word")


if __name__ == "__main__":
    main()
