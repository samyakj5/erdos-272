"""Cache the pure rectangle-counting helper across all guard estimators."""
from functools import cache
import guard86,guard89,guard98,guard100,guard107
pairs=cache(guard86.pairs)
for m in (guard86,guard89,guard98,guard100,guard107):
    m.pairs=pairs
