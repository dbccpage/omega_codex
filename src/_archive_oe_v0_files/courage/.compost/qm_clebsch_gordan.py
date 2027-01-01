import math
from fractions import Fraction
from typing import List, Dict, Tuple, Union, Set
import functools

# --- Helper Functions ---

@functools.lru_cache(maxsize=None)
def _factorial(n: int) -> int:
    """
    Memoized factorial function.
    Raises ValueError for negative input, as factorials are not defined for negative numbers.
    """
    if n < 0:
        raise ValueError(f"Factorial is not defined for negative numbers: {n}")
    return math.factorial(n)

@functools.lru_cache(maxsize=None)
def _square_free_int(n: int) -> Tuple[int, int]:
    """
    Decomposes an integer n into (coefficient, square_free_part) such that sqrt(n) = coefficient * sqrt(square_free_part).
    Example: _square_free_int(12) returns (2, 3) because sqrt(12) = 2*sqrt(3).
    Example: _square_free_int(72) returns (6, 2) because sqrt(72) = 6*sqrt(2).
    """
    if n < 0:
        raise ValueError(f"Cannot take square root of negative number for square-free decomposition: {n}")
    if n == 0:
        return 0, 1 # sqrt(0) is 0. Represented as 0 * sqrt(1)

    coeff = 1
    sf_part = n
    
    # Iterate through potential prime factors up to sqrt(sf_part)
    # Using integer square root for optimization.
    for i in range(2, int(math.isqrt(sf_part)) + 1):
        if i * i > sf_part:
            break
        
        while sf_part % (i * i) == 0:
            coeff *= i
            sf_part //= (i * i)
            
    return coeff, sf_part

# --- SqrtRational Class for Exact Arithmetic ---

class SqrtRational:
    """
    Represents numbers of the form `sum(rational_coeff_i * sqrt(square_free_int_part_i))`.
    Internally stores a dictionary mapping `square_free_int_part` (int) to `rational_coefficient` (Fraction).
    This design allows for exact addition, subtraction, multiplication, and division,
    correctly grouping terms with identical square-free parts.
    """
    def __init__(self, rational_coeff: Union[int, float, Fraction, 'SqrtRational'] = 0, square_free_int_part: int = 1):
        self.terms: Dict[int, Fraction] = {} # sf_int -> rational_coeff

        if isinstance(rational_coeff, SqrtRational):
            self.terms =