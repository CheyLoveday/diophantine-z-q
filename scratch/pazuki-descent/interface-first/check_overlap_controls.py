"""Exact bounded controls for the scalar specialization and overlap formula."""

from itertools import product
import json


def add(left, right):
    return tuple((a + b) % 3 for a, b in zip(left, right))


def scale(value, scalar):
    return tuple(scalar * a % 3 for a in value)


def multiply(left, right):
    """Use C = F3 × F3 × F3[u]/(u² + 1), in the basis 1,u on F9."""
    a, b, c, d = left
    e, f, g, h = right
    return a * e % 3, b * f % 3, (c * g - d * h) % 3, (c * h + d * g) % 3


def polynomial_square(coefficients):
    zero = (0, 0, 0, 0)
    result = [zero] * (2 * len(coefficients) - 1)
    for i, left in enumerate(coefficients):
        for j, right in enumerate(coefficients):
            result[i + j] = add(result[i + j], multiply(left, right))
    return result


def check_scalar():
    assert all((u * u + 1) % 3 for u in range(3))
    zero, one = (0, 0, 0, 0), (1, 1, 1, 0)
    coefficients = list(product(range(3), repeat=4))
    signs, specialized_to_one = 0, [0, 0, 0]
    for constant, linear in product(coefficients, repeat=2):
        if polynomial_square((constant, linear)) != [one, zero, zero]:
            continue
        signs += 1
        for point in range(3):
            if add(constant, scale(linear, point)) == one:
                specialized_to_one[point] += 1
                assert (constant, linear) == (one, zero)
    assert signs == 8 and specialized_to_one == [1, 1, 1]
    return {
        "algebra": "F3[t] tensor (F3 x F3 x F3[u]/(u^2+1))",
        "polynomials": len(coefficients) ** 2,
        "degree_at_most": 1,
        "square_one": signs,
        "square_one_with_each_identity_specialization": specialized_to_one,
    }


def check_overlap(order, multiplier):
    group = range(order)
    kernel = [h for h in group if multiplier * h % order == 0]
    actual = {
        (x, y) for x, y in product(group, repeat=2)
        if multiplier * (x - y) % order == 0
    }
    transported = {(x, (x + h) % order) for x, h in product(group, kernel)}
    assert actual == transported and len(actual) == order * len(kernel)
    moved = 0
    for x, y in actual:
        h = (y - x) % order
        assert (y, (-h) % order) == (y, (x - y) % order)
        moved += h != (-h) % order
    return {"group_order": order, "multiplier": multiplier,
            "pairs": len(actual), "swaps_changing_kernel_coordinate": moved}


if __name__ == "__main__":
    doubling = check_overlap(6, 2)
    tripling = check_overlap(6, 3)
    assert doubling["swaps_changing_kernel_coordinate"] == 0
    assert tripling["swaps_changing_kernel_coordinate"] == 12
    print(json.dumps({"scalar": check_scalar(), "overlaps": [doubling, tripling]}, indent=2))
