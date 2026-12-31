# Lesson 1: 10-Problem Mini Set

**These problems test core concepts from Lesson 1. Answers at the end.**

---

## Problems

### Problem 1: Triangle Inequality
Can the following sets of lengths form a triangle? Answer YES or NO.

a) 3, 4, 5
b) 1, 2, 3
c) 5, 12, 13
d) 2, 2, 5

---

### Problem 2: Law of Cosines
A triangle has edges a = 5, b = 7, c = 8.

Find the angle θ_C (opposite edge c) using the Law of Cosines.

Express your answer in degrees (round to nearest degree).

---

### Problem 3: Heron's Formula
Using the same triangle (a = 5, b = 7, c = 8), compute the area.

---

### Problem 4: Angle Sum Check
For the triangle in Problems 2-3, compute all three angles and verify they sum to 180°.

---

### Problem 5: Rigidity DOF
A structure has 5 nodes and 6 edges in 2D.

a) Calculate the internal DOF using the formula 2n - e - 3.
b) Is this structure rigid, under-constrained, or over-constrained?

---

### Problem 6: 3D Rigidity
A tetrahedron has 4 nodes and 6 edges.

Verify that the 3D rigidity formula (3n - e - 6) gives 0 internal DOF.

---

### Problem 7: Intrinsic vs Extrinsic
Classify each property as INTRINSIC or EXTRINSIC:

a) The area of the triangle
b) The x-coordinate of vertex A
c) The angle at vertex B
d) Whether the triangle "points up"
e) The ratio of the longest edge to the shortest edge

---

### Problem 8: Bits of a Triangle
If edge lengths range from 0 to 10 cm and measurement precision is 0.001 cm:

a) How many bits per edge?
b) How many total bits for the three edges?

---

### Problem 9: Degenerate Triangle
For what value of c does the triangle with a = 3, b = 4 become degenerate (zero area)?

---

### Problem 10: Curvature Signature
A triangle drawn on a surface has angles that sum to 190°.

a) What kind of curvature does this indicate?
b) Is this surface locally like a sphere, a saddle, or a flat plane?

---

## Answers

### Answer 1:
a) YES (3+4=7 > 5, 3+5=8 > 4, 4+5=9 > 3)
b) NO (1+2=3, not greater than 3 — degenerate)
c) YES (5+12=17 > 13, etc.)
d) NO (2+2=4 < 5)

### Answer 2:
cos θ_C = (5² + 7² - 8²) / (2 × 5 × 7) = (25 + 49 - 64) / 70 = 10/70 = 1/7

θ_C = arccos(1/7) ≈ 81.79° ≈ **82°**

### Answer 3:
s = (5 + 7 + 8) / 2 = 10

Area = √[10 × (10-5) × (10-7) × (10-8)]
     = √[10 × 5 × 3 × 2]
     = √300
     ≈ **17.32 square units**

### Answer 4:
- θ_C ≈ 81.79° (from Problem 2)
- cos θ_A = (7² + 8² - 5²) / (2 × 7 × 8) = (49 + 64 - 25) / 112 = 88/112 = 11/14
  θ_A = arccos(11/14) ≈ 38.21°
- cos θ_B = (5² + 8² - 7²) / (2 × 5 × 8) = (25 + 64 - 49) / 80 = 40/80 = 1/2
  θ_B = arccos(1/2) = 60°

Sum: 38.21° + 60° + 81.79° = **180°** ✓

### Answer 5:
a) DOF = 2(5) - 6 - 3 = 10 - 6 - 3 = **1**
b) **Under-constrained** (1 DOF means it can still deform)

### Answer 6:
DOF = 3(4) - 6 - 6 = 12 - 6 - 6 = **0** ✓

The tetrahedron is minimally rigid in 3D.

### Answer 7:
a) INTRINSIC (determined by edges alone)
b) EXTRINSIC (depends on coordinate choice)
c) INTRINSIC (derived from edge lengths)
d) EXTRINSIC (depends on orientation convention)
e) INTRINSIC (ratio of edge lengths)

### Answer 8:
a) Bits per edge = log₂(10 / 0.001) = log₂(10,000) ≈ **13.3 bits**
b) Total ≈ 3 × 13.3 ≈ **40 bits**

### Answer 9:
Degenerate when a + b = c or |a - b| = c

- a + b = c → 3 + 4 = 7 → **c = 7**
- |a - b| = c → |3 - 4| = 1 → c = 1

So c = 1 or c = 7 gives degenerate triangles.

### Answer 10:
a) Angle sum > 180° indicates **positive curvature**
b) This is locally like a **sphere** (positive Gaussian curvature)

---

## Scoring Guide

- 9-10 correct: Ready for Lesson 2
- 7-8 correct: Review weak areas, then proceed
- 5-6 correct: Re-read relevant sections
- < 5 correct: Work through Lesson 1 again with the notebook exercises

---

*End of 10-Problem Mini Set*
