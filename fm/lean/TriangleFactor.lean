import WitnessedDifference.FiniteStateEffectReadout
namespace SpineSquare
open WitnessedDifference.FiniteHermitianization WitnessedDifference.FiniteStateEffectReadout
def herm (a b : Rat) (z : GaussianRat) : GMatrix2 := ⟨⟨a,0⟩,z,gconj z,⟨b,0⟩⟩
def tri (a : Rat) (z d : GaussianRat) : GMatrix2 := ⟨⟨a,0⟩,z,gzero,d⟩
theorem gram_tri (a b : Rat) (z d : GaussianRat) (h : gnorm d = a*b-gnorm z) :
    gram (tri a z d) = mscale a (herm a b z) := by
  have diag : z.re*z.re + z.im*z.im + (d.re*d.re + d.im*d.im) = a*b := by
    change gnorm z + gnorm d = a*b
    rw [h]
    rat_ring
  apply matrix_ext <;> apply gaussian_ext <;>
    dsimp [tri, herm, gram, mdagger, mmul, mscale, gadd, gmul, gconj, gzero] <;> first | (rat_ring; done) | (simp only [Q.neg_mul, Q.sub_eq_add_neg, Q.neg_neg]; exact diag)
theorem mass_tri (a b : Rat) (z d : GaussianRat) (h : gnorm d = a*b-gnorm z)
    (trace_one : a+b=1) : frobeniusSquare (tri a z d) = a := by
  calc
    _ = a*a + gnorm z + gnorm d := by dsimp [frobeniusSquare, tri, gnorm, gzero]; rat_ring
    _ = a*(a+b) := by rw [h]; rat_ring
    _ = a := by rw [trace_one, Q.mul_one]
def rectGram (a : Rat) (z d e : GaussianRat) : GMatrix2 :=
  madd (gram (tri a z d)) (gram (tri 0 gzero e))
theorem three_row_gram (a b : Rat) (z d e : GaussianRat)
    (h : gnorm d + gnorm e = a*b-gnorm z) : rectGram a z d e = mscale a (herm a b z) := by
  have diag : (gnorm z + gnorm d) + gnorm e = a*b := by
    rw [Q.add_assoc, h]
    rat_ring
  apply matrix_ext <;> apply gaussian_ext <;>
    dsimp [rectGram, madd, gram, tri, herm, mdagger, mmul, mscale, gadd, gmul, gconj, gzero] <;>
    first | (rat_ring; done) | (simp only [Q.mul_zero, Q.neg_zero, Q.zero_add, Q.add_zero, Q.neg_mul, Q.sub_eq_add_neg, Q.neg_neg]; exact diag)
#print axioms three_row_gram
#print axioms gram_tri
#print axioms mass_tri
end SpineSquare