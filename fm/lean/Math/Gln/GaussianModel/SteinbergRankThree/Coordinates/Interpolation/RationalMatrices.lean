import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Newton
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Lagrange
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions

noncomputable section

namespace SteinbergRankThree.Coordinates
open Half

variable [Datum] {𝕜 : Coef} {P : Type} [Leaf P] {z z' v : P → Fin 3 → Cl} {f g : P → Pol Cl}

variable (𝕜) in
structure IsColumn (z : P → Fin 3 → Cl) : Prop where
  isFn (x : Row) : IsFn 𝕜 fun p => dot (z p) x
  inv (x : Row) : IsFn 𝕜 fun p => (dot (z p) x)⁻¹

theorem isColumn_vec {z : P → Hs} (h : IsFn 𝕜 z) : IsColumn 𝕜 fun p => (z p).vec := ⟨Hs.isFn_form h, Hs.isFn_form_inv h⟩

theorem IsColumn.site (h : IsColumn 𝕜 z) (γ) : IsColumn 𝕜 fun p => site (z p) γ := by
  constructor <;> intro x <;> simp only [dot_site]; exacts [h.isFn _, h.inv _]

variable (𝕜) in
def IsFnPol (f : P → Pol Cl) : Prop := ∃ q : Pol (Fn 𝕜 P), ∀ p, f p = q.map ((Pi.evalRingHom _ p).comp (Fn 𝕜 P).val.toRingHom)

theorem IsFnPol.coeff (h : IsFnPol 𝕜 f) (n) : IsFn 𝕜 fun p => (f p).coeff n := by
  obtain ⟨q, e⟩ := h
  simp only [e, MvPolynomial.coeff_map]; exact mem_Fn.1 (q.coeff n).2

theorem IsFnPol.C {c : P → Cl} (h : IsFn 𝕜 c) : IsFnPol 𝕜 fun p => .C (c p) := ⟨.C ⟨c, mem_Fn.2 h⟩, by simp⟩

theorem IsFnPol.X (j) : IsFnPol 𝕜 fun _ : P => .X j := ⟨.X j, by simp⟩

theorem IsFnPol.add (h : IsFnPol 𝕜 f) (h' : IsFnPol 𝕜 g) : IsFnPol 𝕜 fun p => f p + g p := 
  let ⟨q, e⟩ := h; let ⟨q', e'⟩ := h'; ⟨q + q', fun p => by rw [map_add, ← e, ← e']⟩

theorem IsFnPol.mul (h : IsFnPol 𝕜 f) (h' : IsFnPol 𝕜 g) : IsFnPol 𝕜 fun p => f p * g p := 
  let ⟨q, e⟩ := h; let ⟨q', e'⟩ := h'; ⟨q * q', fun p => by rw [map_mul, ← e, ← e']⟩

theorem IsFnPol.sub (h : IsFnPol 𝕜 f) (h' : IsFnPol 𝕜 g) : IsFnPol 𝕜 fun p => f p - g p :=
  let ⟨q, e⟩ := h; let ⟨q', e'⟩ := h'; ⟨q - q', fun p => by rw [map_sub, ← e, ← e']⟩

theorem IsFnPol.sum {ι : Type*} (s : Finset ι) {f : ι → P → Pol Cl} (h : ∀ i, IsFnPol 𝕜 (f i)) : IsFnPol 𝕜 fun p => ∑ i ∈ s, f i p := by
  choose q e using h; exact ⟨∑ i ∈ s, q i, fun p => by simp only [map_sum, e]⟩

theorem IsFnPol.prod {ι : Type*} (s : Finset ι) {f : ι → P → Pol Cl} (h : ∀ i, IsFnPol 𝕜 (f i)) : IsFnPol 𝕜 fun p => ∏ i ∈ s, f i p := by
  choose q e using h; exact ⟨∏ i ∈ s, q i, fun p => by simp only [map_prod, e]⟩

theorem IsFnPol.pow (h : IsFnPol 𝕜 f) (n : ℕ) : IsFnPol 𝕜 fun p => f p ^ n := let ⟨q, e⟩ := h; ⟨q ^ n, fun p => by rw [map_pow, ← e]⟩

theorem IsFnPol.aeval (h : IsFnPol 𝕜 f) {q : P → Fin 3 → Pol Cl} (h' : ∀ j, IsFnPol 𝕜 fun p => q p j) : IsFnPol 𝕜 fun p => (f p).aeval (q p) := by
  obtain ⟨u, e⟩ := h
  simp only [e]; clear e
  induction u using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]; exact .C (mem_Fn.1 c.2)
  | add u v a b => simp only [map_add]; exact a.add b
  | mul_X u j a => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]; exact a.mul (h' j)

theorem IsFnPol.shifted (h : IsFnPol 𝕜 f) (h' : ∀ j, IsFn 𝕜 fun p => v p j) : IsFnPol 𝕜 fun p => shifted (v p) (f p) := 
  h.aeval fun j => (IsFnPol.X j).add (.C (h' j))

theorem IsColumn.binom₃ (h : IsColumn 𝕜 z) (m k) : IsFnPol 𝕜 fun p => binom₃ (z p) m k := by
  simp only [Coordinates.binom₃, binom, map_prod, map_mul, Polynomial.aeval_sub, Polynomial.aeval_C, Polynomial.aeval_X]
  exact .prod _ fun j => .prod _ fun i => (IsFnPol.C (h.inv _)).mul ((IsFnPol.X j).sub (.C (h.isFn _)))

theorem IsColumn.lagrangeInterpolant (h : IsColumn 𝕜 z) (m j) (h' : IsFnPol 𝕜 f) : IsFnPol 𝕜 fun p => (lagrangeInterpolant (z p) m j).aeval (f p) := by
  simp only [Coordinates.lagrangeInterpolant, lagrange, Lagrange.basis, Lagrange.basisDivisor, Algebra.smul_def, Polynomial.algebraMap_apply, map_sum, map_prod,
    map_mul, Polynomial.aeval_sub, Polynomial.aeval_C, Polynomial.aeval_X, ← LinearMap.map_sub]
  exact .sum _ fun k => (IsFnPol.C (isFn_algebraMap _)).mul (.prod _ fun i => (IsFnPol.C (h.inv _)).mul (h'.sub (.C (h.isFn _))))

theorem IsColumn.coef₃ (h : IsColumn 𝕜 z) (m k) (h' : IsFnPol 𝕜 f) : IsFn 𝕜 fun p => coef₃ (z p) m k (f p) := by
  simp only [Coordinates.coef₃, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, newton]
  refine .sum fun i _ => .mul (.prod fun j _ => .div (.prod fun _ _ => h.isFn _) (IsInv.prod fun _ _ => h.inv _)) ?_
  have := (h'.shifted (v := fun p j => dot (z p) (node m (i j))) fun j => h.isFn _).coeff 0
  simp only [coeff_zero_shifted] at this; exact this

end SteinbergRankThree.Coordinates
