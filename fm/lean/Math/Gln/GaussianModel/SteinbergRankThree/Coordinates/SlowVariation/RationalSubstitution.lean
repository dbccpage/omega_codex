import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.CoefficientOrders

noncomputable section

namespace SteinbergRankThree.Coordinates
open Half MvPolynomial
open Finsupp (weight)

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {y : P} {t : ℝ} {w : Fin 3 → ℝ} {f : P → Pol Cl} {Z Z' : P → Hs}

def drift (z e : Fin 3 → Cl) (m : ℕ) : Polynomial Cl :=
  Lagrange.interpolate (.range (ℓ ^ (3 * m))) (fun k => dot z (node m k)) fun k => dot e (node m k)

def subst (z z' : Fin 3 → Cl) (m : ℕ) : Pol Cl →ₐ[Cl] Pol Cl := aeval fun j => X j + (drift z' (z - z') m).aeval (X j)

def recentre (v v' : Fin 3 → Cl) (S : Pol Cl →ₐ[Cl] Pol Cl) : Pol Cl →ₐ[Cl] Pol Cl := (shifted v').comp (S.comp (shifted (-v)))

def substRoundTripError (z z' : Fin 3 → Cl) (m : ℕ) : Module.End Cl (Pol Cl) := 1 - ((subst z' z m).comp (subst z z' m)).toLinearMap

def approxInvSubst (z z' : Fin 3 → Cl) (m n : ℕ) : Module.End Cl (Pol Cl) := (∑ k ∈ .range n, substRoundTripError z z' m ^ k) * (subst z' z m).toLinearMap

theorem approxInvSubst_subst (z z' m n f) : approxInvSubst z z' m n (subst z z' m f) = f - (substRoundTripError z z' m ^ n) f := by
  simpa [approxInvSubst, substRoundTripError] using LinearMap.congr_fun (geom_sum_mul_neg (substRoundTripError z z' m) n) f

@[simp] theorem subst_self (z m) : subst z z m = .id _ _ := by ext1; simp [subst, drift, dot_apply]

theorem recentre_shifted (v v' S f) : recentre v v' S (shifted v f) = shifted v' (S f) := by simp [recentre, shifted_shifted]

theorem subst_X_sub_mem (z z' m j) : subst z z' m (X j) - X j ∈ below Cl (ℓ ^ (3 * m) : ℕ) := by
  have p : 0 < ℓ ^ (3 * m) := pow_pos (Fact.out : ℓ.Prime).pos _
  have : (drift z' (z - z') m).natDegree < ℓ ^ (3 * m) := by
    simp only [drift, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor]
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k h => ?_).trans_lt (Nat.sub_one_lt p.ne')
    refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_prod_le ..).trans ?_)
    exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => (Polynomial.natDegree_C_mul_le ..).trans (by simp)).trans (by simp [h])
  convert pure₃_mem_below (p := Pi.mulSingle j (drift z' (z - z') m)) fun i => Nat.cast_lt.2 (?_ : _ < ℓ ^ (3 * m))
  · rw [pure₃, Finset.prod_eq_single j] <;> simp +contextual [subst]
  · by_cases e : i = j <;> simp [e, this, p]

theorem graded_binom₃ (hZ : IsFn 𝕜 Z) (m k) : Graded 𝕜 y 0 0 fun x => binom₃ (Z x).vec m k := by
  simp only [binom₃, binom, map_prod, map_mul, Polynomial.aeval_C, Polynomial.aeval_sub, Polynomial.aeval_X]
  exact .plain_prod fun j => .plain_prod fun i =>
    ((Graded.C (Hs.isFn_form_inv hZ _)).mul ((Graded.plain_X j).sub (.C (Hs.isFn_form hZ _)))).mono (by simp)

theorem isFn_site (hZ : IsFn 𝕜 Z) {ζ : P → Fin 3 → Cl} (hζ : IsFn 𝕜 ζ) (a j) : IsFn 𝕜 fun x => (site (Z x).vec a + ζ x) j :=
  (Hs.isFn_form hZ _).add ((isFn_apply j).comp hζ)

structure IsMotion (𝕜 : Coef) (y : P) (S : P → Pol Cl →ₐ[Cl] Pol Cl) : Prop where
  graded (j) : Graded 𝕜 y 0 0 fun x => S x (X j)
  self (g) : S y g = g

theorem isMotion_subst (hZ : IsFn 𝕜 Z) (hZ' : IsFn 𝕜 Z') (e : Z y = Z' y) (m) : IsMotion 𝕜 y fun x => subst (Z x).vec (Z' x).vec m := by
  refine ⟨fun j => ?_, by simp [e]⟩
  simp only [subst, aeval_X, drift, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor, ← map_sub (dot _), map_sum, map_prod,
    map_mul, Polynomial.aeval_C, Polynomial.aeval_sub, Polynomial.aeval_X]
  refine (Graded.plain_X j).add (.sum fun k _ => ((Graded.C ?_).mul (.plain_prod fun i => ?_)).mono (by simp))
  · simp only [dot_apply, Pi.sub_apply]; is_fn
  · exact ((Graded.C (Hs.isFn_form_inv hZ' _)).mul ((Graded.plain_X j).sub (.C (Hs.isFn_form hZ' _)))).mono (by simp)

theorem graded_monomial (α) : Graded 𝕜 y w (-weight w α) fun _ => monomial α 1 := .monomial _ (by simpa using ZeroJet.of_isFn isFn_one)

namespace IsMotion
variable {S T : P → Pol Cl →ₐ[Cl] Pol Cl} (h : IsMotion 𝕜 y S)
include h

theorem plain (k : Graded 𝕜 y 0 t f) : Graded 𝕜 y 0 t fun x => S x (f x) := k.plain_algHom h.1

theorem comp (k : IsMotion 𝕜 y T) : IsMotion 𝕜 y fun x => (S x).comp (T x) := ⟨fun j => h.plain (k.1 j), by simp [h.2, k.2]⟩

protected theorem recentre {v v' : P → Fin 3 → Cl} (a : ∀ j, IsFn 𝕜 (v · j)) (b : ∀ j, IsFn 𝕜 (v' · j)) (e : v y = v' y) :
    IsMotion 𝕜 y fun x => recentre (v x) (v' x) (S x) :=
  ⟨fun j => by
    simp only [recentre, AlgHom.comp_apply]
    exact (h.plain ((Graded.plain_X j).shifted (v := fun x => -v x) fun j => by simpa using (a j).neg)).shifted b,
    by simp [recentre, h.2, shifted_shifted, e]⟩

theorem weighted (l : ∀ j x α, (S x (X j) - X j).coeff α ≠ 0 → weight w α ≤ 1 + w j) (k : Graded 𝕜 y w t f) :
    Graded 𝕜 y w t fun x => S x (f x) :=
  k.algHom fun j => ((((h.1 j).sub (.plain_X j)).of_eq_zero (by simp [h.2]) fun x α n => by linarith [l j x α n]).add (.X j)).congr (by simp)

theorem zeroJet {n : ℕ} {α β : Fin 3 →₀ ℕ} (l : α.degree + n ≤ β.degree) : ZeroJet 𝕜 y n fun x => (S x (monomial β 1)).coeff α := by
  have e (α : Fin 3 →₀ ℕ) : weight (-1 : Fin 3 → ℝ) α = -α.degree := by simp [Finsupp.weight_apply, Finsupp.sum_fintype, Finsupp.degree_eq_sum]
  refine ((h.weighted (w := -1) (by simp [e]) (graded_monomial β)).2 α).mono ?_
  rify at l; rw [e, e]; linarith

theorem pow (k : Graded 𝕜 y 0 0 f) (n : ℕ) : Graded 𝕜 y 0 n fun x => ((1 - (S x).toLinearMap : Module.End _ _) ^ n) (f x) := by
  induction n with
  | zero => simpa
  | succ n i =>
    simp only [pow_succ', Module.End.mul_apply]
    refine i.linear _ fun α => ?_
    have a := graded_monomial (𝕜 := 𝕜) (y := y) (w := 0) α
    exact (((a.sub (h.plain a)).of_eq_zero (t := 1) (by simp [h.2]) (by simp)).smul (i.2 α)).mono (by simp)

end IsMotion

theorem Graded.approxInvSubst (k : Graded 𝕜 y 0 0 f) (hZ : IsFn 𝕜 Z) (hZ' : IsFn 𝕜 Z') (e : Z y = Z' y) (m n) :
    Graded 𝕜 y 0 0 fun x => approxInvSubst (Z x).vec (Z' x).vec m n (f x) := by
  have a := isMotion_subst hZ' hZ e.symm m
  simp only [Coordinates.approxInvSubst, Module.End.mul_apply, LinearMap.sum_apply]
  exact .sum fun i _ => ((a.comp (isMotion_subst hZ hZ' e m)).pow (a.plain k) i).mono (by simp)

theorem Graded.zeroJet_subst (k : Graded 𝕜 y 0 0 f) (hZ : IsFn 𝕜 Z) (hZ' : IsFn 𝕜 Z') (e : Z y = Z' y) {m n d : ℕ} (b : ∀ x, f x ∈ below Cl d)
    {α : Fin 3 →₀ ℕ} {j} (l : d + n * ℓ ^ (3 * m) ≤ α j) : ZeroJet 𝕜 y n fun x => (subst (Z x).vec (Z' x).vec m (f x)).coeff α := by
  set V := ((ℓ ^ (3 * m) : ℕ) : ℝ)
  have p : 0 < V := Nat.cast_pos.2 (pow_pos (Fact.out : ℓ.Prime).pos _)
  have q (α : Fin 3 →₀ ℕ) : weight (Pi.single j V⁻¹) α = α j / V := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Pi.single_apply, div_eq_mul_inv, -Finsupp.sum_ite_eq']
  refine (((isMotion_subst hZ hZ' e m).weighted (w := Pi.single j V⁻¹) (t := -(d / V)) (fun i x α n => ?_) (k.of_le fun x α n => ?_)).2 α).mono ?_
  · rw [q]
    exact le_add_of_le_of_nonneg ((div_le_one p).2 (mem_below.1 (subst_X_sub_mem _ _ m i) α n j).le) (by rw [Pi.single_apply]; positivity)
  · grw [q, mem_below.1 (b x) α n j]; simp
  · rw [q, neg_add_eq_sub, ← sub_div, le_div_iff₀ p, le_sub_iff_add_le']; unfold V; exact_mod_cast l

end SteinbergRankThree.Coordinates
