import Mathlib

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.RegularModule
open Finset Filter Topology
open scoped Nat
variable {Λ A : Type} [AddCommGroup Λ] [CommRing A] [Algebra ℝ A] {N : AddSubmonoid Λ} {m n : ℕ}

theorem exists_extend (h : ∀ x, ∃ a ∈ N, x + a ∈ N) {G : Type*} [AddCommMonoid G] (g : N →+ G) (k : ∀ a, IsAddUnit (g a)) :
    ∃ g' : Λ →+ G, ∀ a : N, g' a = g a :=
  let f : AddSubmonoid.LocalizationMap (⊤ : AddSubmonoid N) Λ := N.subtype.toLocalizationMap (fun _ => AddGroup.isAddUnit _)
    (fun x => let ⟨a, m, k⟩ := h x; ⟨(⟨_, k⟩, ⟨⟨a, m⟩, trivial⟩), rfl⟩) fun _ _ e => ⟨0, congrArg _ (Subtype.ext e)⟩
  ⟨f.lift fun a => k a, f.lift_eq _⟩

omit [Algebra ℝ A] in
theorem prod_sub_one (x : Fin n → A) : ∏ i, (x i - 1) = ∑ I : Finset (Fin n), (-1) ^ (n - #I) * ∏ i ∈ I, x i := by
  simp [sub_eq_add_neg, Fintype.prod_add, card_compl, mul_comm]

omit [Algebra ℝ A] in
theorem char_sum {G ι : Type} [AddCommMonoid G] (χ : AddChar G A) (I : Finset ι) (μ : ι → G) : χ (∑ i ∈ I, μ i) = ∏ i ∈ I, χ (μ i) := by
  induction I using Finset.cons_induction <;> simp [χ.map_add_eq_mul, *]

theorem difference_eq {G : Type} [AddCommMonoid G] (χ : AddChar G A) (l : A →ₗ[ℝ] ℝ) (x) (μ : Fin n → G) :
    ∑ I : Finset (Fin n), (-1) ^ (n - #I) * l (χ (x + ∑ i ∈ I, μ i)) = l (χ x * ∏ i, (χ (μ i) - 1)) := by
  rw [prod_sub_one, mul_sum, map_sum]
  exact sum_congr rfl fun I _ => by rw [← smul_eq_mul, ← map_smul, Algebra.smul_def]; simp [χ.map_add_eq_mul, char_sum, mul_left_comm]

theorem prod_eq_zero_of_pow (x : Fin n → A) (h : ∀ I : Finset (Fin n), (∏ i ∈ I, x i - 1) ^ n = 0) : ∏ i, (x i - 1) = 0 := by
  let U := ∑ k ∈ range (n + 1), (-1) ^ (n - k) * n.choose k * ∏ i, ∑ j ∈ range k, x i ^ j
  have u : IsNilpotent (U - n !) := by
    have e (i) : Ideal.Quotient.mk (nilradical A) (x i) = 1 := Ideal.Quotient.eq (y := 1).2 ⟨n, by simpa using h {i}⟩
    have := congr_fun (fwdDiff_iter_eq_factorial (R := A ⧸ nilradical A) (n := n)) 0
    exact (Ideal.Quotient.eq (I := nilradical A)).1 (by simpa [U, e, fwdDiff_iter_eq_sum_shift] using this)
  have v : IsUnit (n ! : A) := by simpa using (IsUnit.mk0 (n ! : ℝ) (by positivity)).map (algebraMap ℝ A)
  refine (u.isUnit_add_right_of_commute v (.all ..)).mul_right_eq_zero.1 ?_
  simp only [sub_add_cancel, U, sum_mul, mul_assoc, ← prod_mul_distrib]
  simp only [← sum_mul, geom_sum_mul, prod_sub_one, mul_sum, prod_pow]
  refine sum_comm.trans (sum_eq_zero fun I _ => ?_)
  rw [← mul_eq_zero_of_right ((-1) ^ (n - #I)) (h I), sub_eq_add_neg, add_pow, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem char_prod_eq_zero (χ : AddChar Λ A) (h : ∀ μ ∈ N, (χ μ - 1) ^ n = 0) {μ : Fin n → Λ} (k : ∀ i, μ i ∈ AddSubgroup.closure (N : Set Λ)) :
    ∏ i, (χ (μ i) - 1) = 0 := by
  have e (i) : χ (μ i) - 1 ∈ Ideal.span ((χ · - 1) '' N) := by
    refine AddSubgroup.closure_induction (fun x m => Ideal.subset_span ⟨x, m, rfl⟩) (by simp) (fun x y _ _ a b => ?_) (fun x _ a => ?_) (k i)
    · simpa [χ.map_add_eq_mul, mul_sub] using add_mem (Ideal.mul_mem_left _ (χ x) b) a
    · simpa [mul_sub, ← χ.map_add_eq_mul] using neg_mem (Ideal.mul_mem_left _ (χ (-x)) a)
  have := Ideal.prod_mem_prod (s := univ) fun i _ => e i
  rwa [Ideal.prod_span, Ideal.span_eq_bot.2] at this
  intro _ m
  obtain ⟨g, o, rfl⟩ := (Set.mem_fintype_prod ..).1 m
  choose ν m e using o
  simpa only [← e] using prod_eq_zero_of_pow _ fun I => char_sum χ I ν ▸ h _ (sum_mem fun i _ => m i)

theorem tendsto_leading (l : A →ₗ[ℝ] ℝ) {x : A} (h : ∀ j > n, l ((x - 1) ^ j) = 0) :
    Tendsto (fun k : ℕ => n ! * l (x ^ k) / k ^ n) atTop (𝓝 (l ((x - 1) ^ n))) := by
  have c (j) (m : j ∈ range (n + 1)) : Tendsto (fun k : ℕ => (k.choose j / k ^ n : ℝ)) atTop (𝓝 (if j = n then (n ! : ℝ)⁻¹ else 0)) := by
    refine ((isEquivalent_choose j).div (.refl (u := fun k : ℕ => (k : ℝ) ^ n))).symm.tendsto_nhds ?_
    split_ifs with e
    · exact tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun k o => by simp [e, field])
    · simpa [Pi.div_def, div_right_comm] using
        ((tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (show j < n by grind)).comp tendsto_natCast_atTop_atTop).div_const (j ! : ℝ)
  have := (tendsto_finsetSum _ fun j m => (c j m).mul_const (l ((x - 1) ^ j))).const_mul (n ! : ℝ)
  simp [n.factorial_ne_zero] at this
  refine this.congr' ((eventually_ge_atTop n).mono fun k o => ?_)
  have e : l (x ^ k) = ∑ j ∈ range (n + 1), k.choose j * l ((x - 1) ^ j) := by
    rw [sum_subset (range_mono (Nat.succ_le_succ o)) fun j _ m => by simp [h j (by grind)]]
    nth_rw 1 [← sub_add_cancel x 1, add_pow, map_sum]
    simp only [one_pow, mul_one, ← nsmul_eq_mul', ← nsmul_eq_mul, map_nsmul]
  simp only [e, mul_div_assoc, div_mul_eq_mul_div, sum_div]

structure Model (f : N → ℝ) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra ℝ A]
  χ : AddChar Λ A
  l : A →ₗ[ℝ] ℝ
  eq (a : N) : l (χ a) = f a
  faithful {p} : (∀ a : N, l (χ a * p) = 0) → p = 0
  nil (a : N) : IsNilpotent (χ a - 1)

attribute [instance] Model.ring Model.algebra

def mono {G : Type} [AddCommMonoid G] : AddChar G (AddMonoidAlgebra ℝ G) := AddChar.toMonoidHomEquiv.symm (AddMonoidAlgebra.of ℝ G)

theorem mono_ext {G : Type} [AddCommMonoid G] {l : AddMonoidAlgebra ℝ G →ₗ[ℝ] ℝ} (h : ∀ a, l (mono a) = 0) (p) : l p = 0 := by
  induction p using AddMonoidAlgebra.induction_on
  exacts [h _, by simp [*], by simp [*]]

variable {f : N → ℝ}

theorem exists_model (h : ∀ x, ∃ a ∈ N, x + a ∈ N) {S} (g : N ≤ .closure S)
    (k : ∀ μ ∈ S, ∃ (m : μ ∈ N) (n : ℕ), ∀ a, ∑ I : Finset (Fin n), (-1) ^ (n - #I) * f (a + #I • ⟨μ, m⟩) = 0) : Nonempty (Model f) := by
  obtain ⟨l, e⟩ : ∃ l : AddMonoidAlgebra ℝ N →ₗ[ℝ] ℝ, ∀ a, l (mono a) = f a := ⟨_, (AddMonoidAlgebra.basis N ℝ).constr_basis ℝ f⟩
  let I : Ideal (AddMonoidAlgebra ℝ N) :=
    ⟨⟨⟨{p | ∀ q, l (q * p) = 0}, by simp +contextual [mul_add]⟩, by simp⟩, fun a b h q => (congrArg l (mul_assoc q a b).symm).trans (h _)⟩
  let χ : AddChar N (_ ⧸ I) := (Ideal.Quotient.mk I).toMonoidHom.compAddChar mono
  let L : _ ⧸ I →ₗ[ℝ] ℝ := (I.restrictScalars ℝ).liftQ l fun p m => by simpa using m 1
  replace e (a) : L (χ a) = f a := e a
  have z : ∀ p, (∀ a, L (χ a * p) = 0) → p = 0 :=
    Ideal.Quotient.mk_surjective.forall.2 fun p h => Ideal.Quotient.eq_zero_iff_mem.2 (mono_ext (l := l ∘ₗ .mulRight ℝ p) h)
  have u (a) : IsNilpotent (χ a - 1) := by
    suffices ∀ μ ∈ N, ∃ m : μ ∈ N, IsNilpotent (χ ⟨μ, m⟩ - 1) from (this _ a.2).2
    refine fun μ m => AddSubmonoid.closure_induction (fun μ m => ?_) ⟨zero_mem _, by simp [← AddSubmonoid.zero_def]⟩ ?_ (g m)
    · obtain ⟨m, n, k⟩ := k μ m
      exact ⟨m, n, z _ fun a => by simpa only [e, sum_const, k, prod_const, card_fin] using (difference_eq χ L a fun _ : Fin n => ⟨μ, m⟩).symm⟩
    · refine fun μ ν _ _ ⟨m, a⟩ ⟨m', b⟩ => ⟨add_mem m m', ?_⟩
      simpa [mul_sub, ← χ.map_add_eq_mul] using (Commute.all ..).isNilpotent_add ((Commute.all (χ ⟨μ, m⟩) _).isNilpotent_mul_left b) a
  obtain ⟨ψ, o⟩ := exists_extend h χ.toAddMonoidHom fun a =>
    isAddUnit_iff_exists_neg.2 (show IsUnit (χ a) by simpa using (u a).isUnit_add_one).exists_right_inv
  replace o (a : N) : AddChar.toAddMonoidHomEquiv.symm ψ a = χ a := o a
  exact ⟨_, AddChar.toAddMonoidHomEquiv.symm ψ, L, by simpa only [o] using e, fun h => z _ (by simpa only [o] using h), by simpa only [o] using u⟩

namespace Model
variable (X : Model f) {μ : N}

theorem tendsto (h : (X.χ μ - 1) ^ (n + 1) = 0) (a : N) :
    Tendsto (fun k : ℕ => n ! * f (a + k • μ) / k ^ n) atTop (𝓝 (X.l (X.χ a * (X.χ μ - 1) ^ n))) := by
  simpa [← X.eq, X.χ.map_add_eq_mul, X.χ.map_nsmul_eq_pow] using
    tendsto_leading (n := n) (X.l ∘ₗ .mulLeft ℝ (X.χ a)) (x := X.χ μ) fun j l => by simp [pow_eq_zero_of_le l h]

theorem pow_eq_zero (h : ∀ a, ∃ C : ℝ, ∃ᶠ k : ℕ in atTop, |f (a + k • μ)| ≤ C * k ^ n) : (X.χ μ - 1) ^ (n + 1) = 0 := by
  obtain ⟨m, e⟩ := X.nil μ
  replace e := pow_eq_zero_of_le (show m ≤ n + 1 + m by omega) e
  induction m with
  | zero => exact e
  | succ m i =>
    refine i (X.faithful fun a => abs_nonpos_iff.1 ?_)
    obtain ⟨C, h⟩ := h a
    have := ((tendsto_pow_div_pow_atTop_zero (show n < n + 1 + m by omega)).comp tendsto_natCast_atTop_atTop).const_mul ((n + 1 + m)! * C)
    refine (le_of_tendsto_of_tendsto_of_frequently (X.tendsto (n := n + 1 + m) e a).abs this (h.mono fun k l => ?_)).trans (by simp)
    simp only [abs_div, abs_mul, abs_pow, Nat.abs_cast, Function.comp, ← mul_div_assoc, mul_assoc]; gcongr

end Model
end SteinbergRankThree.Bundles.Curves.RegularModule
