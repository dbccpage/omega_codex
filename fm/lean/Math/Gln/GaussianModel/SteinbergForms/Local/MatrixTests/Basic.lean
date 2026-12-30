import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.OperatorLengths
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.IntegralMatrices

noncomputable section

namespace SteinbergForms.Local

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Finite J] {κ μ ν : σ → Type} {ρ ρ' : J → σ → Type}
  [∀ i, Fintype (κ i)] {a : ∀ j i, Matrix (ρ j i) (κ i) Cl} {b : ∀ j i, Matrix (ρ' j i) (κ i) Cl} {s s' : J → ∀ i, Matrix (κ i) (κ i) Cl}
  {φ ψ : ∀ i, Matrix (κ i) (κ i) Cl} {Y : J → K.Sub Unit} {R R' : Chart κ} {θ θ' D : ℝ}

namespace Lengths

def Implies (θ θ' : ℝ) (a : ∀ i, Matrix (μ i) (κ i) Cl) (b : ∀ i, Matrix (ν i) (κ i) Cl) : Prop :=
  ∀ᶠ i in σ.𝒰, ∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates (a i) (small θ i) v → ApproxAnnihilates (b i) (small θ' i) v

theorem Implies.square {a : ∀ i, Matrix (μ i) (κ i) Cl} {b : ∀ i, Matrix (ν i) (κ i) Cl} (l : Implies θ θ' a b) (h : IsInt a) (k : IsInt b) :
    Implies θ θ' (square a) (square b) := by
  simpa only [Implies, approxKernel_square_iff h (small_gt ..).le, approxKernel_square_iff k (small_gt ..).le] using l

theorem norm_op (h : IsInt φ := by fun_prop) : ‖ordOp K R φ‖ ≤ 1 := norm_ordOp_le_one R (.of_forall (entry_le h))

variable (K) in
abbrev ops (R : Chart κ) (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) (j : J) : Bop K := ordOp K R (square (a j))

omit [Finite J] in
theorem norm_ops (j) : ‖ops K R a j‖ ≤ 1 := norm_op

theorem opSol_le_of_implies (f : Fits R Y) (h : ∀ j, IsInt (s j)) (k : ∀ j, IsInt (s' j)) (l : ∀ j, Implies θ θ' (s j) (s' j)) :
    ball 0 ⊓ opSol (fun j => ordOp K R (s j)) Y θ ≤ opSol (fun j => ordOp K R (s' j)) Y θ' := opSol_le f.off fun j => by
  obtain ⟨π, o, m, n⟩ := exists_scalar σ θ
  obtain ⟨𝕜, e⟩ := h j
  have key (i : σ) : ∃ c : Matrix (κ i) (κ i) Cl, Entries 𝕜.int c ∧ ((∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates (s j i) (small θ i) v → ApproxAnnihilates (s' j i) (small θ' i) v) →
      (∀ u v, ‖(s' j i * c) u v‖ ≤ small θ' i) ∧ ∀ u v, ‖(s' j i - (π i)⁻¹ • (s' j i * c) * s j i) u v‖ ≤ small θ' i) := by
    by_cases d : ∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates (s j i) (small θ i) v → ApproxAnnihilates (s' j i) (small θ' i) v
    · obtain ⟨_, ⟨c, x, rfl⟩, y⟩ := exists_factor (Entries.coef (e i)) (m 𝕜 i) (n i).1 fun v l h => d v l (h.mono (n i).2.1)
      exact ⟨c, x, fun _ => y⟩
    · exact ⟨0, .zero, (absurd · d)⟩
  choose c x y using key
  have := ordinary (h j); have := ordinary (k j); have := Ordinary.of_int 𝕜 x
  refine ⟨ordOp K R fun i => (π i)⁻¹ • (s' j i * c i), on_ordOp .., norm_ordOp_le_of_mul R (by positivity) ℓ ((l j).mono fun i d u v => ?_), ?_⟩
  · rw [Matrix.smul_apply, norm_smul, ← small_eq_pow, ← neg_add_eq_sub, ← small_mul, ← mul_assoc]
    exact mul_le_mul (n i).2.2 ((y i d).1 u v) (norm_nonneg _) ((norm_nonneg _).trans (n i).2.2)
  · rw [← ordOp_mul R, ← ordOp_sub R]
    exact norm_ordOp_le R (by positivity) ((l j).mono fun i d => small_eq_pow θ' i ▸ (y i d).2)

variable [HasChart κ]

theorem opLength_le_chart (f : Fits R Y) (f' : Fits R' Y) (d : Disjoint R.sites R'.sites) : opLength (ops K R' a) Y θ ≤ opLength (ops K R a) Y θ := by
  classical
  obtain ⟨u, o, n, e, c⟩ := exists_swap_charts (ordOp_eq_one.1 f.one) (ordOp_eq_one.1 f'.one) d
  refine le_trans (opLength_le (fun j => (norm_mul_le_of_le (norm_ops j) n).trans (one_mul _).le) ?_) (opLength_mul_le norm_ops n)
  refine opSol_le (S := R.sites ∪ R'.sites) (fun j => by have := f.off j; have := f'.off j; sites) fun j => ⟨u, o, by simpa, ?_⟩
  rw [← mul_assoc, c, mul_assoc, e, mul_one, sub_self, norm_zero]; positivity

theorem length_chart (f : Fits R Y) (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) (θ) : length a Y θ = opLength (ops K R a) Y θ := by
  have key {R R' : Chart κ} (f : Fits R Y) (f' : Fits R' Y) : opLength (ops K R' a) Y θ ≤ opLength (ops K R a) Y θ := by
    obtain ⟨T, t, d⟩ := exists_fits κ Y (R.sites ∪ R'.sites).countable_toSet
    rw [Finset.disjoint_coe, Finset.disjoint_union_left] at d
    exact (opLength_le_chart t f' d.2.symm).trans (opLength_le_chart f t d.1)
  have : Nonempty {R : Chart κ // Fits R Y} := ⟨R, f⟩
  unfold length
  exact (iSup_congr fun R' => (key f R'.2).antisymm (key R'.2 f)).trans ciSup_const

variable (κ Y) in
theorem fits : ∃ R : Chart κ, Fits R Y := (exists_fits κ Y Set.countable_empty).imp fun _ h => h.1

theorem length_eq_op (f : Fits R Y) (h : ∀ j, IsInt (a j)) (k : ∀ j, IsInt (s j)) (e : ∀ j i v r, 0 ≤ r → (ApproxAnnihilates (s j i) r v ↔ ApproxAnnihilates (a j i) r v)) :
    length a Y θ = opLength (fun j => ordOp K R (s j)) Y θ := by
  have e (j i v) := (e j i v _ (small_gt θ i).le).trans (approxKernel_square_iff (h j) (small_gt θ i).le).symm
  rw [length_chart f]
  exact (opLength_le (fun j => norm_op (k j)) (opSol_le_of_implies f k (fun _ => isInt_square _) fun j => .of_forall fun i v _ => (e j i v).1)).antisymm
    (opLength_le norm_ops (opSol_le_of_implies f (fun _ => isInt_square _) k fun j => .of_forall fun i v _ => (e j i v).2))

theorem length_mul_eq (f : Fits R Y) (h : ∀ j, IsInt (a j)) (k : IsInt φ) :
    length (fun j i => a j i * φ i) Y θ = opLength (ops K R a · * ordOp K R φ) Y θ := by
  simp only [← ordOp_mul R (ordinary (isInt_square _)) (ordinary k)]
  exact length_eq_op f (fun j => isInt_mul (h j) k) (fun _ => by fun_prop) fun j i v r p => by simp only [approxKernel_mul_iff, approxKernel_square_iff (h j) p]

theorem length_nonneg : 0 ≤ length a Y θ := by obtain ⟨R, f⟩ := fits κ Y; exact length_chart f a θ ▸ len_nonneg ..

theorem length_le (p : 0 ≤ θ) : length a Y θ ≤ θ := by
  obtain ⟨R, f⟩ := fits κ Y
  simpa [length_chart f] using opLength_mul_le_rank (Y := Y) (norm_ops (R := R) (a := a)) norm_one.le p

variable (a Y) in
theorem length_le_add (l : θ ≤ θ') : length a Y θ' ≤ length a Y θ + (θ' - θ) := by
  obtain ⟨R, f⟩ := fits κ Y
  simpa [length_chart f] using opLength_add_le (Y := Y) (θ := θ) (norm_ops (R := R) (a := a)) (sub_nonneg.2 l)

variable (Y) (h : ∀ j, IsInt (a j))
include h

theorem length_le_of_implies (k : ∀ j, IsInt (b j)) (l : ∀ j, Implies θ θ' (a j) (b j)) : length b Y θ' ≤ length a Y θ := by
  obtain ⟨R, f⟩ := fits κ Y
  simp only [length_chart f]
  exact opLength_le norm_ops (opSol_le_of_implies f (fun _ => isInt_square _) (fun _ => isInt_square _) fun j => (l j).square (h j) (k j))

theorem length_congr (k : ∀ j, IsInt (b j)) (e : ∀ j i v, ‖v‖ ≤ 1 → (ApproxAnnihilates (a j i) (small θ i) v ↔ ApproxAnnihilates (b j i) (small θ i) v)) :
    length a Y θ = length b Y θ :=
  (length_le_of_implies Y k h fun j => .of_forall fun i v l => (e j i v l).2).antisymm (length_le_of_implies Y h k fun j => .of_forall fun i v l => (e j i v l).1)

theorem length_mul_le_self (k : IsInt φ) : length (fun j i => a j i * φ i) Y θ ≤ length a Y θ := by
  obtain ⟨R, f⟩ := fits κ Y
  rw [length_mul_eq f h k, length_chart f]; exact opLength_mul_le norm_ops (norm_op k)

theorem length_mul_add_le (k : IsInt φ) (k' : IsInt ψ) :
    length (fun j i => a j i * (φ i + ψ i)) Y θ ≤ length (fun j i => a j i * φ i) Y θ + length (fun j i => a j i * ψ i) Y θ := by
  obtain ⟨R, f⟩ := fits κ Y
  rw [length_mul_eq f h k, length_mul_eq f h k', length_mul_eq f h (isInt_add k k'), ordOp_add R (ordinary k) (ordinary k')]
  exact opLength_mul_add_le norm_ops ..

theorem length_mul_le_rank (k : IsInt φ) (p : 0 ≤ θ) : length (fun j i => a j i * φ i) Y θ ≤ θ * ordRank φ := by
  obtain ⟨R, f⟩ := fits κ Y
  grw [length_mul_eq f h k, opLength_mul_le_rank norm_ops (norm_op k) p, rank_ordOp_le]

theorem length_add_mul_le (k : ∀ j, IsInt (b j)) (k' : IsInt φ) (l : ∀ j, Implies θ θ' (a j) (b j)) (z : ∀ j i, b j i * φ i = 0) :
    length b Y θ' + length (fun j i => a j i * φ i) Y θ ≤ length a Y θ := by
  obtain ⟨R, f⟩ := fits κ Y
  rw [length_mul_eq f h k', length_chart f, length_chart f]
  refine opLength_add_mul_le norm_ops (opSol_le_of_implies f (fun _ => isInt_square _) (fun _ => isInt_square _) fun j => (l j).square (h j) (k j))
    (norm_op k') fun j => ?_
  have (i : σ) : square (b j) i * φ i = 0 := Matrix.ext fun u v =>
    norm_le_zero_iff.1 ((approxKernel_square_iff (v := (φ i · v)) (k j) le_rfl).2 (fun u => norm_le_zero_iff.2 congr($(z j i) u v)) u)
  simp [← ordOp_mul R (ordinary (isInt_square _)) (ordinary k'), this]

variable [∀ i, Fintype (μ i)] [HasChart μ]

theorem length_reindex (e : ∀ i, μ i ≃ κ i) : length (fun j i => (a j i).submatrix id (e i)) Y θ = length a Y θ := by
  classical
  obtain ⟨R, f⟩ := fits κ Y
  have f' : Fits (R.comap fun i => (e i).toEmbedding) Y := ⟨fun {_} => by simpa using (ordOp_reindex R e _).trans f.one, f.off⟩
  rw [length_chart f a, show ops K R a = _ from funext fun j => (ordOp_reindex R e (square (a j))).symm]
  refine length_eq_op f' (fun j => isInt_submatrix (h j) ..) (fun _ => by fun_prop) fun j i v r p => ?_
  simp only [ApproxAnnihilates, submatrix_mulVec_equiv]
  exact (e i).forall_congr_right.trans (approxKernel_square_iff (h j) p)

theorem length_kronecker {e : ∀ i, Matrix (μ i) (μ i) Cl} (k : IsInt e) (m : ∀ i, e i * e i = e i) :
    length (fun j i => a j i ⊗ₖ e i) Y θ = ordRank e * length a Y θ := by
  classical
  obtain ⟨R, f⟩ := fits κ Y
  obtain ⟨T, t, d⟩ := exists_fits μ Y R.sites.countable_toSet
  have f' : Fits (R.tens T (Finset.disjoint_coe.1 d)) Y := ⟨fun {_} => by
    have := ordOp_kronecker (K := K) R T (Finset.disjoint_coe.1 d) .one .one
    simp only [f.one, t.one, one_kronecker_one, mul_one] at this
    convert this, fun j => by simpa using On.inter (f.off j) (t.off j)⟩
  rw [length_chart f, ← rank_ordOp_of_one (ordOp_eq_one.1 t.one) (ordinary k), ← opLength_idem norm_ops (norm_op k)
    (by simp only [← ordOp_mul T (ordinary k) (ordinary k), m]) (on_ordOp T e) (fun _ => (on_ordOp R _).mono d.subset_compl_right) t.off]
  simp only [← ordOp_kronecker R T (Finset.disjoint_coe.1 d) (ordinary (isInt_square _)) (ordinary k)]
  exact length_eq_op f' (fun j => isInt_kronecker (h j) k) (fun _ => by fun_prop) fun j i v r p => by simp only [approxKernel_kronecker_iff_left, approxKernel_square_iff (h j) p]

end Lengths

open Lengths

variable [HasChart κ] (a Y)

omit [Finite J] in
theorem config_comap {α : Type} (p : α → J) : (config K a).comap p = config K fun x => a (p x) := rfl

theorem test_nonneg (p : 0 ≤ θ) : 0 ≤ test a Y θ := div_nonneg length_nonneg p

theorem test_le_one (p : 0 < θ) : test a Y θ ≤ 1 := (div_le_one p).2 (length_le p.le)

theorem test_mono (p : 0 < θ) (l : θ ≤ θ') : test a Y θ ≤ test a Y θ' := by
  obtain ⟨R, f⟩ := fits κ Y
  simpa only [test, length_chart f] using opLength_div_mono norm_ops p l

theorem length_div_le (p : 0 < θ) (q : 0 ≤ D) : length a Y (θ + D) / θ ≤ test a Y (θ + D) + D / θ := by
  have : length a Y (θ + D) / θ = test a Y (θ + D) + D / θ * test a Y (θ + D) := by unfold test; field_simp
  rw [this, add_le_add_iff_left]; exact mul_le_of_le_one_right (by positivity) (test_le_one a Y (by positivity))

theorem test_add_le (p : 0 < θ) (q : 0 ≤ D) : test a Y (θ + D) ≤ test a Y θ + D / θ := by
  rw [test, test, ← add_div]
  exact div_le_div₀ (add_nonneg length_nonneg q) (by simpa using length_le_add a Y (le_add_of_nonneg_right q)) p (by linarith)

variable {Y} in
theorem Fits.move {α : Type} {Y' : α → K.Sub Unit} (f : Fits R Y') {g : Equiv.Perm Site} (o : ∀ j, On (g '' R.sites)ᶜ (Y j)) : Fits (R.move g) Y :=
  ⟨fun {_} => by rw [← perm_ordOp, f.one, smul_one], by simpa using o⟩

theorem tendsto_test_in {α : Type} {Y' : α → K.Sub Unit} (f : Fits R Y') : Tendsto (test a Y) atTop (𝓝 (1 - (configIn K R a).count Y)) := by
  obtain ⟨g, o⟩ := (configIn K R a).exists_off Y
  have f' := f.move o
  unfold test
  simp only [Theta.Config.count_eq_move o, length_chart f']
  convert tendsto_opLength (norm_ops (a := a)) (fun _ => on_ordOp ..) f'.off with j
  simp [Theta.Config.sol, ← perm_ordOp]

theorem tendsto_test : Tendsto (test a Y) atTop (𝓝 (1 - (config K a).count Y)) :=
  tendsto_test_in a Y (exists_fits κ (fun _ : Unit => (⊥ : K.Sub Unit)) Set.countable_empty).choose_spec.1

theorem test_le_count (p : 0 < θ) : test a Y θ ≤ 1 - (config K a).count Y :=
  ge_of_tendsto (tendsto_test a Y) ((eventually_ge_atTop θ).mono fun _ => test_mono a Y p)

omit [Finite J] in
theorem Fits.equiv {α : Type} {Y' : α → K.Sub Unit} (f : Fits R Y') : (configIn K R a).Equiv (config K a) := fun _ _ p Y =>
  sub_right_injective (tendsto_nhds_unique (tendsto_test_in (fun x => a (p x)) Y f) (tendsto_test _ Y))

end SteinbergForms.Local
