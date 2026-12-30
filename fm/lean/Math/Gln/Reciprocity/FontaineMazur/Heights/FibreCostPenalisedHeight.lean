import Gln.Reciprocity.FontaineMazur.Heights.PenalisedHeightCost
import Gln.Reciprocity.FontaineMazur.Heights.Pencil

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily ParabolicBundle HeightUpperBound

variable {Θ : Type} [Fintype Θ] [Nonempty Θ] {ϖ : ℝ≥0}

@[simp] theorem harderNarasimhanFibre_zero {Y : Type*} [CatZeroCone Y] {M : RankModule F} [WeightCone F M Y] (ν : κ ↪ OnePoint F)
    (s : OnePoint F) : harderNarasimhanFibre ν (fun _ => (0 : Y)) s = 0 := EuclideanCone.norm_eq_zero.1 <| le_antisymm
  ((LimitBundleFiltration.norm_fibre_le _ s).trans (by simpa using norm_harderNarasimhanFiltration₂_le ν fun _ => (0 : Y)))
  (EuclideanCone.norm_nonneg _)

theorem fibre_pi [DecidableEq ι] {ν : κ ↪ OnePoint F} {s : F} (off : ↑s ∉ Set.range ν)
    (x : κ → ι → CenteredFamily X Θ) :
    fibre ν ϖ (fun v => .pi (x v)) s = .pi fun i => fibre ν ϖ (x · i) s := CenteredFamily.ext fun E hE => by
  have hEi (i) : Uniform (E · i) := hE.comp (isBalanced_eval i)
  simp only [fibre_apply off hE, pi_apply _ hE]
  refine (coneSum_induction_family (fun (v : Option κ) i => v.elim (fibre ν ϖ (x · i) s) (x · i) (E · i))
    (P := fun t z => (∀ v, IsCentered (z v)) ∧ (∀ v, DependsOnVar (z v) (tuple fun j : t => (E · j))) ∧
      ϖ⁻¹ • harderNarasimhanFibre ν (fun v => ϖ • z (some v)) s = z none) univ
    ⟨inferInstance, fun _ => .zero _, ?_⟩ ?_).2.2
  · simp
  rintro i t hi z ⟨_, dep, eq⟩
  refine ⟨inferInstance, fun v => dependsOnVar_cons hi (dependsOnVar _ (hEi i)) (dep v), ?_⟩
  simp only [Option.elim_some, Option.elim_none, ← eq, fibre_apply off (hEi i), smul_coneAdd ϖ]
  rw [FiltrationCone.harderNarasimhanFibre_coneAdd off (Uniform.independent_of_notMem (E := fun i => (E · i)) hE hi)
    (fun _ => (dependsOnVar _ (hEi i)).nnreal_smul _) fun _ => (dep _).nnreal_smul _, smul_coneAdd]

theorem dist_fibre_le_sum (pos : 0 < ϖ) (ν : κ ↪ OnePoint F) (s : F) (x x' : κ → CenteredFamily X Θ) :
    dist (fibre ν ϖ x s) (fibre ν ϖ x' s) ≤ ∑ v, dist (x v) (x' v) := by
  rw [HeightUpperBound.fibre, HeightUpperBound.fibre, dist_smul_smul, NNReal.coe_inv,
    inv_mul_le_iff₀ (by positivity), mul_sum]
  exact (dist_harderNarasimhanFibre_le ..).trans (by simp [dist_smul_smul])

variable {α β Λ R : ℝ}

theorem price_fibreTerm_pi (x : Fin 4 → ι → CenteredFamily X Γ) (y : ι → CenteredFamily X Γ) :
    price α β (fun v => CenteredFamily.pi (x v)) (.pi y) = ∑ i, price α β (x · i) (y i) := by
  simp only [price, Fin.sum_univ_four, norm_pi_sq, inner_pi, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]

theorem price_fibreTerm_le_of_dist {Y : Type*} [CatZeroCone Y] (hα : 0 ≤ α) (hβ : 0 ≤ β) {x x' : Fin 4 → Y} {y y' : Y} {d : ℝ}
    (hx : ∀ v, ‖x v‖ ≤ R ∧ dist (x' v) (x v) ≤ d) (hy : ‖y‖ ≤ R ∧ dist y' y ≤ d) :
    price α β x' y' ≤ price α β x y + 3 * (α + β) * (2 * R * d + d ^ 2) := by
  have key {a a' b b' : Y} (ha : ‖a‖ ≤ R ∧ dist a' a ≤ d) (hb : ‖b‖ ≤ R ∧ dist b' b ≤ d) :
      ⟪a', b'⟫ ≤ ⟪a, b⟫ + (2 * R * d + d ^ 2) ∧ ⟪a, b⟫ ≤ ⟪a', b'⟫ + (2 * R * d + d ^ 2) := by
    have hd := dist_nonneg.trans ha.2
    have : ‖a'‖ ≤ d + R := (dist_triangle a' a 0).trans (add_le_add ha.2 ha.1)
    have h1 := mul_le_mul_of_nonneg_left this hd
    have h2 := mul_le_mul_of_nonneg_left hb.1 hd
    have h3 := inner_le_inner_add_of_dist_le ha.2 b
    have h4 := inner_le_inner_add_of_dist_le (dist_comm a' a ▸ ha.2) b
    have h5 := inner_le_inner_add_of_dist_le hb.2 a'
    have h6 := inner_le_inner_add_of_dist_le (dist_comm b' b ▸ hb.2) a'
    simp only [EuclideanCone.inner_comm _ a'] at h5 h6
    constructor <;> linarith
  have h1 := sum_le_sum (s := univ) fun v _ => (key (hx v) (hx v)).1
  have h2 := sum_le_sum (s := univ) fun v _ => (key (hx v) hy).2
  obtain ⟨h3, h4⟩ := key hy hy
  simp only [price, Fin.sum_univ_four, EuclideanCone.inner_self] at *
  linear_combination α * (h1 / 2 + 3 / 8 * h3 + h4 / 2 + (h3 + h4) / 16) + β * (h2 / 4 + 9 / 8 * h3 + 7 / 8 * h4)

structure IsFibreHeightConstantsPrice (α β : ℝ) : Prop where
  left : 0 ≤ α
  right : 0 ≤ β
  lt : 2 * Real.exp (-α) < 1
  eq : Real.exp β * (1 - 2 * Real.exp (-α)) ^ 2 = 8

variable (h : IsFibreHeightConstantsPrice α β) {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) (pos : 0 < ϖ)
include h pos

theorem htLE_fibre {x : Fin 4 → CenteredFamily X Θ} {D : Fin 4 → ℝ} (hx : ∀ v, HtLE (x v) (D v)) :
    HtLE (fibre (fourthRoots sq) ϖ x 0) (∑ v, D v + ϖ * price α β x (fibre (fourthRoots sq) ϖ x 0)) :=
  .of_uniform fun E hE => by
    have := height_fibre h.left h.right h.lt h.eq sq fun v => (hx v).smul ϖ E
    simp only [nnreal_smul_apply] at this
    rw [← (eq_inv_smul_iff₀ pos.ne').1 (fibre_apply (zero_notMem_range_fourthRoots sq) hE), price_fibreHeightExcess_smul] at this
    replace this := this.smul ϖ⁻¹
    rw [inv_smul_smul₀ pos.ne'] at this
    refine this.mono (by simp) (le_of_eq ?_)
    simp only [price, inner_apply, norm_apply, ← mul_sum, NNReal.coe_inv]
    field_simp

variable (hΛ : 0 < Λ) (small : 3 * ϖ * (α + β) ≤ Λ)
include hΛ small

theorem penalisedBound_fibre {x : Fin 4 → CenteredFamily X Θ} {c : Fin 4 → ℝ} (hx : ∀ v, PenalisedHeightLE (12 * Λ) (x v) (c v))
    (short : ∀ v, ‖x v‖ ^ 2 ≤ R) (short' : ‖fibre (fourthRoots sq) ϖ x 0‖ ^ 2 ≤ R) :
    PenalisedHeightLE Λ (fibre (fourthRoots sq) ϖ x 0)
      (∑ v, c v + ϖ * price α β x (fibre (fourthRoots sq) ϖ x 0) + (3 * ϖ * (α + β)) ^ 2 * R / Λ) := by
  choose z D hz le using hx
  refine ⟨_, _, htLE_fibre h sq pos hz, ?_⟩
  have near := dist_fibre_le_sum pos (fourthRoots sq) 0 z x
  have h1 := price_fibreTerm_le_of_dist h.left h.right (x' := z) (fun v => ⟨Real.le_sqrt_of_sq_le (short v),
    single_le_sum (f := fun v => dist (z v) (x v)) (fun _ _ => dist_nonneg) (mem_univ v)⟩)
    ⟨Real.le_sqrt_of_sq_le short', near⟩
  have h2 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => dist (z v) (x v))
  have h3 := sum_le_sum (s := univ) fun v _ => le v
  have h4 (a d : ℝ) : 2 * a * √R * d ≤ a ^ 2 * R / Λ + Λ * d ^ 2 := by
    nth_rw 2 [← Real.sq_sqrt ((sq_nonneg _).trans short')]
    field_simp
    nlinarith [sq_nonneg (a * √R - Λ * d)]
  simp only [sum_add_distrib, ← mul_sum, card_univ, Fintype.card_fin, Nat.cast_ofNat] at h2 h3
  grw [near, h1]
  generalize ∑ v, dist (z v) (x v) = d at *
  linear_combination h3 + 3 * Λ * h2 + h4 (3 * ϖ * (α + β)) d + d ^ 2 * small

theorem cost_penalisedHeight_fibre_le {x : Fin 4 → CenteredFamily X Θ} (short : ∀ v, ‖x v‖ ^ 2 ≤ R)
    (short' : ‖fibre (fourthRoots sq) ϖ x 0‖ ^ 2 ≤ R) :
    cost Λ (fibre (fourthRoots sq) ϖ x 0) ≤ ∑ v, cost (12 * Λ) (x v) +
      ϖ * price α β x (fibre (fourthRoots sq) ϖ x 0) + (3 * ϖ * (α + β)) ^ 2 * R / Λ := by
  refine cost_penalisedHeight_le_of_eventually hΛ.le 4 fun ε hε => ?_
  filter_upwards [eventually_all.2 fun v => eventually_penalisedHeightLE_pi (12 * Λ) (x v) hε] with n hx
  have := penalisedBound_fibre h sq pos hΛ small (R := n.factorial * R) hx
  simp only [fibre_pi (zero_notMem_range_fourthRoots sq), price_fibreTerm_pi, norm_pi_sq, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at this
  refine (this (fun v => by grw [short v]) (by grw [short'])).mono (le_of_eq ?_)
  simp only [Fin.sum_univ_four]
  ring

theorem cost_penalisedHeight_pi_fibre_le {x : Fin 4 → ι → CenteredFamily X Θ} (short : ∀ v i, ‖x v i‖ ^ 2 ≤ R)
    (short' : ∀ i, ‖fibre (fourthRoots sq) ϖ (x · i) 0‖ ^ 2 ≤ R) :
    cost Λ (.pi fun i => fibre (fourthRoots sq) ϖ (x · i) 0) ≤ ∑ v, cost (12 * Λ) (.pi (x v)) +
      ∑ i, (ϖ * price α β (x · i) (fibre (fourthRoots sq) ϖ (x · i) 0) + (3 * ϖ * (α + β)) ^ 2 * R / Λ) := by
  classical
  have := cost_penalisedHeight_fibre_le h sq pos hΛ small (R := ∑ _ : ι, R) (x := fun v => .pi (x v))
  simp only [fibre_pi (zero_notMem_range_fourthRoots sq), price_fibreTerm_pi, norm_pi_sq] at this
  refine (this (fun v => sum_le_sum fun i _ => short v i) (sum_le_sum fun i _ => short' i)).trans_eq ?_
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, add_assoc]

end FontaineMazurTheory.Heights
