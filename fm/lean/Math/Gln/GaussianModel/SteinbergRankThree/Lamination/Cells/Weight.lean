import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Points
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.GraphIdeals

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Function Set
open scoped NNReal

variable [Datum] {σ : Scale} {ψ : Gt → ℝ} {C : Set G}

theorem cellWeight_le_one (x ψ) (i : σ) (g z) : cellWeight x ψ i g z ≤ 1 :=
  finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun _ => pow_le_one' (gap_le_one ..) _

@[simp] theorem cellWeight_smul (x ψ) (i : σ) (γ : Γ) (g z) : cellWeight x ψ i (γ • g) (γ • z) = cellWeight x ψ i g z :=
  (finprod_comp_equiv (MulAction.toPerm γ)).symm.trans <| finprod_congr fun y => by
    rw [MulAction.toPerm_apply, place_smul, Γ.smul_eq_unitMat, Γ.smul_eq_unitMat, gap_smul]

theorem keeps_cellWeight (w x ψ) : (canonical (σ := σ) w).Keeps (metric w * cellWeight x ψ) :=
  (keeps_metric w).mul_right (.of_invariant fun _ _ _ _ => cellWeight_smul ..)

theorem exists_nefSeq_points : ∃ (C : ℕ) (B : ℝ≥0), ∀ (𝕜 : Coef) R (θ : Hs → ℝ) t (F : Finset Hs), (F : Set Hs).Pairwise (B ≤ spread · ·) →
    (∀ y ∈ F, 𝕜.Has y ∧ θ y ≤ t) → ∀ s, (∀ y ∈ F, s ≤ θ y) →
      NefSeq 𝕜 (region Hs R) fun (i : σ) z => (canon z ^ C) ^ expo (t - s) i * ∏ y ∈ F, gap y z ^ expo (θ y - s) i := by
  classical
  obtain ⟨C, B, h⟩ := nef_points
  refine ⟨C, B, fun 𝕜 R θ t F => ?_⟩
  induction F using Finset.induction_on_min_value θ with
  | empty => exact fun _ _ s _ => by simpa using NefSeq.power ((nef_canon 𝕜 R).pow C) (.expo (σ := σ) (t - s))
  | insert a F n low ih =>
    intro far has s l
    refine ((NefSeq.power (h 𝕜 _ far (fun y m => (has y m).1) R) (.expo (θ a - s))).mul
      (ih (far.mono (by simp)) (fun y m => has y (by simp [m])) _ low)).congr ?_
    have e {u} (k : θ a ≤ u) := scaledExponent_add (σ := σ) (sub_nonneg.2 (l a (by simp))) (sub_nonneg.2 k)
    filter_upwards [e (has a (by simp)).2, F.eventually_all.2 fun y m => e (low y m)] with i b c z _
    simp only [sub_add_sub_cancel'] at b c
    simp only [finprod_mem_coe_finset, F.prod_insert n, b]
    rw [F.prod_congr rfl fun y m => congrArg (gap y z ^ ·) (c y m)]
    simp only [pow_add, Finset.prod_mul_distrib, Finset.prod_pow]; ring

namespace IsSimple

theorem isStep_thickness (h : IsSimple ψ) (x z) : IsStep fun g => thickness x ψ (place g z) := .of_locally (β := Set (Gt × ℝ)) fun C c => by
  obtain ⟨R, r⟩ := exists_region z
  have f := ((finite_reps x h.compact c R).image Prod.fst).prod h.finite
  refine ⟨_, (IsStep.of_sets (Z := fun p : f.toFinset => {g | ψ (onLeaf p.1.1 g) = p.1.2}) (fun _ => (h.measurable.comp (measurable_onLeaf _)) (.singleton _))
    fun _ _ => toFinite _).map (Subtype.val '' ·), fun g a g' b e => ?_⟩
  wlog l : thickness x ψ (place g' z) < thickness x ψ (place g z) generalizing g g' with H
  · exact (not_lt.1 l).eq_or_lt.elim id fun l => (H g' b g a e.symm l).symm
  have p := (thickness_nonneg h.nonneg).trans_lt l
  obtain ⟨u, d, m⟩ := (mem_cellPoints (S := {u | _ ≤ ψ u})).1 ((h.le_thickness_iff p).1 le_rfl)
  have e : ψ (onLeaf u g') = ψ (onLeaf u g) := (Set.ext_iff.1 (Subtype.val_injective.image_injective e)
    ⟨(u, _), f.mem_toFinset.2 ⟨⟨(u, z), ⟨d, r, g, a, subset_closure (p.trans_le m).ne'⟩, rfl⟩, onLeaf u g, rfl⟩⟩).1 rfl
  exact l.le.antisymm' (le_trans m (e.ge.trans (h.le_thickness (onLeaf_smul d g'))))

theorem exists_points (h : IsSimple ψ) (x) (c : IsCompact C) (R) : ∃ F : Finset Hs, (∀ y ∈ F, ∃ g ∈ C, y ∈ cellPoints x (support ψ) g) ∧
    ∀ F' ⊇ F, ∀ i : σ, ∀ g ∈ C, ∀ z ∈ region Hs R, cellWeight x ψ i g z = ∏ y ∈ F', gap y z ^ expo (thickness x ψ (place g y)) i := by
  have f : {y ∈ region Hs (4 + R) | ∃ g ∈ C, y ∈ cellPoints x (support ψ) g}.Finite :=
    (finite_cellPoints x h.compact c _).subset fun y ⟨r, g, a, b⟩ => ⟨r, g, a, cellPoints_mono subset_closure b⟩
  refine ⟨f.toFinset, fun y m => (f.mem_toFinset.1 m).2, fun F l i g a z r => finprod_eq_prod_of_mulSupport_subset _ fun y n =>
    l (f.mem_toFinset.2 ⟨mem_region_iff_height.2 ?_, g, a, ?_⟩)⟩
  · grw [height_le_spread z, spread_comm, spread_le_of_gap ((gap_le_one y z).lt_of_ne fun e => n (by simp [e])), mem_region_iff_height.1 r, pow_add]
  · have o : thickness x ψ (place g y) ≠ 0 := fun e => n (by simp [e])
    obtain ⟨u, a, b⟩ := h.exists_thickness o
    exact ⟨u, b.trans_ne o, a⟩

theorem cellWeight_le (h : IsSimple ψ) (x) (i : σ) (g y z) : cellWeight x ψ i g z ≤ gap y z ^ expo (thickness x ψ (place g y)) i := by
  classical
  obtain ⟨R, r⟩ := exists_region z
  obtain ⟨F, -, e⟩ := h.exists_points (σ := σ) x (isCompact_singleton (x := g)) R
  rw [e _ (F.subset_insert y) i g rfl z r, ← Finset.mul_prod_erase _ _ (F.mem_insert_self y)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun _ _ => pow_le_one' (gap_le_one ..) _)

theorem isWeight (h : IsSimple ψ) (x) : IsWeight (cellWeight (σ := σ) x ψ) := .of_locally fun R _ c =>
  let ⟨F, _, e⟩ := h.exists_points (σ := σ) x c R
  ⟨_, .prod (s := F) fun y _ => (IsWeight.of_bounded fun _ => ⟨1, fun z _ => gap_le_one y z⟩).profile (h.isStep_thickness x y), e F le_rfl⟩

theorem exists_isNef : ∃ (B : ℝ≥0) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (S : Fin n → Set Gt) ψ, IsSimple ψ → (∀ k, Sparse B (S k)) → support ψ ⊆ ⋃ k, S k →
    ∀ t w, (∀ u, ψ u ≤ t) → C * (n * t) ≤ w → ∀ x, IsNef (metric w * cellWeight (σ := σ) x ψ) := by
  obtain ⟨C, B, nef⟩ := exists_nefSeq_points (σ := σ)
  refine ⟨B, C + 1, by positivity, fun n S ψ h sp cover t w top wide x => ⟨(isMetric_metric w).1.mul (h.isWeight x), ?_⟩⟩
  have t0 := (h.nonneg 1).trans (top 1)
  refine (eventually_has_cellPoints x).exists.imp fun 𝕜 has R g => ?_
  obtain ⟨F, m, e⟩ := h.exists_points (σ := σ) x (isCompact_singleton (x := g)) R
  have (y) (a : y ∈ F) : ∃ k : ℕ, ∃ l : k < n, y ∈ cellPoints x (S ⟨k, l⟩) g := by
    obtain ⟨_, rfl, u, a, b⟩ := m y a
    obtain ⟨k, a⟩ := mem_iUnion.1 (cover a)
    exact ⟨k, k.2, u, a, b⟩
  choose! c l m using this
  have (k) (a : k ∈ Finset.range n) := nef 𝕜 R (thickness x ψ <| place g ·) t {y ∈ F | c y = k}
    (((sp ⟨k, Finset.mem_range.1 a⟩).pairwise x g).mono fun y a => by obtain ⟨b, rfl⟩ := Finset.mem_filter.1 a; exact m y b)
    (fun y a => ⟨has _ _ _ (m y (Finset.mem_filter.1 a).1), Real.sSup_le (forall_mem_image.2 fun u _ => top u) t0⟩) 0 fun _ _ => thickness_nonneg h.nonneg
  refine ((NefSeq.power (nef_canon 𝕜 R) (.expo (w - C * (n * t)))).mul (.prod this)).congr ?_
  filter_upwards [eventually_exponent_eq_add_sub (σ := σ) (s := C * (n * t)) (by positivity) (wide.trans' (by gcongr; simp)), eventually_exponent_nat_mul C (n * t), eventually_exponent_nat_mul n t] with i a b d z r
  simp only [Pi.mul_apply, e F le_rfl i g rfl z r, metric, a, b, d, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_fiberwise_of_maps_to fun y a => Finset.mem_range.2 (l y a), Finset.prod_const, Finset.card_range]
  ring

theorem exists_isWide : ∃ (B : ℝ≥0) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (S : Fin n → Set Gt) ψ, IsSimple ψ → (∀ k, Sparse B (S k)) → support ψ ⊆ ⋃ k, S k →
    ∀ t w, (∀ u, ψ u ≤ t) → C * (n * t) < w → ∀ x, IsWide polarisation.ω (metric w * cellWeight (σ := σ) x ψ) := by
  obtain ⟨B, C, c, nef⟩ := exists_isNef (σ := σ)
  refine ⟨B, C, c, fun n S ψ h sp cover t w top wide x => ?_⟩
  have t0 := (h.nonneg 1).trans (top 1)
  refine ((isWide_metric (sub_pos.2 wide)).mul_left (nef n S ψ h sp cover t _ top le_rfl x)).congr polarisation.ample
    ((isMetric_metric w).1.mul (h.isWeight x)) fun R g => (eventually_exponent_eq_add_sub (by positivity) wide.le).mono fun i e z _ => ?_
  simp only [Pi.mul_apply, metric, e]; ring

end IsSimple

end SteinbergRankThree.Lam
