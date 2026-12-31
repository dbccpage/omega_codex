import Gln.GaussianModel.SteinbergForms.Definite.Traces.RegularFunctions
import Gln.GaussianModel.SteinbergForms.Unitary.Building.Kernel

noncomputable section
namespace SteinbergForms.Definite.Traces
open Unitary.Building (periods isOpen_stabs of_finiteRank hasSum_kernel)
open Minors (faceStabiliser mem_faceStabiliser faceStabiliser_anti deepToG finiteRank)
open IsLattice (domain)
open MeasureTheory Filter Topology Function
set_option maxSynthPendingDepth 3

variable [Datum] {U : Wide} {e : LeafGroup → ℝ} {S : Fin 2 → Finset (Fin n)} {φ : forms Γ.diag}

theorem exists_image (h : Minors.IsFinite e) : ∃ V : Submodule ℝ (G → ℝ), V.FG ∧ ∀ φ : forms deepToG, (fun y => ∫ g, e (G.toGc g) * φ.1 (y * g)) ∈ V := by
  obtain ⟨int, f, K, rank, bump, near, lim⟩ := h
  have I {f : LeafGroup → ℝ} : Integrable f → Integrable fun g => f (G.toGc g) := G.measurePreserving_toGc.integrable_comp_of_integrable
  have J (i) : Integrable (f i) := (bump i).1.integrable_of_hasCompactSupport (bump i).2
  have c (y) : Continuous fun x => (G.toGc x, G.toGc y) := by fun_prop
  have eq (φ : forms deepToG) (y) : ∫ g, e (G.toGc g) * φ.1 (y * g) = ∫ x in domain deepToG, K (G.toGc x, G.toGc y) * φ.1 x := by
    obtain ⟨⟨B, b⟩, C, le⟩ := And.intro (bounded φ) (of_finiteRank rank).2.1
    refine tendsto_nhds_unique (l := atTop) (f := fun i => ∫ g, f i (G.toGc g) * φ.1 (y * g)) ?_ ?_
    · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (zero_mul B ▸ near.mul_const B))
      have k := ((J i).sub int).abs.mul_const B
      rw [← integral_sub (integrable_mul (I (J i)) ..) (integrable_mul (I int) ..), ← integral_mul_const]
      exact (norm_integral_le_of_norm_le (I k) (.of_forall fun g => by rw [← sub_mul]; exact norm_mul_le_of_le le_rfl (b _))).trans
        (integral_map G.continuous_toGc.aemeasurable k.1).ge
    refine (tendsto_integral_filter_of_dominated_convergence (F := fun i x => Minors.kernel (f i) (G.toGc x) (G.toGc y) * φ.1 x) _
      (.of_forall fun i => (((Minors.continuous_kernel (bump i).1 (bump i).2).comp (c y)).mul φ.2.1).aestronglyMeasurable) ?_
      ((integrableOn deepToG φ.2.1).norm.const_mul (C + 1)) (.of_forall fun x => (lim.tendsto_at (_, _)).mul_const _)).congr fun i => ?_
    · exact (Metric.tendstoUniformly_iff.1 lim 1 one_pos).mono fun i l => .of_forall fun x => norm_mul_le_of_le
        ((norm_le_norm_add_const_of_dist_le ((dist_comm ..).trans_le (l (G.toGc x, G.toGc y)).le)).trans (add_le_add (le _) le_rfl)) le_rfl
    rw [← integral_mul_left_eq_self (μ := volume) _ y⁻¹, ← integral_series deepToG ((integrable_mul (I (J i)) φ y).comp_mul_left y⁻¹)]
    simp only [mul_inv_cancel_left, φ.2.2 _ _, tsum_mul_right, ← (hasSum_kernel (bump i).2 ..).tsum_eq, map_mul, map_inv, mul_assoc]; rfl
  simp only [eq]
  clear eq lim
  induction rank using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨u, v⟩, rfl⟩ := h
    exact ⟨_, Submodule.fg_span_singleton (v ∘ G.toGc), fun φ => Submodule.mem_span_singleton.2 ⟨∫ x in domain deepToG, u (G.toGc x) * φ.1 x,
      funext fun _ => (integral_mul_const ..).symm.trans (congrArg _ (funext fun _ => mul_right_comm ..))⟩⟩
  | zero => exact ⟨⊥, Submodule.fg_bot, fun _ => by simp; rfl⟩
  | add _ _ s t a b =>
    obtain ⟨⟨_, u, p⟩, _, v, q⟩ := And.intro a b
    refine ⟨_, u.sup v, fun φ => Set.mem_of_eq_of_mem (funext fun y => ?_) (Submodule.add_mem_sup (p φ) (q φ))⟩
    have i {K} (h : K ∈ finiteRank) := integrableOn deepToG (((of_finiteRank h).1.comp (c y)).mul φ.2.1)
    exact (congrArg _ (funext fun _ => add_mul ..)).trans (integral_add (i s) (i t))
  | smul r _ _ a =>
    obtain ⟨V, u, p⟩ := a
    exact ⟨V, u, fun φ => by simp only [Pi.smul_apply, smul_mul_assoc, integral_smul]; exact V.smul_mem r (p φ)⟩

def rooms : forms Γ.diag →ₗ[ℝ] LocalSL → G → ℝ := ⟨⟨fun φ s g => φ.1 (g, s), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def fixed (K : Subgroup LocalSL) : Submodule ℝ (LocalSL → G → ℝ) where
  carrier := {φ | K ≤ periods φ}
  zero_mem' _ _ _ := rfl
  add_mem' p q _ k h := congr($(p k h) + $(q k h))
  smul_mem' r _ p _ k h := congr(r • $(p k h))

theorem fixed_le (S) : fixed (parahoric S) ≤ fixed (faceStabiliser .univ) := fun _ => (faceStabiliser_anti (Set.subset_univ _)).trans

theorem restrict_snd (s : Set LocalSL) : (volume : Measure AllPlacesGroup).restrict (Prod.snd ⁻¹' s) = .prod volume (volume.restrict s) := by
  rw [← Set.univ_prod, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

variable (ne : ∀ i, (S i).Nonempty)

include ne in
theorem volume_parahoric : volume (parahoric S : Set LocalSL) ≠ 0 ∧ volume (parahoric S : Set LocalSL) ≠ ⊤ :=
  ⟨(isOpen_stabs _).measure_ne_zero _ ⟨1, one_mem _⟩, measure_ne_top_of_subset (by exact fun _ h i _ => mem_faceStabiliser.1 h i _ (ne i).choose_spec)
    (isCompact_univ_pi fun i => Hs.isCompact_stab (ne i).choose).measure_ne_top⟩

variable (U) in
def frameAt : Frame U AllPlacesGroup where
  H := ⟨(parahoric S).comap (.snd ..), (isOpen_stabs _).preimage continuous_snd⟩
  π := G.toGc.comp (.fst ..)
  continuous := G.continuous_toGc.comp continuous_fst
  c := (volume (parahoric S : Set LocalSL)).toNNReal
  pos := ENNReal.toNNReal_ne_zero.2 (volume_parahoric ne)
  map := (Measure.map_map G.continuous_toGc.measurable measurable_fst).symm.trans <| by
    erw [restrict_snd (parahoric S), Measure.map_fst_prod, Measure.map_smul, Measure.restrict_apply_univ, ENNReal.smul_def, ENNReal.coe_toNNReal (volume_parahoric ne).2]
    exacts [rfl, G.continuous_toGc.aemeasurable]
  σ := (MonoidHom.inl ..).comp (Full.toG.comp U.P.full.sl)
  mem _ := (parahoric S).one_mem
  eq _ := rfl
  conj x := (Full.toG_surjective x.1).imp fun h e => ⟨congrArg G.toGc e, fun g => Prod.ext
    (show x.1 * Full.toG _ * x.1⁻¹ = Full.toG (U.P.full.sl _) by rw [← Split.conj_sl, map_mul, map_mul, map_inv, e]; rfl) (by simp)⟩

theorem op_eq (h : Tame e) (p : rooms φ ∈ fixed (parahoric S)) (x) : ((frameAt U ne).op _ h φ).1 x = ∫ g : G, e (G.toGc g) * φ.1 (x * (g, 1)) := by
  refine .trans (b := ∫ y : AllPlacesGroup, e (G.toGc y.1) * φ.1 (x * (y.1, 1)) * Set.indicator (parahoric S) (fun _ => (volume.real (parahoric S : Set LocalSL))⁻¹) y.2)
    (congrArg (integral _) (funext fun y => ?_)) ((integral_prod_mul (fun g : G => e (G.toGc g) * φ.1 (x * (g, 1))) _).trans ?_)
  · rw [Frame.lift]; split_ifs with k
    · rw [Set.indicator_of_mem (show y.2 ∈ parahoric S from k), ← mul_rotate _ (e _)]; exact congrArg _ (show φ.1 (x * y) = φ.1 (x.1 * y.1, x.2 * 1) by rw [mul_one]; exact congrFun (p k x.2) _)
    · rw [Set.indicator_of_notMem (show y.2 ∉ parahoric S from k)]; simp
  rw [integral_indicator_const _ (by exact (isOpen_stabs _).measurableSet), smul_eq_mul, mul_inv_cancel₀, mul_one]
  exact ENNReal.toReal_ne_zero.2 (volume_parahoric ne)

theorem op_fixed (h : Tame e) (p : φ ∈ ((frameAt U ne).op _ h).range) : rooms φ ∈ fixed (parahoric S) := fun k z s => funext fun g => by
  obtain ⟨φ, rfl⟩ := p
  have := (frameAt U ne).op_mul _ h (y := (1, k)) z φ (g, s)
  simp only [show (frameAt U ne).π (1, k) = 1 from map_one G.toGc, inv_one, one_mul, Prod.mk_mul_mk, mul_one] at this
  exact this

variable (t : IsTest U e)

def smooth : Module.End ℝ (forms Γ.diag) := (frameAt U fun _ => Finset.univ_nonempty).op _ (tame t)

theorem parahoric_univ : parahoric (fun _ => .univ) = faceStabiliser .univ := by simp [parahoric]

theorem smooth_eq (p : rooms φ ∈ fixed (faceStabiliser .univ)) (x) : (smooth t φ).1 x = ∫ g : G, e (G.toGc g) * φ.1 (x * (g, 1)) := op_eq _ _ (parahoric_univ ▸ p) x

theorem op_eq_smooth (p : rooms φ ∈ fixed (parahoric S)) : (frameAt U ne).op _ (tame t) φ = smooth t φ := by
  ext x; rw [op_eq _ _ p, smooth_eq t (fixed_le S p)]

def space : Submodule ℝ (LocalSL → G → ℝ) := ((fixed (faceStabiliser .univ)).comap rooms).map (rooms ∘ₗ smooth t)

theorem space_le : space t ≤ fixed (faceStabiliser .univ) := by rintro _ ⟨φ, -, rfl⟩; exact fixed_le _ (op_fixed _ (tame t) ⟨φ, rfl⟩)

def form : space t →ₗ[ℝ] forms Γ.diag :=
  ⟨⟨fun φ => ⟨fun x => φ.1 x.2 x.1, by obtain ⟨_, ψ, -, rfl⟩ := φ; exact (smooth t _).2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem form_eq_zero {φ} (h : form t φ = 0) : φ = 0 := Subtype.ext (congrArg rooms h)

theorem smooth_eq_zero {φ} (h : smooth t (form t φ) = 0) : φ = 0 :=
  form_eq_zero t (Frame.eq_zero _ _ t (by obtain ⟨_, ψ, _, rfl⟩ := φ; exact ⟨ψ, rfl⟩) h)

instance : FiniteDimensional ℝ (space t) := by
  obtain ⟨V, fg, mem⟩ := exists_image t.isFinite
  have := Module.Finite.iff_fg.2 fg
  refine .of_injective ((LinearMap.proj 1).restrict (q := V) ?_) ((injective_iff_map_eq_zero _).2 fun φ z => ?_)
  · rintro _ ⟨φ, p, rfl⟩
    refine Set.mem_of_eq_of_mem (funext fun y => (smooth_eq t p _).trans (by simp)) (mem ⟨fun g => φ.1 (g, 1), φ.2.1.comp (.prodMk_left _), fun γ g => ?_⟩)
    refine .trans ?_ (φ.2.2 γ (g, 1))
    simpa [rooms, deepToG] using (congrFun (@p (Γ.toSL γ) (mem_faceStabiliser.2 fun j k _ => Hs.normStabiliser_le_stab k (γ.2 j trivial)) 1) (deepToG γ * g)).symm
  ext s g
  obtain ⟨γ, k⟩ := Γ.denseRange_toSL.exists_mem_open ((isOpen_stabs .univ).preimage (continuous_mul_const s)) ⟨s⁻¹, by simp⟩
  have e := space_le t φ.2 k 1
  rw [one_mul] at e
  exact ((form t φ).2.2 γ (g, s)).symm.trans (congrFun (e.trans (congrArg Subtype.val z)) _)

def invariants (S : Fin 2 → Finset (Fin n)) : Submodule ℝ (space t) := (fixed (parahoric S)).comap (space t).subtype

theorem finrank_range : FiniteDimensional ℝ ((frameAt U ne).op Γ.diag (tame t)).range ∧
    Module.finrank ℝ ((frameAt U ne).op Γ.diag (tame t)).range = Module.finrank ℝ (invariants t S) := by
  let E := (frameAt U ne).op Γ.diag (tame t)
  let f : E.range →ₗ[ℝ] invariants t S := ((rooms ∘ₗ E).restrict (q := space t) fun φ p =>
    ⟨φ, fixed_le S (op_fixed ne _ p), congrArg rooms (op_eq_smooth ne t (op_fixed ne _ p)).symm⟩).codRestrict _ fun φ => op_fixed ne (tame t) ⟨φ.1, rfl⟩
  have inj : Injective f := (injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext (Frame.eq_zero _ _ t φ.2 (congrArg (form t ·.1) z))
  have := FiniteDimensional.of_injective f inj
  exact ⟨this, (LinearMap.finrank_le_finrank_of_injective inj).antisymm <| LinearMap.finrank_le_finrank_of_injective
    (f := E.rangeRestrict ∘ₗ form t ∘ₗ (invariants t S).subtype) <| (injective_iff_map_eq_zero _).2 fun φ z =>
      Subtype.ext (smooth_eq_zero t ((op_eq_smooth ne t (φ := form t φ) φ.2).symm.trans (congrArg Subtype.val z)))⟩

end SteinbergForms.Definite.Traces
