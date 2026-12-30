import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Exhaustion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.AllCovers.InvariantBoxes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Filter Topology Powers Closed MeasureTheory
open Grand (Arith thetaCode HasField Fld)
open FormsAsCovers.Close (flow)
open FormsAsCovers.Period (Profile)
open FormsAsCovers.Period.Fast (incl extendedProfile)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [Graph.IsGauss (Fld n)] {Z : GaussianFoundations.Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} (p : Weight Λ) {D : LieCover Λ} {ψ Ψ f : flow D.labels → ℝ}

theorem Weight.restriction_inv (σ : p.zone.Space) : (restriction D.cover σ.1)⁻¹ = incl D.labels (D.q (p.graph σ)) := by
  obtain ⟨f, r, e⟩ := D.restricts
  refine (inv_eq_of_mul_eq_one_right (D.cover.faithful _ ?_ fun _ _ X m => ?_)).trans (e _).symm
  · rw [Flow.pos_mul, r.pos_eq]; exact (congrArg₂ _ ((restriction D.cover).pos _) ((toCover W).pos_hom _)).trans (by simp)
  have k := D.cover.act.mem (restriction D.cover σ.1) m
  rw [D.cover.act.mul_apply _ _ m, r.act_eq _ k]
  exact (act_toCover _ (r.le k)).symm.trans (by rw [← act_restriction _ m, ← (absolute L).act.mul_apply _ _ ((CoverField.of D.cover).le_closure m), mul_inv_cancel,
    (absolute L).act.one_apply ((CoverField.of D.cover).le_closure m)])

theorem Weight.lifted_graph (ψ : flow D.labels → ℝ) (σ : p.zone.Space) : Prime.lifted D.labels ψ σ.1 = Grand.fdeg n * ψ (D.q (p.graph σ)) :=
  congrArg (_ * ·) ((congrArg _ (p.restriction_inv σ)).trans (Subtype.val_injective.extend_apply ..))

theorem Weight.le_of_lifted {δ : ℝ} {m : ℕ} (_ : Profile f) (h : Profile ψ) (le : Prime.lifted D.labels f ≤ δ • p.zone.ψ)
    (deep : ∀ v, δ * ((exists_index Λ).choose * p.ψ v) ≤ m * (Grand.fdeg n * ψ (D.q v))) : f ≤ (m : ℝ) • ψ := fun y => by
  obtain ⟨u, e⟩ := (restriction D.cover).onto (incl D.labels y)⁻¹
  replace e : (restriction D.cover u)⁻¹ = incl D.labels y := inv_eq_iff_eq_inv.2 e
  have d : (0 : ℝ) < Grand.fdeg n := mod_cast Module.finrank_pos
  replace le : Grand.fdeg n * f y ≤ δ * p.zone.ψ u := (congrArg (_ * ·) ((congrArg _ e).trans (Subtype.val_injective.extend_apply ..))).ge.trans (le u)
  refine le_of_mul_le_mul_left (le.trans ?_) d
  obtain z | z := eq_or_ne (p.zone.ψ u) 0
  · rw [z, mul_zero]; exact mul_nonneg d.le (mul_nonneg m.cast_nonneg (h.1 y))
  obtain rfl : D.q (p.graph ⟨u, subset_tsupport _ z⟩) = y := Subtype.ext ((p.restriction_inv _).symm.trans e)
  exact (congrArg (fun x => δ * ((exists_index Λ).choose * x)) (padded_of (p.graph ⟨u, subset_tsupport _ z⟩))).trans_le ((deep _).trans_eq (mul_left_comm ..))

theorem Weight.exists_clipped {δ : ℝ} {m : ℕ} (pos : 0 < δ) (deep : ∀ v, δ * ((exists_index Λ).choose * p.ψ v) ≤ m * (Grand.fdeg n * ψ (D.q v))) (cont : Continuous f)
    (le : ∀ y ∈ ψ.support, |f y| ≤ 1) : ∃ g : flow D.labels → ℝ, Continuous g ∧ (∀ y, |g y| ≤ 1) ∧ (∀ y, ψ y ≠ 0 → f y = g y) ∧ ∀ σ, f (D.q (p.graph σ)) = g (D.q (p.graph σ)) := by
  have index : (0 : ℝ) < (exists_index Λ).choose := (NNReal.coe_nonneg _).lt_of_ne' (left_ne_zero_of_mul_eq_one (((exists_index Λ).choose_spec p.2 p.3).trans p.total))
  have eq {x : ℝ} (l : |x| ≤ 1) : x = max (-1) (min 1 x) := by clear * - l; grind
  refine ⟨fun y => max (-1) (min 1 (f y)), by fun_prop, by simp [abs_le], (eq <| le · ·), fun σ => eq (p.graph_mem (S := {v | |f (D.q v)| ≤ 1})
    (isClosed_le (cont.comp D.q.2).abs continuous_const) (fun v ne => le _ fun e => ?_) σ)⟩
  simpa [e] using (mul_pos pos (mul_pos index ((p.nonneg v).lt_of_ne' ne))).trans_le (deep v)

theorem integral_lifted (h : Continuous ψ) (k : HasCompactSupport ψ) : ∫ u, lifted D.labels ψ u = ∫ y, ψ y :=
  (integral_lift _ (continuous_const.mul ((padded_compact h k).1.comp continuous_inv))).trans (FormsAsCovers.Period.Fast.integral_band_eq ψ)

variable {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω}
  {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) (level : p.ψ = Ψ ∘ D.q)
include level

theorem Weight.exists_profile {φ : C(p.zone.Space, ℝ)} (h : Banded.IsShape (p.group H D) φ) {c : ℝ} (pos : 0 ≤ c) : ∃ ψ, Profile ψ ∧
    Prime.lifted D.labels ψ ≤ c • p.zone.ψ ∧ (∀ u, Prime.lifted D.labels ψ u.1 = c * p.zone.ψ u.1 * φ u) ∧
      ∀ f, Continuous f → ∫ y, ψ y * f y = c * integral p.zone.μ fun σ => φ σ * f (D.q (p.graph σ)) := by
  obtain ⟨F, eF⟩ := φ.exists_extension' ((show Continuous fun σ : p.zone.Space => σ.1 from continuous_subtype_val).isClosedEmbedding p.zone.embedding.injective)
  replace eF (σ : p.zone.Space) : F σ.1 = φ σ := congrFun eF σ
  have on {P : Weil L → Prop} (a : ∀ u, p.zone.ψ u = 0 → P u) (b : ∀ σ : p.zone.Space, P σ.1) (u) : P u := (em _).elim (a u) fun n => b ⟨u, subset_tsupport _ n⟩
  have same : Function.FactorsThrough (fun u => c * p.zone.ψ u * F u) (restriction D.cover) := fun v u e => by
    obtain ⟨g, rfl⟩ : ∃ g, g * u = v := ⟨_, inv_mul_cancel_right v u⟩
    replace e : restriction D.cover g = 1 := mul_eq_right.1 ((map_mul (restriction D.cover).1 g u).symm.trans e)
    have flat : (Weil L).pos g = 0 := ((restriction D.cover).pos g).symm.trans ((congrArg _ e).trans (by simp))
    obtain ⟨z, ez, one⟩ := (fixed_iff D flat).2 fun _ _ X m => by rw [act_restriction g m, e, D.cover.act.one_apply m]
    have keep (u) : p.lifted (g * u) = p.lifted u := congrArg (_ * ·) <| by
      rw [mul_inv_rev, map_mul, map_inv _ g, ← ez]
      by_cases m : (toCover W).hom u⁻¹ ∈ Λ.group
      · obtain ⟨x, e⟩ : ∃ x : flow Λ, x.1 = (toCover W).hom u⁻¹ := ⟨⟨_, m⟩, rfl⟩
        rw [← e, padded_of]; exact (padded_of (x * z⁻¹)).trans (by simp [level, one])
      rw [padded_off m, padded_off (by rwa [mul_mem_cancel_right (inv_mem z.2)])]
    let γ : p.symmetries := ⟨(⟨g, by simpa⟩, 1), fun u => by simp [keep]⟩
    change c * p.lifted _ * _ = c * p.lifted _ * _
    rw [keep]
    refine on (P := fun u => c * p.zone.ψ u * F (g * u) = c * p.zone.ψ u * F u) (by simp +contextual) (fun σ => congrArg _ ?_) u
    rw [eF, ← (h σ).2 γ ((p.mem_group H).2 (Bool.rec ⟨1, (map_one _).symm, map_one _⟩ ⟨z, ez, one⟩)), ← eF]
    exact congrArg F (show _ = g * σ.1 * 1⁻¹ by simp)
  obtain ⟨ξ, eξ⟩ := (Function.factorsThrough_iff _).1 same
  have proper : IsProperMap (restriction D.cover) := (toCover D.cover).isProperMap
  have cont : Continuous ξ := (proper.isClosedMap.isQuotientMap proper.continuous (restriction D.cover).onto).continuous_iff.2 (eξ ▸ (p.zone.continuous.const_mul c).mul F.2)
  replace eξ (u) : ξ (restriction D.cover u) = c * p.zone.ψ u * F u := congrFun eξ.symm u
  have compact : HasCompactSupport ξ := .intro (p.zone.profile.3.image proper.continuous) <| (restriction D.cover).onto.forall.2 fun u m =>
    (eξ u).trans (by simp [image_eq_zero_of_notMem_tsupport fun k => m ⟨u, k, rfl⟩])
  have d : (0 : ℝ) < Grand.fdeg n := mod_cast Module.finrank_pos
  obtain ⟨ψ, eψ⟩ : ∃ ψ : flow D.labels → ℝ, ψ = fun y => (Grand.fdeg n : ℝ)⁻¹ * ξ (incl D.labels y)⁻¹ := ⟨_, rfl⟩
  have prof : Profile ψ := eψ ▸ ⟨fun y => mul_nonneg (by positivity) ((restriction D.cover).onto.forall (p := (0 ≤ ξ ·)).2 (on (fun u e => (eξ u).trans_ge (by simp [e]))
    fun σ => (eξ _).trans_ge (mul_nonneg (mul_nonneg pos (p.zone.profile.1 _)) (eF σ ▸ (h σ).1.1))) _), continuous_const.mul (cont.comp continuous_subtype_val.inv),
    .mul_left (f := fun _ => _) ((compact.comp_homeomorph (.inv _)).comp_isClosedEmbedding (D.labels.group.isClosed_of_isOpen D.labels.isOpen).isClosedEmbedding_subtypeVal)⟩
  have val (σ : p.zone.Space) : Grand.fdeg n * ψ (D.q (p.graph σ)) = c * p.zone.ψ σ.1 * φ σ := by
    rw [eψ, mul_inv_cancel_left₀ d.ne', ← p.restriction_inv, inv_inv, eξ, eF]
  have zero (f : flow D.labels → ℝ) (u) (e : p.zone.ψ u = 0) : Prime.lifted D.labels (fun y => ψ y * f y) u = 0 := mul_eq_zero_of_right _ <| by
    obtain ⟨y, k⟩ | k := em (∃ y, incl D.labels y = (restriction D.cover u)⁻¹)
    exacts [(congrArg _ k.symm).trans ((Subtype.val_injective.extend_apply ..).trans (by simp [eψ, k, eξ, e])), Function.extend_apply' _ _ _ k]
  refine ⟨ψ, prof, on (fun u e => by simpa [e] using (zero 1 u e).le) fun σ => ((p.lifted_graph ψ σ).trans (val σ)).trans_le
    (mul_le_of_le_one_right (mul_nonneg pos (p.zone.profile.1 _)) (h σ).1.2), fun σ => (p.lifted_graph ψ σ).trans (val σ), fun f k => ?_⟩
  obtain ⟨g, eg⟩ : ∃ g : Weil L → ℝ, (g ·.1) = fun σ => φ σ * f (D.q (p.graph σ)) := ⟨_, Function.extend_comp p.zone.embedding.injective _ 0⟩
  rw [← integral_lifted (ψ := fun y => ψ y * f y) (prof.2.mul k) prof.3.mul_right, ← eg, p.zone.integral_μ, ← integral_const_mul]
  refine congrArg _ (funext (on (fun u e => by simp [zero f u e, e]) fun σ => ?_))
  rw [p.lifted_graph, ← mul_assoc, val, show g σ.1 = _ from congrFun eg σ]; ring

omit level in
variable [Grand.Volume.Exact k] in
structure Weight.IsTile {F : CoverField L} {𝓣 : F.Two} {S} (B : FormsAsCovers.Near.Diagonal.Base 𝓣 S) (s : Set ((flow D.labels → ℝ) × (ℕ → Grand.InvertibleMatrixClass F.Sq))) (m : ℕ)
    (ψ : flow D.labels → ℝ) (ρ : (H.banded p.zone).ring →+* Op Ω) : Prop where
  profile : Profile ψ
  pos : 0 < ∫ y, ψ y
  below : ∃ r, (H.banded p.zone).Below r m (‖ρ ·‖)
  balances : H.Balances ρ B (FormsAsCovers.Near.Diagonal.scale L * ∫ y, ψ y)
  kills : ∀ x ∈ s, ψ ≤ x.1 → H.Kills ρ x.2

theorem Weight.exists_tiles [Grand.Volume.Exact k] {F : CoverField L} {𝓣 : F.Two} {S} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 S} {s c} (ties : H.BandEquationsMatch p.zone B D.labels s c) (c0 : 0 < c) {V : Lin} [Tensor V] [Complete V]
    [Products V] {M : (H.banded p.zone).Rep V} {r₀ r ε m} (below : (H.banded p.zone).Below r₀ m (‖M.ρ ·‖)) (large : 2 * r₀ ≤ r) (r0 : 0 ≤ r) (pos : 0 < ε) : letI d := (m + 1 : ℝ) / c
    ∃ w ≥ 0, ∃ (J : Finset ℕ) (ψ : ℕ → _) (ρ : ℕ → _), w * J.card ≤ r / d ∧
      (∀ j ∈ J, p.IsTile H B s m (ψ j) (ρ j) ∧ Prime.lifted D.labels (ψ j) ≤ d • p.zone.ψ ∧ ∫ y, ψ j y ≤ d * (3 / r)) ∧
      (∀ f, Continuous f → (∀ y, |f y| ≤ 1) → |integral ((H.banded p.zone).length (‖M.ρ ·‖)) (f <| D.q <| p.graph ·) - w * ∑ j ∈ J, ∫ y, ψ j y * f y| ≤ ε) ∧
      ∀ x γ, (∀ g ∈ p.group H D, |‖M.ρ x‖ - ‖(M.twist g).ρ x‖| ≤ γ) → |‖M.ρ x‖ - ∑ j ∈ J, w * (∫ y, ψ j y) * ‖ρ j x‖| ≤ γ + ε := by
  have : CompactSpace (p.group H D) := isCompact_iff_compactSpace.1 (p.isClosed_group H).isCompact
  obtain ⟨N, φ, shape, small, mean, ranks⟩ := below.exists_balancedTo (p.group H D) (p.isAtomless H _) large pos
  have d0 : 0 < (m + 1 : ℝ) / c := by positivity
  choose ψ prof le same int using fun j => p.exists_profile H level (shape j) d0.le
  have mass (j) : ∫ y, ψ j y = (m + 1 : ℝ) / c * integral (H.banded p.zone).μ (φ j) := by simpa using! int j 1 continuous_const
  have each (j) : ∃ N : (H.banded p.zone).Rep Ω, N.IsBox m (φ j) ∧ (ψ j ≠ 0 → p.IsTile H B s m (ψ j) N.ρ) := by
    obtain zero | ne := eq_or_ne (ψ j) 0
    · have e : integral (H.banded p.zone).μ (φ j) = 0 := (mul_eq_zero_iff_left d0.ne').1 ((mass j).symm.trans (by simp [zero]))
      refine ⟨(H.banded p.zone).standard m, ⟨fun l => (l.ne' e).elim, fun t δ F => (mul_eq_zero_of_left e _).trans (integral_eq_zero_of_ae ?_).symm⟩, (absurd zero ·)⟩
      filter_upwards [(integral_eq_zero_iff_of_nonneg (shape j · |>.1.1) ((φ j).2.integrable_of_hasCompactSupport (.of_compactSpace _))).1 e] with u (e : φ j u = 0)
      rw [e, min_eq_left (by positivity), min_eq_left (by positivity)]; simp
    obtain ⟨y, n⟩ := Function.ne_iff.1 ne
    have heavy := (prof j).2.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (prof j).3 (prof j).1 n
    obtain ⟨N, box, bal, kills⟩ := ties.box m (φ j) (prof j) heavy ((smul_le_smul_of_nonneg_left (le j) c0.le).trans_eq (by rw [smul_smul, mul_div_cancel₀ _ c0.ne']))
      fun u => by rw [same]; field_simp
    exact ⟨N, box, fun _ => ⟨prof j, heavy, ⟨_, box.below (pos_of_mul_pos_right (heavy.trans_eq (mass j)) d0.le)⟩, bal, kills⟩⟩
  choose X box tile using each
  generalize (m + 1 : ℝ) / c = d at *
  classical
  refine ⟨r / (N + 1) / d, by positivity, {j ∈ Finset.range (N + 1) | ψ j ≠ 0}, ψ, (X · |>.ρ), ?_, fun j mem => ⟨tile j (Finset.mem_filter.1 mem).2, le j,
    (mass j).trans_le (mul_le_mul_of_nonneg_left (small j) d0.le)⟩, fun f cont one => ?_, fun x γ fix => ?_⟩
  · grw [Finset.card_filter_le, Finset.card_range]; exact le_of_eq (by push_cast; field_simp)
  all_goals rw [Finset.sum_filter_of_ne fun j _ => mt fun e => by simp [e]]
  · refine le_trans (le_of_eq (congrArg (|_ - ·|) ?_)) (mean ⟨_, cont.comp (D.q.2.comp p.graph.2)⟩ (fun _ => one _) fun g mem σ => congrArg f (p.graph_smul H mem σ))
    simp only [int _ f cont, ← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ d0.ne']; rfl
  refine le_trans (le_of_eq (congrArg (|_ - ·|) ?_)) (ranks (V := fun _ => ⟨Ω⟩) X box x γ fix)
  simp only [mass, Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ d0.ne']

end FormsAsCovers.Summit.Prime
