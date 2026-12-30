import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.GenericBoxComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.DivisorOnCovers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory Powers Powers.Bands FormsAsCovers.Near
open Grand (Arith thetaCode HasField Fld)
open Grand.Volume (Exact graph_ofMap)
open FormsAsCovers.Bound.Base (Has value has_value)
open OpHom (ofFEmb)
open scoped Grand.Volume

variable {L L₁ : Lin} [World L] [Arith L] [World L₁] [Sheaves L₁] [Places L₁] {Y Y₀ : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y} {M₀ : Integers.Cover (thetaCode L) Y₀}
  {S : Realisation M L₁} {ι : Type} [Countable ι] {π : Y →ₜ* Y₀}

local notation "𝔽" => CoverField.of M

theorem adj_comp (r : Maass.Legs.Restricts M M₀ π) (θ) : Y.adj (θ ∘ π) = Y₀.adj θ ∘ π := by ext; simp [Flow.adj, Flow.exp, r.pos_eq]

theorem restriction_comp (r : Maass.Legs.Restricts M M₀ π) (u) : π (restriction M u) = restriction M₀ u :=
  mul_inv_eq_one.1 <| M₀.faithful _ (by simp [r.pos_eq]) fun _ _ X x => by
    rw [M₀.act.mul_apply _ _ x, r.act_eq _ x, ← act_restriction u (r.le x), act_restriction u x, ← M₀.act.mul_apply _ _ x, mul_inv_cancel, M₀.act.one_apply x]

structure IsListed (f : ι → FormsAsCovers.Cover.Formula S.curve (Unit ⊕ Unit)) (p : Copy L₁ L) (D : FormsAsCovers.Cover.Triple L₁ Y) (u : ℕ → Grand.InvertibleMatrixClass (𝔽).Sq) : Prop where
  continuous : Continuous D.1
  integrable : Integrable (Y.adj D.1)
  near (i : ℕ) : ∃ j, (f j).Has D (1 / (i + 1)) ∧ Completes (u i) ((f j).copy p)

theorem FactorDiagonalFamily.lists_vanish (kit : FactorDiagonalFamily S.curve) (rich : (consts S.curve).Rich) (f : ι → FormsAsCovers.Cover.Formula S.curve (Unit ⊕ Unit)) : ∀ᶠ p in S.ext.copies,
    ∀ ⦃D u φ χ⦄ (s : Sight kit p), IsListed f p D u → Nice φ → 0 < mass φ → φ ≤ Y.adj D.1 ⊔ 0 → Nice χ → χ ≤ s.b.ψ → χ ≤ s.g.scale • φ ∘ s.g.q →
      ∀ γ > 0, ∀ᶠ i in atTop, ∃ a, Grand.matrixClass a = u i ∧ exc ((s.φ (s.emb ((𝔽).swap a.1.graph))).map .snd) (s.ideal χ) ≤ γ := by
  obtain ⟨θ, nice, dense⟩ := exists_seq_nice_approx_mass Y
  choose g first second copy using fun j => exists_turned (f j)
  choose ε e van using fun n : ℕ => kit.formula_vanishes rich n.one_div_pos_of_nat
  filter_upwards [eventually_countable_forall.2 fun x : ι × ℕ => eventually_imp_distrib_left.2 fun h : ∃ D, (f x.1).Has D (1 / (x.2 + 1)) =>
      (f x.1).tied.choose_spec.1.nearIso (Eventually.mono h.choose_spec fun _ => And.left),
    eventually_countable_forall.2 fun x : ι × ℕ × ℕ => eventually_imp_distrib_left.2 fun h : ∃ y : _ × ℝ, (g x.1).Has y.1 y.2 ∧ y.2 ≤ ε x.2.1 ∧ Continuous y.1.1 ∧
      Integrable y.1.1 ∧ 0 < mass (θ x.2.2) ∧ θ x.2.2 ≤ y.1.1 ⊔ 0 => have k := h.choose_spec; van _ k.1 k.2.1 k.2.2.1 k.2.2.2.1 (nice _) k.2.2.2.2.1 k.2.2.2.2.2]
    with p iso van D u φ χ s h x heavy le y top low γ pos
  choose j has comp using h.near
  have scale := (s.g.scale_mem (s.g.bddAbove s.D)).1; have := s.b.pos
  obtain ⟨⟨n, l⟩, i, sub, near⟩ := And.intro (FactorDiagonalFamily.eventually_le (show 0 < γ / 4 by linarith)).exists (dense x (mass φ ⊓ (s.b.k * (γ / 4) / s.g.scale)) (by positivity))
  filter_upwards [FactorDiagonalFamily.eventually_le (e n), FactorDiagonalFamily.eventually_le (show 0 < γ / 10 by linarith)] with k small tiny
  obtain ⟨a, eq, close⟩ := (comp k).near (iso (j k, k) ⟨_, has k⟩)
  have up {φ} (h : Nice φ) := (h.lift s.g.q).smul scale.le
  have size {φ} (h : Nice φ) : mass (s.g.scale • φ ∘ s.g.q) = s.g.scale * mass φ := (mass_smul ..).trans (congrArg _ (integral_lift s.g.q h.2))
  have q : IsProfile (χ ⊓ s.g.scale • θ i ∘ s.g.q) := y.1.inf (up (nice i)).1
  have rest : exc (s.ideal (χ ⊓ s.g.scale • θ i ∘ s.g.q)) (s.ideal χ) ≤ γ / 4 := by
    have : mass χ + mass (s.g.scale • θ i ∘ s.g.q) ≤ mass (χ ⊓ s.g.scale • θ i ∘ s.g.q) + mass (s.g.scale • φ ∘ s.g.q) :=
      (integral_add y.1.2 (up (nice i)).1.2).ge.trans ((integral_mono (y.1.2.add (up (nice i)).1.2) (q.2.add (up x).1.2) fun u =>
        (min_add_max ..).ge.trans (add_le_add_right (max_le (low u) (mul_le_mul_of_nonneg_left (sub _) scale.le)) _)).trans_eq (integral_add q.2 (up x).1.2))
    rw [size x, size (nice i)] at this
    rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (s.b.ideal_anti s.D q y.1 inf_le_left)]
    refine le_of_mul_le_mul_left ?_ s.b.pos
    linarith [s.b.rk_ideal s.D y.1 top, s.b.rk_ideal s.D q (inf_le_left.trans top), (lt_div_iff₀ scale).1 ((sub_lt_iff_lt_add'.2 near).trans_le inf_le_right)]
  specialize van (j k, n, i) ⟨(D.flip, _), has_turned (first _) (second _) (has k), small, continuous_adj h.continuous, h.integrable,
    by linarith [near.trans_le (add_le_add_right inf_le_left _)], sub.trans le⟩ s q (inf_le_left.trans top) inf_le_right
  refine ⟨a, eq, ?_⟩
  grw [excess_triangle₄ _ (s.ideal (χ ⊓ s.g.scale • θ i ∘ s.g.q)), rest, excess_triangle₄ _ ((s.φ (s.emb ((g (j k)).copy p))).map .snd), van, excess_map_le₃, s.φ.excess_spec_le, copy, Emb.excess_hom_eq,
    Emb.excess_hom_eq, excess_le_dist₂, dist_comm]
  linarith

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)]

variable (n) in
set_option maxHeartbeats 800000 in
theorem eventually_exists_isListed (𝓣 : (𝔽).Two) (rich : (consts S.curve).Rich) (f : ι → FormsAsCovers.Cover.Formula S.curve (Unit ⊕ Unit)) : ∀ᶠ p in S.ext.copies,
    ∃ (T : _) (B : Diagonal.Base 𝓣 T), (∀ x, Yoneda.Fixes B x) ∧ ∀ ⦃L₂ : Lin⦄ [World L₂] [Sheaves L₂] [Places L₂] (R : Realisation (absolute L) L₂), ∃ c,
    ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] [Products Ω] ⦃k : SubField Ω⦄ [Exact k] ⦃σ⦄ (H : ContainsCurveConstants R k σ), 0 < c ∧ ∀ ⦃G : Type⦄ [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (z : Zone (Weil L) G) {Y₀} {M₀ : Integers.Cover (thetaCode L) Y₀} (Γ : LanglandsGroupTheory.Labels M₀ (Fld n)) {π 𝓢}, Maass.Legs.Restricts M M₀ π →
      (∀ x ∈ (𝓢 : Set (_ × _)), ∃ D, IsListed f p D x.2 ∧ FormsAsCovers.Cover.GraphMeasures.profileDivisor (n := FormsAsCovers.Graph.base n) Γ x.1 ∘ π ≤ D.1 ⊔ 0) → H.BandEquationsMatch z B Γ 𝓢 c := by
  obtain ⟨kit⟩ : Nonempty (FactorDiagonalFamily S.curve) := inferInstance
  filter_upwards [kit.eventually_balanced 𝓣, kit.lists_vanish rich f, eventually_grafts S (N := absolute L) kit (restriction M) (CoverField.of M).le_closure fun u _ => act_restriction u]
    with p ⟨T, B, fixes, bal⟩ van graft
  refine ⟨T, B, fixes, fun L₂ _ _ _ R => ?_⟩
  obtain ⟨g, eq, copies⟩ := graft R
  refine ⟨g.scale, fun Ω _ _ _ k _ σ H => ?_⟩
  have scale := (g.scale_mem (g.bddAbove H.doubled)).1
  refine ⟨scale, fun G _ _ _ z Y₀ M₀ Γ π 𝓢 res listed => ?_⟩
  let ρ : Onto Y Y₀ := ⟨π, res.surjective, res.pos_eq⟩
  have down (ψ) : (FormsAsCovers.Period.Fast.extendedProfile Γ ψ ∘ π) ∘ g.q = lifted Γ ψ := eq ▸ funext fun u => congrArg (FormsAsCovers.Period.Fast.extendedProfile Γ ψ) (restriction_comp res u)
  let s (m) : Sight kit p := { H, z, m, b := Classical.ofNonempty, g, copies }
  have nice {ψ} (h : FormsAsCovers.Period.Profile ψ) : Nice (FormsAsCovers.Period.Fast.extendedProfile Γ ψ ∘ π) := have w := FormsAsCovers.Period.Fast.within_band_of_profile h
    Nice.lift (φ := FormsAsCovers.Period.Fast.extendedProfile Γ ψ) (q := ρ) ⟨⟨fun y => mul_nonneg (Nat.cast_nonneg _) (Function.extend_nonneg (f := FormsAsCovers.Period.Fast.incl Γ) (g := ψ) (e := 0) h.1 le_rfl y⁻¹), w.1.integrable_of_hasCompactSupport w.2, w.2⟩, w.1⟩
  have total {ψ} (h : FormsAsCovers.Period.Profile ψ) : mass (FormsAsCovers.Period.Fast.extendedProfile Γ ψ ∘ π) = ∫ y, ψ y :=
    (integral_lift ρ (FormsAsCovers.Period.Fast.within_band_of_profile h).1).trans (FormsAsCovers.Period.Fast.integral_band_eq ψ)
  have kills {ψ x χ} (m) (h : FormsAsCovers.Period.Profile ψ) (pos : 0 < ∫ y, ψ y) (mem : x ∈ 𝓢) (under : ψ ≤ x.1) (y : Nice χ) (top : χ ≤ (s m).b.ψ)
      (low : χ ≤ g.scale • lifted Γ ψ) {ρ : (H.banded z).ring →+* Op Ω} (r : ℝ) (le : ∀ a, ‖ρ a‖ = r * exc (value (s m).φ a.1).range ((s m).ideal χ)) (r0 : 0 < r) : H.Kills ρ x.2 := by
    obtain ⟨D, t, l⟩ := listed x mem
    replace l := (adj_mono (show FormsAsCovers.Cover.GraphMeasures.profileDivisor (n := FormsAsCovers.Graph.base n) Γ ψ ∘ π ≤ _ from fun y => (FormsAsCovers.Cover.GraphMeasures.profileDivisor_mono under _).trans (l y))).trans (c := Y.adj D.1 ⊔ 0) fun y => by
      obtain k | k := le_total (D.1 y⁻¹) 0 <;> simp [Flow.adj, k]
    rw [adj_comp res] at l
    refine fun γ e => (van (s m) t (nice h) (total h ▸ pos) ((congrArg (· ∘ π) Rules.adj_adj).ge.trans l) y top (low.trans_eq (congrArg _ (down ψ).symm)) _ (div_pos e r0)).mono
      fun _ => .imp fun a => .imp_right fun small => ?_
    obtain ⟨q, g, h, e, one, sub⟩ := H.doubled.exists_terms z (ofFEmb (turned _ σ) (Grand.Volume.ofMap a.1))
    refine ⟨q, g, h, e, one, (le h).trans_le ((le_div_iff₀' r0).1 (le_trans (excess_mono₃ ((sub (s m).b).trans_eq ?_) le_rfl) small))⟩
    rw [graph_ofFEmb, graph_ofMap]; rfl
  refine ⟨fun ψ m φ h pos le same => ?_, fun ψ x m h pos le mem under => kills m h pos mem under ⟨(s m).b.profile, (s m).b.continuous⟩ le_rfl ((s m).b.eq.trans_le le) 1
    (fun a => (rank_smul ..).trans (by simp [Sight.ideal]; rfl)) one_pos, g.scale_le H.doubled⟩
  have up : Nice (g.scale • lifted Γ ψ) := down ψ ▸ ((nice h).lift _).smul scale.le
  have size : mass (g.scale • lifted Γ ψ) = g.scale * ∫ y, ψ y := (mass_smul ..).trans (congrArg _ (down ψ ▸ (integral_lift _ (nice h).2).trans (total h)))
  obtain ⟨N, box, rank⟩ := H.exists_isBox z m φ up.1 (by rw [size]; positivity) le same
  have width := (s m).b.pos
  replace rank (a) : (s m).b.k * exc (value (s m).φ a.1).range ((s m).ideal (g.scale • lifted Γ ψ)) = (g.scale * ∫ y, ψ y) * ‖N.ρ a‖ := size ▸ rank a
  have norm (a) : ‖N.ρ a‖ = (s m).b.k / (g.scale * ∫ y, ψ y) * exc (value (s m).φ a.1).range ((s m).ideal (g.scale • lifted Γ ψ)) := by
    rw [div_mul_eq_mul_div, rank, mul_div_cancel_left₀ _ (by positivity)]
  replace le := le.trans (s m).b.eq.ge
  refine ⟨N, box, fun T T0 v mem η e => ?_, fun x mem under => kills m h pos mem under up le le_rfl _ norm (by positivity)⟩
  obtain ⟨w, more, bal⟩ := bal v mem _ (half_pos e)
  filter_upwards [bal, B.P₂.valid.thin.eventually_le_const (half_pos e), B.P₂.valid.thin.eventually_le_const mem.1] with i bal thin narrow E x defn fast fix
  specialize bal T (s m) (X := x.1.range) (nice h) (total h ▸ pos) (le_of_eq_of_le (congrArg _ (down ψ)) le) (Class.map _ fast)
  have time := Real.exp_log (div_pos ((Rat.cast_pos (K := ℝ)).2 T0) (Diagonal.scale_pos (L := L)))
  generalize Real.log (T / Diagonal.scale L) = t at *
  obtain ⟨τ, eτ⟩ : ∃ τ, (turned (.of M) σ).comp ((CoverField.of M).flows 0 t) = τ := ⟨_, rfl⟩
  rw [eτ] at defn fix
  have range (y) : (ofFEmb τ y).range = τ y.range := by change Lin.Sub.map _ (Op.graph _) = τ (Lin.Sub.map _ _); rw [graph_ofFEmb, Hom.map_map]
  have ker : (s m).emb ((CoverField.of M).leg₁ ((CoverField.of M).flow t (B.P₂.J.K i 0 ⊓ B.P₂.J.V w))) = E.1.ker ⊓ τ ((CoverField.of M).leg₂ (B.P₂.J.V w)) := by
    rw [defn, show (ofFEmb τ (B.O₂.e i)).ker = τ (B.O₂.e i).ker from (by
      change Lin.Sub.comap _ (Op.graph _) = τ (Lin.Sub.comap _ _); rw [graph_ofFEmb, Hom.map_comap]), B.O₂.ker_e, ← eτ]
    simp [Sight.emb, s]
  have hx : x.1.range ≤ τ ((CoverField.of M).leg₂ (B.P₂.J.V w)) := by
    rw [← fix]; refine Op.range_mul_le.trans ?_; rw [range, B.O₂.range_V]; exact τ.mono ((CoverField.of M).leg₂.mono (B.P₂.valid.mono more))
  have he : E.1.range = τ ((CoverField.of M).leg₂ (B.P₂.J.V (B.P₂.J.μ i))) := by rw [defn, range, B.O₂.range_e]; simp [Diagonal.Jets.μ]
  have small : ‖E.1 * x.1‖ ≤ η / 2 := (rank_mul_le_left ..).trans ((congrArg rk he).trans_le (by rwa [Emb.rk_eq, Emb.rk_eq, B.P₂.valid.rk_μ]))
  have int (a : (H.banded z).ring) := has_value ((s m).b.integral H.doubled (H.doubled.integral le_rfl (s m).b a))
  have val : (s m).φ x.1.range = (value (s m).φ x.1).range := (((s m).b.extends_val _).fast (Class.map _ fast)).trans
    ((Hom.map_map ..).trans (congrArg (Lin.Sub.map .snd) ((((s m).b.extends_val _).fast fast).symm.trans (int x))))
  have key := excess_range_le_excess_range_mul (by rw [defn, ← _root_.map_mul, B.O₂.idem_e]) (int E) (int x) (he.trans_le (τ.mono ((CoverField.of M).leg₂.mono (B.P₂.valid.mono (narrow.trans more))))) hx
    ((s m).ideal (g.scale • lifted Γ ψ))
  have meet : rk (x.1.range ⊓ (E.1.ker ⊓ τ ((CoverField.of M).leg₂ (B.P₂.J.V w)))) = ‖x.1‖ - ‖E.1 * x.1‖ := by
    rw [← inf_assoc, inf_right_comm, inf_eq_left.2 hx, ← Grand.Volume.exc_range_ker_eq_norm_mul, excess_eq_rank_sub_rank_inf₂]; exact (sub_sub_cancel ..).symm
  rw [← ((int E).mul (int x)).value_eq] at key
  rw [ker, val, excess_eq_rank_sub_rank_inf₂ x.1.range, meet, total h, show _ ∘ (s m).g.q = _ from down ψ] at bal
  replace bal := bal.trans ((mul_le_mul_of_nonneg_left key width.le).trans_eq ((rank (E * x)).trans (mul_assoc ..)))
  replace bal := le_of_mul_le_mul_left bal scale
  have := Diagonal.scale_pos (L := L); have μ0 := B.P₂.valid.pos i
  rw [show ‖B.O₂.cells.p i‖ = B.P₂.J.μ i from (B.O₂.rank_p B.P₂.valid_on i).trans (by simp [Diagonal.Jets.μ]), (div_eq_iff this.ne').1 time.symm]
  refine le_of_mul_le_mul_left (le_trans ?_ bal) pos
  change _ ≤ _ * (‖x.1‖ - _) - _
  field_simp; nlinarith [mul_le_mul_of_nonneg_left small (mul_pos t.exp_pos μ0).le]

end FormsAsCovers.Summit.Prime
