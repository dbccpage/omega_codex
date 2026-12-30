import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.CentralFrobenius
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FixedSpecialPoints

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {O : Set G} {A : 𝓢.F.Sub Unit} {z : Share 𝓢} {φ : x.pairs} {g : G} {δ : ℝ}

theorem eventually_free {C : Set G} (c : IsCompact C) : ∀ᶠ a in typical x.s x.𝒟.emb, ∀ g ∈ C, G.toGt g • a.y = a.y → g = 1 := by
  rintro ⟨V, v, r, pos, f⟩
  obtain ⟨s, D, d, cover⟩ := CMPoint.exists_compact_fixed c
  obtain ⟨R, -, few⟩ := exists_card_le d v
  have big := ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 x.prime.out.one_lt)).comp
    (tendsto_id.const_mul_atTop' (r := 6) (by simp))).const_mul_atTop pos
  obtain ⟨n, many, lt⟩ := (f.and_eventually (big.eventually_gt_atTop (s.card * R))).exists
  refine lt.not_ge (few s _ (many.mono ?_))
  rintro _ ⟨a, bad, -, rfl⟩
  exact by_contra fun h => bad fun g m e => by_contra fun n => h (cover _ g m n e)

def Agree (z : Share 𝓢) (A A' : 𝓢.F.Sub Unit) : Prop :=
  ∀ ε > 0, ∀ᶠ w in 𝓝 z, ∀ y, x.Fixes y → share 𝓢 y = w → dist ((𝓢.cm y).x A) ((𝓢.cm y).x A') ≤ ε

theorem Agree.trans {A' A''} (h : Agree z A A') (k : Agree z A' A'') : Agree z A A'' := fun ε e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with w a b y f e
  grw [dist_triangle, a y f e, b y f e, add_halves]

def inertia (A : 𝓢.F.Sub Unit) (z : Share 𝓢) : Subgroup x.pairs where
  carrier := {h | ∀ φ, Agree z (𝓢.act (φ * h) A) (𝓢.act φ A)}
  one_mem' φ ε e := .of_forall fun _ _ _ _ => by rw [mul_one, dist_self]; exact e.le
  mul_mem' {g h} a b φ := mul_assoc φ g h ▸ (b _).trans (a φ)
  inv_mem' {g} a φ ε e := (a (φ * g⁻¹) ε e).mono fun _ h y f e => by simpa only [inv_mul_cancel_right, dist_comm] using h y f e

theorem conj_mem_inertia (r : 𝓢.Regular A) (m : φ ∈ inertia A z) (g : G) : shift x g * φ * (shift x g)⁻¹ ∈ inertia A (g • z) := fun χ ε e => by
  filter_upwards [((continuous_const_smul g⁻¹).tendsto' _ _ (inv_smul_smul g z)).eventually (m (χ * shift x g) ε e)]
  rintro _ h y f rfl
  have e (χ) : (𝓢.cm (G.toGt g⁻¹ • y)).x (𝓢.act χ A) = (𝓢.cm y).x (𝓢.act (χ * (shift x g)⁻¹) A) := by
    rw [(r.act χ).cm_smul f, 𝓢.act.mul_apply, ← map_inv]; rfl
  simpa only [e, mul_assoc, mul_inv_cancel, mul_one] using h _ (fixes_smul f _) (share_smul g⁻¹ y)

theorem isClosed_inertia : IsClosed (inertia A z : Set x.pairs) := isClosed_iff_frequently.2 fun h f φ ε e => by
  obtain ⟨g, m, d⟩ := (f.and_eventually (Metric.tendsto_nhds.1 (((𝓢.act.continuous A).comp (continuous_const_mul φ)).tendsto h) _ (half_pos e))).exists
  filter_upwards [m φ _ (half_pos e)] with w a y f e
  have : dist ((𝓢.cm y).x (𝓢.act (φ * g) A)) ((𝓢.cm y).x (𝓢.act (φ * h) A)) ≤ ε / 2 := ((𝓢.cm y).x.dist_le ..).trans d.le
  exact (dist_triangle_left ..).trans ((add_le_add this (a y f e)).trans_eq (add_halves ε))

theorem agree_of_zero {χ} {D : C(Share 𝓢, ℝ)} (k : ∀ z : 𝓢.B.Pt, exc (z.x (𝓢.act χ A)) (z.x (𝓢.act φ A)) = D (.of z)) (zero : D z = 0) :
    Agree z (𝓢.act χ A) (𝓢.act φ A) := fun ε e => by
  filter_upwards [(D.continuous.tendsto' z 0 zero).eventually_le_const (half_pos e)]
  rintro _ l y f rfl
  rw [share_eq f, ← k] at l
  have := excess_swap₂ ((𝓢.cm y).x (𝓢.act φ A)) ((𝓢.cm y).x (𝓢.act χ A))
  simp only [(𝓢.cm y).x.rk_eq, Emb.rk_eq, add_sub_cancel_right] at this
  rw [dist_eq_excess_add_excess, ← this]; exact (add_le_add l l).trans_eq (add_halves ε)

theorem mem_inertia_of (r : 𝓢.Regular A) {ζ : 𝓢.B.Pt} (h : ∀ χ, ζ.x (𝓢.act (χ * φ) A) = ζ.x (𝓢.act χ A)) : φ ∈ inertia A (.of ζ) := fun χ =>
  let ⟨_, k⟩ := exists_excess_eq (r.act (χ * φ)) (r.act χ); agree_of_zero k ((k ζ).symm.trans (excess_eq_zero₂.2 (h χ).le))

variable (m : z ∈ limits x.s x.𝒟.emb O (share 𝓢))
include m

theorem frobPair_smul (n : ℕ) : x.frobPair ^ n • z = z :=
  (isClosed_eq (continuous_const_smul _) continuous_id).mem_of_mapClusterPt m (.of_forall fun a => share_moves (moves_pow a.ordinary n))

theorem slopeAt_smul : slopeAt x.s • z = contraction x • z := by
  rw [contraction, mul_smul, inv_smul_eq_iff.2 (frobPair_smul m 3).symm, shift_smul]

theorem frobPair_mem (r : 𝓢.Regular A)
    (h : ∀ (y : CMPoint) φ, y.Ordinary x.𝒟.emb x.s → (𝓢.cm y).x (𝓢.act (φ * x.frobPair) A) = (𝓢.cm y).x (𝓢.act φ A)) :
    x.frobPair ∈ inertia A z := fun φ => by
  obtain ⟨D, k⟩ := exists_excess_eq (r.act (φ * x.frobPair)) (r.act φ)
  refine agree_of_zero k ((isClosed_eq D.continuous continuous_const).mem_of_mapClusterPt m (.of_forall fun a => ?_))
  rw [Set.mem_ofPred, share_eq (.of_ordinary a.ordinary), ← k]; exact excess_eq_zero₂.2 (h _ φ a.ordinary).le

theorem mem_of_inertia (r : 𝓢.Regular A) {C : Set G} (c : IsCompact C) (d : 0 < δ) (i : shift x g ∈ inertia A z) (l : g ∈ levi x.s)
    (h : ∀ y y' : CMPoint, y.Ordinary x.𝒟.emb x.s → y'.Ordinary x.𝒟.emb x.s → exc ((𝓢.cm y).x A) ((𝓢.cm y').x A) ≤ δ → ∃ g ∈ C, G.toGt g • y = y') :
    g ∈ C := by
  obtain ⟨a, near, free⟩ := ((m.frequently (i 1 δ d)).and_eventually
    ((eventually_free (c.image (continuous_const_mul g⁻¹))).filter_mono inf_le_left)).exists
  have f := Place.Fixes.of_ordinary a.ordinary
  specialize near _ f rfl
  rw [one_mul, 𝓢.act.one_apply, dist_comm] at near
  obtain ⟨k, m, e⟩ := h _ (G.toGt g • a.y) a.ordinary (a.ordinary.smul (mem_levi_iff_single.1 l)) (by rw [r.cm_smul f]; exact (excess_le_dist₂ ..).trans near)
  rwa [inv_mul_eq_one.1 (free _ ⟨k, m, rfl⟩ (by rw [map_mul, mul_smul, e, map_inv, inv_smul_smul]))]

end SteinbergRankThree.Gauss.Parabolic
