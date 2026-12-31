import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.LocalBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.BandOrder

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space Fibres Filter Topology NumberField
open Real (exp)
open RamanujanBound.Statement (IsCuspForm HasSatake)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors units IsConvex)
open FormsAsCovers.Graph (Pair IsGauss step base)
open FormsAsCovers.Near.Copy (whole)
open GaussianFoundations.Ideles (Place DegOne pnorm)
open FormsAsCovers.Summit.Cover (Early)

variable {P : Type}

theorem isTest_points {T : Sheaves P} {Q a χ} {z : (P → ℝ) → ℝ} (q : T.IsThick Q) (t : T.IsTest Q a χ) :
    ∀ l, (∀ υ ∈ l, 0 < z υ ∧ T.Dom (z υ) (υ ⊔ 0)) → T.IsTest Q (T.price 1 ^ l.length * (l.map z).prod * a) (T.op (points l) χ)
  | [], _ => by simpa [points]
  | υ :: l, h => by
    obtain ⟨⟨p, dom⟩, rest⟩ := List.forall_mem_cons.1 h
    have := q.isTest_smul (isTest_points q t l rest) le_rfl (inv_mul_cancel₀ p.ne' ▸ dom.smul (abs_of_pos (inv_pos.2 p)).le) (z υ)
    rw [smul_inv_smul₀ p.ne', abs_of_pos p, ← op_mul] at this
    exact (congrArg (T.IsTest Q · _) (by simp; ring)).mp this

variable [Divisors P] {n N : ℕ} (d : ℕ) [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)] {pr : P → Pair n}
  {bad : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Place (Fld n) → Fin (frank n) → ℂ} {ψ ψ' ρ : ℝ → ℝ} {η : ℝ} {V₀ V U H₀ : P → ℝ}
  {Y : GaussianFoundations.Flow} {Fr : DegOne (Fld n) → Y} (G : Summit.Cover.Graphs (n := base n) Fr fun p => (pr p).det) (R : NestedBandPair (n := base n) (fun p => (pr p).det) bad)
  {K : FactorListData P n} {ζ : Exact.Class P}

variable (pr V U H₀ ζ) in
def IsFaint (l : List (P → ℝ)) (A δ : ℝ) (τ : ∀ H : (convex P).Convex, (Deg H → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ᶠ T in theories P d, A • T.H - H₀ ∈ T.Nef → ∀ x ∈ Set.Ioc (0 : ℝ) 1, T.Dom x (fastPencil pr) → ∀ y > 0, T.Dom y U → ∀ z : _ → ℝ, (∀ υ ∈ l, 0 < z υ ∧ T.Dom (z υ) (υ ⊔ 0)) →
    ∀ ⦃H χ M⦄, T.Div = Deg H → T.IsTest (fun _ => True) 1 χ → (∀ Z, HasParts T Z χ) → T.LiesOn V M →
      |τ H (lifted (hilbertTest H d ζ U) (hilbertOf H χ M))| ≤ δ * (x * y * (l.map z).prod * T.mass M)

variable {d} in
theorem IsFaint.combine {l A δ δ' ε τ τ'} (h : IsFaint d pr V U H₀ ζ l A δ τ) (k : IsFaint d pr V U H₀ ζ l A δ' τ') (a b : ℝ) (le : |a| * δ + |b| * δ' = ε) :
    IsFaint d pr V U H₀ ζ l A ε (a • τ + b • τ') := by
  filter_upwards [h, k] with T h k nef x p dx y q dy z dz H χ M div test parts on
  simp only [Pi.add_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  grw [abs_add_le, abs_mul, abs_mul, h nef x p dx y q dy z dz div test parts on, k nef x p dx y q dy z dz div test parts on, ← le]; exact le_of_eq (by ring)

variable {d} in
theorem IsFaint.more {l A δ τ H₁} (h : IsFaint d pr V U H₀ ζ l A δ τ) (c : IsConvex H₁) : IsFaint d pr V U (H₀ + H₁) ζ l A δ τ := by
  filter_upwards [h, eventually_theories_of_rich (eventually_nef (Y := whole P) c)] with T h c nef
  exact h (by convert add_mem nef c using 1; abel)

variable (pr V₀ V) in
structure IsTrimmed (η ℓ L : ℝ) : Prop extends IsInner pr V₀ V where
  concave : IsConvex (-V)
  before (𝔭 : Place (Fld n)) (j : ℕ) : |j * step 𝔭 - L| ≤ 2 * η → IsBefore pr {𝔭} (L - ℓ) V

variable {a : ℂ} {ξ : ℝ → Exact.Class P} {υ : P → ℝ} {f : Global.Lattices n N → ℝ} (plan : K.IsTrue N φ pr ρ) (single : K.factors = [⟨pr, a, ξ, υ⟩]) (cusp : IsCuspForm φ)
  (good : ∀ 𝔭 ∉ bad, ↑N ∉ 𝔭.asIdeal ∧ HasSatake 𝔭 φ (α 𝔭) ∧ ∀ i, ‖α 𝔭 i‖ = 1) (pos : ∀ v, Y.pos (Fr v) = Real.log (pnorm v.1))
  (re : Close.Spreads Fr (fun v => (∑ i, α v i).re) 0) (im : Close.Spreads Fr (fun v => (∑ i, α v i).im) 0) (bell : IsBell η ψ) (bell' : IsBell η ψ')
  (cut : IsBell (2 * η) ρ) (small : η ≤ 1 / 30)
  (narrow : R.η ≤ η) (near : IsStrip pr bad ψ 0 V₀) (far : ∀ s, IsStrip pr bad ψ' (-s) (K.V s) ∧ R.V s ≤ K.V s ⊔ 0) (w : IsCentral f) (dU : U ∈ (whole P).Div) (pU : 0 ≤ U)
  (first : Extends pr U ζ f 0)
include plan single cusp good pos re im bell bell' cut small narrow near far w dU pU first

theorem faint_blend {θ ℓ} (early : Early (1 - ℓ) θ) (two : 2 ≤ ℓ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ H₀, IsConvex H₀ ∧ ∀ A ≥ 1, ∀ δ > 0, ∀ᶠ L in atTop, Avoids bad (2 * η) L → ∀ ⦃V u⦄,
    IsTrimmed pr V₀ V η ℓ L → u ∈ units P → (∀ p, Graph.IsFinite (pr p).det → G.order p (Y.shift (Y.real L) θ) = u p) →
      IsFaint d pr V U H₀ ζ K.lines A (δ * exp L) (K.test d L (blend (R.V L) (R.W L) (exp L • ε • u))) ∧
        (u = 0 → IsFaint d pr V U H₀ ζ K.lines A (2 * (δ * exp L)) (K.test d L (R.V L))) := by
  obtain ⟨e, price⟩ := price_exists_degreeNormBound_eq_pow (Cox.const d 0)
  filter_upwards [first_moment d G R plan.family early two plan.rank plan.tame cusp good pos re im w a bell bell' cut small narrow] with ε ⟨H₀, c, bound⟩
  refine ⟨H₀, c, fun A one δ p => ?_⟩
  filter_upwards [bound A one (δ / ((2 * 1) ^ e) ^ K.lines.length) (by positivity), eventually_gt_atTop 1] with L bound long avoids V u trim unit order
  have second := (plan.each ⟨pr, a, ξ, υ⟩ (by simp [single])).2 L
  obtain ⟨s, _, period, all⟩ := exists_window n (r := η + η) (L := L) (by linarith)
  have ok 𝔭 (m : 𝔭 ∈ s) := (good 𝔭 fun k => (avoids 𝔭 k _).not_ge (abs_sub_comm L _ ▸ two_mul η ▸ period 𝔭 m)).1
  have meet {D} (div nonneg) (le : D ≤ R.V L) := trim.posPart.meet (D := D) le_sup_right near bell (by linarith) plan.family (far L).1 bell' (by linarith) long div nonneg one_pos
    (fun p q => (one_mul (K.V L p)).symm ▸ (le_max_iff.1 (le.trans (far L).2 p)).resolve_right q.not_ge) all
  have top := blend_le (u := exp L • ε • u) (R.le L).1 ((R.le L).1.trans (R.le L).2)
  obtain ⟨_, part, full⟩ := ((meet (blend_div (R.div L).1 (R.div L).2 ((units P).smul_mem (exp L) ((units P).smul_mem ε unit)) (R.le L).1 (R.le L).2)
    (blend_nonneg (R.le L).1 ((R.le L).1.trans (R.le L).2)) top).and (meet (R.div L).1 (R.le L).1 le_rfl)).exists
  have lift := IsSquare.isBoundedOver (d := d) ⟨plan.family, plan.family, fun _ => rfl⟩ plan.rank first w.isShort ok dU pU le_sup_left
  refine (and_iff_left_of_imp fun (k : IsFaint ..) z => ?_).2 ?_
  · rw [z, smul_zero, smul_zero, blend_zero (R.le L).1 (R.le L).2] at k part
    filter_upwards [k, lift, test_half plan ok full (far L).2 part] with T k lift half nef x p dx y q dy z dz H χ M div test parts on
    have := k nef x p dx y q dy z dz div test parts on
    rw [lifted_eq div] at this ⊢
    refine (congrArg abs (half div (lift div ⟨test.1, fun _ _ => ⟨_, test.mono (by simp)⟩⟩) (on.mono fun _ _ => le_max_left ..))).trans_le ?_
    rw [abs_mul, abs_two, mul_assoc 2]; exact mul_le_mul_of_nonneg_left this zero_le_two
  filter_upwards [bound avoids near trim.1 trim.concave trim.before (far L).1 (far L).2 unit order dU pU first second, lift, eventually_true,
    test_eq_class (d := d) plan ok part (top.trans (far L).2) (second.exists_sum (isNode_special plan.family (Classical.arbitrary _))).1 fun 𝔭 m => by
      rw [FactorListData.forms, single]
      exact computes plan.rank second (isSpecial plan.family (Nat.le_of_succ_le plan.rank) (ok 𝔭 m)) ((plan.cutoff.cutoffAt L).isShort (tame_smul plan.tame a))]
    with T bound lift true eq nef x px dx y q dy z dz H χ M div test parts on
  generalize blend (R.V L) (R.W L) (exp L • ε • u) = D at *
  have inner := (agrees_hilbertTest (H := H) d ζ U).isLimit div true.const_eq test.1
  have outer := (agrees_hilbertTest (H := H) d (ξ L) D).isLimit div true.const_eq inner.1
  have := (isTest_points (thick_liesOn V) ⟨outer.1.mono (by simp), by have := px.1; positivity, fun on =>
    have k := (bound nef x px dx y q dy test parts inner on).choose_spec; (congrArg abs (outer.eq k.2)).trans_le k.1⟩ _ dz).le on
  rw [lifted_eq div]
  refine (congrArg abs ((eq div (lift div ⟨test.1, fun _ _ => ⟨_, test.mono (by simp)⟩⟩) (on.mono fun _ _ => le_max_left ..)).trans (congrFun (after_op div ..) M))).trans_le
    (this.trans_eq ?_)
  rw [price T true.const_eq]; field_simp

include G in
theorem faint_plain {ℓ} (two : 2 ≤ ℓ) : ∃ H₀, IsConvex H₀ ∧ ∀ A ≥ 1, ∀ δ > 0, ∀ᶠ L in atTop, Avoids bad (2 * η) L → ∀ ⦃V⦄, IsTrimmed pr V₀ V η ℓ L →
    IsFaint d pr V U H₀ ζ K.lines A δ (R.plain (K.test d) L) := by
  obtain ⟨_, H₀, c, h⟩ := (faint_blend d G R plan single cusp good pos re im bell bell' cut small narrow near far w dU pU first (θ := 0) ⟨continuous_zero, zero_mem _, fun _ => rfl⟩ two).exists
  refine ⟨H₀, c, fun A one δ p => (h A one _ (half_pos p)).mono fun L h avoids V trim => ?_⟩
  replace h := (h avoids trim (zero_mem _) (by simp)).2 rfl
  simpa only [zero_smul, add_zero, NestedBandPair.plain] using h.combine (ε := δ) h (exp (-L)) 0 (by simp [Real.exp_neg]; field_simp)

theorem faint_signed {θ} {u : ℤ → P → ℝ} (early : Early (-1) θ) (unit : ∀ j : ℤ, u j ∈ units P ∧ ∀ p, Graph.IsFinite (pr p).det → G.order p (Y.shift (Y.real j) θ) = u j p) (y : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ H₀, IsConvex H₀ ∧ ∀ A ≥ 1, ∀ δ > 0, ∀ᶠ j : ℕ in atTop, Avoids bad (2 * η) (y + j) → ∀ ⦃V⦄, IsTrimmed pr V₀ V η (2 + |y|) (y + j) →
      IsFaint d pr V U H₀ ζ K.lines A δ (R.signed y u (K.test d) ε j) := by
  have two : 2 ≤ 2 + |y| := by simp
  obtain ⟨H₁, c₁, plain⟩ := faint_plain d G R plan single cusp good pos re im bell bell' cut small narrow near far w dU pU first two
  have k := early.shift (-y)
  filter_upwards [self_mem_nhdsWithin, faint_blend d G R plan single cusp good pos re im bell bell' cut small narrow near far w dU pU first
    ⟨k.1, k.2, fun l => k.3 (l.trans (by linarith [le_abs_self y]))⟩ two] with ε (q : 0 < ε) ⟨H₀, c, h⟩
  have late := tendsto_atTop_add_const_left _ y (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨_, Divisors.add_mem c c₁, fun A one δ p => ?_⟩
  filter_upwards [late.eventually (h A one (δ * ε / 4) (by positivity)), late.eventually (plain A one (δ * ε / 2) (by positivity))] with j h plain avoids V trim
  convert ((h avoids trim (unit j).1 fun p f => (congrArg _ (by ext; exact congrArg θ (by rw [mul_assoc, ← mul_inv_rev, ← Y.real_add, neg_add_cancel_left]; rfl))).trans ((unit j).2 p f)).1.more c₁).combine (ε := δ)
    (add_comm H₁ H₀ ▸ (plain avoids trim).more c) (ε⁻¹ * (2 * exp (-(y + j)))) (-ε⁻¹)
    (by rw [abs_neg, abs_of_pos (inv_pos.2 q), abs_of_pos (by positivity), Real.exp_neg]; field_simp; ring) using 1
  simp only [NestedBandPair.signed, NestedBandPair.part, Pi.smul_apply]; module

end FormsAsCovers.Summit.Near
