import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.InteriorTame
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.ThetaCriterionBits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SheetShortLattice

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open GaussianFoundations.Galois
open Middle (Legs)
open Diagonal (flatGroundFieldEmbedding)
open Robustness.Inner (Slight)
open scoped Grand.Volume NNReal
variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}

namespace Setting
variable (A : Setting E H c T k 𝓣 ε) (W : ∀ q, Window (A.g q) c.T) (j : Bool) {q : E.I × ℕ} {b b' : E.β}

local instance (γ q) : Module (A.scene.R q) ((A.input γ).V q) := inferInstanceAs (Module (A.Y' q).flat.Cᵐᵒᵖ (A.V γ q))

theorem acts_eq (q) : (A.input freeCoverPerm).acts q = reading sectionSites freeCoverPerm (A.S q).ρ := RingHom.ext fun s =>
  congrArg (fun s => siteEnd freeCoverPerm ((A.S q).ρ s)) <| show up _ (A.coeff.hom q.1 (QuaternionForms.move _ ((E.S q.1).ι (QuaternionForms.move _ (QuaternionForms.move _ s))))) = QuaternionForms.move _ (Diagonal.PartialClassEmbedding.groundFn _ s) by
    rw [← Diagonal.True.hom_move, A.coeff.eq, up_raise, ← Diagonal.True.hom_move]; simp only [Transport.move_trans]; rfl

theorem input_row (e : A.extra b = 0) (t q) : (A.input freeCoverPerm).row t b q = site freeCoverPerm (A.row t (A.level b) q) :=
  congrArg (fun π : A.Piece => site freeCoverPerm (E.clock.fst.row E.Q (π.lat (A.level b)) t q)) (A.shifted_eq _ _ e)

theorem input_sub (e : A.extra b = 0) (t q) : (A.input freeCoverPerm).Z j t b q = site freeCoverPerm (A.sub j t (A.level b) q) :=
  congrArg (site _) (by simp only [subAt, A.shifted_eq _ _ e])

theorem input_steps (e : A.extra b = 0) (e' : A.extra b' = 0) (t) : ∀ s ∈ X.self.secs ↑((A.level b' - A.level b) • (A.r q).Z),
    (A.input freeCoverPerm).row t b q ≤ ((A.input freeCoverPerm).row t b' q).comap ((A.input freeCoverPerm).acts q s) := by
  rintro _ ⟨s, m, (rfl : X.self.fn s = _)⟩
  rw [A.input_row e, A.input_row e', show (A.input freeCoverPerm).acts q (X.self.fn s) = _ from (RingHom.congr_fun (A.acts_eq q) _).trans (reading_fn_eq_siteEnd ..)]
  change A.row t (A.level b) q ≤ (A.row t (A.level b') q).comap ((A.S q).ρ ((A.Y' q).flat.fn (pullRing _ sectionSites s)))
  obtain e | ⟨z, l⟩ := A.whole.lat_cases (A.level b) t q
  · exact e.trans_le bot_le
  rw [row, row, A.whole.lat_eq z (A.le_level b) l, A.whole.lat_eq z (A.le_level b') l]
  exact (A.S q).free.maps (A.whole.cvx z (A.le_level b) q) (A.whole.cvx z (A.le_level b') q) (pull_mem _ _ (X.self.sec_le (le_of_eq (congrArg Subtype.val (by module))) m))

theorem rank_le (e : A.extra b = 0) (e' : A.extra b' = 0) (le : A.level b ≤ A.level b') : ((A.input freeCoverPerm).rank b' : ℝ) ≤ (A.level b' / A.level b) ^ d * (A.input freeCoverPerm).rank b := by
  have pos := c.mem.1.trans_le (A.le_level b)
  have one := (one_le_div pos).2 le
  have v := 𝔠.M.X.tower.v_pos
  have len (b) := (A.input freeCoverPerm).len_row (b := b) zero_le_one
  simp only [Rat.cast_one, one_pow, mul_one] at len
  rw [← mul_le_mul_iff_left₀ v, mul_assoc, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← len, ENNReal.ofReal_mul (by positivity), ← len]
  refine (Robustness.Bridge.ultralimit_mono (A.eventually_isLargeIndexLevel.mono fun q l => ?_)).trans_eq (Robustness.Bridge.ultralimit_const_mul ENNReal.ofReal_ne_top)
  have cv (b) := A.whole.cvx zero_le_one (A.le_level b) q
  have size {b} (e : A.extra b = 0) : Rk ((A.input freeCoverPerm).row 1 b q) ⊥ = _ := (congrArg (Rk · ⊥) (A.input_row e 1 q)).trans
    ((Rk_site _ _ ⊥).trans ((congrArg (Rk · ⊥) (A.whole.lat_eq zero_le_one (A.le_level b) l)).trans (((A.S q).free.len (cv b)).2 trivial)))
  refine (size e').trans_le (le_of_le_of_eq ?_ (congrArg _ (size e).symm))
  rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← X.vol_smul (cv b) (zero_le_one.trans one)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (vol_le X (b := (A.level b' / A.level b) • _) (cv b') ((((A.convex_hodge q).add (cvx (A.r q).ample)).smul (sub_nonneg.2 one)).congr
    (by simp only [whole]; match_scalars <;> field_simp <;> ring))) (div_pos c.m0 (vol_pos (A.g q).big (A.g q).ample)).le)

variable (X 𝔠 c k) in
theorem exists_lipschitz : ∃ Λ : ℝ≥0, ∀ {N far T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far} (A : Setting E H c T k 𝓣 ε) {b b'}, A.extra b = 0 → A.extra b' = 0 → A.level b ≤ A.level b' →
    ((A.input freeCoverPerm).rank b' : ℝ) ≤ (A.input freeCoverPerm).rank b + Λ * (A.level b' - A.level b) := by
  obtain ⟨T0, K0⟩ := And.intro c.mem.1 c.K0
  refine ⟨(c.thickness d k 𝔠.M.X.tower.v).toNNReal * ⟨d * (c.K / c.T) ^ (d - 1) / c.T, by positivity⟩, fun A b b' e e' le => (A.rank_le e e' le).trans ?_⟩
  have pos := T0.trans_le (A.le_level b)
  have one := (one_le_div pos).2 le
  have step : (A.level b' / A.level b) ^ d - 1 ≤ (A.level b' - A.level b) / c.T * d * (c.K / c.T) ^ (d - 1) := by
    have := le_of_abs_le (abs_pow_sub_pow_le (A.level b' / A.level b) 1 d)
    rw [one_pow, abs_one, abs_of_nonneg (sub_nonneg.2 one), abs_of_pos (one_pos.trans_le one), max_eq_left one, div_sub_one pos.ne'] at this
    have _ := sub_nonneg.2 le
    refine this.trans ?_
    gcongr; exacts [A.le_level b, (A.mem b').2, A.le_level b]
  have := mul_le_mul step (NNReal.coe_le_coe.2 ((A.input freeCoverPerm).small b)) (NNReal.coe_nonneg _) ((sub_nonneg.2 (one_le_pow₀ one)).trans step)
  change _ ≤ _ + (_ : ℝ≥0) * (d * (c.K / c.T) ^ (d - 1) / c.T) * _
  linear_combination this

abbrev spot (ξ o t a : ℝ) (b : E.β) (q : E.I × ℕ) : Deg H :=
  (t - A.x) • (A.r q).Q + (A.level b - A.y) • (A.r q).Z + a • ((A.r q).Q - (W q).e) + o • (t • (A.hodge q - (A.r q).Q) + ξ • (A.r q).Q)

variable {A W} {ϑ : ℕ → P → ℝ} {K' : ℕ} {w x ξ : ℝ}

namespace IsClose
variable (h : A.IsClose W ϑ K' w x ξ) (high : A.y ≤ A.level b)
include h high

theorem convex_spot {o t} (m : o ∈ Set.Icc 0 1) (l : A.x ≤ t) (a q) : Cvx (A.spot W ξ o t a b q) :=
  ((((A.r q).pos ((1 - o) * (t - A.x) + o * (ξ - A.x)) (A.level b - A.y) 0 rfl (add_nonneg (mul_nonneg (sub_nonneg.2 m.2) (sub_nonneg.2 l))
    (mul_nonneg m.1 (sub_nonneg.2 h.offset.2)))).1.add (h.convex_smul_sub a q)).add ((A.convex_hodge q).smul (mul_nonneg m.1 (h.offset.1.trans l)))).congr

variable {t : ℚ} (lo : A.x ≤ t) (l : A.IsLargeIndexLevel q)
include lo l

theorem lat_mem (a : ℝ) : A.whole.lat (A.level b) (a • ϑ (E.clock.term q.1) + ((t : ℝ) • A.hodge q).1) q ∈
    Set.Icc ((A.S q).upper.row (A.spot W ξ 0 t a b q)) ((A.S q).upper.row (A.spot W ξ 1 t a b q)) := by
  obtain ⟨_, _⟩ := h.offset
  have cv := (A.convex_hodge q).smul (h.offset.1.trans lo)
  have x {o} (m : o ∈ Set.Icc 0 1) := (W q).cvx (h.convex_spot high m lo a q)
  have y {o} (m : o ∈ Set.Icc 0 1) := cvx (ample_of (A.g q).ample c.quarter (x m) X.self)
  have z := cvx (A.ample_row (q := q) (A.le_level b) ((h.convex_smul_sub a q).add cv))
  have eq : A.whole.lat _ _ q = (A.S q).Γ (a • ((A.r q).Q - (W q).e) + (t : ℝ) • A.hodge q + (A.level b • (A.r q).Z + (A.r q).w)) :=
    A.whole.lattice_eq_of_convex ((h.convex_smul_sub a q).add cv) (A.le_level b) l
  rw [Submodule.coe_add, Submodule.coe_smul, h.theta] at eq
  rw [(A.S q).upper_eq (x (by simp)), (A.S q).upper_eq (x (by simp)), eq]
  exact ⟨((A.S q).free.grows (y (by simp)) z (A.le_of_add_smul_hodge_eq l t 0 (by rw [A.polarisation_eq_neg_row]; module))).1, ((A.S q).free.grows z (y (by simp)) (A.le_of_add_smul_hodge_eq l 0 ξ (by rw [A.polarisation_eq_neg_row]; module))).1⟩

theorem sub_le_lower : A.sub j t (A.level b) q ≤ ((A.S q).lower j).row (A.spot W ξ 1 t 0 b q) := by
  refine le_inf ((A.sub_le j t b q).trans (by simpa only [zero_smul ℝ (ϑ _), zero_add] using! (h.lat_mem high lo l 0).2))
    (iSup_le fun i => iSup_le fun _ => le_iInf₂ fun s broad => ?_)
  obtain ⟨⟨⟨s0, _⟩, _, _⟩, _, _, _⟩ := And.intro (And.intro (A.shift_mem j i) h.offset) (And.intro (A.mem b).2 (And.intro A.one c.mem.2))
  have low := A.low_le j i ⟨A.le_level b, (A.mem b).2⟩ q
  have am := A.ample_row (q := q) (A.le_level b) ((A.r q).cQ.smul s0)
  rw [Rat.cast_sub]
  generalize ((A.piece j i).s : ℝ) = y at *
  have cv : Cvx ((c.K + 1) • (A.g q).p - (A.g q).h - (A.r q).row y (A.level b)) :=
    (((A.g q).near.2.add ((A.g q).le.smul c.K0)).add ((A.r q).pos (c.K - y) (c.K - A.level b) (c.K - 1) rfl).1).congr (by rw [(A.r q).eq]; module)
  have top := ample_of (a := (c.K + 1) • (A.g q).p - (A.g q).h) am one_pos cv.congr (A.Y' q).flat
  refine gen_le ((((A.S q).side j).shows.closed top).comap _) fun r m v e => ?_
  change ((A.S q).ρ _ * (A.S q).ρ ((A.Y' q).flat.fn _)) v ∈ (A.S q).Ker _ _
  rw [← (A.S q).ρ.map_mul, ← (A.Y' q).flat.fn.map_mul]
  refine ((A.S q).side j).shows.maps am top ?_ (low e)
  obtain e | k := broad_mul' (broad.mono (A.le_of_add_smul_hodge_eq (D := (c.K + 1) • (A.g q).p - A.spot W ξ 1 t 0 b q)
    (D' := (c.K + 1) • (A.g q).p - (A.g q).h - (A.r q).row y (A.level b) - (t - y) • A.hodge q) l y ξ (by rw [A.polarisation_eq_neg_row]; module))) (pull_mem _ (TestsBoundedBy.even.trans third) m)
  exacts [by rw [e, mul_zero]; exact zero_mem _, mem_of_broad k cv (sub_add_cancel ..)]

end IsClose

variable (X K) in
set_option maxHeartbeats 1600000 in
theorem exists_shows : ∃ Λ : ℝ≥0, ∀ {N far k c T 𝓣 ε H} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} {W j ϑ K' w x ξ b} {δ : ℝ≥0} {a t : ℚ} {α D : E.I × ℕ → Deg H},
    A.IsClose W ϑ K' w x ξ → Inner.IsInner K δ a E.T.𝒰 (A.covers W j A.still) → K ≤ K' → (δ : ℝ) ∈ Set.Icc c.η 32⁻¹ → x ≤ a / 8 → A.extra b = 0 →
    (t - A.x ∈ Set.Icc (32⁻¹ : ℝ) (K - 1) ∧ (t : ℝ) ∈ Set.Icc (2 * c.T) (K - 1)) → A.level b - A.y ∈ Set.Icc (32⁻¹ : ℝ) (K - 1) → (∀ᶠ q in E.T.𝒰, Cvx (D q + α q)) →
    Slight E.T.𝒰 (A.covers W j A.still) (fun q => |(D q + α q).1 - ((A.spot W ξ 0 t a b q).1 + (a / 8 : ℝ) • (W q).e.1)| - (a / 8 - x) • (W q).e.1) →
    (A.input freeCoverPerm).Shows j a t b (Λ * δ) (fun q => (A.top α q).row (D q)) fun q => (A.top α q ⊓ A.bot W j a α q).row (D q) := by
  refine (exists_exhibits X K).imp fun Λ key _ _ _ c _ _ _ H E A W j ϑ K' w x ξ b δ a t α D h inner long mδ narrow extra ⟨mt, mt'⟩ mb cv near => ?_
  obtain ⟨⟨⟨⟨_, small⟩, _, _⟩, ⟨_, _⟩, _, _⟩, ⟨⟨_, _⟩, x0, _⟩, ⟨a0, _⟩, ⟨_, _⟩, _⟩ := And.intro (And.intro (And.intro mδ mt) (And.intro mt' mb))
    (And.intro (And.intro h.offset h.mem) (And.intro (And.intro inner.nonneg inner.le) (And.intro (And.intro h.range ((Nat.cast_le (α := ℝ)).2 long)) c.mem.1)))
  have high : A.y ≤ A.level b := by linarith
  let C := A.covers W j A.still
  let B := A.spot W ξ 0 t a b
  have win (q) : (C q).InNefDegreeRange 32⁻¹ (K - 1) (B q) := ⟨(((A.r q).pos (t - A.x - 32⁻¹) (A.level b - A.y - 32⁻¹) 0 rfl).1.add (h.convex_smul_sub a q)).congr (b := B q - (32⁻¹ : ℝ) • (W q).q)
    (by rw [h.sum]; module), ((((A.g q).le.smul (x := K - 1) (by linarith)).add ((A.r q).pos (K - 1 - t + A.x) (K - 1 - A.level b + A.y) (K - 1) rfl).1).add (h.convex_smul_sub (-a) q)).congr
      (b := (K - 1 : ℝ) • (A.g q).p - B q) (by rw [(A.r q).eq]; module)⟩
  have late (t' a' : ℝ) {u v} (e : t' + a' = t + a) (m : t' ∈ Set.Icc A.x K') (lo : u ≤ a - a') (hi : a - a' + x ≤ v) : Inner.Within E.T.𝒰 C B u v (A.spot W ξ 1 t' a' b) := by
    obtain rfl := eq_sub_of_add_eq e
    refine ⟨.of_forall (h.convex_spot high (by simp) m.1 a'), h.slight_of j (-(t + a - a')) (-ξ) (a - a' - u) (fun q => ?_) (by linarith) (by nlinarith [m.1]) (by nlinarith),
      h.slight_of j (t + a - a') ξ (v - (a - a')) (fun q => ?_) (by linarith) (by nlinarith [m.2]) (by nlinarith)⟩
    · change (B q + u • (W q).e - A.spot W ξ 1 _ a' b q).1 = _; exact congrArg _ (by module)
    · change (A.spot W ξ 1 _ a' b q - (B q + v • (W q).e)).1 = _; exact congrArg _ (by module)
  replace key := key inner small ⟨x0.le, narrow⟩ win cv near (late t a rfl ⟨by linarith, by linarith⟩ (by simp) (by simp))
    (late (t + a) 0 (add_zero _) ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
  have lo : A.x ≤ t := by linarith
  have lo' : A.x ≤ (t + a : ℚ) := by push_cast; linarith
  have good : Level.Good c (t + a : ℚ) (A.level b) := ⟨A.half, A.one, by constructor <;> push_cast <;> linarith, by linarith [(A.mem b).1], (A.mem b).2⟩
  have range (q) := (((win q).shift a0).mono (w' := 0) (k' := c.K)).cvx
  refine (A.input freeCoverPerm).shows_of (ϑ := ϑ) ⟨h.units.1, h.units.2⟩ (Rat.cast_nonneg.1 a0) inner.pos
    (U := fun q => (site freeCoverPerm (A.whole.lat (A.level b) ((a : ℝ) • ϑ (E.clock.term q.1) + ((t : ℝ) • A.hodge q).1) q) :)) (Z := fun q => (site freeCoverPerm (A.sub j (t + a) (A.level b) q) :))
    (fun q => congrArg (fun π : A.Piece => site freeCoverPerm (π.lat (A.level b) _ q)) (A.shifted_eq _ _ extra)) (A.input_sub j extra _) ((key.and (A.eventually_isLargeIndexLevel.and cv)).mono fun q ⟨key, l, cv⟩ => ?_)
  have ker := A.ker_near good j l
  rw [show (A.r q).row (t + a : ℚ) (A.level b) = B q + (a : ℝ) • (W q).e - (A.g q).h by rw [A.polarisation_eq_neg_row]; push_cast; module, ← (A.S q).lower_eq j ((W q).cvx (range q).1) (range q).2] at ker
  have Γ (D) : (C q).Γ.row D = site _ ((A.S q).upper.row D) := congrArg (site _ <| (A.S q).upper.row ·) (add_zero D)
  have R (D) : (C q).Rel.row D = site _ (((A.S q).lower j).row D) := congrArg (site _ <| ((A.S q).lower j).row ·) (add_zero D)
  exact key (A.top_eq W j A.still (add_zero _) cv) (A.bot_eq W j A.still (add_zero _)) ((Γ _).trans_le ((site _).monotone (h.lat_mem high lo l a).1))
    (((site _).monotone (h.lat_mem high lo l a).2).trans (Γ _).ge) (((site _).monotone (Rat.cast_add (α := ℝ) t a ▸ h.sub_le_lower j high lo' l)).trans (R _).ge)
    (((congrArg (Rk · _) (R _)).trans (Rk_site ..)).trans_le (ker.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal mδ.1) 2)))

end Setting
end FormsAsCovers.Summit.Robustness.Covers
