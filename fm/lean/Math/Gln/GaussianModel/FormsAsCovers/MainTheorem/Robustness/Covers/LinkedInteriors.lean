import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.InteriorBetweenRows

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open scoped ENNReal
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k : ℕ} {distant : Bool} {E : Middle.Scene 𝔠 X N distant} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}

local notation "𝐉" => Function.Embedding.trans TestsBoundedBy.even third

section
variable {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (G : QuaternionForms.Gauge Λ) (θ : Module.End Λ V) {Γ Γ₀ R Z Z' : Submodule Λ V}

theorem total_le (R' Ker) (low : Γ₀ ≤ Γ) (inside : R ≤ Γ) (dies : Ker ≤ Γ) : G Γ (R' ⊓ Γ ⊔ Γ ⊓ Z.comap θ) ≤ G (Γ.map θ) (Γ₀.map θ ⊔ Z) + (G Γ₀ (R ⊔ Ker) + (G R R' + G Ker (Z.comap θ))) := by
  refine (G.triangle _ (Γ₀ ⊔ Γ ⊓ Z.comap θ) _).trans (add_le_add ?_ ?_)
  · rw [G.map_left, ← G.self_inf Γ (.comap θ _)]
    refine G.anti_right fun v ⟨m, k⟩ => ?_
    obtain ⟨_, ⟨u, i, rfl⟩, z, j, e⟩ := Submodule.mem_sup.1 k
    exact Submodule.mem_sup.2 ⟨u, i, v - u, ⟨sub_mem m (low i), by simpa [← e] using j⟩, add_sub_cancel ..⟩
  grw [G.sup_le_add, G.eq_zero (le_sup_right (b := Γ ⊓ Z.comap θ)), add_zero, G.triangle Γ₀ (R ⊔ Ker), G.sup_sup]
  exact add_le_add le_rfl (add_le_add ((G.anti_right (le_inf inf_le_right (inf_le_left.trans inside))).trans (G.self_inf ..).le) ((G.anti_right (inf_le_inf_right _ dies)).trans (G.self_inf ..).le))

theorem single_le (R' Ker Ker') : G (R ⊓ Γ ⊓ (Γ ⊓ Z.comap θ)) (Γ ⊓ Z'.comap θ) ≤ G (Γ.map θ ⊓ R.map θ) R' + G (Γ.map θ ⊓ Z) Ker + G (R' ⊓ Ker) Ker' + G (Γ.map θ ⊓ Ker') Z' := by
  refine (G.anti_right (inf_le_inf_right _ (inf_le_left.trans inf_le_right))).trans ((G.self_inf (R ⊓ Γ ⊓ _) _).trans_le ((G.map_left ..).ge.trans ?_))
  refine (G.mono_left (show _ ≤ Γ.map θ ⊓ (Γ.map θ ⊓ R.map θ ⊓ (Γ.map θ ⊓ Z)) from ?_)).trans ((G.triangle ..).trans (add_le_add ((G.inf_inf ..).trans ?_) le_rfl))
  · rintro _ ⟨v, ⟨⟨r, m⟩, -, z⟩, rfl⟩; exact ⟨⟨v, m, rfl⟩, ⟨⟨v, m, rfl⟩, v, r, rfl⟩, ⟨v, m, rfl⟩, z⟩
  rw [G.self, zero_add]; exact (G.triangle ..).trans (add_le_add (G.inf_inf ..) le_rfl)

end

theorem isLinked_of_true {m ϑ a} {y δ : ℝ} (D : Middle.Input E T m) (h : E.HasUnits ϑ) {F : Set (Middle.Ratio 𝔠)} (a0 : 0 ≤ a) (le : N * y ≤ δ)
    (key : ∀ t ∈ 𝓣, ∀ j (i : E.window), ∀ᶠ q in E.T.𝒰, letI Z j := D.row t i q ⊓ (D.Z j (t + a) i q).comap (onValues E.S E.R D.V q (E.f (𝔠.M.x (a • 𝔠.γ (E.clock.term q.1)))))
      E.T.ℓ q (D.row t i q) (D.Rel t i q ⊔ Z j) ≤ .ofReal y ∧ E.T.ℓ q (D.Rel t i q ⊓ Z j) (Z !j) ≤ .ofReal y)
    (letters : ∀ p ∈ F, ∀ (i : E.window) (den num : ℕ → X.self.Fn), UltraPower.mk late den = UltraPower.map late E.f p.den → UltraPower.mk late num = UltraPower.map late E.f p.num →
      ∀ᶠ q in E.T.𝒰, letI act (z : ℕ → X.self.Fn) := onValues E.S E.R D.V q (z (E.clock.term q.1))
      E.T.ℓ q (D.row p.tgt i q ⊓ (D.row (p.src - p.e) i q ⊓ (D.Rel p.src i q).comap (act den)).map (act num)) (D.Rel p.tgt i q) ≤ .ofReal y) : D.IsLinked a F 𝓣 δ := by
  have sum {f : E.window → ℝ≥0∞} (h : ∀ b, f b ≤ .ofReal y) : ∑ b, f b ≤ .ofReal δ := (Finset.sum_le_card_nsmul _ _ _ fun b _ => h b).trans (by
    grw [← le, ENNReal.ofReal_mul N.cast_nonneg, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, E.card]; simp)
  let z : Robustness.Bridge.Terms E.f := ⟨(fun i => E.f (𝔠.M.x (a • 𝔠.γ i)), 𝔠.Θ a), (UltraPower.map_mk ..).symm.trans (congrArg (UltraPower.map late E.f)
    (congrArg (UltraPower.mk late) (funext fun i => congrArg (fun y : Unit → ℚ => 𝔠.M.x (y () • 𝔠.γ i)) (Blur.True.approx_rat (fun _ => a) i).symm)))⟩
  have edge (j b t) := (D.is_lim b t fun _ => le_rfl).inf_comap (S' := (D.lattices b).shadow (t + a)) (g := fun q => onValues E.S E.R D.V q (Terms.seq E.f z (E.clock.term q.1)))
    (φ := (D.ambient b).act (Terms.lim E.f z))
    ⟨bot_unique (ultralimit_le (h.le.mono fun q l => ((E.T.ℓ q).eq_zero (Submodule.map_le_iff_le_comap.2 fun ξ i => (D.lattices b).mono (D' := ((t + a : ℚ) : ℝ) • E.Q (E.clock.idx q.1))
      (by rw [Rat.cast_add, add_comm (t : ℝ), add_smul]; exact add_le_add (smul_le_smul_of_nonneg_left l (Rat.cast_nonneg.2 a0)) le_rfl) q ((D.lattices b).maps (h.mem _ a) ξ i))).le)),
      fun ξ _ => congr($((D.lattices b).ambient_act E.free.holds z) _).trans ((D.lattices b).action.hom_far _ ξ)⟩ (D.is_lim b (t + a) (D.le _ b · |>.1 j))
  refine ⟨fun j t m => sum fun b => ?_, fun j t m => sum fun b => ?_, fun p m => sum fun b => ?_⟩
  · exact ((D.is_lim b t fun _ => le_rfl).len ((D.is_lim b t (D.le t b · |>.2)).sup (edge j b t))).trans_le (ultralimit_le ((key t m j b).mono fun _ => And.left))
  · exact (((D.is_lim b t (D.le t b · |>.2)).inf_comap (g := fun _ => .id) (φ := .id) ⟨bot_unique (ultralimit_le (by simp)), E.T.cls_surjective.forall.2 fun _ _ => rfl⟩
      (edge j b t)).len (edge _ b t)).trans_le (ultralimit_le ((key t m j b).mono fun _ => And.right))
  obtain ⟨⟨den, x, e₁⟩, num, y, e₂⟩ := And.intro (E.free.holds.exists_good p.mem.1) (E.free.holds.exists_good p.mem.2)
  have maps {a s t z} (good : z ∈ (Robustness.Bridge.Terms.good E.Z E.Q E.f).sec a) (e : a + s = t) : ((D.lattices b).shadow s).Maps ((D.lattices b).shadow t)
      (fun q => onValues E.S E.R D.V q (Terms.seq E.f z (E.clock.term q.1))) ((D.ambient b).act (Terms.lim E.f z)) :=
    ⟨e ▸ good.2 (D.lattices b) s, fun ξ _ => congr($((D.lattices b).ambient_act E.free.holds z) _).trans ((D.lattices b).action.hom_far _ ξ)⟩
  have image := ((D.is_lim b (p.src - p.e) fun _ => le_rfl).inf_comap (maps x (add_sub_cancel ..)) (D.is_lim b _ (D.le _ b · |>.2))).map (maps (t := p.tgt) y (by ring))
  rw [e₁, e₂] at image
  exact (image.len (D.is_lim b _ (D.le _ b · |>.2))).trans_le ((ultralimit_mono (.of_forall fun q => ((E.T.ℓ q).triangle _ (D.row p.tgt b q ⊓ _) _).trans
    (add_le_add ((E.T.ℓ q).inf_self ..).le le_rfl))).trans (ultralimit_add₂.trans_le ((add_le_add image.near.le
      (ultralimit_le (letters p m b (Terms.seq E.f den) (Terms.seq E.f num) (by rw [Terms.mk_seq, e₁]) (by rw [Terms.mk_seq, e₂])))).trans (zero_add _).le)))

def Numbers.defect (c : Numbers) (d : ℕ) (θ ε : ℝ) : ℝ := c.m * (3 * c.K) ^ d * (3 + d / c.T) * θ + ε

namespace Setting
variable (A : Setting E H c T k 𝓣 ε) {W : ∀ q, Window (A.g q) c.T} {ϑ : ℕ → P → ℝ} {K : ℕ} {w w' x ξ θ δ δ' Λ : ℝ} {a t t' : ℚ} {f : ℕ → X.F} {q : E.I × ℕ}

structure Keeps (θ : ℝ) (t t' : ℚ) (f : ℕ → X.F) : Prop where
  src : t ∈ 𝓣
  tgt : t' ∈ 𝓣
  ratio : ∀ᶠ q in E.T.𝒰, ∃ e σ s, IsRatio (Y := X.self) (A.g q).u θ ((t' - t : ℝ) • (A.r q).Q) e (X.self.embed (f (E.clock.term q.1))) σ s
  respects : ∀ᶠ q in E.T.𝒰, ∀ b ∈ Set.Icc (2 * c.T - A.y) (c.K - A.y),
    Respects (A.g q).p (A.R q) (2 * θ) ε ((t - A.x) • (A.r q).Q + b • (A.r q).Z) ((t' - A.x) • (A.r q).Q + b • (A.r q).Z) (ev^[7] (f (E.clock.term q.1)))

theorem ratio_one (z : 0 ≤ θ) (l : t ≤ t') (q) : IsRatio (Y := X.self) (A.g q).u θ ((t' - t : ℝ) • (A.r q).Q) 0 (X.self.embed 1) 1 1 :=
  ⟨Cvx.zero, show Cvx _ from ((A.g q).cu.smul z).congr, X.self.all.one le_rfl, X.self.all.one ((A.r q).pos (t' - t) 0 0 (by module) (sub_nonneg.2 (Rat.cast_le.2 l))).2, by simpa, by simpa⟩

theorem row_add (t b : ℝ) (q) : (A.r q).row t b + (A.g q).h = (t - A.x) • (A.r q).Q + (b - A.y) • (A.r q).Z := by rw [A.polarisation_eq_neg_row]; module

abbrev act (q) (s : X.self.Fn) := onFn 𝐉 (A.S q).ρ s

variable {A} in
theorem Piece.maps (π : A.Piece) {D s} (m : s ∈ X.self.secs D) {D₁ D₂} (l : D + D₁ ≤ D₂) (b q) : π.lat b D₁ q ≤ (π.lat b D₂ q).comap (A.act q s) :=
  iSup_le fun h v i => Submodule.mem_iSup_of_mem h (gen_mono l (onFn_mem_gen_of_mem_sections m v i))

theorem low_mono {b b'} (z : (0 : ℝ) ≤ t) (x : c.T ≤ b) (y : b ≤ b') (l : A.IsLargeIndexLevel q) : (A.S q).Γ ((A.r q).row t b) ≤ A.row t b' q :=
  ((A.S q).free.grows (cvx (A.ample_row x ((A.r q).cQ.smul z))) (A.whole.cvx (Rat.cast_nonneg.1 z) (x.trans y) q)
    (add_le_add (smul_le_smul_of_nonneg_left (A.le_hodge l) z) (add_le_add (smul_le_smul_of_nonneg_right y (A.r q).nonneg.2.1) le_rfl))).1.trans (A.row_eq (Rat.cast_nonneg.1 z) (x.trans y) l).ge

theorem rel_le (m : t ∈ 𝓣) (b) (l : A.IsLargeIndexLevel q) : A.rel t (A.level b) q ≤ A.row t (A.level b) q := let ⟨x, _, y, _⟩ := A.good m b q.1
  (ite_eq_left m).trans_le (((A.S q).links.le _).trans (A.low_mono (by linarith [x.fibre.1, c.mem.1]) (by linarith [x.base.1, c.mem.1]) y l))

theorem graph (m : t ∈ 𝓣) (j b q) : letI D := (A.r q).row t (A.level b)
    Rk ((A.S q).Γ D) (A.rel t (A.level b) q ⊔ (A.S q).Ker j D) ≤ .ofReal ε + 7 * .ofReal c.η ∧ Rk (A.rel t (A.level b) q ⊓ (A.S q).Ker j D) ((A.S q).Ker (!j) D) ≤ .ofReal ε + 7 * .ofReal c.η := by
  obtain ⟨x, y, l⟩ := A.good m b q.1
  rw [rel, ite_eq_left m]
  generalize A.level b + (A.exists_offset q.1).choose = s at x l
  refine (A.S q).linked (A.r q) j x y l (ε := ε) (Z := ((A.S q).Ker · _)) ?_ fun j => ⟨(A.S q).image_le _ j y, le_rfl⟩
  rw [A.row_add]; exact (A.alike q).graph _ ⟨t, m, rfl⟩ _ ⟨sub_le_sub_right x.base.1 _, sub_le_sub_right x.base.2 _⟩ j

namespace IsClose
variable {A} (h : A.IsClose W ϑ K w x ξ)
include h

theorem vol_le : ∀ᶠ q in E.T.𝒰, X.vol (c.K • A.hodge q + (c.K • (A.r q).Z + (A.r q).w)).1 ≤ (3 * c.K) ^ d * X.vol (A.g q).u := by
  obtain ⟨⟨_, _⟩, K0, one⟩ := And.intro h.mem (And.intro c.K0 A.one)
  refine (h.slight_of true c.K 0 c.K (fun _ => rfl) K0 (by nlinarith) (by nlinarith [h.offset.1.trans h.offset.2]) c.K (by linarith)).mono fun q k => ?_
  rw [← X.vol_smul (A.g q).cu (by positivity)]
  replace k : X.Effective (c.K • (W q).q.1 - (c.K • (A.hodge q - (A.r q).Q) + (0 : ℝ) • (A.r q).Q - c.K • (W q).e).1) := k.mono (sub_le_sub_left (le_posPart _) _)
  exact Effective.vol_le ((k.add (.of_convex (((W q).e_le.smul K0).add ((A.r q).pos 0 0 (3 * c.K - 1) rfl).1))).mono (le_of_eq (by rw [h.sum, (A.r q).eq]; push_cast; module)))
    (cvx (A.ample_row (c.mem.2.trans one) ((A.convex_hodge q).smul K0))) ((A.g q).cu.smul (by positivity))

theorem letter (keeps : A.Keeps θ t t' f) (mem : θ ∈ Set.Ioc 0 c.T) (ε0 : 0 ≤ ε) (top : a ≤ c.K) (b) : ∀ᶠ q in E.T.𝒰, ∀ s, ‖s‖ ≤ θ →
    Rk (A.row a (A.level b) q ⊓ ((A.rel t (A.level b) q).map (A.act q (X.self.embed (f (E.clock.term q.1)))) ⊔ (A.act q s).range)) (A.rel t' (A.level b) q) ≤ .ofReal (c.defect d θ ε) := by
  filter_upwards [A.eventually_isLargeIndexLevel, h.vol_le, keeps.ratio, keeps.respects] with q l vol ⟨e, _, _, r⟩ respects s small
  have cv := cvx (A.ample_row (q := q) (c.mem.2.trans A.one) ((A.convex_hodge q).smul c.K0))
  have big {t : ℚ} (top : t ≤ c.K) : A.row t (A.level b) q ≤ (A.S q).Γ (c.K • A.hodge q + (c.K • (A.r q).Z + (A.r q).w)) := (A.whole.lat_cases ..).elim (·.trans_le bot_le) fun ⟨z, _⟩ =>
    (A.row_eq z (A.le_level b) l).trans_le ((A.S q).free.grows (A.whole.cvx z (A.le_level b) q) cv (add_le_add (smul_le_smul_of_nonneg_right top (E.free.holds.nonneg _))
      (add_le_add (smul_le_smul_of_nonneg_right (A.mem b).2 (A.r q).nonneg.2.1) le_rfl))).1
  have inside := (A.rel_le keeps.tgt b l).trans (big (A.rows _ keeps.tgt).2)
  obtain ⟨⟨_, _, ⟨_, _⟩, i, j⟩, -⟩ := A.good keeps.src b q.1
  simp only [rel, ite_eq_left keeps.src, ite_eq_left keeps.tgt] at inside ⊢
  generalize A.level b + (A.exists_offset q.1).choose = y at *
  have := c.mem.1
  rw [show (t' - t : ℝ) • (A.r q).Q = (A.r q).row t' y - (A.r q).row t y by module] at r
  have follows : Follows (A.g q) (A.R q) θ ε ((A.r q).row t y) ((A.r q).row t' y) (QuaternionForms.move 𝐉 (f (E.clock.term q.1))) := by
    rw [← Transport.move_trans, move_third]
    exact ⟨by rw [A.row_add, A.row_add]; exact respects _ ⟨sub_le_sub_right i _, sub_le_sub_right j _⟩, e, _, _, ratio_even (Y := X.self) (ratio_even (ratio_even (ratio_even r)))⟩
  have key := (A.S q).defect ((A.r q).pos (t - c.T) (y - c.T) (1 - c.T) (by rw [(A.r q).eq]; module)).1 cv inside mem ε0 follows ((norm_hom (pullFn (A.Y' q).flat 𝐉) _).trans_le small)
    ((Covers.vol_le X (b := (3 * c.K) • (A.g q).u) ((A.r q).pos t y 1 (by module)).1 ((A.r q).pos (3 * c.K - t) (3 * c.K - y) (3 * c.K - 1) (by rw [(A.r q).eq]; module)).1).trans
      (X.vol_smul (A.g q).cu (by linarith)).le) vol
  rw [Diagonal.True.hom_move, ← groundFn_embed] at key
  exact (Rk.mono_left (inf_le_inf_right _ (big top))).trans key

variable (flat : ∀ j, Fine.IsPlateau E.T.𝒰 (A.cover W j) K Λ δ' w' 0 a x) (le : w' ≤ w) (a0 : 0 ≤ a) (δ0 : 0 ≤ δ') (ε0 : 0 ≤ ε) (mem : θ ∈ Set.Ioc 0 c.T)
  (one : 1 ≤ A.stretch) (stretch : (A.stretch - 1 : ℝ) * K ≤ ξ) (theta : ∀ i, X.self.embed (f i) = E.f (𝔠.M.x (a • 𝔠.γ i)))
include flat le a0 δ0 ε0 mem one stretch theta

set_option maxHeartbeats 1600000 in
theorem linked (lo : w + A.x ≤ t) (hi : (t + a : ℝ) ≤ K - 1) (unit : A.Keeps θ t (A.stretch * t) 1) (turn : A.Keeps θ (A.stretch * t) (A.stretch * (t + a)) f) (j) (b : E.window) : ∀ᶠ q in E.T.𝒰,
    letI Γ := A.row t (A.level b) q; letI R := A.rel (A.stretch * t) (A.level b) q ⊓ Γ; letI y := ENNReal.ofReal (2 * δ' + c.defect d θ ε + ε + 11 * c.η)
    letI Z j := Γ ⊓ (A.sub j (t + a) (A.level b) q).comap (A.act q (E.f (𝔠.M.x (a • 𝔠.γ (E.clock.term q.1))))); Rk Γ (R ⊔ Z j) ≤ y ∧ Rk (R ⊓ Z j) (Z !j) ≤ y := by
  obtain ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _, _⟩ := And.intro (And.intro (And.intro h.offset.1 c.m0) (And.intro h.low h.range)) (And.intro (And.intro c.η0 c.K0) (And.intro c.mem.1 mem.1))
  rify at a0 one
  have t0 : (0 : ℝ) ≤ t := by linarith
  have far : ((A.stretch * (t + a) : ℚ) : ℝ) ∈ Set.Icc (t + a : ℝ) (t + a + ξ) := by push_cast; constructor <;> nlinarith
  filter_upwards [A.eventually_isLargeIndexLevel, h.units.le, eventually_all.2 fun j => h.plateau b (flat j) a0 le lo hi far (A.rows _ turn.tgt).2, h.letter (a := t) unit mem ε0 (by linarith) b,
    h.letter (a := t + a) turn mem ε0 (by push_cast; linarith) b] with q l below flat first second
  replace first := first 0 (by simpa using mem.1.le); replace second := second 0 (by simpa using mem.1.le)
  simp only [act, Pi.one_apply, map_one, map_zero, LinearMap.range_zero, sup_bot_eq, theta] at first second
  rw [Module.End.one_eq_id, Submodule.map_id, inf_eq_right.2 (A.rel_le unit.src b l)] at first
  have maps (π : A.Piece) {t t' : ℚ} (e : a + t = t') := π.maps (D₂ := (t' : ℝ) • E.Q (E.clock.idx q.1)) (D₁ := (t : ℝ) • E.Q (E.clock.idx q.1)) (h.units.mem (E.clock.term q.1) a)
    (by rw [← e, Rat.cast_add, add_smul]; exact add_le_add (smul_le_smul_of_nonneg_left below a0) le_rfl) (A.level b) q
  have top : (A.row t (A.level b) q).map _ ≤ A.turned ϑ a t b q := Submodule.map_le_iff_le_comap.2 (A.whole.maps (h.units.mem (E.clock.term q.1) a) le_rfl _ q)
  have near (j) := A.ker_near (t := t + a) (h.good b (by push_cast; linarith) (by push_cast; linarith)) j l
  rw [Rat.cast_add] at near
  have : 0 ≤ c.defect d θ ε := by unfold Numbers.defect; positivity
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_ofNat]
  have low := A.low_mono t0 (A.le_level b) le_rfl l
  refine ⟨(total_le Rk _ _ _ low (A.rel_le unit.src b l) ((((A.S q).side j).shows.le (A.ample_row (A.le_level b) ((A.r q).cQ.smul t0))).trans low)).trans
    ((add_le_add (b := .ofReal δ' + (0 + 2 * .ofReal c.η)) ((Rk.triangle ..).trans (add_le_add ((Rk.mono_left top).trans (flat j).1) ((Rk.sup_sup ..).trans (add_le_add (Rk.eq_zero ?_).le (near j)))))
      (add_le_add (A.graph unit.src j b q).1 (add_le_add first ((Rk.anti_right ?_).trans (A.ker_near (h.good b lo (by linarith)) j l))))).trans (le_iff_exists_add.2 ⟨.ofReal δ', by ring⟩)),
    (single_le Rk _ _ _ _).trans ((add_le_add (add_le_add (add_le_add ((Rk.mono_left (inf_le_inf_right _ (Submodule.map_le_iff_le_comap.2 (maps A.whole (add_comm ..))))).trans second)
      ((Rk.mono (inf_le_inf top le_sup_left) ?_).trans (flat j).2)) (A.graph turn.tgt j b q).2)
      ((Rk.triangle ..).trans (add_le_add ((Rk.mono_left (inf_le_inf top le_sup_right)).trans (flat !j).2) (near !j)))).trans (le_iff_exists_add.2 ⟨2 * .ofReal c.η, by ring⟩))⟩
  · refine fun v m => ⟨_, (A.whole.lattice_eq_of_convex ((A.r q).cQ.smul t0) (A.le_level b) l).le (A.whole.maps (h.units.mem (E.clock.term q.1) (-a)) (le_of_eq (by push_cast; module)) _ q m), ?_⟩
    rw [← Module.End.mul_apply, act, act, ← map_mul, ← map_mul, ← AddChar.map_add_eq_mul, neg_smul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, map_one]; rfl
  · exact iSup_le fun i => (maps (A.piece j i) (t' := t + a - (A.piece j i).s) (by ring)).trans (Submodule.comap_mono (le_iSup_of_le i le_rfl))
  exact (A.S q).ker_mono j (A.ample_row (A.le_level b) ((A.r q).cQ.smul (add_nonneg t0 a0))) ((A.r q).pos _ 0 0 (by module) (sub_nonneg.2 far.1))

set_option maxHeartbeats 800000 in
theorem isLinked (γ) {F : Set (Middle.Ratio 𝔠)} {𝓢 : Finset ℚ} (small : N * (2 * δ' + c.defect d θ ε + ε + 11 * c.η) ≤ δ)
    (rows : ∀ t ∈ 𝓢, w + A.x ≤ t ∧ (t + a : ℝ) ≤ K - 1 ∧ A.Keeps θ t (A.stretch * t) 1 ∧ A.Keeps θ (A.stretch * t) (A.stretch * (t + a)) f)
    (letters : ∀ p ∈ F, ∃ f : ℕ → X.F, ‖UltraPower.map late E.f p.num - .mk late (X.self.embed <| f ·) * UltraPower.map late E.f p.den‖ < θ ∧
      A.Keeps θ (A.stretch * p.src) (A.stretch * p.tgt) f) : (A.input γ).IsLinked a F 𝓢 δ := by
  have eq (q s) : onValues E.S (fun q => (A.Y' q).flat.Cᵐᵒᵖ) (A.V γ) q s = siteEnd γ (A.act q s) := by rw [A.onValues_eq]; rfl
  refine isLinked_of_true (ϑ := ϑ) (A.input γ) ⟨h.units.1, h.units.2⟩ a0 small (fun t m j (b : E.window) => ?_) fun p m (b : E.window) den num e₁ e₂ => ?_ <;>
    simp only [Middle.Input.row, A.input_Γ, A.input_Z, A.input_Rel]
  · obtain ⟨lo, hi, unit, turn⟩ := rows t m
    refine (h.linked flat le a0 δ0 ε0 mem one stretch theta lo hi unit turn j b).mono fun q key => ?_
    generalize ENNReal.ofReal (2 * δ' + _ + _ + _) = y at key ⊢
    suffices ∀ f, f = siteEnd γ (A.act q (E.f (𝔠.M.x (a • 𝔠.γ (E.clock.term q.1))))) → letI Γ := A.row t (A.level b) q; letI R := site γ (A.rel (A.stretch * t) (A.level b) q ⊓ Γ)
      letI Z j := site γ Γ ⊓ (site γ (A.sub j (t + a) (A.level b) q)).comap f; Rk (site γ Γ) (R ⊔ Z j) ≤ y ∧ Rk (R ⊓ Z j) (Z !j) ≤ y from this _ (eq ..)
    rintro _ rfl
    rw [← Rk_site γ, ← Rk_site γ (_ ⊓ _), OrderIso.map_sup] at key; exact key
  obtain ⟨f, near, keeps⟩ := letters p m
  rw [← show _ = UltraPower.map late E.f p.den from e₁, ← show _ = UltraPower.map late E.f p.num from e₂, ← map_mul, ← map_sub] at near
  have top : p.tgt ≤ c.K := by have := (A.rows _ keeps.tgt).2; rify at one; push_cast at this; by_contra! k; nlinarith [c.K0]
  filter_upwards [h.letter keeps mem ε0 top b.1, (runs E).term.eventually ((UltraPower.tendsto_rank late _).eventually_le_const near)] with q key near
  let Γ (t) := A.row t (A.level b.1) q
  let R (t) := site γ (A.rel (A.stretch * t) (A.level b) q ⊓ Γ t)
  suffices ∀ f g, f = siteEnd γ (A.act q (den (E.clock.term q.1))) → g = siteEnd γ (A.act q (num (E.clock.term q.1))) →
    Rk (site γ (Γ p.tgt) ⊓ (site γ (Γ (p.src - p.e)) ⊓ (R p.src).comap f).map g) (R p.tgt) ≤ .ofReal (c.defect d θ ε) from
      (this _ _ (eq ..) (eq ..)).trans (ENNReal.ofReal_le_ofReal (by linarith only [δ0, ε0, c.η0]))
  rintro _ _ rfl rfl
  refine (Rk_site γ (Γ p.tgt ⊓ (Γ (p.src - p.e) ⊓ (A.rel (A.stretch * p.src) (A.level b.1) q ⊓ Γ p.src).comap (A.act q (den (E.clock.term q.1)))).map (A.act q (num (E.clock.term q.1)))) _).trans_le
    ((Rk.anti_right (le_inf inf_le_right (inf_le_left.trans inf_le_left))).trans ((Rk.self_inf ..).trans_le ((Rk.mono_left (inf_le_inf_left _ ?_)).trans (key _ near))))
  rintro _ ⟨v, ⟨-, m, -⟩, rfl⟩
  refine Submodule.mem_sup.2 ⟨_, ⟨_, m, rfl⟩, _, ⟨v, rfl⟩, ?_⟩
  simp only [act]; rw [Pi.sub_apply, Pi.mul_apply, map_sub, map_mul]; exact add_sub_cancel ..

end IsClose
end Setting
end FormsAsCovers.Summit.Robustness.Covers
