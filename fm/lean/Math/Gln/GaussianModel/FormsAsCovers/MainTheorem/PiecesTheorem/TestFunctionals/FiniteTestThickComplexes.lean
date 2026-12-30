import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AwayFromInfinity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.FiniteTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ThickAlongDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.NarrowEquations
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.FarTestNaturality

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Robustness Robustness.Ranks Fibres Grand.GradedComplexes
open Grand.Limit (Divisors IsConvex units majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Tests.Mods (Avoids)
open FormsAsCovers.Near.Copy (whole)
open Period.Local (euler)
variable {P R : Type} {d : ℕ} [Ring R] [BigLength R]

section
variable [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H : (convex P).Convex} (z Z : Deg H) {h : Deg H} {E : (Y.all.axes H).Mod R}

def kind : Kind (Y.all.deg H) := ⟨injective Y H, {(Y.all.cox H).form Z}, {(Y.all.cox H).form z}⟩

def IsAway (E : (Y.all.axes H).Mod R) : Prop := (Y.narrow H).IsThickComplex E ∧ Avoids ((Y.all.cox H).form z) E.obj

def SeesOnly (Ω : Set P) : Prop := ∀ (R : Type) [Ring R] [BigLength R], Infinity.True.Finite.IsSharp (Y.all.cox H) (whole P) Ω (IsAway (R := R) Y z)

variable {Y z Z}

theorem thin_polar (am : IsAmple (Y.all.rich H) h) (t : Tendsto (fun θ : ℝ => thin (injective Y H) h (θ • h) E) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ : ℝ => thin (injective Y H) h (θ • polar H) E) (𝓝[>] 0) (𝓝 0) := by
  refine (Far.Line.NarrowSectionsNearlyInvertibleOn.of_tendsto am ?_ (fun g n => ?_) t).tendsto_thin h _
  · rintro _ ⟨g, s, m, u, rfl⟩ _ ⟨g', s', m', u', rfl⟩
    exact ⟨g + g', _, Y.all.mul m m', u.mul u', Tests.Filtration.of_mul m m' rfl⟩
  obtain ⟨z, m, u⟩ := Y.exists_central (U := g.1) n
  exact ⟨_, ⟨g, _, m, u, rfl⟩, Tests.Filtration.of_mem ..⟩

theorem isAway_of (am : IsAmple (Y.all.rich H) h) (k : (kind Y z Z).Has h E) : IsAway Y z E := by
  refine ⟨fun j a => .of_forall fun t => ?_, have := k.unit _ rfl; (ObjectProperty.ι _).map_isIso (Shear.sec ((Y.all.cox H).form z).cen ((Y.all.cox H).form z).g E)⟩
  generalize a + _ = a
  obtain ⟨K, pos, da, dH⟩ := ((eventually_gt_atTop 0).and ((am.eventually a).and (am.eventually (polar H)))).exists
  have key {ε : ℝ} (p : 0 < ε) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s ∈ (Y.narrow H).sec δ, ∀ x ∈ Set.Icc 0 δ, ∀ b c, b = a - x • polar H → c = b + δ • polar H →
      isoError ((Language.Thick.coh j E).act b c s) ≤ ε := by
    have := cost_twist_constant_pos d (K + K)
    filter_upwards [((thin_polar am k.thick).const_mul (cost d (K + K))).eventually_le_const (show _ < ε by simpa), Ioc_mem_nhdsGT one_pos] with δ l o
    rintro _ ⟨s, m, rfl⟩ x i _ _ rfl rfl
    grw [isoError_le_lossAt, cost_lossAt_le_const_mul_loss (K := K + K) am.nef (da.add ((smul_smul x K h ▸ dH.smul i.1).of_le am.nef (mul_le_of_le_one_left pos.le (i.2.trans o.2))).neg).congr,
      loss_le_thin (U := injective Y H) ⟨_, _, m.1, m.2, rfl⟩ (Tests.Filtration.of_mem ..), l]
  refine ⟨fun ε p => ?_, fun ε p => ?_⟩ <;> filter_upwards [key p, self_mem_nhdsWithin] with δ k (p : 0 < δ) s m
  · linarith [(isoError_eq _).ge.trans (k s m 0 ⟨le_rfl, p.le⟩ a (a + δ • (Y.all.axes H).h) (by simp) rfl), rank_le_tgt ((Language.Thick.coh j E).act a (a + δ • (Y.all.axes H).h) s)]
  · linarith [(isoError_eq _).ge.trans (k s m δ ⟨p.le, le_rfl⟩ (a - δ • (Y.all.axes H).h) a rfl (sub_add_cancel ..).symm),
      rank_le_src ((Language.Thick.coh j E).act (a - δ • (Y.all.axes H).h) a s)]

end

def HasNarrowDenominators [Divisors P] (X : Summit.Model P d) (z : P → ℝ) (Ω : Set P) : Prop :=
  ∀ F ∈ (convex P).Div, (∀ p ∈ Ω, F p = 0) → ∀ δ > (0 : ℝ), ∃ k : ℕ, X.Effective (δ • majorant - (F - k • z)⁺)

theorem fading [Graph.Meets d P] {X : Summit.Model P (d + 1)} {u : P → ℝ} {Ω : Set P} (vol : X.vol = Tests.volume) (big : X.IsBig majorant) (unit : u ∈ units P)
    (sub : ∀ p, u p ≤ 0 → p ∈ Ω) : HasNarrowDenominators X (u ⊔ 0) Ω := fun F div zero δ p => by
  obtain ⟨B, b, a⟩ := Tests.mem_span_cone.1 div
  replace big := big.smul (show 0 < δ / (d + 1 + 1) by positivity)
  have n : _ ∈ (convex P).Convex := big.1
  obtain ⟨k, lt⟩ := ((Tests.tendsto_volume_sup unit (add_mem b n) (add_mem a n) fun p l => by simp [zero p (sub p l)]).eventually_lt_const big.3).exists
  rw [← vol, add_right_comm B _ (k • (u ⊔ 0)), ← sup_add, sub_lt_iff_lt_add'] at lt
  refine ⟨k, (Model.Effective.of_vol a (add_mem b (nsmul_mem ((convex P).sup_mem (unit_convex unit) (zero_mem _)) k) :) n lt).mono (le_of_eq ?_)⟩
  congr 1
  · match_scalars; field
  · congr 1; abel

open Infinity.True.Inverse in
theorem isLimit_of_gen [Divisors P] {v : P × ℝ → ℝ} (g : FormsAsCovers.Near.Line.Gen v) : Infinity.True.Inverse.IsLimit (convex P) majorant v := by
  have z (p : P) := (Grand.Limit.majorant_pos p).le
  induction g with
  | old c => exact .of_over z (.old c)
  | unit c => exact .of_over z ((Infinity.True.Inverse.Over.term (w := .id ℝ) c (zero_mem _)).congr (by simp))
  | add _ _ a b => exact a.add b
  | smul p _ a => exact (a.smul z p le_rfl).congr (by simp)
  | sup _ _ a b => exact a.sup b
  | limit v _ l a => exact .limit fun ε p => ⟨_, a ε p, l ε p⟩

open Infinity.True.Finite Infinity.True.Inverse FormsAsCovers.Near.Inverse FormsAsCovers.Tests in
theorem exists_divisor_le_add_majorant [Divisors P] {Y : Tests.Space P} (maj : majorant ∈ Y.Convex) {B F : P × ℝ → ℝ} (b : Infinity.True.Inverse.IsLimit Y majorant B)
    (a : Infinity.True.Inverse.IsLimit Y majorant (B + F)) {Ω : Set P} (ne : Ω.Nonempty) (zero : ∀ x, x.1 ∈ Ω → F x = 0) {ε : ℝ}
    (pos : 0 < ε) : ∃ E ∈ Y.Div, (∀ p ∈ Ω, E p = 0) ∧ ∀ x, F x ≤ E x.1 + ε * majorant x := by
  obtain ⟨⟨U, u, x⟩, V, v, y⟩ := And.intro (b (ε / 4) (by positivity)) (a (ε / 4) (by positivity))
  obtain ⟨U, u, low, top⟩ : ∃ U, Over Y (.id ℝ) U ∧ (∀ x, x.1 ∈ Ω → V x ≤ U x) ∧ ∀ x, F x ≤ V x - U x + ε * (majorant x.1 + |x.2|) := by
    have abs : Over Y (.id ℝ) fun x => majorant x.1 + |x.2| :=
      ((Over.term (w := .id ℝ) 1 maj).sup (.term (-1) maj)).congr (by simp [abs_eq_max_neg, max_add_add_left])
    refine ⟨_, u.add (abs.smul (half_pos pos).le 1), fun p m => ?_, fun p => ?_⟩ <;> have x := abs_le.1 (x p) <;> have y := abs_le.1 (y p) <;> dsimp at y ⊢ <;> rw [one_mul]
    exacts [by linarith [zero p m], by linarith]
  obtain ⟨s, terms, max⟩ := v.exists_finset
  have := Divisors.nonempty P
  have weight i (m : i ∈ s) : i.2 ∈ weights U := fun p => by
    obtain ⟨⟨t, a, b⟩, q, o⟩ := And.intro u.exists_finset ne
    refine ⟨i.1 q - ∑ j ∈ t, |j.1 q - j.1 p|, Set.forall_mem_range.2 fun υ => ?_⟩
    obtain ⟨j, n, l⟩ := b q υ
    linarith [(terms i m).2 q υ, low (q, υ) o, (a j n).2 p υ, Finset.single_le_sum (f := fun j : (P → ℝ) × ℝ => |j.1 q - j.1 p|) (by simp) n, le_abs_self (j.1 q - j.1 p)]
  refine ⟨∑ i ∈ s, (i.1 - slice U i.2) ⊔ 0, (sum_mem fun i m => Tests.Space.sup_div (sub_mem (Tests.Space.mem_div (terms i m).1)
    (Tests.Space.mem_div (u.slice_mem (weight i m)))) (zero_mem _)), fun p o => ?_, fun ⟨p, υ⟩ => (top _).trans (add_le_add ?_ le_rfl)⟩ <;> rw [Finset.sum_apply]
  · exact Finset.sum_eq_zero fun i m => max_eq_right (sub_nonpos.2 (le_ciInf fun υ => by linarith [(terms i m).2 p υ, low (p, υ) o]))
  obtain ⟨i, m, l⟩ := max p υ
  refine le_trans (le_max_of_le_left ?_) (Finset.single_le_sum (f := fun i : (P → ℝ) × ℝ => ((i.1 - slice U i.2) ⊔ 0) p) (fun _ _ => le_max_right ..) m)
  have : slice U i.2 p ≤ _ := ciInf_le (weight i m p) υ
  dsimp; linarith

theorem HasNarrowDenominators.line [Divisors P] {X : Summit.Model P d} {z Ω} (h : HasNarrowDenominators X z Ω) (ne : Ω.Nonempty) : HasNarrowDenominators X.line (z ∘ Prod.fst) (Prod.fst ⁻¹' Ω) := fun F div zero δ p => by
  obtain ⟨B, b, a⟩ := Tests.mem_span_cone.1 div
  obtain ⟨E, div, zero, le⟩ := exists_divisor_le_add_majorant (Y := convex P) (F := F) Divisors.majorant_mem (isLimit_of_gen b) (isLimit_of_gen a) ne zero (half_pos p)
  refine (h E div zero _ (half_pos p)).imp fun k e => (e.pull X.toLine).mono fun x => ?_
  have := le x; have := mul_pos p (Grand.Limit.majorant_pos x); have := mul_nonneg p.le (abs_nonneg x.2)
  have e : δ * majorant x = δ * majorant x.1 + δ * |x.2| := mul_add ..
  change δ / 2 * majorant x.1 - max (E x.1 - k • z x.1) 0 ≤ δ * majorant x - max (F x - k • z x.1) 0
  generalize k • z x.1 = t
  rw [le_sub_comm]; exact max_le (by linarith [le_max_left (E x.1 - t) 0]) (by linarith [le_max_right (E x.1 - t) 0])

open Infinity.True.Finite Tests.Filtration Tests.Mods Large in
open RamanujanBound.Descent (ext_cone) in
theorem HasNarrowDenominators.seesOnly [Divisors P] {X : Summit.Model P (d + 1)} {u : P → ℝ} {Ω : Set P} (h : HasNarrowDenominators X u Ω) (Y : X.Over) {H : (convex P).Convex} {z : Deg H} {c : ℝ}
    (pos : 0 < c) (big : c • majorant ≤ H.1) (le : u ≤ z.1) (pz : 0 ≤ z.1) (cz : z.1 ∈ (convex P).Convex) : SeesOnly Y z Ω := by
  have fades {F} (div : F ∈ (convex P).Div) (zero : ∀ p : Ω, F p = 0) {δ : ℝ} (p : 0 < δ) : ∃ k : ℕ, ∃ s ∈ Y.all.sec (δ • H.1), IsUnit s ∧
      ∀ V, V - F ∈ (convex P).Convex → ∀ x ∈ Y.all.sec V, x * s ∈ Y.all.sec (k • z.1 + V + δ • H.1 - F) := by
    have n := (convex P).Convex.smul_mem p.le H.2
    obtain ⟨k, eff⟩ := h F div (zero ⟨·, ·⟩) _ (mul_pos p pos)
    obtain ⟨s, unit, broad⟩ := eff.mono (w := δ • H.1 - (F - k • u)⁺) (by grw [mul_smul, big]) Y
    exact ⟨k, s, one_mul s ▸ broad.mem n (by simpa using posPart_nonneg _) (Y.all.one le_rfl), unit, fun V c _ => broad.mem
      (show _ ∈ (convex P).Convex by convert add_mem c (add_mem n (nsmul_mem cz k)) using 1; abel) (by grw [← le_posPart, le]; exact le_of_eq (by abel))⟩
  intro R _ _ a b x y div zero M q i j
  refine isZero_of_charts (Q := fun M => (Y.narrow H).IsThickComplex M ∧ Avoids ((Y.all.cox H).form z) M.obj ∧ Nil ((Y.all.cox H).form a) M.obj ∧ Nil ((Y.all.cox H).form b) M.obj)
    (fun y M ⟨t, v, i, j⟩ => ⟨(Y.narrow H).triClass.ext₃ (ext_res y M) t (t.tw _), (avoidsClass _).ext₃ (ext_cone _) v (v.twist _), nil_cone' i _, nil_cone' j _⟩)
    (fun l M ⟨t, v, i, j⟩ w => ?_) ⟨q.1, q.2, i, j⟩
  obtain ⟨n, i, j⟩ : ∃ n : ℕ, Kills ((Y.all.cox H).form (n • a)) (𝟙 M.obj) ∧ Kills ((Y.all.cox H).form (n • b)) (𝟙 M.obj) := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Tests.Cox.form_smul _ x, Tests.Cox.form_smul _ y]
    obtain ⟨⟨m, i⟩, n, j⟩ := And.intro (nil_iff.1 i) (nil_iff.1 j)
    exact ⟨m + n, i.of_dvd (pow_dvd_pow _ (by simp)), j.of_dvd (pow_dvd_pow _ (by simp))⟩
  refine isZero_of_thick t i j fun δ p => ?_
  obtain ⟨k, s, ms, unit, h⟩ := fades (F := (d + 1 + 1) • n • (a.1 ⊓ b.1)) (nsmul_mem (nsmul_mem div _) _)
    (fun p => smul_eq_zero_of_right (d + 1 + 1) (smul_eq_zero_of_right n (zero p))) p
  obtain ⟨m, u, u'⟩ := ((eventually_sub (F := Y.all) ((d + 1 + 1) • n • a)).and (eventually_sub (F := Y.all) ((d + 1 + 1) • n • b))).exists
  obtain ⟨ξ, mξ, e⟩ := exists_of (SetLike.pow_mem_graded m ((Y.all.axes H).mem l))
  have pk : 0 ≤ (k • z).1 := nsmul_nonneg pz k
  refine ⟨_, ⟨s, ⟨ms, unit⟩, rfl⟩, (Y.all.cox H).form (k • z) * (Y.all.axes H).form l ^ m,
    .mul (by rw [← Nat.cast_smul_eq_nsmul ℝ, (Y.all.cox H).form_smul pz]; exact v.pow k) (w.pow m), ?_⟩
  change ((Y.all.cox H).form (k • z)).x * (Y.all.axes H).x l ^ m * _ ∈ _
  rw [← e, show ((Y.all.cox H).form (k • z)).x = Y.all.of (k • z) 1 from ite_eq_left pk, ← of_mul (Y.all.one pk) mξ rfl,
    ← of_mul (g := k • z + _) (g' := δ • (convex P).polar H) (Y.all.mul (Y.all.one pk) mξ) ms rfl, one_mul]
  have cv {g : P → ℝ} (u : (m • (Y.all.axes H).h).1 - g ∈ (convex P).Convex) : k • z.1 + (m • (Y.all.axes H).h).1 + δ • H.1 - g ∈ (convex P).Convex := by
    convert add_mem u (add_mem (nsmul_mem cz k) ((convex P).Convex.smul_mem p.le H.2)) using 1; abel
  replace x : 0 ≤ (n • a).1 := nsmul_nonneg x n
  replace y : 0 ≤ (n • b).1 := nsmul_nonneg y n
  rw [nsmul_inf n] at h
  exact (Holds.of x (Ideal.subset_span (.inl rfl))).inf (.of y (Ideal.subset_span (.inr rfl))) x y (cv u) (cv u') _
    (h _ (by rw [nsmul_inf, sub_inf]; exact (convex P).sup_mem u u') ξ mξ)

end FormsAsCovers.Summit.Generic
