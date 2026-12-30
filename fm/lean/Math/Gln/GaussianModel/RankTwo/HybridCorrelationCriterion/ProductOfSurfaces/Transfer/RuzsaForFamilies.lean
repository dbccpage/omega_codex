import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FunctionFieldMorphism
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Transfer.PetridisInequality
import Gln.GaussianModel.MaassForms.Classes.Invariance.VolumeLowerBound

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Roofs Filter Topology
open scoped Classical

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Tensor (Ω' n)] {ι ι' κ : Type} [Fintype ι] [Fintype ι']

structure Transfer (𝓕 : Varieties Ω ι) (𝓖 : Varieties Ω' ι') (l : κ → ι) (r : κ → ι') where
  emb (n) : PartialFieldEmb (𝓕.term n).field (Ω' n)
  term (n) : Morphism (𝓕.term n) (𝓖.term n) l r (emb n)
  filter_eq : 𝓖.𝒰 = 𝓕.𝒰
  unit_eq : 𝓖.unit = 𝓕.unit

namespace Transfer
variable {𝓕 : Varieties Ω ι} {𝓖 : Varieties Ω' ι'} {l : κ → ι} {r : κ → ι'} (e : Transfer 𝓕 𝓖 l r) {A P Q R X Y : ∀ n, Sys (Ω n)} {C : ∀ n, Sys (Ω' n)} {Λ : ℝ}

def sys (X : ∀ n, Sys (Ω n)) (n) : Sys (Ω' n) := (X n).map (e.emb n).toPPoint

abbrev cls (X : ∀ n, Sys (Ω n)) : 𝓖.Cl := 𝓖.cls (e.sys X)

def scale (k : I → ℕ) : Transfer (𝓕.scale k) (𝓖.scale k) l r := ⟨e.emb, e.term, e.filter_eq, by ext; simp [e.unit_eq]⟩

@[simp] theorem sys_one : e.sys 1 = 1 := funext fun _ => Sys.map_one _

include e

theorem eventually {p : I → Prop} (h : ∀ᶠ n in 𝓕.𝒰, p n) : ∀ᶠ n in 𝓖.𝒰, p n := e.filter_eq ▸ h

theorem left : l.Injective := (nonempty_of_neBot 𝓕.𝒰.toFilter).elim fun n => (e.term n).left

theorem right : r.Injective := (nonempty_of_neBot 𝓕.𝒰.toFilter).elim fun n => (e.term n).right

theorem slow_eq : 𝓖.slow = 𝓕.slow := by simp only [Varieties.slow, e.filter_eq]

theorem «over» (x : 𝓕.Over X) : 𝓖.Over (e.sys X) := e.eventually (x.mono fun n x => x.map _ (𝓕.term n).le (fun _ => (e.term n).const) fun _ => (e.term n).field)

theorem sys_mul (x : 𝓕.Over X) (y : 𝓕.Over Y) : ∀ᶠ n in 𝓖.𝒰, e.sys (X * Y) n = (e.sys X * e.sys Y) n :=
  e.eventually ((x.and y).mono fun n h => Sys.map_mul _ (𝓕.term n).le h.1 h.2)

theorem sys_bundle (x : 𝓕.Over X) (k) : ∀ᶠ n in 𝓖.𝒰, e.sys (bundle k X) n = bundle k (e.sys X) n := e.eventually (x.mono fun n h => Sys.map_pow _ (𝓕.term n).le h _)

theorem tilt (x : 𝓕.Over X) (p : 0 ≤ Λ) : (∀ a, 𝓖.tilt (e.sys X) (r a) Λ = 𝓕.tilt X (l a) Λ) ∧ ∀ i, (∀ a, r a ≠ i) → 𝓖.tilt (e.sys X) i Λ = 0 := by
  have eq (i) : 𝓖.tilt (e.sys X) i Λ =
      𝓕.lim fun n => tiltHt (Λ * 𝓕.unit n) (((𝓖.term n).height i).emb (e.emb n ((X n).source ⊓ (X n).kernel))) / (X n).rank / 𝓕.unit n := by
    rw [Varieties.tilt, Varieties.lim, e.filter_eq, e.unit_eq]
    refine 𝓕.lim_congr (x.mono fun n x => ?_)
    have s := (𝓕.term n).le x.source
    rw [(e.emb n).map_inf s x.kernel, Sys.rank, ← (e.emb n).exc_apply_apply s x.kernel]
    rw [PHom.map_inf _ ((e.term n).field s) ((e.term n).field x.kernel)]
    exact congrArg (· / _) (Height.tilt_sys _ ((e.term n).field s) ((e.term n).field x.kernel) _)
  have f := x.mono fun n x => (𝓕.term n).field.inf ((𝓕.term n).le x.source) x.kernel
  refine ⟨fun a => (eq _).trans (𝓕.lim_congr (f.mono fun n f => ?_)), fun i o => (eq i).trans ((𝓕.lim_congr (f.mono fun n f => ?_)).trans (𝓕.lim_const 0))⟩
  · rw [(e.term n).tilt a f (𝓕.mul_unit_nonneg_for_price p n), Height.tilt]
  · simp only [(e.term n).other o f (𝓕.mul_unit_nonneg_for_price p n), zero_div]

theorem deg (x : 𝓕.Over X) (a) : 𝓖.deg (e.sys X) (r a) = 𝓕.deg X (l a) := iSup_congr fun Λ => (e.tilt x Λ.cast_nonneg).1 a

theorem other (x : 𝓕.Over X) {i} (o : ∀ a, r a ≠ i) : 𝓖.deg (e.sys X) i = 0 := (iSup_congr fun Λ : ℕ => (e.tilt x Λ.cast_nonneg).2 i o).trans ciSup_const

theorem rational (x : 𝓕.Rational X) : 𝓖.Rational (e.sys X) := by
  refine ⟨e.over x.over, fun i => ?_⟩
  have h (Λ : ℕ) := e.tilt x.over Λ.cast_nonneg
  obtain ⟨a, rfl⟩ | o := exists_or_forall_not fun a => r a = i
  · simpa only [(h _).1] using x.bdd (l a)
  · simp [(h _).2 i o]

theorem cls_eq_zero (x : 𝓕.Over X) (h : ∀ a, 𝓕.deg X (l a) = 0) : e.cls X = 0 := Varieties.cls_eq_zero fun i => by
  obtain ⟨a, rfl⟩ | o := exists_or_forall_not fun a => r a = i
  exacts [(e.deg x a).trans (h a), e.other x o]

theorem incl (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓖.Incl (e.sys X) (e.sys Y) := fun ε p =>
  e.eventually (by filter_upwards [h ε p, x, y] with n h using Invariance.incl_map h _ (𝓕.term n).le fun _ => (e.term n).const)

variable [∀ n, Complete (Ω' n)]

theorem cls_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : e.cls (X * Y) = e.cls X + e.cls Y :=
  (cls_congr (e.sys_mul x.over y.over)).trans (Varieties.cls_mul (e.rational x) (e.rational y))

theorem cls_pow (x : 𝓕.Rational X) (m : ℕ) : e.cls (X ^ m) = (m : ℝ) • e.cls X := by
  induction m with
  | zero => simp [cls]
  | succ m h => simp [pow_succ, e.cls_mul (x.pow m) x, h, add_smul]

theorem cls_le (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Rational Y) : e.cls X ≤ e.cls Y := (e.incl h x y.over).cls_le (e.over x) (e.rational y)

theorem up_cls (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, (e.scale k).cls (bundle k X) = 𝓖.up k (e.cls X) :=
  e.slow_eq ▸ (lifts (e.rational x)).mono fun k h => (cls_congr (𝓕 := 𝓖.scale k) (e.sys_bundle x.over k)).trans h.cls

variable [∀ n, Complete (Ω n)]

def hull (C : ∀ n, Sys (Ω' n)) (X : 𝓕.Pad → ∀ n, Sys (Ω n)) (Λ : ℝ) (x : 𝓕.Pad × 𝓖.Pad × I) : ℝ :=
  (e.sys (X x.1) x.2.2 * (x.2.1.sys x.2.2 * C x.2.2)).hull (𝓖.const x.2.2) (Λ * x.2.1.κ x.2.2) / x.2.1.κ x.2.2

omit [∀ n, Complete (Ω n)] in
theorem tendsto_hull {X : 𝓕.Pad → _} {v} (c : 𝓖.Over C) (x : ∀ T, 𝓕.Over (X T)) (p : 0 ≤ Λ) (h : Tendsto (fun T => 𝓖.hullOver .univ (e.sys (X T) * C) Λ) (𝓕.late .univ) (𝓝 v)) :
    Tendsto (e.hull C X Λ) ((𝓕.late .univ).curry ((𝓖.late .univ).curry 𝓕.𝒰)) (𝓝 v) := tendsto_nhds.2 fun s o m => (h.eventually (o.eventually_mem m)).mono fun T m => by
  have := (tendsto_curry_hullOver .univ ((e.over (x T)).mul c) (.of_forall fun _ => p) tendsto_const_nhds).eventually (o.eventually_mem m)
  simp only [Pad.unit_univ, e.filter_eq, Pi.mul_apply, mul_left_comm _ (e.sys _ _)] at this
  exact this

theorem tendsto_small {v} (c : 𝓖.Over C) (x : 𝓕.Over X) (h : ∀ Λ, 0 ≤ Λ → 𝓖.hull (e.sys X * C) Λ = min v Λ) (p : 0 ≤ v) (le : v ≤ Λ) :
    Tendsto (e.hull C (·.sys * X) Λ) ((𝓕.late .univ).curry ((𝓖.late .univ).curry 𝓕.𝒰)) (𝓝 v) := by
  have o := (e.over x).mul c
  have := tendsto_hullOver_mul (s := .univ) (f := 𝓕.late .univ) o (.of_forall fun T => e.rational T.rational) (fun i _ => ?_) (p.trans le)
  · rw [hullOver_univ o (p.trans le), h Λ (p.trans le), min_eq_left le] at this
    refine e.tendsto_hull c (fun T => T.over.mul x) (p.trans le) (this.congr fun T => congrFun (hullOver_congr ((e.sys_mul T.over x).mono fun n h => ?_)) Λ)
    simp only [Pi.mul_apply, h]; exact (mul_rotate ..).symm
  obtain ⟨a, rfl⟩ | o := exists_or_forall_not fun a => r a = i
  · simpa only [e.deg (Pad.over _), (Pad.even _).deg_eq] using tendsto_width_free (Finset.mem_univ (l a))
  · simp [e.other (Pad.over _) o]

theorem le_of_pure {a b c a' b' c' τ : ℝ} (oa : 𝓕.Over A) (oq : 𝓕.Over Q) (or : 𝓕.Over R) (oc : 𝓖.Over C) (sub : ∀ᶠ n in 𝓕.𝒰, (Q n).IsSub (𝓕.const n) (R n))
    (share : Tendsto (fun n => (Q n).rank / (R n).rank) 𝓕.𝒰 (𝓝 1)) (a0 : 0 < a) (a1 : 0 ≤ a') (b1 : 0 ≤ b') (t0 : 0 < τ) (lt : c - b < τ * a)
    (ha : ∀ Λ, 0 ≤ Λ → 𝓕.hull A Λ = min a Λ) (hb : ∀ Λ, 0 ≤ Λ → 𝓕.hull (A * Q) Λ = min b Λ) (hc : ∀ Λ, 0 ≤ Λ → 𝓕.hull (A * R) Λ = min c Λ)
    (ha' : ∀ Λ, 0 ≤ Λ → 𝓖.hull (e.sys A * C) Λ = min a' Λ) (hb' : ∀ Λ, 0 ≤ Λ → 𝓖.hull (e.sys (A * Q) * C) Λ = min b' Λ)
    (hc' : ∀ Λ, 0 ≤ Λ → 𝓖.hull (e.sys R * C) Λ = min c' Λ) : c' ≤ b' + τ * a' := by
  obtain ⟨L, l0, lb, lc⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop b).and (eventually_ge_atTop c))).exists
  obtain ⟨μ, ma, mb, mc⟩ := ((eventually_ge_atTop a').and ((tendsto_id.const_mul_atTop t0).eventually ((eventually_ge_atTop b').and (eventually_ge_atTop c')))).exists
  dsimp at mb mc
  let f := (𝓕.late .univ).curry ((𝓖.late .univ).curry 𝓕.𝒰.toFilter)
  have ev {p : 𝓕.Pad × 𝓖.Pad × I → Prop} : (∀ᶠ x in f, p x) ↔ ∀ᶠ T in 𝓕.late .univ, ∀ᶠ U in 𝓖.late .univ, ∀ᶠ n in 𝓕.𝒰, p (T, U, n) := .rfl
  let H (X : ∀ n, Sys (Ω n)) (Λ : ℝ) (x : 𝓕.Pad × 𝓖.Pad × I) := (x.1.sys x.2.2 * X x.2.2).hull (𝓕.const x.2.2) (Λ * x.1.κ x.2.2) / x.1.κ x.2.2
  have old {X v} (x : 𝓕.Over X) (h : ∀ Λ, 0 ≤ Λ → 𝓕.hull X Λ = min v Λ) (Λ) (p : 0 ≤ Λ) (le : v ≤ Λ) : Tendsto (H X Λ) f (𝓝 v) := by
    have := tendsto_curry_hullOver .univ x (.of_forall fun _ => p) tendsto_const_nhds
    simp only [hullOver_univ x p, h Λ p, min_eq_left le, Pad.unit_univ] at this
    exact fun s m => ev.2 (Eventually.mono (this m) fun _ h => .of_forall fun _ => h)
  have small {X v Λ} := e.tendsto_small (X := X) (v := v) (Λ := Λ) oc
  have ρ : Tendsto (fun x : 𝓕.Pad × 𝓖.Pad × I => (Q x.2.2).rank / (R x.2.2).rank) f (𝓝 1) := fun s m => ev.2 (.of_forall fun _ => .of_forall fun _ => share m)
  have t₁ := old (oa.mul or) hc (2 * L) (by positivity) (by linarith)
  have gain := (((old oa ha a a0.le le_rfl).const_mul τ).sub t₁).add (ρ.mul (old (oa.mul oq) hb (2 * L) (by positivity) (by linarith)))
  have excess := ((e.tendsto_hull (v := c') oc (fun _ => or) (b1.trans mb) (by simp [hullOver_univ ((e.over or).mul oc), hc', b1.trans mb, mc])).sub_const b').sub_const (τ * a')
  have error := ((ρ.mul ((small (oa.mul oq) hb' b1 mb).sub (small (oa.mul oq) hb' b1 le_rfl))).add
    (((t₁.sub (old (oa.mul or) hc L l0.le lc)).div_const L).const_mul (τ * μ))).add (((small oa ha' a1 ma).sub (small oa ha' a1 le_rfl)).const_mul τ)
  by_contra! h
  obtain ⟨T, h⟩ := (ev.1 ((excess.eventually_const_lt (u := 0) (by linarith)).and
    ((error.const_mul (τ * a)).eventually_lt (gain.mul excess) (by simpa using mul_pos (by linarith) (by linarith))))).exists
  obtain ⟨U, h⟩ := h.exists
  have oc : ∀ᶠ n in 𝓕.𝒰, (U.sys n * C n).Over (𝓖.const n) (𝓖.field n) := e.filter_eq ▸ U.over.mul oc
  obtain ⟨n, ⟨pos, lt⟩, sub, ot, oq, or, oc⟩ := (h.and (sub.and ((T.over.mul oa).and (oq.and (or.and oc))))).exists
  have k := T.κ_pos n; have k' := U.κ_pos n; have m0 := a1.trans ma
  obtain ⟨s, z, h₁, h₂, h₃⟩ := exists_share (μ := μ * U.κ n) (e.emb n) (𝓕.term n).le (fun _ => (e.term n).const) (𝓖.term n).rich ot or (sub.mul_left ot.source) (ot.mul oq) oc.top t0.le
    (mul_pos l0 k).le (mul_pos a0 k).le (mul_nonneg a1 k'.le) (by gcongr) (mul_nonneg b1 k'.le) (by rw [← mul_assoc]; gcongr)
  simp only [Sys.rank_mul, mul_div_mul_left _ _ ot.pos.ne'] at h₁ h₃
  simp only [H, hull, sys, Pi.mul_apply, mul_assoc] at h₁ h₂ h₃ pos lt
  rw [← le_div_iff₀ (mul_pos l0 k)] at h₂
  refine lt.not_ge ((mul_le_mul_of_nonneg_right (c := τ * a * s) ?_ pos.le).trans ?_)
  · linear_combination h₁ / T.κ n + τ * a * s * mul_inv_cancel₀ k.ne'
  · linear_combination τ * a * (h₃ / U.κ n + τ * μ * h₂ + (s * (b' + τ * a') + τ * μ * z) * mul_inv_cancel₀ k'.ne')

variable [Nonempty ι] [Nonempty ι'] {γ : 𝓖.Cl}

theorem ruzsa_sub (a : 𝓕.Rational A) (q : 𝓕.Rational Q) (v : 𝓕.Rational R) (c : Nef γ) (p : 0 < 𝓕.vol (𝓕.cls A)) (sub : ∀ᶠ n in 𝓕.𝒰, (Q n).IsSub (𝓕.const n) (R n))
    (share : Tendsto (fun n => (Q n).rank / (R n).rank) 𝓕.𝒰 (𝓝 1)) {τ} (t0 : 0 < τ) (lt : 𝓕.vol (𝓕.cls A + 𝓕.cls R) - 𝓕.vol (𝓕.cls A + 𝓕.cls Q) < τ * 𝓕.vol (𝓕.cls A)) :
    𝓖.vol (e.cls R + γ) ≤ 𝓖.vol (e.cls A + e.cls Q + γ) + τ * 𝓖.vol (e.cls A + γ) := by
  obtain ⟨C, o, rfl⟩ := c.exists_cls
  have old {X} (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ Λ, 0 ≤ Λ → (𝓕.scale k).hull (bundle k X) Λ = min (𝓕.vol (𝓕.cls X)) Λ := volume_eq_vol (.cls (𝓕 := 𝓕) X) ▸ hull_slow x
  have new {X} (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ Λ, 0 ≤ Λ → (𝓖.scale k).hull (e.sys (bundle k X) * bundle k C) Λ = min (𝓖.vol (e.cls X + 𝓖.cls C)) Λ := by
    refine e.slow_eq ▸ (hull_slow ((e.rational x).mul o)).mono fun k h Λ p => ?_
    rw [← Varieties.cls_mul (e.rational x) o, ← volume_eq_vol (.cls _), ← h Λ p]
    exact Invariance.hull_congr (𝓕 := 𝓖.scale k) ((e.sys_bundle x.over k).mono fun n h => by rw [Pi.mul_apply, h]; exact (mul_pow ..).symm) Λ
  have near := slow_of_eventually (l := 𝓕.𝒰.toFilter) (.of_forall fun m : ℕ => (share.pow m).eventually (Metric.closedBall_mem_nhds _ (Nat.one_div_pos_of_nat (n := m))))
  obtain ⟨k, t, near, h₁, h₂, h₃, h₄, h₅, h₆⟩ := (slow_tendsto.and <| near.and <| (old a).and <| (old (a.mul q)).and <| (old (a.mul v)).and <| (new a).and <| (new (a.mul q)).and (new v)).exists
  simp only [map_mul, e.cls_mul, Varieties.cls_mul, a, q, v] at h₂ h₃ h₅
  refine (e.scale k).le_of_pure (a.over.pows k) (q.over.pows k) (v.over.pows k) (o.over.pows k) ((sub.and v.over).mono fun n h => h.1.pow h.2.source _) ?_ p
    ((Nef.cls _).add c).vol_nonneg (((Nef.cls _).add (.cls _)).add c).vol_nonneg t0 lt h₁ h₂ h₃ h₄ h₅ h₆
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) (by simpa [div_pow] using near) (tendsto_one_div_add_atTop_nhds_zero_nat.comp t))

theorem ruzsa_incl (a : 𝓕.Rational A) (q : 𝓕.Rational Q) (v : 𝓕.Rational R) (c : Nef γ) (p : 0 < 𝓕.vol (𝓕.cls A)) (h : 𝓕.Incl Q R) {τ} (t0 : 0 < τ)
    (lt : 𝓕.vol (𝓕.cls A + 𝓕.cls R) - 𝓕.vol (𝓕.cls A + 𝓕.cls Q) < τ * 𝓕.vol (𝓕.cls A)) : 𝓖.vol (e.cls R + γ) ≤ 𝓖.vol (e.cls A + e.cls Q + γ) + τ * 𝓖.vol (e.cls A + γ) := by
  obtain ⟨K, C, sub, share, o, i, j⟩ := Invariance.exists_isSub_of_incl h q.over v.over
  have ⟨z, d⟩ := Varieties.Over.rational (𝓕 := 𝓕) (a := 0) (sub.mono fun n h => h.2.mono le_rfl (𝓕.term n).le) fun i Λ =>
    Varieties.Over.tilt_le (sub.mono fun n h => h.2.mono le_rfl (𝓕.term n).le) Λ.cast_nonneg (sub.mono fun n h => by simpa using (((𝓕.term n).height i).tilt_const h.2.1 h.2.2 (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)).le)
  have k := j.rational o (q.mul z)
  have lo := Nef.vol_mono ((Nef.cls A).add (.cls Q)) ((Nef.cls A).add (.cls K)) (add_le_add le_rfl (i.cls_le q.over k))
  refine (e.ruzsa_sub a k v c p (sub.mono fun _ h => h.1) share t0 (by linarith)).trans (add_le_add (Nef.vol_mono ?_ ?_ ?_) le_rfl)
  iterate 2 exact ((Nef.cls _).add (.cls _)).add c
  grw [e.cls_le j o (q.mul z), e.cls_mul q z, e.cls_eq_zero z.over fun _ => (d _).antisymm (deg_nonneg ..), add_zero]

theorem ruzsa (h : 𝓕.Precedes X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (a : 𝓕.Rational A) (c : Nef γ) (pos : 0 < 𝓕.vol (𝓕.cls A)) (p : P = X ∨ P = Y) (q : Q = X ∨ Q = Y)
    {τ} (t0 : 0 < τ) (lt : 𝓕.vol (𝓕.cls A + 𝓕.cls Y) < τ * 𝓕.vol (𝓕.cls A) + 𝓕.vol (𝓕.cls A + 𝓕.cls Q)) :
    𝓖.vol (e.cls P + γ) ≤ 𝓖.vol (e.cls A + e.cls Q + γ) + τ * 𝓖.vol (e.cls A + γ) := by
  have rat {P} (p : P = X ∨ P = Y) : 𝓕.Rational P := by grind
  have up (ξ : 𝓖.Cl) := e.slow_eq ▸ eventually_vol_up ξ
  obtain ⟨ε, e0, lt⟩ := exists_vol_add_lt lt 𝓕.rulings
  refine frequently_const.1 ((h.frequently e0).mp ?_)
  filter_upwards [lifts a, lifts (rat p), lifts (rat q), lifts y, e.up_cls a, e.up_cls (rat p), e.up_cls (rat q), e.slow_eq ▸ c.up, eventually_up_rulings 𝓕,
    eventually_vol_up (𝓕.cls A), eventually_vol_up (𝓕.cls A + 𝓕.cls Q), eventually_vol_up (𝓕.cls A + 𝓕.cls Y + ε • 𝓕.rulings),
    up (e.cls P + γ), up (e.cls A + e.cls Q + γ), up (e.cls A + γ)] with k la lp lq ly ea ep eq c er v₁ v₂ v₃ w₁ w₂ w₃ ⟨R, v, i, j, le⟩
  have incl {P} (p : P = X ∨ P = Y) : (𝓕.scale k).Incl (bundle k P) R := by obtain rfl | rfl := p; exacts [i, j]
  simp only [map_add, map_smul, ← la.cls, ← lq.cls, ← ly.cls, er, ← ea, ← ep, ← eq] at v₁ v₂ v₃ w₁ w₂ w₃
  rw [← v₁] at pos lt
  rw [← w₁, ← w₂, ← w₃]
  refine (Nef.vol_mono ((Nef.cls _).add c) ((Nef.cls _).add c) (add_le_add ((e.scale k).cls_le (incl p) lp.rational.over v) le_rfl)).trans
    ((e.scale k).ruzsa_incl la.rational lq.rational v c pos (incl q) t0 ?_)
  rw [sub_lt_iff_lt_add, v₂]
  exact ((Nef.vol_mono ((Nef.cls _).add (.cls _)) (((Nef.cls _).add (.cls _)).add (.smul e0.le (nef_rulings _))) ((add_le_add le_rfl le).trans_eq (add_assoc ..).symm)).trans_eq v₃).trans_lt lt

end Transfer
end RankTwoForms.Hybrid
