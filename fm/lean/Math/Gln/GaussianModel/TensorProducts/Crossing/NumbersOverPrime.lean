import Gln.GaussianModel.TensorProducts.LocalCalculus.Global
import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules

noncomputable section
namespace GaussianTensorProducts.Cross
open Grand.Limit Finset Theory

variable {I P ι κ : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R : ι → ℝ} {𝒯 : Theory R P} {Z ϑ ϑ' U W W' v : ι → P → ℝ} {X X' T T' : ι → Loc P}
  {t t' c : ι → ℂ} {a : ι → ℝ} {A : ι → Type} {s : ∀ i, Finset (A i)} {S : ι → Set P}

variable (𝒯 Z) in
def HasNum (X : ι → Loc P) (W : ι → P → ℝ) (t : ι → ℂ) : Prop := ∃ y, Evals R 𝒯.good Z X W y ∧ Negligible R fun i => deg (y i) - t i

theorem HasNum.congr (h : HasNum 𝒯 Z X W t) (e : ∀ i, X i = X' i) : HasNum 𝒯 Z X' W t := funext e ▸ h

theorem HasNum.near (h : HasNum 𝒯 Z X W t) (e : Negligible R fun i => t i - t' i) : HasNum 𝒯 Z X W t' := h.imp fun _ => .imp_right (·.triangle e)

theorem HasNum.eq {y} (h : HasNum 𝒯 Z X W t) (o : Over R 𝒯.good Z) (k : Evals R 𝒯.good Z X W y) : Negligible R fun i => deg (y i) - t i :=
  let ⟨_, a, b⟩ := h; .triangle (((k.unique a).negligible_of_error_of_over o).deg.congr fun _ => map_sub ..) b

variable (𝒯 Z) in
structure IsFibre : Prop where
  full : 𝒯.Vertical fun _ => majorant
  normed : Normed R Z
  lies : Over R 𝒯.good Z
  fibre : 𝒯.Slim Z
  flat : 𝒯.Null fun i => dv (Z i)

theorem IsFibre.vertical (f : IsFibre 𝒯 Z) (g : 𝒯.Good W) : 𝒯.Vertical W := g.size.trans f.full

theorem IsFibre.dv (f : IsFibre 𝒯 Z) (g : 𝒯.Good W) : 𝒯.Lives (fun i => {p | W i p ≠ 0}) fun i => dv (W i) := .vertical g (f.vertical g)

variable (𝒯 Z ϑ) in
structure Site extends IsFibre 𝒯 Z where
  S : ι → Set P
  Y : ι → Loc P
  test : 𝒯.IsTest ϑ Y
  lives : 𝒯.Lives S fun i => cut (ϑ i) * Y i
  le (i) : ∀ p ∈ 𝒯.good i, ϑ i p ≤ Z i p
  good {i p} : p ∈ S i → p ∈ 𝒯.good i
  pos {i p} : p ∈ S i → 0 < ϑ i p

def IsFibre.site (f : IsFibre 𝒯 Z) (h : 𝒯.Slim ϑ) (l : ∀ i, ∀ p ∈ 𝒯.good i, ϑ i p ≤ Z i p) : Site 𝒯 Z ϑ :=
  ⟨f, fun i => {p ∈ 𝒯.good i | 0 < ϑ i p}, _, .one h, ((Lives.cut h).mul_right .one).mono fun _ _ => .intro, l, And.left, And.right⟩

namespace Site
variable (σ : Site 𝒯 Z ϑ)

include σ in
theorem isCuttingDivisor_theta : 𝒯.Slim ϑ := σ.test.slim

def comp (e : κ → ι) : Site (𝒯.comp e) (fun k => Z (e k)) fun k => ϑ (e k) :=
  ⟨⟨σ.full.comp e, σ.normed.comp e, NegligibleOn.comp σ.lies e, σ.fibre.comp e, σ.flat.comp e⟩, (σ.S <| e ·), (σ.Y <| e ·), σ.test.comp e, σ.lives.comp e, (σ.le <| e ·), σ.good, σ.pos⟩

def mul (h : 𝒯.IsTest ϑ T) (l : 𝒯.Lives S fun i => cut (ϑ i) * T i) : Site 𝒯 Z ϑ :=
  ⟨σ.1, fun i => σ.S i ∩ S i, _, h.mul σ.test, (σ.lives.mul l).congr fun i => by linear_combination T i * σ.Y i * cut_mul_self (ϑ i), σ.le, (σ.good ·.1), (σ.pos ·.1)⟩

def IsBigOOnSet (W U : ι → P → ℝ) : Prop := ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, 0 ≤ Q i ∧ ∀ p ∈ σ.S i, |W i p| ≤ Q i * U i p

structure Small (W : ι → P → ℝ) : Prop where
  good : 𝒯.Good W
  le : σ.IsBigOOnSet W ϑ

structure Val (W : ι → P → ℝ) (X : ι → Loc P) (t : ι → ℂ) : Prop where
  small : σ.Small W
  test : 𝒯.IsTest ϑ X
  num {V : ι → P → ℝ} : 𝒯.Good V → 𝒯.Below V ϑ → (∀ i, ∀ p ∈ σ.S i, V i p = W i p) → HasNum 𝒯 Z (fun i => X i * σ.Y i) V t

include σ in
theorem exists_actual (g : 𝒯.Good W) (l : 𝒯.Below W ϑ) : ∃ V, Normed R V ∧ 𝒯.Near W V ∧ Under R V Z := by
  obtain ⟨⟨u, a, e⟩, Q, δ, b, d, l⟩ := And.intro g l
  have k := (σ.normed.const_mul b).abs
  refine ⟨_, k.neg.max (k.min a.normed), .trans ?_ (Near.max .refl (Near.min .refl e)), _, _, b.abs, .zero, fun i p => by rw [← abs_mul]; grind⟩
  refine Below.idle ⟨fun _ => 0, _, .const _, d.abs, fun i p m => ?_⟩ .zero
  have x : Q i * |ϑ i p| ≤ |Q i * Z i p| := by rw [abs_mul]; exact mul_le_mul (le_abs_self _) (abs_le_abs_of_nonneg (σ.isCuttingDivisor_theta.nonneg i p m) (σ.le i p m)) (abs_nonneg _) (abs_nonneg _)
  have y := l i p m
  rw [← abs_of_pos (majorant_pos p), ← abs_mul]
  clear * - x y; grind

variable {σ}

theorem IsBigOOnSet.of_le (l : ∀ i, ∀ p ∈ σ.S i, |W i p| ≤ U i p) : σ.IsBigOOnSet W U := ⟨fun _ => 1, .const _, by simpa⟩

theorem IsBigOOnSet.refl (h : 𝒯.Slim U) : σ.IsBigOOnSet U U := .of_le fun i p m => (abs_of_nonneg (h.nonneg i p (σ.good m))).le

theorem IsBigOOnSet.trans : σ.IsBigOOnSet W v → σ.IsBigOOnSet v U → σ.IsBigOOnSet W U
  | ⟨_, a, x⟩, ⟨_, b, y⟩ => ⟨_, a.mul b, fun i => ⟨mul_nonneg (x i).1 (y i).1, fun p m =>
    ((x i).2 p m).trans ((mul_le_mul_of_nonneg_left (le_of_abs_le ((y i).2 p m)) (x i).1).trans_eq (mul_assoc ..).symm)⟩⟩

variable (σ) in
def lower (h : 𝒯.Slim ϑ') (l : ∀ i, ∀ p ∈ 𝒯.good i, ϑ' i p ≤ ϑ i p) (k : σ.IsBigOOnSet ϑ ϑ') : Site 𝒯 Z ϑ' :=
  have t : 𝒯.IsTest ϑ' σ.Y := by have := σ.test.step; apply σ.test.mono h <;> assumption
  ⟨σ.1, σ.S, σ.Y, t, (σ.lives.mul_left (.cut h)).congr_good t.tame.step fun i p m s => by have := l i p m; simp only [Pi.mul_apply, cut_apply]; grind,
    fun i p m => (l i p m).trans (σ.le i p m), σ.good, fun {i p} m => let ⟨_, _, k⟩ := k; pos_of_mul_pos_right ((σ.pos m).trans_le (le_of_abs_le ((k i).2 p m))) (k i).1⟩

namespace Small

theorem of_le (h : σ.Small W) (g : 𝒯.Good W') (l : ∀ i, ∀ p ∈ σ.S i, |W' i p| ≤ |W i p|) : σ.Small W' :=
  ⟨g, h.le.imp fun _ => .imp_right fun k i => (k i).imp_right fun k p m => (l i p m).trans (k p m)⟩

theorem const_mul (h : σ.Small W) (b : Bounded R a) : σ.Small fun i p => a i * W i p :=
  let ⟨_, c, k⟩ := h.le; ⟨h.good.const_mul b, _, b.abs.mul c, fun i => ⟨mul_nonneg (abs_nonneg _) (k i).1, fun p m => by grw [abs_mul, (k i).2 p m, mul_assoc]⟩⟩

protected theorem add : σ.Small W → σ.Small W' → σ.Small fun i p => W i p + W' i p
  | ⟨g, _, a, x⟩, ⟨h, _, b, y⟩ => ⟨g.add h, _, a.add b, fun i => ⟨add_nonneg (x i).1 (y i).1, fun p m => by grw [abs_add_le, (x i).2 p m, (y i).2 p m, add_mul]⟩⟩

protected theorem sub (h : σ.Small W) (k : σ.Small W') : σ.Small fun i p => W i p - W' i p := by simpa [sub_eq_add_neg] using h.add (k.const_mul (.const (-1)))

protected theorem comp (h : σ.Small W) (e : κ → ι) : (σ.comp e).Small fun k => W (e k) := let ⟨_, b, k⟩ := h.le; ⟨h.good.comp e, _, b.comp e, (k <| e ·)⟩

theorem sum {W : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (σ.comp fun x : Σ i, s i => x.1).Small fun x => W x.1 x.2) :
    σ.Small fun i p => ∑ a ∈ s i, W i a p := by
  obtain ⟨g, Q, c, k⟩ := h
  refine ⟨.sum_finset b g, _, Bounded.sum_many (f := fun i a => Q ⟨i, a⟩) (by simpa using b) c, fun i => ⟨sum_nonneg fun _ _ => (k _).1, fun p m => ?_⟩⟩
  dsimp only; rw [← sum_coe_sort, sum_mul]
  exact norm_sum_le_of_le (E := ℝ) _ fun a _ => (k ⟨i, a⟩).2 p m

theorem exists_good_truncation (h : σ.Small W) (u : 𝒯.Slim U) (l : σ.IsBigOOnSet W U) :
    ∃ V, 𝒯.Good V ∧ 𝒯.Below V ϑ ∧ (∀ i, ∀ p ∈ σ.S i, V i p = W i p) ∧ 𝒯.Below V fun i p => min (ϑ i p) (U i p) := by
  obtain ⟨⟨g, Q, a, x⟩, Q', b, y⟩ := And.intro h l
  have k := (σ.isCuttingDivisor_theta.min u).const_mul (a.max b) fun i => le_max_of_le_left (x i).1
  have v := σ.vertical g
  have l : 𝒯.Below (fun i p => clip (max (Q i) (Q' i) * min (ϑ i p) (U i p)) (W i p)) _ := .of_le_mul (a.max b) fun i p m => abs_clip_le (k.nonneg i p m)
  refine ⟨_, by unfold clip; tame, l.trans (Below.refl.of_le fun i p m => (abs_of_nonneg ((σ.isCuttingDivisor_theta.min u).nonneg i p m)).trans_le (min_le_left ..)), fun i p m => clamp_eq_self_of_abs_le ?_, l⟩
  obtain e | e := min_choice (ϑ i p) (U i p) <;> rw [e]
  · exact ((x i).2 p m).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (σ.pos m).le)
  exact ((y i).2 p m).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (u.nonneg i p (σ.good m)))

theorem exists_rep (h : σ.Small W) : ∃ V, 𝒯.Good V ∧ 𝒯.Below V ϑ ∧ ∀ i, ∀ p ∈ σ.S i, V i p = W i p := (h.exists_good_truncation σ.isCuttingDivisor_theta h.le).imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩

theorem val (h : σ.Small W) (x : 𝒯.IsTest ϑ X) (g : 𝒯.Good v) (l : 𝒯.Below v ϑ) (e : ∀ i, ∀ p ∈ σ.S i, v i p = W i p) (k : HasNum 𝒯 Z (fun i => X i * σ.Y i) v t) :
    σ.Val W X t := ⟨h, x, fun g' l' e' => k.imp fun _ => .imp_left fun k =>
  (Evals.add_right (x.mul σ.test) l (l'.sub l) k ((x.mul σ.test).evals_lives (l'.sub l) (g'.sub g) (σ.mul x (.of_tame (S := fun _ => .univ) x.tame (by simp))).lives
    (.of_eq_zero fun i p m => sub_eq_zero.2 ((e' i p m.2.1).trans (e i p m.2.1).symm)))).congr (fun _ => rfl) (by simp) (by simp)⟩

theorem exists_val (h : σ.Small W) (x : 𝒯.IsTest ϑ X) : ∃ t, σ.Val W X t := by
  obtain ⟨v, g, l, e⟩ := h.exists_rep
  obtain ⟨_, a, b, c⟩ := σ.exists_actual g l
  obtain ⟨y, k, -⟩ := (x.mul σ.test).exists_evals l a b c
  exact ⟨(deg <| y ·), h.val x g l e ⟨y, k, by simpa using Negligible.zero⟩⟩

theorem null_on (h : σ.Small W) (x : 𝒯.IsTest ϑ X) (u : 𝒯.Slim U) (l : σ.IsBigOOnSet W U) (k : 𝒯.Null fun i => cut (ϑ i) * σ.Y i * cut (U i) * X i) : σ.Val W X fun _ => 0 :=
  let ⟨_, g, a, e, b⟩ := h.exists_good_truncation u l
  h.val x g a e ⟨_, (x.mul σ.test).evals_zero a g (σ.isCuttingDivisor_theta.min u) (k.congr fun i => by rw [cut_min]; ring) b, by simpa using Negligible.zero⟩

theorem null (h : σ.Small W) (x : 𝒯.IsTest ϑ X) (k : 𝒯.Null fun i => cut (ϑ i) * σ.Y i * X i) : σ.Val W X fun _ => 0 :=
  h.null_on x σ.isCuttingDivisor_theta h.le ((k.mul (.cut σ.isCuttingDivisor_theta)).congr fun _ => mul_right_comm ..)

end Small

namespace Val
variable (h : σ.Val W X t)
include h

theorem near (e : Negligible R fun i => t i - t' i) : σ.Val W X t' := ⟨h.1, h.2, fun g l k => (h.num g l k).near e⟩

protected theorem congr (x : ∀ i, X i = X' i) (e : ∀ i, t i = t' i) : σ.Val W X' t' := funext x ▸ funext e ▸ h

theorem left (g : 𝒯.Good W') (e : ∀ i, ∀ p ∈ σ.S i, W' i p = W i p) : σ.Val W' X t :=
  ⟨h.1.of_le g fun i p m => (e i p m).symm ▸ le_rfl, h.2, fun g l k => h.num g l fun i p m => (k i p m).trans (e i p m)⟩

theorem unique (k : σ.Val W X t') : Negligible R fun i => t i - t' i :=
  let ⟨_, g, l, e⟩ := h.1.exists_rep; let ⟨_, a, b⟩ := h.num g l e; b.symm.triangle ((k.num g l e).eq σ.lies a)

protected theorem comp (f : κ → ι) : (σ.comp f).Val (fun k => W (f k)) (fun k => X (f k)) fun k => t (f k) :=
  let ⟨_, g, l, e⟩ := h.1.exists_rep; let ⟨_, a, b⟩ := h.num g l e; (h.1.comp f).val (h.2.comp f) (g.comp f) (l.comp f) (e <| f ·) ⟨_, a.comp f, b.comp f⟩

protected theorem add (k : σ.Val W X' t') : σ.Val W (fun i => X i + X' i) fun i => t i + t' i :=
  let ⟨_, g, l, e⟩ := h.1.exists_rep; let ⟨_, a, x⟩ := h.num g l e; let ⟨_, b, y⟩ := k.num g l e
  h.1.val (h.2.add k.2) g l e (.congr ⟨_, a.add b, (x.add y).congr fun _ => by rw [map_add]; ring⟩ fun _ => (add_mul ..).symm)

protected theorem smul (b : Bounded R c) : σ.Val W (fun i => c i • X i) fun i => c i * t i :=
  let ⟨_, g, l, e⟩ := h.1.exists_rep; let ⟨_, a, x⟩ := h.num g l e
  h.1.val (h.2.smul b) g l e (.congr ⟨_, a.smul b, (b.mul_negligible x).congr fun _ => by simp [mul_sub]⟩ fun _ => (smul_mul_assoc ..).symm)

protected theorem sub (k : σ.Val W X' t') : σ.Val W (fun i => X i - X' i) fun i => t i - t' i :=
  (h.add (k.smul (.const (-1)))).congr (fun _ => by module) fun _ => by ring

theorem replace (k : σ.Val W (fun i => X i - X' i) fun _ => 0) : σ.Val W X' t := (h.sub k).congr (by simp) (by simp)

theorem cong (x : 𝒯.IsTest ϑ X') (u : 𝒯.Slim U) (l : σ.IsBigOOnSet W U) (k : 𝒯.Cong (fun i => cut (ϑ i) * σ.Y i * cut (U i)) X X') : σ.Val W X' t :=
  h.replace (h.1.null_on (h.2.sub x) u l k.null)

theorem add_left (k : σ.Val W' X t') : σ.Val (fun i p => W i p + W' i p) X fun i => t i + t' i :=
  let ⟨_, g, l, e⟩ := h.1.exists_rep; let ⟨_, g', l', e'⟩ := k.1.exists_rep; let ⟨_, a, x⟩ := h.num g l e; let ⟨_, b, y⟩ := k.num g' l' e'
  (h.1.add k.1).val h.2 (g.add g') (l.add l') (fun i p m => congrArg₂ _ (e i p m) (e' i p m))
    ⟨_, .add_right (h.2.mul σ.test) l l' a b, (x.add y).congr fun _ => by rw [map_add]; ring⟩

theorem const_mul (b : Bounded R a) : σ.Val (fun i p => a i * W i p) X fun i => a i * t i :=
  let ⟨_, g, l, e⟩ := h.1.exists_rep; let ⟨_, k, x⟩ := h.num g l e
  (h.1.const_mul b).val h.2 (g.const_mul b) (l.const_mul b) (fun i p m => congrArg _ (e i p m)) ⟨_, k.const_mul b, (b.ofReal.mul_negligible x).congr fun _ => by simp [mul_sub]⟩

theorem sub_left (k : σ.Val W' X t') : σ.Val (fun i p => W i p - W' i p) X fun i => t i - t' i := by
  simpa [sub_eq_add_neg] using h.add_left (k.const_mul (.const (-1)))

end Val

theorem Val.swap (h : σ.Val W (fun i => dv (W' i) * X i) t) (k : σ.Small W') (x : 𝒯.IsTest ϑ X) : σ.Val W' (fun i => dv (W i) * X i) t := by
  have key {W u v t} (h : σ.Val W (fun i => dv (u i) * X i) t) (a : 𝒯.Good u) (b : 𝒯.Good v) (e : ∀ i, ∀ p ∈ σ.S i, u i p = v i p) : σ.Val W (fun i => dv (v i) * X i) t :=
    h.replace <| h.1.null (h.2.sub (.mul (.dv σ.isCuttingDivisor_theta b) x)) <| (((σ.lives.mul (σ.dv (a.sub b))).null fun i p _ m => m.2 (sub_eq_zero.2 (e i p m.1))).mul x.tame).congr fun i => by
      rw [divisor_sub₂]; linear_combination σ.Y i * (dv (u i) - dv (v i)) * X i * cut_mul_self (ϑ i)
  obtain ⟨⟨u, g, l, e⟩, u', g', l', e'⟩ := And.intro h.1.exists_rep k.exists_rep
  obtain ⟨⟨_, a, b, c⟩, _, a', b', c'⟩ := And.intro (σ.exists_actual g l) (σ.exists_actual g' l')
  obtain ⟨y, p, q⟩ := ((key h k.1 g' fun i p m => (e' i p m).symm).num g l e).congr fun _ => mul_assoc ..
  exact key (k.val (.mul (.dv σ.isCuttingDivisor_theta g) x) g' l' e' (.congr ⟨y, .swap (x.mul σ.test) l l' p a b c a' b' c', q⟩ fun _ => (mul_assoc ..).symm)) g h.1.1 e

theorem Small.sum_right {X : ∀ i, A i → Loc P} {t : ∀ i, A i → ℂ} (k : σ.Small W) (b : Bounded R fun i => (#(s i) : ℝ))
    (h : (σ.comp fun x : Σ i, s i => x.1).Val (fun x => W x.1) (fun x => X x.1 x.2) fun x => t x.1 x.2) : σ.Val W (fun i => ∑ a ∈ s i, X i a) fun i => ∑ a ∈ s i, t i a := by
  obtain ⟨u, g, l, e⟩ := k.exists_rep
  obtain ⟨y, p, q⟩ := h.num (g.comp _) (l.comp _) (e ·.1)
  replace c : Bounded R fun i => (#(univ : Finset (s i)) : ℝ) := by simpa using b
  let f (x : Σ i, (univ : Finset (s i))) : Σ i, s i := ⟨x.1, x.2⟩
  refine k.val (.sum_finset σ.isCuttingDivisor_theta b h.2) g l e (.congr ⟨_, .sum_finset (X := fun i (a : s i) => X i a * σ.Y i) (y := fun i a => y ⟨i, a⟩) g c (p.comp f),
    (Negligible.sum_finset (f := fun i a => deg (y ⟨i, a⟩) - t i a) c (q.comp f)).congr fun i => by simp [sum_attach]⟩ fun i => by rw [← sum_mul, sum_coe_sort])

theorem Val.sum_left {W : ∀ i, A i → P → ℝ} {t : ∀ i, A i → ℂ} (x : 𝒯.IsTest ϑ X) (b : Bounded R fun i => (#(s i) : ℝ))
    (h : (σ.comp fun x : Σ i, s i => x.1).Val (fun x => W x.1 x.2) (fun x => X x.1) fun x => t x.1 x.2) : σ.Val (fun i p => ∑ a ∈ s i, W i a p) X fun i => ∑ a ∈ s i, t i a := by
  obtain ⟨u, g, l, e⟩ := h.1.exists_rep
  obtain ⟨y, p, q⟩ := h.num g l e
  replace c : Bounded R fun i => (#(univ : Finset (s i)) : ℝ) := by simpa using b
  let f (x : Σ i, (univ : Finset (s i))) : Σ i, s i := ⟨x.1, x.2⟩
  exact (h.1.sum b).val x (.sum_finset (u := fun i a => u ⟨i, a⟩) c (g.comp f)) (.sum_finset c (l.comp f))
    (fun i p m => (sum_congr rfl fun a _ => e ⟨i, a⟩ p m).trans (sum_coe_sort _ (W i · p)))
    ⟨_, .sum_right (y := fun i a => y ⟨i, a⟩) (x.mul σ.test) c (l.comp f) (p.comp f),
      (Negligible.sum_finset (f := fun i a => deg (y ⟨i, a⟩) - t i a) c (q.comp f)).congr fun i => by simp [sum_attach]⟩

theorem Small.kills (k : σ.Small v) (h : σ.Small W) (x : 𝒯.IsTest ϑ X) (e : ∀ i, ∀ p ∈ σ.S i, v i p ≠ 0 → W i p = Z i p) : σ.Val W (fun i => dv (v i) * X i) fun _ => 0 := by
  have u := Slim.abs k.1 (σ.vertical k.1)
  have l := σ.lives.mul (.cut u)
  refine .swap (k.null_on (.mul (.dv σ.isCuttingDivisor_theta h.1) x) u (.of_le fun _ _ _ => le_rfl) ?_) h x
  refine ((((l.mul (σ.dv (h.1.sub σ.fibre.1))).null fun i p _ m => m.2 (sub_eq_zero.2 (e i p m.1.1 (abs_pos.1 m.1.2)))).add (σ.flat.mul_left l.tame)).mul x.tame).congr fun i => ?_
  rw [divisor_sub₂]; linear_combination σ.Y i * dv (W i) * X i * cut (|v i ·|) * cut_mul_self (ϑ i)

theorem Val.of_mul {x} {l : 𝒯.Lives S fun i => cut (ϑ i) * T i} (h : (σ.mul x l).Val W X t) (k : σ.Small W) : σ.Val W (fun i => X i * T i) t :=
  ⟨k, h.2.mul x, fun g l e => (h.num g l fun i p m => e i p m.1).congr fun _ => (mul_assoc ..).symm⟩

theorem Val.of_lower {a b} {k : σ.IsBigOOnSet ϑ ϑ'} (h : (σ.lower a b k).Val W X t) (x : 𝒯.IsTest ϑ X) : σ.Val W X t :=
  have o (i p m) := (abs_of_nonneg (a.nonneg i p m)).trans_le (b i p m)
  let ⟨_, g, l, e⟩ := h.1.exists_rep
  Small.val ⟨h.1.1, .trans (σ := σ) h.1.2 (.of_le fun i p m => o i p (σ.good m))⟩ x g (l.trans (Below.refl.of_le o)) e (h.num g l e)

variable (σ) in
structure Eqv (W : ι → P → ℝ) (X X' : ι → Loc P) : Prop where
  left : 𝒯.IsTest ϑ X
  right : 𝒯.IsTest ϑ X'
  val {T : ι → Loc P} : 𝒯.IsTest ϑ T → σ.Val W (fun i => (X i - X' i) * T i) fun _ => 0

theorem Small.eqv (h : σ.Small W) (a : 𝒯.IsTest ϑ X) (b : 𝒯.IsTest ϑ X') (k : 𝒯.Null fun i => cut (ϑ i) * σ.Y i * (X i - X' i)) : σ.Eqv W X X' :=
  ⟨a, b, fun {T} x => h.null ((a.sub b).mul x) ((k.mul x.tame).congr fun i => by linear_combination σ.Y i * (X i - X' i) * T i * cut_mul_self (ϑ i))⟩

theorem Small.refl (h : σ.Small W) (a : 𝒯.IsTest ϑ X) : σ.Eqv W X X := h.eqv a a (by simpa using Null.zero)

namespace Eqv
variable (h : σ.Eqv W X X')
include h

theorem small : σ.Small W := (h.val h.1).1

protected theorem congr (a : ∀ i, X i = T i) (b : ∀ i, X' i = T' i) : σ.Eqv W T T' := funext a ▸ funext b ▸ h

protected theorem symm : σ.Eqv W X' X := ⟨h.2, h.1, fun x => (h.val x.neg).congr (fun _ => by ring) fun _ => rfl⟩

protected theorem trans (k : σ.Eqv W X' T) : σ.Eqv W X T := ⟨h.1, k.2, fun x => ((h.val x).add (k.val x)).congr (fun _ => by ring) (by simp)⟩

protected theorem mul (k : σ.Eqv W T T') : σ.Eqv W (fun i => X i * T i) fun i => X' i * T' i :=
  ⟨h.1.mul k.1, h.2.mul k.2, fun x => ((h.val (k.1.mul x)).add (k.val (h.2.mul x))).congr (fun _ => by ring) (by simp)⟩

theorem mp (k : σ.Val W X t) : σ.Val W X' t := k.replace (by simpa using h.val (.one σ.isCuttingDivisor_theta))

end Eqv

theorem Small.prod {J : Type} {X X' : J → ι → Loc P} (k : σ.Small W) (h : ∀ j, σ.Eqv W (X j) (X' j)) (s : Finset J) : σ.Eqv W (fun i => ∏ j ∈ s, X j i) fun i => ∏ j ∈ s, X' j i := by
  induction s using cons_induction with
  | empty => exact k.refl (.one σ.isCuttingDivisor_theta)
  | cons j s _ ih => simpa only [prod_cons] using (h j).mul ih

theorem Eqv.of_mul {x} {l : 𝒯.Lives S fun i => cut (ϑ i) * T i} (h : (σ.mul x l).Eqv W X X') (k : σ.Small W) : σ.Eqv W (fun i => T i * X i) fun i => T i * X' i :=
  ⟨x.mul h.1, x.mul h.2, fun y => ((h.val y).of_mul k).congr (fun _ => by ring) fun _ => rfl⟩

end Site
end GaussianTensorProducts.Cross
