import Gln.GaussianModel.Foundations.Moduli.Tripod.Bands
import Gln.GaussianModel.Foundations.Moduli.Tripod.Defs

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Set
variable {Ω : Lin} [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {V : Rough Ω ι} {V' : Rough Ω κ} {δ T t c e : ℝ} {k : ℕ}

namespace Rough

omit [Tensor Ω] in
theorem Valid.le_x (h : V.Valid) (l : c ≤ 0) : V.A t ≤ V.x c := (h.le t).trans (inf_le_left.trans (h.anti_x l))
omit [Tensor Ω] in
theorem Valid.le_m (h : V.Valid) (l : c ≤ 0) : V.A t ≤ V.m c := (h.le t).trans (inf_le_right.trans (h.anti_m l))
omit [Tensor Ω] in
theorem Valid.le_A (h : V.Valid) (t) : V.zero ≤ V.A t := (h.zero_le t).trans (inf_le_left.trans inf_le_left)
omit [Tensor Ω] in
theorem Valid.zero_x (h : V.Valid) (t) : V.zero ≤ V.x t := (h.zero_le t).trans (inf_le_left.trans inf_le_right)
omit [Tensor Ω] in
theorem Valid.zero_m (h : V.Valid) (t) : V.zero ≤ V.m t := (h.zero_le t).trans inf_le_right
omit [Tensor Ω] in
theorem Valid.step_x (h : V.Valid) (t a) : V.step (t, a, 0) = V.A t ⊓ V.x a := inf_eq_left.2 (inf_le_left.trans (h.le_m le_rfl))
omit [Tensor Ω] in
theorem Valid.step_m (h : V.Valid) (t c) : V.step (t, 0, c) = V.A t ⊓ V.m c := by simp [step, h.le_x]
omit [Tensor Ω] in
theorem Valid.step_A (h : V.Valid) (t) : V.step (t, 0, 0) = V.A t := by simp [h.step_x, h.le_x]
omit [Tensor Ω] in
theorem In.step {P : Class Ω} (h : V.In P) (p) : P (V.step p) := P.inf (P.inf (h.2 _).1 (h.2 _).2.1) (h.2 _).2.2

theorem Near.rk_step (h : V.Near δ) (p : 0 < δ) (l : t ≤ δ⁻¹) (a c) :
    |exc (V.step (t, a, c)) V.zero / V.unit - max (t - max a 0 - max c 0) 0| ≤ δ := by
  have e : V.step (t, a, c) = V.step (t, max a 0, max c 0) := by
    have := h.le t; simp only [step, h.anti_x.map_sup, h.anti_m.map_sup]; order
  have i := (inv_pos.2 p).le; have u := h.unit_pos; have a0 := le_max_right a 0; have c0 := le_max_right c 0
  rw [e]; generalize max a 0 = a at *; generalize max c 0 = c at *
  rcases le_total (a + c) t with s | s
  · exact h.rk_near t ⟨by linarith, l⟩ a ⟨a0, by linarith⟩ c ⟨c0, by linarith⟩
  have := h.rk_near (max t 0) (by simp [l, p.le]) (min a δ⁻¹) (by simp [a0, p.le]) (min c δ⁻¹) (by simp [c0, p.le])
  rw [max_eq_right (a := _ - _) (by clear this e; generalize δ⁻¹ = d at *; grind)] at this; rw [max_eq_right (by linarith)]
  rw [sub_zero, abs_of_nonneg (div_nonneg (by simp) u.le)] at this ⊢
  exact le_trans (div_le_div_of_nonneg_right (excess_mono₃ (inf_le_inf (inf_le_inf (h.mono (by simp)) (h.anti_x (by simp))) (h.anti_m (by simp))) le_rfl) u.le) this

end Rough

namespace Tripod
section
variable {a z : Ω.Sub ι} {b z' : Ω.Sub κ}

omit [Tensor Ω] in
theorem tens_sup_null (l : z ≤ a) (l' : z' ≤ b) : a.tens b ⊔ (z.left κ ⊔ z'.right ι) = (a.left κ ⊔ z'.right ι) ⊓ (z.left κ ⊔ b.right ι) := by
  rw [sup_comm (a.left κ), sup_inf_assoc_of_le _ (le_sup_of_le_right (by gcongr)), inf_comm, sup_inf_assoc_of_le _ (by gcongr), tens]; ac_rfl

theorem excess_tensor_eq_mul (o : On S a) (p : On S z) (o' : On Sᶜ b) (p' : On Sᶜ z') : exc (a.tens b) (z.left κ ⊔ z'.right ι) = exc a z * exc b z' := by
  have : a.tens b ⊔ (z.left κ ⊔ z'.right ι) = (a ⊔ z).tens (b ⊔ z') ⊔ (z.left κ ⊔ z'.right ι) := by
    rw [sup_tens (by indep) (by indep), tens_sup (by indep) (by indep)]; simp only [tens]; order
  have r := rk_sup_add_inf ((a ⊔ z).left κ ⊔ z'.right ι) (z.left κ ⊔ (b ⊔ z').right ι)
  rw [sup_sup_sup_comm, sup_eq_left.2 (by gcongr; simp : z.left κ ≤ (a ⊔ z).left κ), sup_eq_right.2 (by gcongr; simp : z'.right ι ≤ (b ⊔ z').right ι)] at r
  rw [exc, this, tens_sup_null le_sup_right le_sup_right, rk_left_sup_right (by indep), exc, exc]
  rw [rk_left_sup_right (by indep), rk_left_sup_right (by indep), rk_left_sup_right (by indep)] at r; linarith

end

variable (Ω ι) in
structure RankedSubquotient where
  (bot top : Ω.Sub ι)
  unit : ℝ
  cls : Class Ω
  le : bot ≤ top
  pos : 0 < unit
  mem_bot : cls bot
  mem_top : cls top

namespace RankedSubquotient
variable (E : RankedSubquotient Ω ι)

@[ext] structure Sub where
  val : Ω.Sub ι
  mem : E.cls val
  ge : E.bot ≤ val
  le : val ≤ E.top

instance : Lattice E.Sub where
  __ := PartialOrder.lift Sub.val fun _ _ => Sub.ext
  sup a b := ⟨a.1 ⊔ b.1, E.cls.sup a.2 b.2, le_sup_of_le_left a.3, sup_le a.4 b.4⟩
  inf a b := ⟨a.1 ⊓ b.1, E.cls.inf a.2 b.2, le_inf a.3 b.3, inf_le_of_left_le a.4⟩
  le_sup_left a _ := le_sup_left (a := a.1)
  le_sup_right a _ := le_sup_right (a := a.1)
  sup_le a _ _ := sup_le (a := a.1)
  inf_le_left a _ := inf_le_left (a := a.1)
  inf_le_right a _ := inf_le_right (a := a.1)
  le_inf a _ _ := le_inf (c := a.1)

instance : BoundedOrder E.Sub where
  bot := ⟨_, E.mem_bot, le_rfl, E.le⟩
  top := ⟨_, E.mem_top, E.le, le_rfl⟩
  bot_le a := a.3
  le_top a := a.4

instance : RankLattice E.Sub where
  rk a := (rk a.1 - rk E.bot) / E.unit
  rk_bot := div_eq_zero_iff.2 (.inl (sub_self _))
  rk_sup_add_inf a b := by change (rk (a.1 ⊔ b.1) - _) / _ + (rk (a.1 ⊓ b.1) - _) / _ = _; linear_combination rk_sup_add_inf a.1 b.1 / E.unit
  rk_strictMono a b l := div_lt_div_of_pos_right (sub_lt_sub_right (rk_strictMono (a := a.1) (b := b.1) l) _) E.pos

variable {E} (a b : E.Sub)
omit [Tensor Ω] in @[simp] theorem val_sup : (a ⊔ b).1 = a.1 ⊔ b.1 := rfl
omit [Tensor Ω] in @[simp] theorem val_inf : (a ⊓ b).1 = a.1 ⊓ b.1 := rfl
omit [Tensor Ω] in theorem le_def : a ≤ b ↔ a.1 ≤ b.1 := .rfl
theorem rk_eq : rk a = exc a.1 E.bot / E.unit := by rw [excess_of_ge₂ a.3]; rfl
theorem exc_eq_div_unit : exc a b = exc a.1 b.1 / E.unit := by rw [exc, rk_eq, rk_eq, excess_of_ge₂ (a ⊔ b).3, excess_of_ge₂ b.3, exc, val_sup]; ring

end RankedSubquotient

def bandTolerance (T : ℝ) (k : ℕ) : ℝ := min T⁻¹ (min (T * ((12 * k ^ 2 : ℕ) : ℝ)⁻¹ ^ 2) (T ^ 2 * (k : ℝ)⁻¹ ^ 2))

theorem tolerance_pos₂ (p : 0 < T) (q : 0 < k) : 0 < bandTolerance T k := by unfold bandTolerance; positivity
theorem le_inv_tolerance (p : 0 < T) (q : 0 < k) : T ≤ (bandTolerance T k)⁻¹ := le_inv_of_le_inv₀ (tolerance_pos₂ p q) (min_le_left ..)
theorem tolerance_le₂ : bandTolerance T k ≤ T ^ 2 * (k : ℝ)⁻¹ ^ 2 := min_le_of_right_le (min_le_right ..)
theorem mesh : 12 * ((12 * k ^ 2 : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ ^ 2 := by push_cast; ring

variable (T k S V) in
structure Cut : Prop where
  pos : 0 < T
  k_pos : 0 < k
  sites : V.In (On S)
  near : V.Near (bandTolerance T k)

namespace Cut
variable (u : Cut S V T k) (v : Cut Sᶜ V' T k)

abbrev toRankedSubquotient : RankedSubquotient Ω ι := ⟨V.zero, V.A T, V.unit * T, On S, u.near.le_A T, mul_pos u.near.unit_pos u.pos, u.sites.1, (u.sites.2 T).1⟩

def leg : Leg (12 * k ^ 2) u.toRankedSubquotient.Sub :=
  have h := u.near.toValid; have m : Monotone fun t => T * t := monotone_id.const_mul u.pos.le
  let f Y (o : On S Y) (l : V.zero ≤ Y) : u.toRankedSubquotient.Sub := ⟨V.A T ⊓ Y, Class.inf _ (u.sites.2 T).1 o, le_inf (h.le_A T) l, inf_le_left⟩
  { A t := f (V.A (T * t)) (u.sites.2 _).1 (h.le_A _)
    x t := f (V.x (T * t)) (u.sites.2 _).2.1 (h.zero_x _)
    m t := f (V.m (T * t)) (u.sites.2 _).2.2 (h.zero_m _)
    mono _ _ l := inf_le_inf_left _ (h.mono (m l))
    anti_x _ _ l := inf_le_inf_left _ (h.anti_x (m l))
    anti_m _ _ l := inf_le_inf_left _ (h.anti_m (m l))
    A_one := RankedSubquotient.Sub.ext (inf_eq_left.2 (by simp))
    x_zero := RankedSubquotient.Sub.ext (inf_eq_left.2 (h.le_x (by simp)))
    m_zero := RankedSubquotient.Sub.ext (inf_eq_left.2 (h.le_m (by simp)))
    near {t} l a c := by
      have p := u.pos; replace l := mul_le_of_le_one_right p.le l
      have := (u.near.rk_step (tolerance_pos₂ p u.k_pos) (l.trans (le_inv_tolerance p u.k_pos)) (T * a) (T * c)).trans (min_le_of_right_le (min_le_left ..))
      have e (a) : max (T * a) 0 = T * max a 0 := by simp [mul_max_of_nonneg, p.le]
      refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ this) p
      nth_rw 1 [← abs_of_pos p]; simp only [← abs_mul, e, ← mul_sub, RankedSubquotient.rk_eq, RankedSubquotient.val_inf, f]
      rw [show V.A T ⊓ _ ⊓ _ ⊓ _ = V.step (T * t, T * a, T * c) by have := h.mono l; simp only [Rough.step]; clear * - this; order]
      congr 1; field_simp }

@[simp] theorem val_A (t) : (u.leg.A t).1 = V.A T ⊓ V.A (T * t) := rfl
@[simp] theorem val_x (t) : (u.leg.x t).1 = V.A T ⊓ V.x (T * t) := rfl
@[simp] theorem val_m (t) : (u.leg.m t).1 = V.A T ⊓ V.m (T * t) := rfl
theorem val_A' (l : t ≤ 1) : (u.leg.A t).1 = V.A (T * t) := inf_eq_right.2 (u.near.mono (mul_le_of_le_one_right u.pos.le l))

abbrev prod : RankedSubquotient Ω (ι × κ) :=
  ⟨V.null V', (V.A T).tens (V'.A T) ⊔ V.null V', V.unit * T * (V'.unit * T), ⊤, le_sup_right, mul_pos u.toRankedSubquotient.pos v.toRankedSubquotient.pos, trivial, trivial⟩

variable {u v}
def mul (a : u.toRankedSubquotient.Sub) (b : v.toRankedSubquotient.Sub) : (u.prod v).Sub := ⟨a.1.tens b.1 ⊔ V.null V', trivial, le_sup_right, by grw [a.4, b.4]⟩

theorem rk_mul (a : u.toRankedSubquotient.Sub) (b : v.toRankedSubquotient.Sub) : rk (mul a b) = rk a * rk b := by
  rw [RankedSubquotient.rk_eq, RankedSubquotient.rk_eq, RankedSubquotient.rk_eq, div_mul_div_comm, ← excess_tensor_eq_mul a.2 u.sites.1 b.2 v.sites.1]; simp [mul, exc, Rough.null]

theorem mul_inf_mul (a : u.toRankedSubquotient.Sub) (b : v.toRankedSubquotient.Sub) : mul a ⊤ ⊓ mul ⊤ b = mul a b := by
  ext1; have x : a.1.left κ ≤ (⊤ : u.toRankedSubquotient.Sub).1.left κ := by gcongr; exact a.4
  have y : b.1.right ι ≤ (⊤ : v.toRankedSubquotient.Sub).1.right ι := by gcongr; exact b.4
  have e (a : u.toRankedSubquotient.Sub) (b : v.toRankedSubquotient.Sub) : (mul a b).1 = _ := tens_sup_null a.3 b.3
  simp only [RankedSubquotient.val_inf, e]; order

def hom {α γ : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice γ] [BoundedOrder γ] [RankLattice γ] (f : α → γ) {q : ℝ}
    (s : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (r : ∀ a, rk (f a) = rk a * q) (t : f ⊤ = ⊤) : BoundedLatticeHom α γ :=
  ⟨⟨⟨f, s⟩, fun a b => eq_of_le_of_rk_le ((Monotone.of_map_sup s).map_inf_le a b) <| by
    have := rk_sup_add_inf (f a) (f b); simp only [← s, r] at this ⊢; linear_combination this - q * rk_sup_add_inf a b⟩, t,
    rk_eq_zero.1 (by simp [r, rk_bot])⟩

variable (u v)
def plane : Plane (12 * k ^ 2) u.toRankedSubquotient.Sub v.toRankedSubquotient.Sub (u.prod v).Sub where
  pos := by have := u.k_pos; positivity
  U := u.leg
  V := v.leg
  l := hom (mul · ⊤) (fun a b => RankedSubquotient.Sub.ext <| by
    have o := (⊤ : v.toRankedSubquotient.Sub).2; simp only [mul, RankedSubquotient.val_sup, sup_tens (On.indep_compl a.2 o) (On.indep_compl b.2 o)]; order) (rk_mul · ⊤) rfl
  r := hom (mul ⊤) (fun a b => RankedSubquotient.Sub.ext <| by
    have o := (⊤ : u.toRankedSubquotient.Sub).2; simp only [mul, RankedSubquotient.val_sup, tens_sup (On.indep_compl o a.2) (On.indep_compl o b.2)]; order)
    (fun b => (rk_mul ⊤ b).trans (mul_comm ..)) rfl
  rk_inf a b := (congrArg rk (mul_inf_mul a b)).trans (rk_mul a b)

@[simp] theorem plane_U : (u.plane v).U = u.leg := rfl
@[simp] theorem plane_V : (u.plane v).V = v.leg := rfl
theorem val_l (a) : ((u.plane v).l a).1 = a.1.tens (V'.A T) ⊔ V.null V' := rfl
theorem val_r (b) : ((u.plane v).r b).1 = (V.A T).tens b.1 ⊔ V.null V' := rfl
theorem val_l_r (a b) : ((u.plane v).l a ⊓ (u.plane v).r b).1 = a.1.tens b.1 ⊔ V.null V' := congrArg (·.1) (mul_inf_mul a b)

def ind (Y : Ω.Sub (ι × κ)) : (u.prod v).Sub := ⟨(Y ⊔ V.null V') ⊓ (u.prod v).top, trivial, le_inf le_sup_right le_sup_right, inf_le_right⟩

theorem le_ind {a b Y} (l : a.val.tens b.val ≤ Y) : (u.plane v).l a ⊓ (u.plane v).r b ≤ u.ind v Y :=
  (RankedSubquotient.le_def ..).2 (le_inf ((u.val_l_r v a b).trans_le (sup_le_sup_right l _)) (RankedSubquotient.Sub.le _))

theorem ind_le {Y y z} {a : u.toRankedSubquotient.Sub} {b : v.toRankedSubquotient.Sub} (o : On S y) (o' : On Sᶜ z) (e : a.1 = V.A T ⊓ y) (e' : b.1 = V'.A T ⊓ z)
    (l : Y ≤ y.left κ ⊔ z.right ι) : u.ind v Y ≤ (u.plane v).l a ⊔ (u.plane v).r b := by
  have p : a.1 ≤ y := e.trans_le inf_le_right; have q : b.1 ≤ z := e'.trans_le inf_le_right
  have n : V.null V' ≤ y.left κ ⊔ z.right ι := by unfold Rough.null; gcongr; exacts [a.3.trans p, b.3.trans q]
  refine le_of_le_of_eq (b := u.ind v (y.left κ ⊔ z.right ι)) (inf_le_inf_right _ (sup_le_sup_right l _)) (eq_of_le_of_rk_le (sup_le ?_ ?_) ?_).symm
  · simpa using u.le_ind v (a := a) (b := ⊤) (le_sup_of_le_left (inf_le_of_left_le (by gcongr)))
  · simpa using u.le_ind v (a := ⊤) (b := b) (le_sup_of_le_right (inf_le_of_right_le (by gcongr)))
  have : exc ⊤ (u.ind v (y.left κ ⊔ z.right ι)) = exc ⊤ a * exc ⊤ b := by
    have k {ι : Type} [Finite ι] (X Y : Ω.Sub ι) : exc X (X ⊓ Y) = exc X Y := by simp [excess_eq_rank_sub_rank_inf₂]
    rw [RankedSubquotient.exc_eq_div_unit, RankedSubquotient.exc_eq_div_unit, RankedSubquotient.exc_eq_div_unit, div_mul_div_comm, e, e']; congr 1
    change exc (_ ⊔ V.null V') (_ ⊓ (_ ⊔ V.null V')) = exc (V.A T) _ * exc (V'.A T) _
    rw [inf_comm, k, k, k, ← excess_tensor_eq_mul (u.sites.2 T).1 o (v.sites.2 T).1 o', sup_eq_left.2 n, exc, sup_assoc, sup_eq_right.2 n]; rfl
  have r := (u.plane v).rk_l ⊤; simp only [excess_of_ge₂ le_top, map_top] at this r; rw [Plane.rk_sup]; linarith

variable [Complete Ω]

theorem ind_total {y z} {a : ℝ → u.toRankedSubquotient.Sub} {b : ℝ → v.toRankedSubquotient.Sub} (o : ∀ t, On S (y t)) (o' : ∀ t, On Sᶜ (z t))
    (e : ∀ t, (a t).1 = V.A T ⊓ y (T * t)) (e' : ∀ t, (b t).1 = V'.A T ⊓ z (T * t)) (h : Monotone y ∧ Monotone z ∨ Antitone y ∧ Antitone z) (t) :
    (∀ s ∈ Icc 0 t, (u.plane v).l (a s) ⊓ (u.plane v).r (b (t - s)) ≤ u.ind v (total y z (T * t))) ∧
      u.ind v (total y z (T * t)) ≤ stair (12 * k ^ 2) (fun s => (u.plane v).l (a s)) (fun s => (u.plane v).r (b s)) t := by
  have p := u.pos.le
  have key (s) : u.ind v (total y z (T * t)) ≤ (u.plane v).l (a s) ⊔ (u.plane v).r (b (t - s)) := u.ind_le v (o _) (o' _) (e _) (e' _) <|
    have l : Monotone fun X : Ω.Sub ι => X.left κ := fun _ _ _ => by dsimp only; gcongr
    have r : Monotone fun X : Ω.Sub κ => X.right ι := fun _ _ _ => by dsimp only; gcongr
    Flag.lub_le fun c => mul_sub T t s ▸ box_le (y := fun s => (y s).left κ) (z := fun s => (z s).right ι)
      (h.imp (.imp l.comp r.comp) (.imp l.comp_antitone r.comp_antitone)) c (T * s) (T * t)
  refine ⟨fun s m => u.le_ind v (le_trans ?_ (Flag.le_lub _ ⟨T * s, mul_nonneg p m.1, by grw [m.2]⟩)),
    Finset.le_inf fun s _ => le_inf (key s) (by simpa [sup_comm] using key (t - s))⟩
  rw [e, e', mul_sub]; gcongr <;> exact inf_le_right

theorem ind_R (m : t ∈ Icc 0 1) : u.ind v (total V.A V'.A (T * t)) ≤ (u.plane v).R t ∧
    exc ((u.plane v).R t) (u.ind v (total V.A V'.A (T * t))) ≤ 2 * (k : ℝ)⁻¹ ^ 2 := by
  obtain ⟨a, b : _ ≤ (u.plane v).R t⟩ :=
    u.ind_total v (fun t => (u.sites.2 t).1) (fun t => (v.sites.2 t).1) u.val_A v.val_A (.inl ⟨u.near.mono, v.near.mono⟩) t
  exact ⟨b, by linarith [excess_of_ge₂ b, (u.plane v).tri_le_rk m.2 a, (u.plane v).rk_R_le m.2, mesh (k := k)]⟩

theorem ind_X (m : t ∈ Icc 0 1) : u.ind v (total V.x V'.x (T * t)) ≤ (u.plane v).X t ∧
    exc ((u.plane v).X t) (u.ind v (total V.x V'.x (T * t))) ≤ 2 * (k : ℝ)⁻¹ ^ 2 := by
  obtain ⟨a, b : _ ≤ (u.plane v).X t⟩ :=
    u.ind_total v (fun t => (u.sites.2 t).2.1) (fun t => (v.sites.2 t).2.1) u.val_x v.val_x (.inr ⟨u.near.anti_x, v.near.anti_x⟩) t
  have := (u.plane v).swap.rk_M_le m; rw [Plane.swap_M] at this
  exact ⟨b, by linarith [excess_of_ge₂ b, (u.plane v).swap.sub_tri_le_rk m a, mesh (k := k)]⟩

theorem ind_M (m : t ∈ Icc 0 1) : u.ind v (total V.m V'.m (T * t)) ≤ (u.plane v).M t ∧
    exc ((u.plane v).M t) (u.ind v (total V.m V'.m (T * t))) ≤ 2 * (k : ℝ)⁻¹ ^ 2 := by
  obtain ⟨a, b : _ ≤ (u.plane v).M t⟩ :=
    u.ind_total v (fun t => (u.sites.2 t).2.2) (fun t => (v.sites.2 t).2.2) u.val_m v.val_m (.inr ⟨u.near.anti_m, v.near.anti_m⟩) t
  exact ⟨b, by linarith [excess_of_ge₂ b, (u.plane v).sub_tri_le_rk m a, (u.plane v).rk_M_le m, mesh (k := k)]⟩

theorem total_le (l : t ≤ 1) : total V.A V'.A (T * t) ≤ (u.prod v).top := le_sup_of_le_left <| Flag.lub_le fun ⟨a, p, q⟩ => by
  have := mul_le_of_le_one_right u.pos.le l
  gcongr; exacts [u.near.mono (by linarith), v.near.mono (by linarith)]

include u in
theorem tri_mul (t c) : max (T * t - T * c) 0 ^ 2 / 2 = T ^ 2 * tri (t - c) := by
  rw [tri, ← mul_div_assoc, ← mul_pow, mul_max_of_nonneg _ _ u.pos.le, mul_sub, mul_zero]

omit [Complete Ω] in
theorem excess_val_div_unit (Y Z : (u.prod v).Sub) : exc Y.1 Z.1 / (V.unit * V'.unit) = T ^ 2 * exc Y Z := by
  have := u.pos; rw [RankedSubquotient.exc_eq_div_unit]; dsimp only; field_simp

theorem isStep {G} (g : Rough.IsGraph (bandTolerance T k) V V' G) (m : c ∈ Icc 0 1) : (u.plane v).IsStep k (u.ind v (G (T * c))) c := by
  refine ⟨u.k_pos, mesh.le, m, fun {t} m' => ?_⟩
  have p := u.pos; have q := (mul_pos u.near.unit_pos v.near.unit_pos).le
  have mem {t} (m : t ∈ Icc 0 1) : T * t ∈ Icc 0 (bandTolerance T k)⁻¹ := ⟨mul_nonneg p.le m.1, (mul_le_of_le_one_right p.le m.2).trans (le_inv_tolerance p u.k_pos)⟩
  obtain ⟨a, b, d⟩ := g.2 _ (mem m') _ (mem m); simp only [u.tri_mul, bot_sup_eq] at a b d; generalize G (T * c) = G at *
  have key {Y Z} (l : u.ind v Y ≤ Z) (h : exc G (Y ⊔ V.null V') / (V.unit * V'.unit) ≤ T ^ 2 * tri (t - c) + bandTolerance T k) :
      exc (u.ind v G) Z ≤ tri (t - c) + (k : ℝ)⁻¹ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (pow_pos p 2); grw [mul_add, ← tolerance_le₂, ← h, ← l, ← excess_val_div_unit]; gcongr 1
    exact (excess_inf_right_le ..).trans (by simpa using excess_sup_right_le G (Y ⊔ V.null V') (V.null V'))
  refine ⟨le_of_mul_le_mul_left ?_ (pow_pos p 2), key (u.ind_X v m').1 b, key (u.ind_M v m').1 d⟩
  grw [mul_sub, ← tolerance_le₂, a, ← (u.ind_R v m').1, ← excess_bot₂, ← excess_val_div_unit]; gcongr 1
  exact excess_mono₃ (by have := u.total_le v m'.2; simp only [ind, RankedSubquotient.val_inf] at this ⊢; clear * - this; order) le_rfl

theorem close {G : ℝ → (u.prod v).Sub} (g : Antitone G) (f : ∀ c ∈ grid k, ∀ t ∈ grid k, (u.plane v).Fits e (G c) c t)
    (l : T ^ 2 * (e + 4 * (k : ℝ)⁻¹) ≤ T⁻¹) : V.Close T⁻¹ V' := by
  have p := u.pos; have d := tolerance_pos₂ p u.k_pos; have q := (mul_pos u.near.unit_pos v.near.unit_pos).le
  refine Rough.IsGraph.close (G := fun c => (G (c / T)).1) ⟨fun _ _ l => g (by gcongr), fun t x c y => ?_⟩ ⟨S, u.sites, v.sites⟩
    (u.near.of_le d (min_le_left ..)) (v.near.of_le d (min_le_left ..))
  have mem {t} (m : t ∈ Icc 0 T⁻¹⁻¹) : ∃ s ∈ Icc 0 1, T * s = t :=
    ⟨t / T, ⟨div_nonneg m.1 p.le, (div_le_one p).2 (by simpa using m.2)⟩, mul_div_cancel₀ _ p.ne'⟩
  obtain ⟨t, m, rfl⟩ := mem x; obtain ⟨c, m', rfl⟩ := mem y; obtain ⟨a, b, d⟩ := Plane.fits_of_grid u.k_pos g f m' m
  simp only [u.tri_mul, bot_sup_eq, mul_div_cancel_left₀ _ p.ne']; generalize G c = G at *; have s := Leg.sq_le (n := k)
  have key {Y Z} (n : exc Z (u.ind v Y) ≤ 2 * (k : ℝ)⁻¹ ^ 2) (h : exc G Z ≤ tri (t - c) + (e + 2 * (k : ℝ)⁻¹)) :
      exc G.1 (Y ⊔ V.null V') / (V.unit * V'.unit) ≤ T ^ 2 * tri (t - c) + T⁻¹ := by
    grw [← show (u.ind v Y).1 ≤ Y ⊔ V.null V' from inf_le_left, excess_val_div_unit, ← l, ← mul_add]; gcongr
    linarith [excess_triangle₄ G Z (u.ind v Y)]
  refine ⟨?_, key (u.ind_X v m).2 b, key (u.ind_M v m).2 d⟩
  have n := (u.ind_R v m).2; generalize total V.A V'.A (T * t) = Y at *
  have : exc (G ⊓ u.ind v Y).1 (⊥ : (u.prod v).Sub).1 ≤ exc (G.1 ⊓ Y) (V.zero.left κ ⊔ V'.zero.right ι) :=
    (excess_mono₃ ((inf_le_inf_left _ inf_le_left).trans (inf_sup_assoc_of_le _ G.3).ge) (sup_idem _).le).trans (excess_sup_right_le ..)
  grw [← this, excess_val_div_unit, ← l, ← mul_sub, excess_bot₂]; gcongr
  linarith [rk_le_rk_add_excess (G ⊓ (u.plane v).R t) (G ⊓ u.ind v Y), excess_inf_inf G ((u.plane v).R t) G (u.ind v Y), excess_self₃ G]

end Cut
end Tripod
end GaussianFoundations.Moduli
