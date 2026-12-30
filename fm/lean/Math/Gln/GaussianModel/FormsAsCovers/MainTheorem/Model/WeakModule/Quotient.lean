import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.ThickQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Subquotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.RowExtension

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Summit.Near
open GaussianFoundations.TestsBoundedBy (odd spare)

variable {P F L S α : Type} [Divisors P] [OpField F] [OpField L] [Ring S] [Fintype α] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b v : Deg H} {G : Degrees H}
  {θ η r : ℝ} {n : Deg H → ℕ} {sec : (P → ℝ) → AddSubgroup S}

local notation "𝐡" => Tests.Space.polar H

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable (F n) in
structure Flag where
  (E W B : ∀ a : Deg H, Matrix (Fin (n a)) (Fin (n a)) F)
  idem (a : Deg H) : E a * E a = E a
  reg (a : Deg H) : (1 - E a) * W a * B a * ((1 - E a) * W a) = (1 - E a) * W a

namespace Flag
variable (f : Flag F n)

@[simps] def map (φ : F →+* L) : Flag L n := ⟨(f.E · |>.map φ), (f.W · |>.map φ), (f.B · |>.map φ), fun a => by rw [← Matrix.map_mul, f.idem],
  fun a => by simpa only [_root_.map_mul, _root_.map_sub, _root_.map_one] using! congrArg φ.mapMatrix (f.reg a)⟩

structure In (R : Rows F G n sec) : Prop where
  isConvex {a : Deg H} : G a → IsConvex a.1
  low : R.Keeps (Mx.img <| f.E ·)
  high : R.Keeps (Mx.img <| f.W ·)

def act (M : Matrix (Fin (n b)) (Fin (n a)) F) := (1 - f.E b) * M * (f.W a * f.B a)

theorem map_act (φ : F →+* L) (M : Matrix (Fin (n b)) (Fin (n a)) F) : (f.map φ).act (M.map φ) = (f.act M).map φ := by
  simp [act, Matrix.map_mul, Matrix.map_sub _ (_root_.map_sub φ)]

namespace In
variable {f} {R : Rows F G n sec} (h : f.In R) {s : S}
include h

theorem factor {W : ∀ a, Matrix (Fin (n a)) (Fin (n a)) F} (k : R.Keeps (Mx.img <| W ·)) (m : s ∈ sec ↑(b - a)) : ∃ C : Matrix (Fin (n b)) (Fin (n a)) F, R.act a b s * W a = W b * C := by
  by_cases g : G a ∧ G b; swap; exact ⟨0, by simp [R.off s g]⟩
  exact Mx.img_le_img.1 (by rintro _ ⟨v, rfl⟩; simpa using k.mem (h.isConvex g.1) (h.isConvex g.2) m ⟨v, rfl⟩)

theorem absorb (m : s ∈ sec ↑(b - a)) : (1 - f.E b) * R.act a b s * (1 - f.E a) = (1 - f.E b) * R.act a b s := by
  obtain ⟨C, e⟩ := h.factor h.low m
  rw [Matrix.mul_sub, Matrix.mul_assoc _ _ (f.E a), e, ← Matrix.mul_assoc, one_sub_mul, f.idem]; simp

theorem comm (m : s ∈ sec ↑(b - a)) : f.act (R.act a b s) * ((1 - f.E a) * f.W a) = (1 - f.E b) * R.act a b s * f.W a := by
  rw [act, ← h.absorb m]; simpa only [Matrix.mul_assoc] using congrArg (fun x : Matrix (Fin (n a)) (Fin (n a)) F => (1 - f.E b) ⬝ R.act a b s ⬝ x) (f.reg a)

@[simps] def rows : Rows F G n sec where
  act a b s := f.act (R.act a b s)
  add m k := by simp only [act, R.add m k, Matrix.mul_add, Matrix.add_mul]
  mul {a b c s t} g m k := by
    obtain ⟨C, e⟩ := h.factor h.high m
    rw [← R.mul g m k]
    simpa only [act, Matrix.mul_assoc, ← Matrix.mul_assoc (R.act a b s), e] using congrArg (· * (C * f.B a)) (h.comm k)
  off s g := by simp [act, R.off s g]
  one := R.one

theorem le_rk (m : s ∈ sec ↑(a + v - a)) (k : R.dim a ≤ Mx.rk (R.act a (a + v) s) + r) (g : G a) (l : Mx.rk (f.E (a + v)) ≤ Mx.rk (f.E a) + η) :
    h.rows.dim a ≤ Mx.rk (h.rows.act a (a + v) s) + (r + η) := by
  have x := rk_frobenius ((1 - f.E (a + v)) * R.act a (a + v) s) ((1 - f.E a) * R.act a a 1) (f.W a * f.B a)
  have y := rk_frobenius (1 - f.E a) (R.act a a 1) (f.E a)
  have z := Mx.rk_add_le ((1 - f.E (a + v)) * R.act a (a + v) s) (f.E (a + v) * R.act a (a + v) s)
  rw [← Matrix.mul_assoc _ (1 - f.E a), h.absorb m, Matrix.mul_assoc _ (R.act a (a + v) s), R.mul_one m] at x
  rw [Matrix.mul_assoc, h.low.one_mul (h.isConvex g), one_sub_mul _ (f.E a), f.idem, sub_self, Mx.rk_zero] at y
  rw [← Matrix.add_mul, sub_add_cancel, Matrix.one_mul] at z
  simp only [Rows.dim, rows_act, act] at k ⊢
  linarith [Mx.rk_mul_le_left (f.E (a + v)) (R.act a (a + v) s)]

theorem kernels (k : R.Kernels a v r) (g : G a) (l : Mx.rk (f.E (a + v)) ≤ Mx.rk (f.E a) + η) : h.rows.Kernels a v (r + η) := fun s m u =>
  h.le_rk (by rwa [add_sub_cancel_left]) (k s m u) g l

end In

end Flag

theorem Invariant.closure {U : Submodule Fᵐᵒᵖ (α → F)} (h : Invariant U) : Invariant (Rk.closure U) := fun g v m => by
  obtain ⟨W, e⟩ := Mx.exists_eq_img (saturated_iff_fg.1 (Rk.closed_closure U))
  have turn (g : 𝔖) (W : Matrix α α F) u : (g • W) *ᵥ (g • u) = g • (W *ᵥ u) := funext fun _ => by simp [mulVec, dotProduct, Finset.smul_sum]
  obtain ⟨u, rfl⟩ := ((Rk.closure_mono (X := U) (Y := Mx.img ((spare g)⁻¹ • W)) fun v m => let ⟨u, q⟩ := e.le (Rk.le_closure _ (h g v m))
    ⟨_, (turn (spare g)⁻¹ W u).trans (inv_smul_eq_iff.2 q)⟩).trans (saturated_iff_fg.2 (Mx.fg_img ((spare g)⁻¹ • W))).closure_eq.le) m
  exact e.ge ⟨spare g • u, by rw [Mx.lin_apply, Mx.lin_apply, ← turn, smul_inv_smul]⟩

namespace Action
variable [Consts Y.C F] (A : Action G (emb Y.C F)) (Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (A.n a) → F)) {s : Y.Ring}

def minus (b : Deg H) : Submodule Fᵐᵒᵖ (Fin (A.n b) → F) := Rk.closure (⨆ (a) (_ : ∃ θ > (0 : ℝ), b = a + θ • 𝐡), (A.plus Z a).map (Mx.lin (A.R.act a b 1)))

structure Follows {E : Tests.Filtration (convex P) d S} (φ : F →+* L) (N : Rows L G A.n E.sec) : Prop where
  one {a b : Deg H} : a.1 ≤ b.1 → N.act a b 1 = (A.R.act a b 1).map φ
  keeps {W : ∀ a, Matrix (Fin (A.n a)) (Fin (A.n a)) F} : (∀ a i j, Lies (.range TestsBoundedBy.odd) (W a i j)) → A.R.Keeps (Mx.img <| W ·) →
    (∀ ⦃b : Deg H⦄, IsConvex b.1 → G b → ∀ ε > 0, ∃ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (W (b + θ • 𝐡)) ≤ Mx.rk (W b) + ε) → N.Keeps fun a => Mx.img ((W a).map φ)

structure Truth {Y' : X.Over} (φ : F →+* Y'.C) (N : Rows Y'.C G A.n Y'.all.sec) : Prop extends A.Follows φ N where
  odd {x : F} : Lies (.range odd) x → Lies (.range odd) (φ x)
  const {a : Deg H} (c) : N.act a a (Y'.const c) = ev (UltraPower.mk late c) • N.act a a 1

variable {A Z}

theorem mem_minus {v} (p : 0 < θ) (e : b = a + θ • 𝐡) (m : v ∈ A.plus Z a) : A.R.act a b 1 *ᵥ v ∈ A.minus Z b :=
  Rk.le_closure _ (Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ⟨θ, p, e⟩ ⟨v, m, rfl⟩))

theorem minus_le {U} (s : Saturated U) (h : ∀ a, ∀ θ > (0 : ℝ), b = a + θ • 𝐡 → ∀ v ∈ A.plus Z a, A.R.act a b 1 *ᵥ v ∈ U) : A.minus Z b ≤ U :=
  (Rk.closure_mono (iSup₂_le fun a ⟨θ, p, e⟩ => Submodule.map_le_iff_le_comap.2 (h a θ p e))).trans s.closure_eq.le

namespace IsSub
variable (k : A.IsSub Z) (cv : ∀ {a}, G a → IsConvex a.1) (big : X.IsBig H)
include k cv big

theorem minus_le : A.minus Z b ≤ Z b := Action.minus_le (k.2 b) fun a _ p e _ m => by
  by_cases g : G a
  exacts [(k.2 b).closure_eq.le (plus_le k.1 big (cv g) p e m), by simp [A.R.off _ (g ·.1)]]

theorem eventually_minus {ε : ℝ} (p : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, Rk (A.minus Z b) ((A.plus Z (Over.lower b θ)).map (Mx.lin (A.R.act _ b 1))) ≤ .ofReal ε := by
  let U θ := (A.plus Z (Over.lower b θ)).map (Mx.lin (A.R.act _ b 1))
  have anti {θ η : ℝ} (p : 0 < θ) (l : θ < η) : U η ≤ U θ := by
    rintro _ ⟨v, m, rfl⟩
    have e : Over.lower b θ = Over.lower b η + (η - θ) • 𝐡 := by unfold Model.Over.lower; module
    exact ⟨_, (keeps_plus k.1 big).all cv (one_mem big (sub_pos.2 l) e) m, (Rows.mulVec_mul (fun g _ => e ▸ G.up g (sub_pos.2 l)) (one_mem big (sub_pos.2 l) e)
      (one_mem big p (sub_add_cancel ..).symm) v).trans (by rw [mul_one]; rfl)⟩
  have le {θ} (p : 0 < θ) : U θ ≤ A.minus Z b := Submodule.map_le_iff_le_comap.2 fun _ => mem_minus p (sub_add_cancel ..).symm
  obtain ⟨η, z, l⟩ : ∃ η > 0, length (A.minus Z b) - length (U η) ≤ ε := by
    by_contra! no
    have : Rk (A.minus Z b) ⊥ ≤ .ofReal (length (A.minus Z b) - ε) := by
      nth_rw 1 [Action.minus, Rk.closure_left, iSup_subtype']
      refine Free.Rk_iSup_le fun t => ?_
      obtain ⟨θ, l, z⟩ := ((eventually_all.2 fun i : t => show ∀ᶠ θ in 𝓝[>] 0, (A.plus Z i.1.1).map (Mx.lin (A.R.act _ b 1)) ≤ U θ by
        obtain ⟨⟨a, η, p, e⟩, -⟩ := i; obtain rfl := eq_sub_of_add_eq e.symm
        exact mem_of_superset (Ioo_mem_nhdsGT p) fun _ m => anti m.1 m.2).and self_mem_nhdsWithin).exists
      exact (Rk.mono_left (iSup_le l)).trans ((ENNReal.ofReal_toReal (Rk.ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (show length (U θ) ≤ _ by linarith [no θ z])))
    linarith [show length (A.minus Z b) ≤ _ from ENNReal.toReal_le_of_le_ofReal (by linarith [no 1 one_pos, length_nonneg (U := U 1)]) this]
  exact mem_of_superset (Ioo_mem_nhdsGT z) fun θ m => (Rk.anti_right (anti m.1 m.2)).trans ((Rk_eq_sub (le z)).trans_le (ENNReal.ofReal_le_ofReal l))

theorem exists_minus (a) : ∃ Q : Matrix _ (Fin (A.n a)) F, Mx.img (Q.map od) = A.minus Z a := exists_odd_img (Rk.closed_closure _) <| Invariant.closure fun g v m => by
  rw [iSup_subtype'] at m ⊢
  refine Submodule.iSup_induction (motive := fun v : Fin (A.n a) → F => spare g • v ∈ _) _ m (fun ⟨b, θ, p, e⟩ v m => Submodule.mem_iSup_of_mem ⟨b, θ, p, e⟩ ?_) (by simp) fun _ _ x y => by rw [smul_add]; exact add_mem x y
  obtain ⟨Q, q⟩ := exists_plus big k.3 b
  exact (q ▸ Invariant.img (M := Q.map od) fun _ _ => lies_range_odd_oddEmbedding _).map (A.odd_one (one_mem big p e)) g v m

theorem keeps_minus {E : Tests.Filtration (convex P) d S} {N : Rows L G A.n E.sec} {φ : F →+* L} {U W : ∀ a, Matrix (Fin (A.n a)) (Fin (A.n a)) F} (u : ∀ a, Mx.img (U a) = A.plus Z a)
    (w : ∀ a, Mx.img (W a) = A.minus Z a) (one : ∀ {a b : Deg H}, a.1 ≤ b.1 → N.act a b 1 = (A.R.act a b 1).map φ) (h : N.Keeps fun a => Mx.img ((U a).map φ)) :
    N.Keeps fun a => Mx.img ((W a).map φ) := by
  constructor
  · rintro a _ c ⟨v, rfl⟩
    rw [one le_rfl, Mx.lin_apply, mulVec_mulVec, ← Matrix.map_mul,
      show A.R.act a a 1 * W a = W a from mulVec_ext fun v => (mulVec_mulVec ..).symm.trans (k.1.one c (k.minus_le cv big ((w a).le ⟨v, rfl⟩)))]
  intro a b s v _ _ m
  by_cases g : G a ∧ G b; swap; simp [N.off s g]
  refine fun i => saturated_iff_fg.2 (Mx.fg_img ((W b).map φ)) (?_ : Rk ((Mx.img ((W a).map φ)).map (Mx.lin (N.act a b s))) _ = 0) ⟨v, i, rfl⟩
  refine le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε z _ => ?_)
  obtain ⟨θ, near, p, q, z⟩ := ((k.eventually_minus (b := a) cv big (NNReal.coe_pos.2 z)).and ((G.down g.1).and ((G.down g.2).and self_mem_nhdsWithin))).exists
  have le (a : Deg H) : (Over.lower a θ).1 ≤ a.1 := sub_le_self a.1 (big.smul z).nonneg
  have sub a : Mx.img (A.R.act (Over.lower a θ) a 1 ⬝ U _) ≤ Mx.img (W a) := by
    rw [Mx.img_mul, u, w]; exact Submodule.map_le_iff_le_comap.2 fun _ => Action.mem_minus z (sub_add_cancel ..).symm
  have sub' a : Mx.img ((A.R.act (Over.lower a θ) a 1 ⬝ U _).map φ) ≤ Mx.img ((W a).map φ) :=
    let ⟨C, e⟩ := Mx.img_le_img.1 (sub a); Mx.img_le_img.2 ⟨C.map φ, by rw [e, Matrix.map_mul]⟩
  rw [← u, ← w, ← Mx.img_mul, Rk_eq_sub (sub a), ENNReal.ofReal_coe_nnreal] at near
  refine ((Rk.anti_right ?_).trans (Rk.map_le ..)).trans ((Rk_eq_sub (sub' a)).trans_le (le_add_left ((congrArg _ (congrArg₂ (· - ·) (rk_map φ _) (rk_map φ _))).trans_le near)))
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  have n : s ∈ E.sec ↑(Over.lower b θ - Over.lower a θ) := by rwa [sub_sub_sub_cancel_right]
  obtain ⟨x, e⟩ := h.mem (cv p) (cv q) n ⟨v, rfl⟩
  refine sub' b ⟨x, ?_⟩
  simp only [Mx.lin_apply, Matrix.map_mul, ← one (le _), ← mulVec_mulVec] at e ⊢
  rw [e, mulVec_mulVec, mulVec_mulVec _ (N.act a b s), N.mul q n (E.one (sub_nonneg.2 (le b))), N.mul g.1 (E.one (sub_nonneg.2 (le a))) m, one_mul, mul_one]

theorem minus : A.R.Keeps (A.minus Z) := by
  choose W w using k.exists_minus cv big
  choose U u using exists_plus big k.3
  exact funext w ▸ k.keeps_minus (N := A.R) (φ := .id F) cv big u w (fun _ => rfl) (show A.R.Keeps fun a => Mx.img ((U a).map od) from funext u ▸ keeps_plus k.1 big)

theorem mem_minus (g : G a) (p : 0 < η) (ample : IsConvex (b - a - η • 𝐡).1) (m : s ∈ Y.all.sec ↑(b - a)) : (Z a).map (Mx.lin (A.R.act a b s)) ≤ A.minus Z b := by
  refine Rk.closed_closure _ ?_
  refine le_zero_iff.1 ((Rk.mono_left (Submodule.map_mono (le_plus k.1 big (cv g)))).trans (ENNReal.le_of_forall_pos_le_add fun e z _ => ?_))
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 z) ((d + 1) * 3)
  obtain ⟨θ, near, z, l⟩ := ((eventually_plus k.1 big g (cv g) pos).and (Ioo_mem_nhdsGT (show 0 < η / (d + 1) by positivity))).exists
  rw [lt_div_iff₀ (by positivity)] at l
  refine ((keeps_plus k.1 big).skoda (u := θ • 𝐡) g (cv g) (big.smul z).convex (isConvex_add ample (sub_nonneg.2 l.le) (by module)) m fun t n => Rk.eq_zero ?_).trans
    ((nsmul_le_nsmul_right near _).trans (by rw [zero_add, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by simp; linarith)))
  rintro _ ⟨_, ⟨v, h, rfl⟩, rfl⟩
  exact (k.minus cv big).all cv n (Action.mem_minus z rfl h)

end IsSub

theorem Follows.plus {E : Tests.Filtration (convex P) d S} {φ : F →+* L} {N : Rows L G A.n E.sec} (t : A.Follows φ N) (k : A.IsSub Z) (big : X.IsBig H)
    {Q : ∀ a, Matrix (Fin (A.n a)) (Fin (A.n a)) F} (e : ∀ a : Deg H, IsConvex a.1 → Mx.img ((Q a).map od) = A.plus Z a) : N.Keeps fun a => Mx.img (((Q a).map od).map φ) :=
  have h := keeps_plus k.1 big
  t.keeps (W := fun a => (Q a).map od) (fun a i j => lies_range_odd_oddEmbedding (Q a i j)) ⟨fun c m => h.one c ((e _ c).le m), fun p q m n => (e _ q).ge (h.mem p q m ((e _ p).le n))⟩ (right_of_plus (W := fun a => (Q a).map od) k.1 big e)

namespace Truth
variable {Y' : X.Over} {φ : F →+* Y'.C} {N : Rows Y'.C G A.n Y'.all.sec} (t : A.Truth φ N) (k : A.IsSub Z) (cv : ∀ {a}, G a → IsConvex a.1) (big : X.IsBig H)
include t k big

include cv in
theorem exists_flag {Z'} (k' : A.IsSub Z') (closed : ∀ a : Deg H, IsConvex a.1 → A.plus Z a = Z a) : ∃ (f : Flag F A.n) (_ : f.In A.R) (h : (f.map φ).In N),
    (∀ a, Mx.img (f.E a) = Z a ∧ Mx.img (f.W a) = A.minus Z' a) ∧
    (∀ {S : Type} [Ring S] {E : Tests.Filtration (convex P) d S} {N : Rows Y'.C G A.n E.sec}, A.Follows φ N → (f.map φ).In N) ∧ ∀ a c, h.rows.act a a (Y'.const c) = ev (UltraPower.mk late c) • h.rows.act a a 1 := by
  have each a : ∃ Q : Matrix (Fin (A.n a)) (Fin (A.n a)) F, Q * Q = Q ∧ Mx.img (Q.map od) = Z a := by
    obtain ⟨Q, e⟩ := exists_odd_img (k.2 a) (k.3 a)
    obtain ⟨B, reg, -⟩ := Mx.regular Q
    exact ⟨Q * B, by rw [← mul_assoc, reg], e ▸ le_antisymm (Mx.img_le_img.2 ⟨_, Matrix.map_mul⟩) (Mx.img_le_img.2 ⟨Q.map od, by rw [← Matrix.map_mul, reg]⟩)⟩
  choose E idem e using each
  choose W w using k'.exists_minus cv big
  choose U u using exists_plus big k'.3
  choose B reg _ using fun a => Mx.regular ((1 - (E a).map od) * (W a).map od)
  refine ⟨⟨(E · |>.map od), (W · |>.map od), B, fun a => by rw [← Matrix.map_mul, idem], reg⟩, ⟨cv, by simpa only [e] using k.1, by simpa only [w] using k'.minus cv big⟩,
    ⟨cv, t.plus k big fun a c => (e a).trans (closed a c).symm, k'.keeps_minus cv big u w t.one (t.plus k' big fun a _ => u a)⟩, fun a => ⟨e a, w a⟩,
    fun t => ⟨cv, t.plus k big fun a c => (e a).trans (closed a c).symm, k'.keeps_minus cv big u w t.one (t.plus k' big fun a _ => u a)⟩, fun a c => ?_⟩
  simp only [Flag.In.rows_act, Flag.act, t.const, ← Matrix.smul_mul _ (_ * _), Flag.map_E, one_sub_mul, ← Matrix.smul_mul _ (_ - _), smul_sub]
  congr 2
  exact Matrix.ext fun i j => congrFun (odd_mulVec (A := ((E a).map od).map φ) (fun i j => t.odd (lies_range_odd_oddEmbedding (E a i j))) _ (N.act a a 1 · j)) i

end Truth

end Action

end FormsAsCovers.Summit.Weak
