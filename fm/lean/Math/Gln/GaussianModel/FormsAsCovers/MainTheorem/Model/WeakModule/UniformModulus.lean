import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Quotient

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix

variable {P F : Type} [Divisors P] [OpField F] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b u Q : Deg H} {G : Degrees H} {t : ℝ} {n : Deg H → ℕ}
  {y : Subring.center Y.Ring}

local notation "𝐡" => Tests.Space.polar H

namespace Rows
variable (R : Rows F G n Y.all.sec) (Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (n a) → F))

structure Steady (u : Deg H) (y : Subring.center Y.Ring) : Prop where
  isConvex : IsConvex u.1
  sec : y.1 ∈ Y.all.sec u
  inv {a : Deg H} : G a → ∃ W : Matrix (Fin (n a)) (Fin (n (a + u))) F, W * R.act a (a + u) y = R.act a a 1 ∧ R.act a (a + u) y * W = R.act (a + u) (a + u) 1
  mem {a : Deg H} {v : Fin (n a) → F} : G a → R.act a (a + u) y *ᵥ v ∈ Z (a + u) → R.act a a 1 *ᵥ v ∈ Z a

namespace Steady
variable {R Z} (h : R.Steady Z u y) (cv : ∀ {a}, G a → IsConvex a.1)
include h

theorem comm {c : Deg H} {s} (g : G a) (g' : G b) (m : s ∈ Y.all.sec ↑(b - a)) (e : c = b + u) (v) : R.act (a + u) c s *ᵥ R.act a (a + u) y *ᵥ v = R.act b c y *ᵥ R.act a b s *ᵥ v := by
  subst e; rw [mulVec_mul (fun _ _ => G.add g h.1) (mem_step h.2 a) (mem_shift m u), mulVec_mul (fun _ _ => g') m (mem_step h.2 b), Subring.mem_center_iff.1 y.2]

theorem trim (big : X.IsBig Q) (p : 0 ≤ t) : R.Steady (R.trim Z Q t) u y := ⟨h.1, h.2, h.3, fun {a v} g m => (mem_trim p).2 ⟨⟨v, rfl⟩, fun θ b l e => by
  have z := p.trans l.le; have g' : G b := e ▸ G.add (v := θ • Q) g (Divisors.smul_mem z big.convex); have o : 1 ∈ Y.all.sec _ := one_mem big z e
  have := h.mem g' (h.comm g g' o rfl v ▸ ((mem_trim p).1 m).2 l (by rw [e, add_right_comm]))
  rw [mulVec_mulVec, R.one_mul o] at this; rwa [mulVec_mulVec, R.mul_one o]⟩⟩

include cv

theorem onto (k : R.Keeps Z) (g : G a) : Z (a + u) ≤ (Z a).map (Mx.lin (R.act a (a + u) y)) := fun v m => by
  obtain ⟨W, -, e⟩ := h.inv g
  have : R.act a (a + u) y *ᵥ W *ᵥ v = v := by rw [mulVec_mulVec, e, k.one (cv (G.add g h.1)) m]
  exact ⟨_, h.mem g (this.symm ▸ m), by rwa [Mx.lin_apply, mulVec_mulVec, R.mul_one (mem_step h.2 a)]⟩

theorem length_le (k : R.Keeps Z) (g : G a) : length (Z (a + u)) ≤ length (Z a) := by simpa using Weak.length_le le_rfl ((Rk.eq_zero (h.onto cv k g)).trans_le bot_le)

end Steady

end Rows

namespace Action
variable [Consts Y.C F] {A : Action G (emb Y.C F)} {Z Z' : ∀ a, Submodule Fᵐᵒᵖ (Fin (A.n a) → F)} (k : A.IsSub Z) (k' : A.IsSub Z') (cv : ∀ {a}, G a → IsConvex a.1) (big : X.IsBig H)

include k cv big in
theorem IsSub.minus_onto (h : A.R.Steady Z u y) (g : G a) : A.minus Z (a + u) ≤ (A.minus Z a).map (Mx.lin (A.R.act a (a + u) y)) := by
  have same {a} (g : G a) : A.plus Z a = A.R.trim Z 𝐡 0 a := Submodule.ext fun v => .symm <| (Rows.mem_trim le_rfl).trans
    ⟨fun m => (Submodule.mem_iInf _).2 fun _ => ⟨m.1, Rk.le_closure _ (m.2 Nat.one_div_pos_of_nat rfl)⟩,
      fun m => ⟨((Submodule.mem_iInf _).1 m 0).1, fun _ _ p e => (k.2 _).closure_eq.le (plus_le k.1 big (cv g) p e m)⟩⟩
  refine saturated_iff_fg.2 ((saturated_iff_fg.1 (Rk.closed_closure _)).map _) (le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε z _ => ?_))
  obtain ⟨θ, near, low, z⟩ := ((k.eventually_minus (b := a + u) cv big (NNReal.coe_pos.2 z)).and ((G.down g).and self_mem_nhdsWithin)).exists
  rw [show Over.lower (a + u) θ = Over.lower a θ + u from add_sub_right_comm .., same (G.add low h.1)] at near
  refine (Rk.anti_right ?_).trans (near.trans (by simp))
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨v, i, rfl⟩ := (h.trim (Q := 𝐡) big le_rfl).onto cv (k.1.trim (Q := 𝐡) cv big le_rfl) low m
  exact ⟨_, Action.mem_minus z (sub_add_cancel ..).symm ((same low).ge i), (h.comm low g (one_mem big z (sub_add_cancel ..).symm) rfl v).symm⟩

variable (A Z Z') {Y' : X.Over} (φ : F →+* Y'.C) (N : Rows Y'.C G A.n Y'.all.sec)

structure Near (Q : Deg H) (S : Finset (Deg H)) (η : ℝ) (ω : ℝ → ℝ) extends Flag F A.n where
  old : toFlag.In A.R
  new : (toFlag.map φ).In N
  others {S : Type} [Ring S] {E : Tests.Filtration (convex P) d S} {N : Rows Y'.C G A.n E.sec} : A.Follows φ N → (toFlag.map φ).In N
  const (a : Deg H) (c) : new.rows.act a a (Y'.const c) = ev (UltraPower.mk late c) • new.rows.act a a 1
  low (a : Deg H) : G a → Z a ≤ Mx.img (E a)
  high (a : Deg H) : Mx.img (W a) ≤ Z' a
  step {a : Deg H} {s : Y.Ring} : a ∈ S → s ∈ Y.all.sec Q → Rk ((Mx.img (E a)).map (Mx.lin (A.R.act a (a + Q) s))) (Z (a + Q)) ≤ .ofReal η ∧
    (Z' a).map (Mx.lin (A.R.act a (a + Q) s)) ≤ Mx.img (W (a + Q))
  kernels {a u v : Deg H} {y z : Subring.center Y.Ring} {θ r : ℝ} : a ∈ S → θ ∈ Set.Ioc 0 1 → A.R.Steady Z u y → A.R.Steady Z v z →
    N.Kernels (a + u) (θ • Q + v) r → new.rows.Kernels (a + u) (θ • Q + v) (r + ω θ)
  bijective {a u : Deg H} {y : Subring.center Y.Ring} : G a → A.R.Steady Z u y → A.R.Steady Z' u y →
    Mx.rk (old.rows.act a (a + u) y) = old.rows.dim a ∧ Mx.rk (old.rows.act a (a + u) y) = old.rows.dim (a + u)

variable {A Z Z' φ N}

include k k' cv big in
theorem Truth.nonempty_near (T : A.Truth φ N) (broad : X.IsBig Q) {δ B η s : ℝ} {ω : ℝ → ℝ} (pos : 0 < δ) (dom : δ • H.1 ≤ Q) (ample : IsConvex (Q - δ • 𝐡).1) {S : Finset (Deg H)}
    (good : ∀ a ∈ S, G a) (size : ∑ a ∈ S, A.R.dim a ≤ B) (p : 0 < η) (q : 0 < s) (small : ∀ t ∈ Set.Ioc 0 (s * Real.exp (B / η)), (d + 1) * (2 * t) ≤ 1 ∧ ω (2 * t) ≤ η)
    (onto : ∀ a ∈ S, ∀ θ ∈ Set.Ioc (0 : ℝ) 1, A.R.dim (a + θ • Q) - Mx.rk (A.R.act a (a + θ • Q) 1) ≤ ω θ) :
    Nonempty (A.Near Z Z' φ N Q S (3 * (d + 1) * η) fun θ => ω θ + η * θ / s) := by
  obtain ⟨t, m, calm⟩ := k.1.exists_trim cv broad k.2 S size p q
  have z := q.trans_le m.1; have sub := k.trim cv broad z
  obtain ⟨one, tiny⟩ := small t ⟨z, m.2⟩
  obtain ⟨f, old, new, e, others, const⟩ := T.exists_flag sub cv big k' fun _ => k.plus_trim cv broad z big pos dom
  have len a : Mx.rk (f.E a) = length (A.R.trim Z Q t a) := congrArg length (e a).1
  have still {a u y} (h : A.R.Steady Z u y) (g : G a) : Mx.rk (f.E (a + u)) ≤ Mx.rk (f.E a) := by simpa only [len] using (h.trim broad z.le).length_le cv sub.1 g
  refine ⟨f, old, new, others, const, fun a g => (k.1.le_trim cv broad z.le (cv g)).trans (e a).1.ge, fun a => (e a).2.trans_le (k'.minus_le cv big), fun {a x} i n => ⟨?_, ?_⟩,
    fun {a u v y _ θ r} i l h h' ker => new.kernels ker (G.add (good a i) h.1) ?_, fun {a u y} g h h' => ?_⟩
  · rw [(e a).1]
    refine (k.trim_mem cv broad z (good a i) ((by module : (1 - (d + 1) * (2 * t)) • Q = a + Q - a - (d + 1) • (2 * t) • Q) ▸ Divisors.smul_mem (sub_nonneg.2 one) broad.convex)
      (mem_step n a)).trans ((nsmul_le_nsmul_right (calm a i _ (by positivity)) _).trans ?_)
    grw [← ENNReal.ofReal_nsmul, onto a i _ ⟨by positivity, by nlinarith [d.cast_nonneg (α := ℝ)]⟩, tiny]
    exact le_of_eq (congrArg _ (by rw [nsmul_eq_mul]; push_cast; field_simp; ring))
  · exact (k'.mem_minus cv big (good a i) pos (by rwa [add_sub_cancel_left]) (mem_step n a)).trans (e _).2.ge
  · have g := good a i; have o := l.1; have up := G.add (v := θ • Q) g (broad.smul o).convex
    have grow := length_le (add_nonneg (sub_nonneg.2 (A.R.rk_le_right (Rows.one_mem broad o.le rfl))) (by positivity)) (calm a i θ o.le)
    obtain ⟨⟨W, w, -⟩, C, c⟩ := And.intro (h.inv g) (old.factor old.low (mem_step h.2 a))
    have back := Mx.rk_mul_le_right W (A.R.act a (a + u) y * f.E a)
    rw [← Matrix.mul_assoc, w, old.low.one_mul (cv g), c] at back
    rw [Flag.map_E, Flag.map_E, rk_map, rk_map, show a + u + (θ • Q + v) = a + θ • Q + u + v by abel]
    linarith [still h up, still h' (G.add up h.1), len a, len (a + θ • Q), onto a i θ l, Mx.rk_mul_le_left (f.E (a + u)) C, show η * θ / t ≤ η * θ / s by grw [m.1]]
  have n := mem_step h.2 a
  refine ⟨(old.rows.rk_le_left n).antisymm ((old.le_rk (r := 0) (η := 0) n ?_ g (by simpa using still h g)).trans (by simp)), (old.rows.rk_le_right n).antisymm ?_⟩
  · obtain ⟨W, w, -⟩ := h.inv g
    rw [add_zero, Rows.dim, ← w]; exact Mx.rk_mul_le_right ..
  have := k'.minus_onto cv big h' g
  rw [← (e a).2, ← (e _).2, ← Mx.img_mul, Mx.img_le_img] at this
  obtain ⟨C, c⟩ := this
  refine le_trans (le_of_eq (congrArg Mx.rk ?_)) (Mx.rk_mul_le_left (f.act (A.R.act a (a + u) y)) ((1 - f.E a) * f.W a * (C * f.B (a + u))))
  rw [← Matrix.mul_assoc, old.comm n, Flag.In.rows_act, Flag.act, Matrix.mul_assoc, ← Matrix.mul_assoc _ (f.W _), old.high.one_mul (cv (G.add g h.1)), c]; simp only [Matrix.mul_assoc]

end Action

theorem Cone.isOver (R : Cone Y.C Y n) (p : IsConvex a.1) (const : ∀ c, R.act a a (Y.const c) = ev (UltraPower.mk late c) • R.act a a 1) :
    IsOver (Y := Y) R.module a ∧ IsLat Y.C (R.module.obj a) :=
  let _ : Consts Y.C Y.C := ⟨.id _⟩; have h := R.embeds p const
  have : IsLat Y.C (R.val p).range := .of_fg (R.range_val p ▸ Mx.fg_img _)
  ⟨⟨_, _, h.1, h.2⟩, .of_equiv (LinearEquiv.ofInjective _ (R.val_injective p))⟩

end FormsAsCovers.Summit.Weak
