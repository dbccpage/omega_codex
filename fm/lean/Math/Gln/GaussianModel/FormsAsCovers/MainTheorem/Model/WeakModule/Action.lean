import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.SectionMatrix

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set Summit.Near
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)
open EvenSiteBaseChange (op_smul_mulVec pad_eq span_pad value)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {𝕋 : EvenSiteBaseChange Y} {a b c h v : Deg H} {D U : P → ℝ}
  {A : Ready G 𝕋} {s s' τ : 𝕋.base.flat.Ring} {S S' : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C}

local notation "𝐡" => Tests.Space.polar H

namespace Ready
open EvenSiteBaseChange (Rk_rows_le)

def Seed.Has (t : A.Seed) (U : P → ℝ) (a : Deg H) (x : FreeAmbientModule 𝕋.base t.pos) : Prop := x = 0 ∨ Fits U (a - t.h) ∧ x ∈ rows _ t.pos U

variable (A) in
structure Acts (a b : Deg H) (s : 𝕋.base.flat.Ring) (S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C) : Prop where
  left : A.proj b * S = S
  right : S * A.proj a = S
  test {U : P → ℝ} : IsConvex U → ∀ᶠ σ in clearing Y H, ∀ (t : A.Seed) x w w', t.Has U a x → t.Sends σ a x w → t.Sends σ b (𝕋.base.flat.fn s • x) w' → w' = S *ᵥ w
  good : G a

variable (A) in
theorem exists_has (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (u : IsConvex U) :
    ∃ V, IsConvex V ∧ ∀ {t : A.Seed} {x}, t.Has U a x → t.Has V b (𝕋.base.flat.fn s • x) := by
  obtain rfl | ⟨D, Q, q, l, m⟩ := m
  · exact ⟨U, u, fun _ => .inl (by rw [map_zero, zero_smul])⟩
  refine ⟨D + U, Divisors.add_mem q.convex u, .imp (fun e => by rw [e, smul_zero]) (.imp (.imp fun δ => .imp_right fun k => ?_)
    (Free.smul_mem_rows ((Tests.Tower.mem_sec q).2 m)))⟩
  exact (add_assoc ..).trans_le ((add_le_add l k).trans_eq (sub_add_sub_cancel ..))

theorem Seed.Has.exists_smul {t : A.Seed} {x} (p : t.Has U a x) (m : τ ∈ 𝕋.base.flat.all.sec 0) (unit : IsUnit (𝕋.base.flat.fn τ)) (u : IsConvex U) :
    ∃ y, t.Has U a y ∧ 𝕋.base.flat.fn τ • y = x := by
  obtain rfl | ⟨f, p⟩ := p
  · exact ⟨0, .inl rfl, smul_zero _⟩
  obtain ⟨R, near⟩ := X.exists_near u
  have fg : (rows 𝕋.base t.pos U).FG := (Free.exists_odd_pads _ t.pos near).imp fun _ h => h.1.trans (Free.rows_eq near).symm
  have closed := (Free.saturated_bot 𝕋.base t.pos).sup_of_field (fg.map (Free.times t.pos (𝕋.base.flat.fn τ)))
  have z := Rk_rows_le t.pos m unit (Model.Near.zero (X := X)).convex u
  rw [zero_add, sub_self, mul_zero, ENNReal.ofReal_zero] at z
  rw [sup_bot_eq] at closed
  exact (closed z p).imp fun _ => .imp_left (.inr ⟨f, ·⟩)

variable (big : X.IsBig H)
include big

theorem eventually_sends (u : IsConvex U) : ∀ᶠ σ in clearing Y H, ∀ (t : A.Seed) a x, t.Has U a x → ∃ w, t.Sends σ a x w := by
  filter_upwards [eventually_clears H u] with σ c t a x
  rintro (rfl | ⟨f, m⟩)
  exacts [⟨_, _, _, 0, .zero, fun _ => zero_mem _, map_zero _, 0, fun _ => zero_mem _, Shares.zero.dvd (by simp), rfl⟩, t.exists_sends big c f m]

theorem mul_proj_eq_zero (g : G a) [Fintype α] {Z : Matrix α (Fin (A.n a)) 𝕋.base.flat.C}
    (z : ∀ U, IsConvex U → ∀ᶠ σ in clearing Y H, ∀ (t : A.Seed) x w, t.Has U a x → t.Sends σ a x w → Z *ᵥ w = 0) : Z * A.proj a = 0 := by
  refine Mx.rk_eq_zero.1 ((le_of_forall_pos_le_add fun e p => ?_).antisymm (Mx.rk_nonneg _))
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p 3
  obtain ⟨θ, ⟨B, spans⟩, ⟨near, -⟩, good, (pos : 0 < θ)⟩ := ((A.spans g p).and_eventually ((A.lower g p).and ((G.down g).and self_mem_nhdsWithin))).exists
  have u := big.smul (half_pos pos)
  have f : Fits ((θ / 2) • H.1) (θ • 𝐡) := ⟨_, half_pos pos, by rw [← add_smul, add_halves]; rfl⟩
  obtain ⟨σ, narrow, z, c, unit⟩ := ((frequently_small big).and_eventually ((z _ u.convex).and ((eventually_clears H u.convex).and (eventually_unit H)))).exists
  obtain ⟨r, pos, large⟩ := ((eventually_gt_atTop 0).and ((((tendsto_id.atTop_mul_const u.pos).const_div_atTop B).const_mul
    (A.R.dim (Over.lower a θ))).eventually_le_const (u := ε) (by simpa))).exists
  obtain ⟨t, W, e, -, l, h⟩ := A.exists_seed big good (sub_add_cancel ..) spans c unit narrow f u.pos pos
  choose x m h using h
  have := rk_frobenius Z (A.proj a) W
  rw [Matrix.mul_assoc, show A.proj a * W = W from Matrix.ext fun i j => congrFun (h j).proj i,
    show Z * W = 0 from Matrix.ext fun i j => congrFun (z t _ _ (.inr ⟨by rwa [e, sub_sub_cancel], m j⟩) (h j)) i, Mx.rk_zero, rk_proj] at this
  dsimp only [id] at large
  linarith

namespace Acts

theorem sends (h : Acts A a b s S) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (u : IsConvex U) :
    ∀ᶠ σ in clearing Y H, ∀ (t : A.Seed) x w, t.Has U a x → t.Sends σ a x w → t.Sends σ b (𝕋.base.flat.fn s • x) (S *ᵥ w) := by
  obtain ⟨V, v, has⟩ := exists_has A m u
  filter_upwards [h.test u, eventually_sends (A := A) big v] with σ h k t x w p q
  obtain ⟨w', k⟩ := k t _ _ (has p)
  exact h t x w w' p q k ▸ k

theorem unique (h : Acts A a b s S) (k : Acts A a b s S') (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : S = S' := by
  rw [← h.right, ← k.right, ← sub_eq_zero, ← Matrix.sub_mul]
  exact mul_proj_eq_zero big h.good fun U u => ((h.sends big m u).and (k.test u)).mono fun σ h t x w p q => by rw [sub_mulVec, h.2 t x w _ p q (h.1 t x w p q), sub_self]

theorem add (h : Acts A a b s S) (k : Acts A a b s' S') (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : Acts A a b (s + s') (S + S') :=
  ⟨by rw [Matrix.mul_add, h.left, k.left], by rw [Matrix.add_mul, h.right, k.right], fun u => ((h.sends big m u).and (k.test u)).mono fun σ h t x w w' p q r => by
    rw [add_mulVec, ← h.2 t x w (w' - S *ᵥ w) p q (by simpa [add_smul, sub_eq_add_neg] using r.add ((h.1 t x w p q).smul (-1))), add_sub_cancel], h.good⟩

theorem mul {S'} (h : Acts A a b s S) (k : Acts A b c s' S') (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : Acts A a c (s' * s) (S' * S) :=
  ⟨by rw [← Matrix.mul_assoc, k.left], by rw [Matrix.mul_assoc, h.right], fun u => let ⟨_, v, has⟩ := exists_has A m u
    ((h.sends big m u).and (k.test v)).mono fun σ h t x w w' p q r => (h.2 t _ _ w' (has p) (h.1 t x w p q) (by rwa [smul_smul, ← map_mul])).trans (mulVec_mulVec ..), h.good⟩

theorem exists_inv {Q} (h : Acts A a a τ Q) (m : τ ∈ 𝕋.base.flat.all.sec 0) (unit : IsUnit (𝕋.base.flat.fn τ)) :
    ∃ W : Matrix (Fin (A.n a)) (Fin (A.n a)) 𝕋.base.flat.C, W * Q = A.proj a := by
  obtain ⟨W, reg, -⟩ := Mx.regular Q
  have onto := mul_proj_eq_zero big h.good (Z := Q * W - 1) fun U u => ((h.test u).and (eventually_sends (A := A) big u)).mono fun σ h t x w p q => by
    obtain ⟨y, i, rfl⟩ := p.exists_smul m unit u
    obtain ⟨w', k⟩ := h.2 t a y i
    rw [h.1 t y w' w i k q, mulVec_mulVec, sub_one_mul, reg, sub_self, zero_mulVec]
  rw [sub_one_mul, sub_eq_zero, mul_assoc] at onto
  have := rk_frobenius Q (A.proj a) (W * Q - 1)
  rw [h.right, mul_sub_one Q, ← mul_assoc, reg, sub_self, Mx.rk_zero, mul_sub_one, ← mul_assoc] at this
  exact ⟨_, sub_eq_zero.1 (Mx.rk_eq_zero.1 (le_antisymm (by linarith [onto ▸ Mx.rk_mul_le_left Q (W * A.proj a)]) (Mx.rk_nonneg (A.proj a * W * Q - _))))⟩

end Acts

variable (A) in
theorem exists_slow {Q x} (k : 𝕋.Cleared H D x) (ga : G a) (gb : G b) (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (e : 𝕋.base.flat.fn s = mk₃ x) (l : a.1 + D ≤ b.1) :
    ∃ S, Acts A a b s S ∧ A.Solves k S :=
  (A.exists_solves k big ga gb l).imp fun _ ⟨p, q, h⟩ => ⟨⟨p, q, fun _ => .of_forall fun _ _ _ _ _ _ u => e ▸ h.eq_mulVec big ga gb slow near l p u, ga⟩, h⟩

variable (A) in
theorem exists_acts (ga : G a) (gb : G b) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : ∃ S, Acts A a b s S := by
  have main {D s} (c : IsConvex D) (m : s ∈ 𝕋.base.flat.all.sec D) : ∀ a b : Deg H, G a → G b → a.1 + D ≤ b.1 → ∃ S, Acts A a b s S := by
    refine 𝕋.induction (p := fun D s => ∀ a b : Deg H, G a → G b → a.1 + D ≤ b.1 → ∃ S, Acts A a b s S)
      (fun near _ slow e a b ga gb l => (A.exists_slow big (slow.nonempty_cleared big near).some ga gb slow near e l).imp fun _ => And.left) (fun _ _ m u p q a b ga gb l => ?_) c m
    obtain ⟨⟨Q, p⟩, S, q⟩ := And.intro (p a a ga ga (add_zero _).le) (q a b ga gb l)
    obtain ⟨W, e⟩ := p.exists_inv big m u
    refine ⟨S * W * A.proj a, by simp only [← Matrix.mul_assoc, q.left], by rw [Matrix.mul_assoc, proj_proj], fun c => ?_, ga⟩
    filter_upwards [p.test c, q.test c, eventually_sends (A := A) big c] with σ h k all t x w w' old i j
    obtain ⟨y, has, rfl⟩ := old.exists_smul m u c
    obtain ⟨z, n⟩ := all t a y has
    rw [h t y z w has n i, k t y z w' has n (by rwa [map_mul, mul_smul]), mulVec_mulVec, Matrix.mul_assoc, p.left, Matrix.mul_assoc, e, q.right]
  obtain rfl | ⟨D, Q, q, l, m⟩ := m; swap
  · exact main q.convex ((Tests.Tower.mem_sec q).2 m) a b ga gb (le_sub_iff_add_le'.1 l)
  obtain ⟨S, h⟩ := main (Model.Near.zero (X := X)).convex (zero_mem _) b b gb gb (add_zero _).le
  refine ⟨0, by simp, by simp, fun c => (h.test c).mono fun σ h t x w w' _ _ k => ?_, ga⟩
  simpa using h t 0 0 w' (.inl rfl) (by simpa using k.smul 0) (by simpa using k)

variable (A)

theorem exists_action : ∃ R : Rows 𝕋.base.flat.C G A.n 𝕋.base.flat.all.sec, ∀ {a b : Deg H} {s}, G a → G b → s ∈ 𝕋.base.flat.all.sec ↑(b - a) → Acts A a b s (R.act a b s) :=
  Rows.exists_of 𝕋.base.flat.all.one_mem_sub (Acts A) (A.exists_acts big) (fun _ _ m n p q r => r.unique big (p.add big q m) (add_mem m n))
    fun _ _ _ m n p q => have k := Tests.Filtration.mul_mem_sub _ m n; ⟨k, fun _ r => (p.mul big q m).unique big r k⟩

def action := (A.exists_action big).choose

theorem acts (ga : G a) (gb : G b) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : Acts A a b s ((A.action big).act a b s) := (A.exists_action big).choose_spec ga gb m

theorem solves {Q x} (k : 𝕋.Cleared H D x) (ga : G a) (gb : G b) (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (m : s ∈ 𝕋.base.flat.all.sec D) (e : 𝕋.base.flat.fn s = mk₃ x)
    (l : a.1 + D ≤ b.1) : A.Solves k ((A.action big).act a b s) :=
  have m := 𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m
  let ⟨_, h, k⟩ := A.exists_slow big k ga gb slow near e l; h.unique big (acts A big ga gb m) m ▸ k

theorem le_rk_action {r ω B} (good : G h) (g : G a) (spans : A.Spans h (a + v - h) ω B) (f : Fits U (a - h)) (u : IsConvex U)
    (vol : 0 < X.vol U) (pos : 0 < r) (k : IsConvex v.1) (p : 0 ≤ v.1) (m : s ∈ 𝕋.base.flat.all.sec v) (unit : IsUnit s) :
    A.R.dim h * (1 - B / (r * X.vol U)) - ω ≤ Mx.rk ((A.action big).act a (a + v) s) + r * (X.vol (v.1 + U) - X.vol U) := by
  have f' : Fits (v.1 + U) (a + v - h) := f.imp fun _ => .imp_right fun l => (add_assoc ..).trans_le ((add_le_add (le_refl v.1) l).trans_eq (by push_cast; abel))
  have u' := Divisors.add_mem k u
  obtain ⟨σ, narrow, ⟨cl, cl'⟩, inv, sends, one⟩ := ((frequently_small big).and_eventually <| ((eventually_clears H u).and (eventually_clears H u')).and ((eventually_unit H).and
    (((acts A big g (G.add g k) (mem_step m a)).sends big (mem_step m a) u).and ((acts A big (G.add g k) (G.add g k) (𝕋.base.flat.all.one_mem_sub (a + v))).test u')))).exists
  obtain ⟨t, W, rfl, rfl, l, gen⟩ := A.exists_seed big good (add_sub_cancel ..) spans cl inv narrow
    (f'.imp fun _ => .imp_right (add_le_add (le_add_of_nonneg_left p) le_rfl).trans) vol pos
  choose φ spec using fun x : rows 𝕋.base t.pos (v.1 + U) => t.exists_sends big cl' f' x.2
  have same {x : rows 𝕋.base t.pos (v.1 + U)} {w} (k : t.Sends σ (a + v) x w) : φ x = w :=
    (one t x w _ (.inr ⟨f', x.2⟩) k (by simpa using spec x)).trans (one t x w w (.inr ⟨f', x.2⟩) k (by simpa using k)).symm
  have key := Rk_image_le (MulSemiringAction.toRingHom 𝔖 𝕋.base.flat.C regroup⁻¹) (.mk' φ fun x y => same ((spec x).add (spec y))) (fun c x => same ((spec x).smul c)) univ
    (Y := ((rows _ t.pos U).map (Free.times t.pos (𝕋.base.flat.fn s))).comap (Submodule.subtype _)) (Y' := Mx.img ((A.action big).act a (a + v) s))
    fun x ⟨y, m, e⟩ => (t.exists_sends big cl f m).imp fun w k => (same ((congrArg (t.Sends σ _ · _) e).mp (sends t y w (.inr ⟨f, m⟩) k))).symm
  rw [Submodule.span_univ, Rk.top_comap_subtype, Rk_rows_le t.pos m (unit.map _) k u] at key
  have gap := mul_nonneg pos.le (sub_nonneg.2 (Free.vol_mono X u u' (le_add_of_nonneg_left p)))
  refine l.trans ((ENNReal.ofReal_le_ofReal_iff (add_nonneg (Mx.rk_nonneg _) gap)).1 ?_)
  rw [ENNReal.ofReal_add (Mx.rk_nonneg _) gap, ← Mx.Rk_img, ← Mx.Rk_img, add_comm (Rk _ _)]
  refine (Rk.triangle ..).trans (add_le_add ((Rk.mono_left ?_).trans key) le_rfl)
  rw [Mx.img_eq_span]
  exact Submodule.span_mono (range_subset_iff.2 fun j => let ⟨x, m, k⟩ := gen j
    ⟨⟨x, by simpa using Free.smul_mem_rows (𝕋.base.flat.all.one p) m⟩, trivial, same k⟩)

end Ready

end FormsAsCovers.Summit.Weak
