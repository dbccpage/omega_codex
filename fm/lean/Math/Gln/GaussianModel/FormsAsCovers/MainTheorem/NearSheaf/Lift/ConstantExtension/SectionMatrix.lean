import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.NearlySurjective
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.CommutingMatrix

noncomputable section
namespace FormsAsCovers.Summit.Near.EvenSiteBaseChange
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open Free (FreeAmbientModule rows)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c h v : Deg H} {D U : P → ℝ} {𝕋 : EvenSiteBaseChange Y}
  {A : Shown M} {s s' τ : 𝕋.base.flat.Ring} {S S' : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C}

local notation "𝐡" => Tests.Space.polar H

def Seed.Has (t : 𝕋.Seed A) (U : P → ℝ) (a : Deg H) (x : FreeAmbientModule 𝕋.base t.pos) : Prop := x = 0 ∨ Fits U (a - t.h) ∧ x ∈ rows _ t.pos U

variable (A) in
structure Acts (a b : Deg H) (s : 𝕋.base.flat.Ring) (S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C) : Prop where
  left : 𝕋.proj A b * S = S
  right : S * 𝕋.proj A a = S
  test {U : P → ℝ} : IsConvex U → ∀ᶠ σ in clearing Y H, ∀ (t : 𝕋.Seed A) x w w', t.Has U a x → t.Sends σ a x w → t.Sends σ b (𝕋.base.flat.fn s • x) w' → w' = S *ᵥ w

variable (A) in
theorem exists_has (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (u : IsConvex U) :
    ∃ V, IsConvex V ∧ ∀ {t : 𝕋.Seed A} {x}, t.Has U a x → t.Has V b (𝕋.base.flat.fn s • x) := by
  obtain rfl | ⟨D, Q, q, l, m⟩ := m
  · exact ⟨U, u, fun _ => .inl (by rw [map_zero, zero_smul])⟩
  refine ⟨D + U, Divisors.add_mem q.convex u, .imp (fun e => by rw [e, smul_zero]) (.imp (.imp fun δ => .imp_right fun k => ?_)
    (Free.smul_mem_rows ((Tests.Tower.mem_sec q).2 m)))⟩
  exact (add_assoc ..).trans_le ((add_le_add l k).trans_eq (sub_add_sub_cancel ..))

theorem Rk_smul_rows {r} (pos : 0 < r) (u : IsUnit (𝕋.base.flat.fn s)) (c : IsConvex U) :
    Rk ((rows _ pos U).map (Free.times pos (𝕋.base.flat.fn s))) ⊥ = .ofReal (r * X.vol U) := by
  obtain ⟨Q, q⟩ := X.exists_near c
  rw [Rk.map_bot, (LinearMap.ker_eq_bot (f := Free.times pos _)).2 u.smul_bijective.1, Free.rows_eq q, Free.Rk_pads _ pos q]

theorem Rk_rows_le {r} (pos : 0 < r) (m : s ∈ 𝕋.base.flat.all.sec D) (u : IsUnit (𝕋.base.flat.fn s)) (k : IsConvex D) (c : IsConvex U) :
    Rk (rows _ pos (D + U)) ((rows _ pos U).map (Free.times pos (𝕋.base.flat.fn s))) = .ofReal (r * (X.vol (D + U) - X.vol U)) := by
  obtain ⟨Q, q⟩ := X.exists_near (Divisors.add_mem k c)
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg pos.le (Free.vol_nonneg X c)), ← Free.Rk_pads 𝕋.base pos q, ← Free.rows_eq q]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (Rk_smul_rows pos u c ▸ Rk.add_of_le (Submodule.map_le_iff_le_comap.2 fun _ => Free.smul_mem_rows m) bot_le)

theorem Seed.Has.exists_smul {t : 𝕋.Seed A} {x} (p : t.Has U a x) (m : τ ∈ 𝕋.base.flat.all.sec 0) (unit : IsUnit (𝕋.base.flat.fn τ)) (u : IsConvex U) :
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

theorem eventually_sends (u : IsConvex U) : ∀ᶠ σ in clearing Y H, ∀ (t : 𝕋.Seed A) a x, t.Has U a x → ∃ w, t.Sends σ a x w := by
  filter_upwards [eventually_clears H u] with σ c t a x
  rintro (rfl | ⟨f, m⟩)
  exacts [⟨_, _, _, 0, .zero, fun _ => zero_mem _, map_zero _, 0, fun _ => zero_mem _, Shares.zero.dvd (by simp), rfl⟩, t.exists_sends big c f m]

theorem mul_proj_eq_zero [Fintype α] {Z : Matrix α (Fin (A.n a)) 𝕋.base.flat.C}
    (z : ∀ U, IsConvex U → ∀ᶠ σ in clearing Y H, ∀ (t : 𝕋.Seed A) x w, t.Has U a x → t.Sends σ a x w → Z *ᵥ w = 0) : Z * 𝕋.proj A a = 0 := by
  refine Mx.rk_eq_zero.1 ((le_of_forall_pos_le_add fun e p => ?_).antisymm (Mx.rk_nonneg _))
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p 3
  obtain ⟨θ, steady, ⟨near, thin⟩, (pos : 0 < θ)⟩ := ((A.frequently_steady a).and_eventually ((A.eventually_lower a p).and self_mem_nhdsWithin)).exists
  have u := big.smul (half_pos pos)
  have f : Fits ((θ / 2) • H.1) (θ • 𝐡) := ⟨_, half_pos pos, by rw [← add_smul, add_halves]; rfl⟩
  have := clearing_neBot (Y := Y) big
  obtain ⟨σ, z, c, unit⟩ := ((z _ u.convex).and ((eventually_clears H u.convex).and (eventually_unit H))).exists
  obtain ⟨r, pos, large⟩ := ((eventually_gt_atTop 0).and ((((tendsto_id.atTop_mul_const u.pos).const_div_atTop (dim M a)).const_mul
    (dim M (Over.lower a θ))).eventually_le_const (u := ε) (by simpa))).exists
  obtain ⟨t, W, e, -, l, h⟩ := exists_seed 𝕋 A big steady (sub_add_cancel ..) (big.smul ‹0 < θ›).convex thin c unit f u.pos pos
  choose x m h using h
  have := rk_frobenius Z (𝕋.proj A a) W
  rw [Matrix.mul_assoc, show 𝕋.proj A a * W = W from Matrix.ext fun i j => congrFun (h j).proj i,
    show Z * W = 0 from Matrix.ext fun i j => congrFun (z t _ _ (.inr ⟨by rwa [e, sub_sub_cancel], m j⟩) (h j)) i, Mx.rk_zero, rk_proj] at this
  dsimp only [id] at large
  linarith [neg_le_of_abs_le near]

namespace Acts

theorem sends (h : Acts A a b s S) (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (u : IsConvex U) :
    ∀ᶠ σ in clearing Y H, ∀ (t : 𝕋.Seed A) x w, t.Has U a x → t.Sends σ a x w → t.Sends σ b (𝕋.base.flat.fn s • x) (S *ᵥ w) := by
  obtain ⟨V, v, has⟩ := exists_has A m u
  filter_upwards [h.test u, eventually_sends (𝕋 := 𝕋) (A := A) big v] with σ h k t x w p q
  obtain ⟨w', k⟩ := k t _ _ (has p)
  exact h t x w w' p q k ▸ k

theorem unique (h : Acts A a b s S) (k : Acts A a b s S') (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : S = S' := by
  rw [← h.right, ← k.right, ← sub_eq_zero, ← Matrix.sub_mul]
  exact mul_proj_eq_zero big fun U u => ((h.sends big m u).and (k.test u)).mono fun σ h t x w p q => by rw [sub_mulVec, h.2 t x w _ p q (h.1 t x w p q), sub_self]

theorem add (h : Acts A a b s S) (k : Acts A a b s' S') (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : Acts A a b (s + s') (S + S') :=
  ⟨by rw [Matrix.mul_add, h.left, k.left], by rw [Matrix.add_mul, h.right, k.right], fun u => ((h.sends big m u).and (k.test u)).mono fun σ h t x w w' p q r => by
    rw [add_mulVec, ← h.2 t x w (w' - S *ᵥ w) p q (by simpa [add_smul, sub_eq_add_neg] using r.add ((h.1 t x w p q).smul (-1))), add_sub_cancel]⟩

theorem mul {S'} (h : Acts A a b s S) (k : Acts A b c s' S') (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : Acts A a c (s' * s) (S' * S) :=
  ⟨by rw [← Matrix.mul_assoc, k.left], by rw [Matrix.mul_assoc, h.right], fun u => let ⟨_, v, has⟩ := exists_has A m u
    ((h.sends big m u).and (k.test v)).mono fun σ h t x w w' p q r => (h.2 t _ _ w' (has p) (h.1 t x w p q) (by rwa [smul_smul, ← map_mul])).trans (mulVec_mulVec ..)⟩

theorem exists_inv {Q} (h : Acts A a a τ Q) (m : τ ∈ 𝕋.base.flat.all.sec 0) (unit : IsUnit (𝕋.base.flat.fn τ)) :
    ∃ W : Matrix (Fin (A.n a)) (Fin (A.n a)) 𝕋.base.flat.C, W * Q = 𝕋.proj A a := by
  obtain ⟨W, reg, -⟩ := Mx.regular Q
  have onto := mul_proj_eq_zero big (a := a) (Z := Q * W - 1) fun U u => ((h.test u).and (eventually_sends (𝕋 := 𝕋) (A := A) big u)).mono fun σ h t x w p q => by
    obtain ⟨y, i, rfl⟩ := p.exists_smul m unit u
    obtain ⟨w', k⟩ := h.2 t a y i
    rw [h.1 t y w' w i k q, mulVec_mulVec, sub_one_mul, reg, sub_self, zero_mulVec]
  rw [sub_one_mul, sub_eq_zero, mul_assoc] at onto
  have := rk_frobenius Q (𝕋.proj A a) (W * Q - 1)
  rw [h.right, mul_sub_one Q, ← mul_assoc, reg, sub_self, Mx.rk_zero, mul_sub_one, ← mul_assoc] at this
  exact ⟨_, sub_eq_zero.1 (Mx.rk_eq_zero.1 (le_antisymm (by linarith [onto ▸ Mx.rk_mul_le_left Q (W * 𝕋.proj A a)]) (Mx.rk_nonneg (𝕋.proj A a * W * Q - _))))⟩

end Acts

variable (A) in
theorem Cleared.exists_acts {Q x} (k : 𝕋.Cleared H D x) (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (e : 𝕋.base.flat.fn s = mk₃ x) (l : a.1 + D ≤ b.1) :
    ∃ S, Acts A a b s S ∧ k.Solves A S :=
  (k.exists_solves A big l).imp fun _ ⟨p, q, h⟩ => ⟨⟨p, q, fun _ => .of_forall fun _ _ _ _ _ _ u => e ▸ h.eq_mulVec big slow near l p u⟩, h⟩

variable (A) in
theorem exists_acts (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : ∃ S, Acts A a b s S := by
  have main {D s} (c : IsConvex D) (m : s ∈ 𝕋.base.flat.all.sec D) : ∀ a b : Deg H, a.1 + D ≤ b.1 → ∃ S, Acts A a b s S := by
    refine 𝕋.induction (p := fun D s => ∀ a b : Deg H, a.1 + D ≤ b.1 → ∃ S, Acts A a b s S)
      (fun near _ slow e a b l => ((slow.nonempty_cleared big near).some.exists_acts A big slow near e l).imp fun _ => And.left) (fun _ _ m u p q a b l => ?_) c m
    obtain ⟨⟨Q, p⟩, S, q⟩ := And.intro (p a a (add_zero _).le) (q a b l)
    obtain ⟨W, e⟩ := p.exists_inv big m u
    refine ⟨S * W * 𝕋.proj A a, by simp only [← Matrix.mul_assoc, q.left], by rw [Matrix.mul_assoc, proj_proj], fun c => ?_⟩
    filter_upwards [p.test c, q.test c, eventually_sends (𝕋 := 𝕋) (A := A) big c] with σ h k all t x w w' old i j
    obtain ⟨y, has, rfl⟩ := old.exists_smul m u c
    obtain ⟨z, n⟩ := all t a y has
    rw [h t y z w has n i, k t y z w' has n (by rwa [map_mul, mul_smul]), mulVec_mulVec, Matrix.mul_assoc, p.left, Matrix.mul_assoc, e, q.right]
  obtain rfl | ⟨D, Q, q, l, m⟩ := m; swap
  · exact main q.convex ((Tests.Tower.mem_sec q).2 m) a b (le_sub_iff_add_le'.1 l)
  obtain ⟨S, h⟩ := main (Model.Near.zero (X := X)).convex (zero_mem _) b b (add_zero _).le
  refine ⟨0, by simp, by simp, fun c => (h.test c).mono fun σ h t x w w' _ _ k => ?_⟩
  simpa using h t 0 0 w' (.inl rfl) (by simpa using k.smul 0) (by simpa using k)

variable (𝕋 A)

def action : Matrices 𝕋.base.flat.all 𝕋.base.flat.C A.n :=
  have h {a b s} m := Classical.epsilon_spec (exists_acts (𝕋 := 𝕋) (a := a) (b := b) (s := s) A big m)
  ⟨fun a b s => Classical.epsilon (Acts A a b s), fun m n => (h (add_mem m n)).unique big ((h m).add big (h n) m) (add_mem m n),
    fun m n => ((h m).mul big (h n) m).unique big (h (Tests.Filtration.mul_mem_sub _ m n)) (Tests.Filtration.mul_mem_sub _ m n)⟩

variable {𝕋}

theorem acts (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : Acts A a b s ((𝕋.action A big).act a b s) := Classical.epsilon_spec (exists_acts A big m)

theorem Cleared.solves {Q x} (k : 𝕋.Cleared H D x) (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (m : s ∈ 𝕋.base.flat.all.sec D) (e : 𝕋.base.flat.fn s = mk₃ x)
    (l : a.1 + D ≤ b.1) : k.Solves A ((𝕋.action A big).act a b s) :=
  have m := 𝕋.base.flat.sec_le (le_sub_iff_add_le'.2 l) m
  let ⟨_, h, k⟩ := k.exists_acts A big slow near e l; h.unique big (acts A big m) m ▸ k

theorem le_rk_action {r ω} (steady : IsSteady M h) (c : IsConvex (a + v - h).1) (thin : Kernels M h (a + v - h) ω) (f : Fits U (a - h)) (u : IsConvex U)
    (vol : 0 < X.vol U) (pos : 0 < r) (k : IsConvex v.1) (p : 0 ≤ v.1) (m : s ∈ 𝕋.base.flat.all.sec v) (unit : IsUnit s) :
    dim M h * (1 - dim M (a + v) / (r * X.vol U)) - ω ≤ Mx.rk ((𝕋.action A big).act a (a + v) s) + r * (X.vol (v.1 + U) - X.vol U) := by
  have := clearing_neBot (Y := Y) big
  have f' : Fits (v.1 + U) (a + v - h) := f.imp fun _ => .imp_right fun l => (add_assoc ..).trans_le ((add_le_add (le_refl v.1) l).trans_eq (by push_cast; abel))
  have u' := Divisors.add_mem k u
  obtain ⟨σ, ⟨cl, cl'⟩, inv, sends, one⟩ := (((eventually_clears H u).and (eventually_clears H u')).and ((eventually_unit H).and
    (((acts A big (mem_step m a)).sends big (mem_step m a) u).and ((acts A big (𝕋.base.flat.all.one_mem_sub (a + v))).test u')))).exists
  obtain ⟨t, W, rfl, rfl, l, gen⟩ := exists_seed 𝕋 A big steady (add_sub_cancel ..) c thin cl inv
    (f'.imp fun _ => .imp_right (add_le_add (le_add_of_nonneg_left p) le_rfl).trans) vol pos
  choose φ spec using fun x : rows 𝕋.base t.pos (v.1 + U) => t.exists_sends big cl' f' x.2
  have same {x : rows 𝕋.base t.pos (v.1 + U)} {w} (k : t.Sends σ (a + v) x w) : φ x = w :=
    (one t x w _ (.inr ⟨f', x.2⟩) k (by simpa using spec x)).trans (one t x w w (.inr ⟨f', x.2⟩) k (by simpa using k)).symm
  have key := Rk_image_le (MulSemiringAction.toRingHom 𝔖 𝕋.base.flat.C regroup⁻¹) (.mk' φ fun x y => same ((spec x).add (spec y))) (fun c x => same ((spec x).smul c)) univ
    (Y := ((rows _ t.pos U).map (Free.times t.pos (𝕋.base.flat.fn s))).comap (Submodule.subtype _)) (Y' := Mx.img ((𝕋.action A big).act a (a + v) s))
    fun x ⟨y, m, e⟩ => (t.exists_sends big cl f m).imp fun w k => (same ((congrArg (t.Sends σ _ · _) e).mp (sends t y w (.inr ⟨f, m⟩) k))).symm
  rw [Submodule.span_univ, Rk.top_comap_subtype, Rk_rows_le t.pos m (unit.map _) k u] at key
  have gap := mul_nonneg pos.le (sub_nonneg.2 (Free.vol_mono X u u' (le_add_of_nonneg_left p)))
  refine l.trans ((ENNReal.ofReal_le_ofReal_iff (add_nonneg (Mx.rk_nonneg _) gap)).1 ?_)
  rw [ENNReal.ofReal_add (Mx.rk_nonneg _) gap, ← Mx.Rk_img, ← Mx.Rk_img, add_comm (Rk _ _)]
  refine (Rk.triangle ..).trans (add_le_add ((Rk.mono_left ?_).trans key) le_rfl)
  rw [Mx.img_eq_span]
  exact Submodule.span_mono (range_subset_iff.2 fun j => let ⟨x, m, k⟩ := gen j
    ⟨⟨x, by simpa using Free.smul_mem_rows (𝕋.base.flat.all.one p) m⟩, trivial, same k⟩)

end FormsAsCovers.Summit.Near.EvenSiteBaseChange
