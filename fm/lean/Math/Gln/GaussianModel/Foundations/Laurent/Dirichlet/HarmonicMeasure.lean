import Gln.GaussianModel.Foundations.Laurent.Dirichlet.OuterFunctions
import Gln.GaussianModel.Foundations.Laurent.Dirichlet.Riesz
import Gln.GaussianModel.Foundations.Laurent.Statements

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory Label Ser

variable {F F' : Type} [OpField F] [OpField F'] {φ : F →ₒ F'} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {f f' k : G → ℝ} {r : ℝ} {a b a' b' : Frame} {Θ Θ' Θ'' : Side → Ser (Ser F)} {s : Side} {A A' B B' : Set G} {x y : G}

def balls (g : G) : Filter (Set G) := (𝓝 g).smallSets ⊓ 𝓟 {B | IsOpen B ∧ g ∈ B}

instance (g : G) : (balls g).NeBot := frequently_iff_neBot.1 (frequently_smallSets.2 fun _ => mem_nhds_iff.1)

omit [Group G] [MeasurableSpace G] [CGroup G] in
theorem in_balls {g} (o : IsOpen A) (m : g ∈ A) : ∀ᶠ B in balls g, B ⊆ A ∧ IsOpen B ∧ g ∈ B :=
  eventually_inf_principal.2 ((eventually_smallSets_subset.2 (o.mem_nhds m)).mono fun _ => .intro)

theorem exists_sets {w : G → G → ℝ} (c : Continuous (uncurry w)) (h : ∀ g, w (x * g * y) g = 0) (g : G) :
    ∃ A A' U U' : Set G, IsOpen A ∧ IsOpen A' ∧ IsOpen U ∧ IsOpen U' ∧ x ∈ A ∧ x * g * y ∈ U ∧ g ∈ U' ∧
      (∀ x ∈ A, ∀ y ∈ A', ∀ g, |w (x * g * y) g| < 1) ∧ ∀ x ∈ A, ∀ g ∈ U', ∀ y, x * g * y ∈ U → y ∈ A' := by
  have : ∀ᶠ v : G × G in 𝓝 (x, y), ∀ g ∈ univ, |w (v.1 * g * v.2) g| < 1 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun g _ => ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) (by fun_prop) (by simp [h])
  obtain ⟨A, A', o, m, o', m', s⟩ := mem_nhds_prod_iff'.1 this
  have : ∀ᶠ v : G × G × G in 𝓝 (x, x * g * y, g), (v.1 * v.2.2)⁻¹ * v.2.1 ∈ A' :=
    ContinuousAt.eventually_mem (by fun_prop) (o'.mem_nhds (by rwa [inv_mul_cancel_left]))
  obtain ⟨V, W, v, i, u, j, t⟩ := mem_nhds_prod_iff'.1 this
  obtain ⟨U, U', u, u', j, j', l⟩ := isOpen_prod_iff.1 u _ _ j
  exact ⟨A ∩ V, A', U, U', o.inter v, o', u, u', ⟨m, i⟩, j, j', fun x i y j g => s (a := (x, y)) ⟨i.1, j⟩ g trivial,
    fun x i g j y k => inv_mul_cancel_left (x * g) y ▸ t (a := (x, x * g * y, g)) ⟨i.2, l ⟨k, j⟩⟩⟩

namespace Disc
variable (𝒟 : Disc F G) (p q : Point φ)

structure Harmonic (ν : Measure G) : Prop extends Central ν where
  lt : q.n < p.n
  above : ∀ {f a b Θ}, 𝒟.IsOuter f a b Θ → ∀ s, Above s (𝒟.c p q a b) (ev p q (Θ s)) (fun g => s.sign * (q.n * ∫ x, f (x * g) ∂ν)) (600 * 𝒟.D * p.n)

def height (a b : Frame) (Θ : Side → Ser (Ser F)) (s : Side) (B : Set G) : ℝ := vl (s.mul (𝒟.c p q a b B) (ev p q (Θ s)))

theorem one_le_unit : 1 ≤ p.n * 𝒟.D := one_le_mul_of_one_le_of_one_le p.one_le 𝒟.one_le
theorem outer_one (ab : a ⫫ b) : 𝒟.IsOuter 0 a b 1 := ⟨continuous_const, ab, .one, fun s => by simpa using analytic_one.above⟩

theorem gauss [Gauss] {X X' : Ser F'} (h : (a, X) ⫫ (a', X')) (o : IsOpen A) (m : x ∈ A) {d d' : ℝ} (v : ∀ {r}, X ∈ Val r → r ≤ d)
    (v' : ∀ {r}, X' ∈ Val r → r ≤ d') (s s' : Side) (k : s'.mul (s.mul (𝒟.fibre p a a' A) X) X' ∈ Val r) : r ≤ d + d' + 4 * (p.n * 𝒟.D) := by
  have := (Gauss.out (𝒟.poles_fibre p)).gauss (.id _) (r := d + 1) (r' := d' + 1) (𝒟.connected p).hasGroup o
    (fun g g' => ⟨g⁻¹ * x * g'⁻¹, trivial, by simpa [mul_assoc]⟩) h (mt v (by simp)) (mt v' (by simp))
  by_contra! l
  replace k := Val.mono k (b := d + 1 + (d' + 1) + 2 * (p.n * 𝒟.D)) (by linarith [𝒟.one_le_unit p])
  simp only [Ser.map_id, OpHom.id_apply] at this
  cases s <;> cases s' <;> dsimp at k <;> tauto

variable {𝒟 p q} (l : q.n < p.n)
include l

theorem IsOuter.quotient (o : 𝒟.IsOuter f a b Θ) (o' : 𝒟.IsOuter f' a' b' Θ') (o'' : 𝒟.IsOuter k a b Θ'') (s) (h : (a, b, Θ s) ⫫ (a', b'))
    (w : ∀ x ∈ A, ∀ y ∈ A', ∀ g, |k (x * g * y) - (f (x * g * y) + f' g)| < 1) :
    s.mul (ev p q (Θ'' s.flip)) (s.mul (𝒟.fibre p a a' A * 𝒟.fibre q b' b A') (s.mul (ev p q (Θ s)) (ev p q (Θ' s)))) ∈ Val (-14 * (p.n * 𝒟.D)) := by
  have c := o''.continuous
  have := ((o.analytic s).mul (k := (s.sign * k · - 1)) o' (o.continuous.const_mul _) o.frames h fun x i y j g => by
    have := abs_lt.1 (w x i y j g); cases s <;> dsimp <;> linarith).quotient o'' (by fun_prop) (fun _ => le_rfl) l (by linarith [𝒟.one_le])
  obtain ⟨_, u⟩ := o.mem s
  obtain ⟨_, v⟩ := o'.mem s
  rw [s.ev l box_val (s.val₂ u v), ev_box l, s.ev l u v] at this
  exact Val.mono this (by linarith)

variable [𝒟.HasEquivalentFibres]

theorem poles_inside : (𝒟.c p q).Poles (2 * (p.n * 𝒟.D)) := (𝒟.poles_c p q).mono (by have := 𝒟.poles.nonneg; rw [two_mul]; gcongr)

namespace IsOuter
variable (o : 𝒟.IsOuter f a b Θ)
include o

theorem mem_iff (u : IsOpen B ∧ x ∈ B) : s.mul (𝒟.c p q a b B) (ev p q (Θ s)) ∈ Val r ↔ r ≤ 𝒟.height p q a b Θ s B := by
  obtain ⟨_, v⟩ := exists_val (ev_series (p := p) (q := q) (o.plane s))
  refine mem_val_iff_le_vl (Val.series (s.val (𝒟.poles_c p q a b B) v le_rfl)) fun e => 𝒟.c_ne_zero p q o.frames u.1 ⟨x, u.2⟩ ?_
  rw [← s.mul_one (𝒟.c p q a b B), ← o.cancel l s 1, ← s.assoc, e, s.zero_mul]

theorem mem_height (u : IsOpen B ∧ x ∈ B) (s : Side) : s.mul (𝒟.c p q a b B) (ev p q (Θ s)) ∈ Val (𝒟.height p q a b Θ s B) := (o.mem_iff l u).2 le_rfl

theorem height_le (u : IsOpen B ∧ x ∈ B) : 𝒟.height p q a b Θ .left B + 𝒟.height p q a b Θ .right B ≤ 0 := not_lt.1 fun h => by
  have := Val.mul (o.mem_height l u .left) (o.mem_height l u .right)
  erw [mul_assoc, show _ * (ev p q _ * _) = _ from o.cancel l .left (𝒟.c p q a b B), idem] at this
  exact 𝒟.c_ne_zero p q o.frames u.1 ⟨x, u.2⟩ (Val.idem_eq_zero this (idem ..) h)

theorem unmixed (B) : ev p q (Θ .right) * 𝒟.c p q a b B * ev p q (Θ .left) ∈ Val (-14 * (p.n * 𝒟.D)) := by
  obtain ⟨c, h⟩ := Frame.exists_fresh (a, b, Θ)
  obtain ⟨i, j, h⟩ := by simpa only [apart_prod] using h
  let m := (AddMonoidHom.mulRight (ev p q (Θ .left))).comp (.mulLeft (ev p q (Θ .right)))
  refine (𝒟.isIso p q).in_of_compress (c := c.fst) (d := c.snd) (z := Θ) (S := (Val _).comap m) o.frames ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ((isClosed_val _).preimage ((continuous_const_mul _).mul_const _)) (fun W W' w w' v v' A A' => ?_) B
  any_goals apart
  have x {W : Ser F'} (w : W ⫫ Θ) (s) := (ev_apart l (o.plane s) (w.symm.apply s)).commute
  replace h := h.symm.apply .left
  have := o.quotient l (A := A) (A' := A') (𝒟.outer_one c.fst_apart_snd) o .left (by apart) (by simp)
  change _ * _ * ev p q _ ∈ Val _
  convert Val.mul_right (Val.mul_left v this) v' using 1
  simp [Side.flip, mul_assoc, (x w _).left_comm, (x w' _).eq]

theorem exists_copy (o' : 𝒟.IsOuter f' a b Θ') : ∃ a' b' Ψ, 𝒟.IsOuter f' a' b' Ψ ∧ 𝒟.height p q a b Θ' = 𝒟.height p q a' b' Ψ ∧
    ∀ s s', (a, b, Θ s, ev p q (Θ s)) ⫫ (a', b', ev p q (Ψ s')) := by
  obtain ⟨g, h⟩ := exists_apart_copy (a, b, Θ') (a, b, Θ)
  refine ⟨_, _, _, o'.copy g, ?_, fun s s' => (h.of fun k e => ?_).symm.of fun k e => ?_⟩
  · ext s B; simp only [height, vl, Pi.smul_apply, ev_copy l g (o'.plane s), ← Link.smul, Label.smul_apply, ← Side.copy, copy_mem_val_iff]
  · rw [Prod.smul_mk, Prod.smul_mk, ← ev_copy l k ((o'.copy g).plane s')]; simp_all [funext_iff]
  · rw [Prod.smul_mk, Prod.smul_mk, Prod.smul_mk, ← ev_copy l k (o.plane s)]; simp_all [funext_iff]

variable [Gauss]

theorem height_add (o' : 𝒟.IsOuter f' a b Θ') (o'' : 𝒟.IsOuter k a b Θ'') (e : ∀ g, k (x * g * y) = f (x * g * y) + f' g) (g s) :
    ∀ᶠ B in balls (x * g * y), ∀ᶠ B' in balls g,
      𝒟.height p q a b Θ'' s B ≤ 𝒟.height p q a b Θ s B + 𝒟.height p q a b Θ' s B' + 20 * (p.n * 𝒟.D) := by
  have := o.continuous; have := o'.continuous; have := o''.continuous
  obtain ⟨A, A', U, U', oa, oa', ou, ou', m, i, j, w, abs⟩ := exists_sets (w := fun u v => k u - (f u + f' v)) (by fun_prop) (fun g => sub_eq_zero.2 (e g)) g
  filter_upwards [in_balls ou i] with B ⟨i, u⟩
  filter_upwards [in_balls ou' j] with B' ⟨j, u'⟩
  obtain ⟨a', b', Ψ, o', e, h⟩ := o.exists_copy l o'
  specialize h s s; simp only [prod_apart, apart_prod] at h
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _, _⟩ := h
  have v := s.val (poles_inside (𝒟 := 𝒟) l a' b' B') (s.val (o''.mem_height l u s) (o.quotient l o' o'' s (by apart) w) le_rfl) le_rfl
  rw [s.assoc, o''.cancel l] at v
  have sq := square_of_iso (𝒟.isIso p q) o.frames o'.frames (by apart)
  have ab := sq.absorb oa' fun x m g n y k => abs x m g (j n) y (i k)
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := sq.commute (A := A) (A' := A') (B := B) (B' := B')
  have c : Commute (ev p q (Θ s)) (𝒟.c p q a' b' B') := Apart.commute (by apart)
  replace ab : s.mul (s.mul (𝒟.c p q a' b' B') (𝒟.c p q a b B)) (𝒟.fibre p a a' A * 𝒟.fibre q b' b A') =
      s.mul (s.mul (𝒟.fibre p a a' A) (𝒟.c p q a b B)) (𝒟.c p q a' b' B') := by
    rw [s.eq_mul c₁, s.eq_mul (c₂.mul_left c₅), c₁.eq, ← ab, s.assoc, s.eq_mul (c₁.mul_left c₃).symm,
      s.eq_mul (c₅.mul_left (c₂.mul_left c₄)).symm, (c₅.mul_left (c₂.mul_left c₄)).eq]
  rw [← s.assoc, ← s.assoc, ab, s.assoc, ← s.assoc _ (ev p q _), s.eq_mul c.symm, ← c.eq, ← s.eq_mul c, s.assoc (ev p q _), ← s.assoc, s.assoc _ _ (ev p q _)] at v
  have := 𝒟.gauss p (by cases s <;> dsimp <;> apart) oa m (o.mem_iff l u).1 (o'.mem_iff l u').1 s s v
  rw [e]; linarith

theorem exists_height (g) : ∃ h : ℝ, ∀ᶠ B in balls g, (IsOpen B ∧ g ∈ B) ∧ ∀ s, |𝒟.height p q a b Θ s B - s.sign * (q.n * h)| ≤ 46 * (p.n * 𝒟.D) := by
  have := o.continuous
  obtain ⟨A, A', U, U', oa, oa', ou, ou', m, i, j, w, abs⟩ := exists_sets (x := 1) (y := 1) (w := fun u v => f u - (0 + f v)) (by fun_prop) (by simp) g
  have le {B B'} (i : B ⊆ U ∩ U') (j : B' ⊆ U ∩ U') (u : IsOpen B ∧ g ∈ B) (u' : IsOpen B' ∧ g ∈ B') :
      -46 * (p.n * 𝒟.D) ≤ 𝒟.height p q a b Θ .right B + 𝒟.height p q a b Θ .left B' := by
    obtain ⟨a', b', Ψ, o', e, h⟩ := o.exists_copy l o
    specialize h .right .left; simp only [prod_apart, apart_prod] at h
    obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _, _⟩ := h
    have v := Val.mul (o.unmixed l B) (Val.mul ((𝒟.outer_one o.frames).quotient l o' o .left (by dsimp; apart) w) (o'.unmixed l B'))
    have ab := (square_of_iso (𝒟.isIso p q) o.frames o'.frames (by apart)).absorb oa' fun x m g n y k => abs x m g (j n).2 y (i k).1
    have c := o.cancel l .left; have c' := o'.cancel l .left
    replace ab (Z) := congrArg (· * Z) ab
    simp only [Side.left_mul, Side.flip, mul_assoc] at c c' ab
    have := 𝒟.gauss p (a := a) (a' := a') (by dsimp; apart) oa m (o.mem_iff l (s := .right) u).1 (o'.mem_iff l (s := .left) u').1 .right .left
      (by simpa [Side.flip, mul_assoc, c, c', ab] using Val.mono v (b := -42 * (p.n * 𝒟.D)) (by linarith) : _ ∈ Val (-42 * (p.n * 𝒟.D)))
    rw [← e] at this; linarith
  have v : IsOpen (U ∩ U') ∧ g ∈ U ∩ U' := ⟨ou.inter ou', by simpa using i, j⟩
  refine ⟨𝒟.height p q a b Θ .left (U ∩ U') / q.n, (in_balls v.1 v.2).mono fun B ⟨i, u⟩ => ⟨u, fun s => ?_⟩⟩
  rw [mul_div_cancel₀ _ (by simp), abs_le]
  cases s <;> constructor <;> dsimp <;> linarith [le i .rfl u v, le .rfl i v u, o.height_le l u, o.height_le l v]

end IsOuter

variable (𝒟) in
theorem exists_harmonic [Gauss] : ∃ ν, 𝒟.Harmonic p q ν := by
  obtain ⟨a, b, ab⟩ := Frame.exists_two
  have unit := 𝒟.one_le_unit p
  have pos : (0 : ℝ) < q.n := by simp
  obtain ⟨c, fresh⟩ := Frame.exists_fresh (a, b)
  choose Θ o _ using fun f : C(G, ℝ) => 𝒟.exists_outer f.continuous ab fresh.symm
  choose h near using fun f => (o f).exists_height l
  obtain ⟨ν, c, e⟩ := exists_central h (u := 158 * (p.n * 𝒟.D) / q.n) (fun k f f' x g y e => by
    have (s : Side) : s.sign * (h k (x * g * y) - h f (x * g * y) - h f' g) ≤ 158 * (p.n * 𝒟.D) / q.n := by
      obtain ⟨B, m, i, j⟩ := (((o f).height_add l (o f') (o k) e g s).and ((near k _).and (near f _))).exists
      obtain ⟨B', m, n⟩ := (m.and (near f' _)).exists
      rw [le_div_iff₀ pos]; linarith [abs_le.1 (i.2 s), abs_le.1 (j.2 s), abs_le.1 (n.2 s)]
    exact abs_le'.2 ⟨by simpa using this .left, by simpa using this .right⟩) fun f r w => by
    obtain ⟨B, u, i⟩ := (near f 1).exists
    have := ((o f).mem_iff l u).1 (Side.left.val (poles_inside l a b B) ((o f).ev_val (r := r) l (by simpa)) le_rfl)
    replace i := abs_le.1 (i .left)
    rw [sub_le_comm, le_div_iff₀ pos]; dsimp at i; linarith
  refine ⟨ν, c, l, fun {f a' b' Ψ} o' s => ?_⟩
  wlog same : a' = a ∧ b' = b generalizing a' b' Ψ
  · obtain ⟨g, e⟩ := Frame.exists_perm₂ o'.frames ab
    simpa [Link.smul, ev_copy l g (o'.plane s)] using (this (o'.copy g) e).copy g⁻¹
  obtain ⟨rfl, rfl⟩ := same
  lift f to C(G, ℝ) using o'.continuous
  have := above_of_local (s := s) (X := ev p q (Θ f s)) (f := fun g => s.sign * (q.n * ∫ x, f (x * g) ∂ν)) (e := 520 * (p.n * 𝒟.D))
    (poles_inside (𝒟 := 𝒟) l a' b') fun g => by
      obtain ⟨B, u, i⟩ := (near f g).exists
      have := mul_le_mul_of_nonneg_left (e f g) pos.le
      rw [mul_left_comm, mul_div_cancel₀ _ pos.ne', ← Nat.abs_cast q.n, ← abs_mul, abs_le] at this
      replace i := abs_le.1 (i s)
      exact ⟨B, u.1, u.2, ((o f).mem_iff l u).2 (by cases s <;> dsimp at i ⊢ <;> linarith)⟩
  replace := this.mul ((o'.analytic s).quotient (o f) (by fun_prop) (by simp) l (by linarith [𝒟.one_le]))
  rw [(o f).cancel l] at this
  exact this.mono fun _ => by linarith

end Disc
end GaussianFoundations.Laurent.Dirichlet
