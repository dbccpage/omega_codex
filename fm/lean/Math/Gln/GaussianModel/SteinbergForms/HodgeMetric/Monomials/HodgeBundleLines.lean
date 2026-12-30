import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.RingStructure
import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.Main

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Frac
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (poles deg volume)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {V : Variety K G P} [V.Generating] {T : Y.Toric Γ} {v : V.Var} {D D' F : Filling.Divisor n}
  {f p q u : Frac Y 𝒰} {α : Type*} [MulAction Laurent.Sym α] [Nominal α] {Ψ : Width}

macro "separate" : tactic => `(tactic| focus (
  (repeat' first | apart_close | apart_step) <;> (apply Laurent.Apart.symm; repeat' first | apart_close | apart_step) <;> fail "separate failed"))

theorem inv_mul_rev {R : Type} [MeanField R] {x y : R} (h : IsUnit x) (k : IsUnit y) : (x * y)⁻¹ = y⁻¹ * x⁻¹ :=
  (h.mul k).mul_left_cancel (by rw [mul_inv (h.mul k), mul_assoc, mul_inv_left k, mul_inv h])

theorem inv_inv_of {R : Type} [MeanField R] {x : R} (h : IsUnit x) : x⁻¹⁻¹ = x := Ring.inverse_inverse h

theorem Frac.inv_S (m : u ∈ S Y 𝒰 D) (h : IsUnit u) (z : deg D = 0) : u⁻¹ ∈ S Y 𝒰 (-D) := mem_of_near fun ε e => by
  obtain ⟨C, a, l⟩ : ∃ C : Filling.Divisor n, C.Ample ∧ ∀ k, deg C k ≤ ε := ⟨poles n (both ε), by simpa [Divisor.Ample], by simp⟩
  obtain ⟨δ, d, big⟩ := (((Divisor.continuous_volume (-C) C).tendsto 0).eventually_const_lt (sub_lt_self _ (mul_pos e a.volume_pos))).exists_gt
  obtain ⟨c, mc, w, k⟩ := m _ (a.smul d)
  obtain ⟨x, mx, y, my, eq, r⟩ := ore_exact one_exact k C
  rw [norm_unit (h.mul w), Divisor.volume_congr (D := 0 + C - _) (E := δ • -C + C) (by simp [z]; abel)] at r
  simp only [zero_smul, zero_add, one_mul] at big r eq
  exact ⟨C, l, x, exact_le mx, c * y, exact_le (mul_exact mc my), by nlinarith [a.volume_pos], by simp [eq, mul_assoc, inv_mul_left h, e.le]⟩

variable (Y 𝒰) in
theorem Frac.exists_unit_apart (h : deg D = 0) (z : α) : ∃ u ∈ S Y 𝒰 D, IsUnit u ∧ u ⫫ z :=
  have ⟨u, m, w⟩ := exists_unit_exact (Y := Y) (𝒰 := 𝒰) h.ge
  have ⟨g, a⟩ := exists_apart_copy u z
  ⟨_, smul_S g (exact_le m), by simpa, a⟩

namespace Mapped
variable (φ : Mapped T v) {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} (h : v.IsForms 𝒰 𝒜) {L L' E : 𝒜.Line}

structure Hodge where
  ergodic : T.Ergodic
  map : Width →L[ℝ] Width
  triv (L : 𝒜.Line) : 𝒜.IsLine L → ((φ.data h).width L).Pos → ∃ q, (φ.host h ergodic).Triv L (map ((φ.data h).width L)) q

def Mult (L : 𝒜.Line) (D : Filling.Divisor n) (q : Frac Y 𝒰) : Prop := ∀ t ∈ φ.Hom 1 L, q * t ∈ S Y 𝒰 D

section
omit [V.Generating]

theorem isLine_line (g) : 𝒜.IsLine L → 𝒜.IsLine (φ.line h g L) := ((h.translate.choose_spec.2.2 _).1 _).1

@[simp] theorem width_line (g L) : 𝒜.width (φ.line h g L) = 𝒜.width L := ((h.translate.choose_spec.2.2 _).1 L).2.1

theorem line_smul (g) (s : Laurent.Sym) (L) : φ.line h g (s • L) = s • φ.line h g L := ((h.translate.choose_spec.2.2 _).1 L).2.2.2 s

variable {φ h}

theorem Mult.left (k : φ.Mult L D q) (m : u ∈ S Y 𝒰 F) (e : F + D = D' := by module) : φ.Mult L D' (u * q) := fun t a => mul_assoc u .. ▸ mul_S m (k t a) e

end

namespace Hodge
variable {φ h} (ρ : φ.Hodge h)

structure Ample (L : 𝒜.Line) (D : Filling.Divisor n) (q : Frac Y 𝒰) : Prop where
  isLine : 𝒜.IsLine L
  pos : ((φ.data h).width L).Pos
  unit : IsUnit q
  deg_eq : deg D = ρ.map ((φ.data h).width L)
  mult : φ.Mult L D q

structure Iso (L : 𝒜.Line) (D : Filling.Divisor n) (q : Frac Y 𝒰) : Prop where
  isLine : 𝒜.IsLine L
  twist : ∃ E F p, ρ.Ample E F p ∧ (L, q) ⫫ (E, p) ∧ ρ.Ample (L * E) (D + F) (q * p)

theorem exists_ample {w : Width} (pos : w.Pos) (z : α) : ∃ E p, ρ.Ample E (poles n (ρ.map w)) p ∧ (φ.data h).width E = w ∧ (E, p) ⫫ z := by
  obtain ⟨E, l, rfl⟩ := (φ.data h).exists_line' w
  obtain ⟨p, t⟩ := ρ.triv E l pos
  obtain ⟨g, a⟩ := exists_apart_copy (E, p) z
  have e := (φ.data h).width_smul g E
  exact ⟨g • E, g • p, ⟨𝒜.isLine_smul g l, e ▸ pos, (t.smul g).unit, by rw [Divisor.deg_poles, ← e], (t.smul g).mult⟩, e, a⟩

variable {ρ}

namespace Ample
variable (a : ρ.Ample L D q)
include a

theorem left (m : u ∈ S Y 𝒰 F) (w : IsUnit u) (z : deg F = 0) (e : F + D = D' := by module) : ρ.Ample L D' (u * q) :=
  ⟨a.isLine, a.pos, w.mul a.unit, by rw [← e, map_add, z, zero_add, a.deg_eq], a.mult.left m e⟩

theorem smul (g : Laurent.Sym) : ρ.Ample (g • L) D (g • q) :=
  have e := (φ.data h).width_smul g L
  ⟨𝒜.isLine_smul g a.isLine, e ▸ a.pos, by simpa using a.unit, e ▸ a.deg_eq,
    fun t m => by simpa using smul_S g (a.mult (g⁻¹ • t) (by simpa using (φ.data h).smul_hom g⁻¹ m))⟩

theorem mul (b : ρ.Ample E F p) (d : L ⫫ (E, p)) : ρ.Ample (L * E) (D + F) (q * p) := by
  have e := (φ.data h).width_mul L E
  refine ⟨(φ.data h).isLine_mul a.isLine b.isLine (apart_prod.1 d).1, e ▸ pos_add a.pos b.pos, a.unit.mul b.unit, by rw [e, map_add, map_add, a.deg_eq, b.deg_eq], ?_⟩
  obtain ⟨x, mx, ux, -⟩ := exists_unit_apart Y 𝒰 (D := poles n (deg D) - D) (by simp) q
  obtain ⟨y, my, uy, ap⟩ := exists_unit_apart Y 𝒰 (D := poles n (deg F) - F) (by simp) (L, q)
  have k : φ.Mult (L * E) (poles n (deg D + deg F)) (x * q * (y * p)) :=
    Host.Mult.mul (H := φ.host h ρ.ergodic) (a.mult.left mx) (b.mult.left my) a.isLine b.isLine a.pos b.pos (apart_prod.1 d).1
      (apart_mul' (apart_prod.1 ap).1 (apart_prod.1 d).2.symm).symm
  rw [mul_assoc, ← left_comm y q (apart_prod.1 ap).2, ← mul_assoc, map_add] at k
  simpa only [inv_mul_left (ux.mul uy)] using k.left (D' := D + F) (inv_S (mul_S mx my rfl) (ux.mul uy) (by simp))

theorem form (k : φ.Mult L' D' p) (m : f ∈ φ.Hom L L') : p * f * q⁻¹ ∈ S Y 𝒰 (D' - D) := by
  obtain ⟨r, t⟩ := ρ.triv L a.isLine a.pos
  rw [← a.deg_eq] at t
  have dvd {F p} (k : φ.Mult L F p) : p * r⁻¹ ∈ S Y 𝒰 (F - poles n (deg D)) := by
    obtain ⟨x, mx, ux, -⟩ := exists_unit_apart Y 𝒰 (D := poles n (deg F) - F) (by simp) q
    simpa only [mul_assoc, inv_mul_left ux] using
      mul_S (F := F - poles n (deg D)) (inv_S mx ux (by simp)) (t.dvd (Θ := deg F) (k.left mx)) (by rw [map_sub]; module)
  simpa only [inv_mul_rev a.unit (isUnit_inv t.unit), inv_inv_of t.unit, mul_assoc, inv_mul_left t.unit] using mul_S (F := D' - D)
    (dvd (p := p * f) fun t b => mul_assoc p .. ▸ k _ ((φ.data h).comp m b)) (inv_S (dvd a.mult) (a.unit.mul (isUnit_inv t.unit)) (by simp))

theorem move (g) (k : ∀ x ∈ S Y 𝒰 D, move T g x ∈ S Y 𝒰 D') (e : deg D' = deg D) : ρ.Ample (φ.line h g L) D' (move T g q) :=
  ⟨φ.isLine_line h g a.isLine, by simpa using a.pos, a.unit.map _, by simpa [e] using a.deg_eq,
    fun t m => by simpa [← mul_move] using k _ (a.mult (Frac.move T g⁻¹ t) (by simpa [← mul_line] using φ.move_hom h g⁻¹ m))⟩

end Ample

namespace Iso
variable (a : ρ.Iso L D q)
include a

theorem unit : IsUnit q := have ⟨_, _, _, b, _, c⟩ := a.twist; (b.unit.mul_right_iff).1 c.unit

theorem deg_eq : deg D = ρ.map ((φ.data h).width L) := by
  obtain ⟨E, _, _, b, _, c⟩ := a.twist
  have := c.deg_eq
  rwa [(φ.data h).width_mul, map_add, map_add, b.deg_eq, add_left_inj] at this

theorem exists_twist (z : α) : ∃ E Ψ p, ρ.Ample E (poles n Ψ) p ∧ (E, p) ⫫ (L, q, z) ∧ ρ.Ample (L * E) (D + poles n Ψ) (q * p) := by
  obtain ⟨E, F, p, b, d, c⟩ := a.twist
  obtain ⟨g, fix, ap⟩ := d.exists_copy (L, q, z)
  replace ap : (g⁻¹ • E, g⁻¹ • p) ⫫ (L, q, z) := by simpa using ap.symm.smul g⁻¹
  obtain ⟨u, m, w, ap'⟩ := exists_unit_apart Y 𝒰 (D := poles n (deg F) - F) (by simp) (L, q, z)
  refine ⟨_, deg F, _, (b.smul g⁻¹).left m w (by simp), prod_apart.2 ((prod_apart.1 ap).imp_right (apart_mul' ap')), ?_⟩
  rw [smul_eq_iff_eq_inv_smul, eq_comm, Prod.smul_mk, Prod.mk.injEq] at fix
  rw [← left_comm u q (apart_prod.1 (apart_prod.1 ap').2).1]
  simpa only [smul_mul', fix] using (c.smul g⁻¹).left (D' := D + poles n (deg F)) m w (by simp)

theorem left (m : u ∈ S Y 𝒰 F) (w : IsUnit u) (z : deg F = 0) (e : F + D = D' := by module) : ρ.Iso L D' (u * q) :=
  have ⟨_, _, _, b, d, c⟩ := a.exists_twist u
  ⟨a.isLine, _, _, _, b, by split_apart; and_intros <;> separate, mul_assoc u .. ▸ c.left m w z (by rw [← e, add_assoc])⟩

theorem smul (g : Laurent.Sym) : ρ.Iso (g • L) D (g • q) :=
  have ⟨_, _, _, b, d, c⟩ := a.twist
  ⟨𝒜.isLine_smul g a.isLine, _, _, _, b.smul g, d.smul g, by simpa only [smul_mul'] using c.smul g⟩

theorem mul (a' : ρ.Iso L' D' p) (d : (L, q) ⫫ (L', p)) : ρ.Iso (L * L') (D + D') (q * p) := by
  obtain ⟨E, _, r, b, e, c⟩ := a.exists_twist (L', p)
  obtain ⟨E', _, r', b', e', c'⟩ := a'.exists_twist (L, q, E, r)
  split_apart
  refine ⟨(φ.data h).isLine_mul a.isLine a'.isLine ‹_›, _, _, _, b.mul b' (by separate), by separate, ?_⟩
  convert c.mul c' (by separate) using 1
  exacts [by ac_rfl, by abel, by simp only [mul_assoc, left_comm r p]]

theorem form (a' : ρ.Iso L' D' p) (m : f ∈ φ.Hom L L') : p * f * q⁻¹ ∈ S Y 𝒰 (D' - D) := by
  obtain ⟨E, _, r, b, e, c⟩ := a.exists_twist (L', f)
  obtain ⟨E', _, r', b', e', c'⟩ := a'.exists_twist (L, f, E, r)
  split_apart
  have k := b.mul b' (by separate)
  convert (c.mul b' (by separate)).form (c'.mul b (by separate)).mult ((φ.data h).twist m k.isLine (by separate) (mul_assoc ..) (by ac_rfl)) using 1
  · congr 1; abel
  · rw [mul_assoc q, inv_mul_rev a.unit k.unit, mul_assoc p r', comm r' r, mul_assoc p (r * r'), comm (r * r') f, mul_assoc p (f * _), mul_assoc f, mul_inv_left k.unit, mul_assoc]

theorem move {d : Width →ₗ[ℝ] Filling.Divisor n} (g) (k : ∀ Ψ, ∀ x ∈ S Y 𝒰 (poles n Ψ), move T g x ∈ S Y 𝒰 (d Ψ)) (e : ∀ Ψ, deg (d Ψ) = Ψ) (eq : D = poles n Ψ) :
    ρ.Iso (φ.line h g L) (d Ψ) (move T g q) := by
  obtain ⟨E, Φ, r, b, ap, c⟩ := a.exists_twist (L, q)
  rw [eq, ← map_add] at c
  have conj (s : Laurent.Sym) (x : 𝒜.Line × Frac Y 𝒰) : (s • x).map (φ.line h g) (Frac.move T g) = (1 * s * 1⁻¹) • x.map (φ.line h g) (Frac.move T g) := by
    simp [Prod.map, line_smul, move_smul]
  exact ⟨φ.isLine_line h g a.isLine, _, _, _, b.move g (k _) (by simp [e]), apart_of_conj conj conj (apart_prod.1 (apart_prod.1 ap).2).2.symm,
    by simpa only [map_mul, map_add] using c.move g (k _) (by simp [e])⟩

end Iso

variable (ρ)

theorem iso_one : ρ.Iso 1 0 1 :=
  have ⟨_, _, a, _, d⟩ := ρ.exists_ample (w := 1) (fun _ => one_pos) ((1, 1) : 𝒜.Line × Frac Y 𝒰)
  ⟨𝒜.isLine_one, _, _, _, a, d.symm, by simpa using a⟩

theorem exists_iso (l : 𝒜.IsLine L) : ∃ q, ρ.Iso L (poles n (ρ.map ((φ.data h).width L))) q := by
  obtain ⟨w, pos, pos'⟩ : ∃ w : Width, w.Pos ∧ ((φ.data h).width L + w).Pos :=
    ⟨fun k => |(φ.data h).width L k| + 1, fun _ => by positivity, fun k => by rw [Pi.add_apply]; linarith [neg_abs_le ((φ.data h).width L k)]⟩
  obtain ⟨E, p, a, e, d⟩ := ρ.exists_ample pos L
  have lE := (φ.data h).isLine_mul l a.isLine (prod_apart.1 d).1.symm
  have wE := ((φ.data h).width_mul L E).trans (congrArg _ e)
  obtain ⟨r, t⟩ := ρ.triv _ lE (wE ▸ pos')
  have b : ρ.Ample (L * E) (poles n (ρ.map ((φ.data h).width L + w))) r := wE ▸ ⟨lE, wE ▸ pos', t.unit, Divisor.deg_poles _, t.mult⟩
  obtain ⟨E', p', a', e', d'⟩ := ρ.exists_ample pos (L, E, p, r)
  split_apart
  have lE' := (φ.data h).isLine_mul l a'.isLine (by separate)
  have wE' := ((φ.data h).width_mul L E').trans (congrArg _ e')
  refine ⟨r * p⁻¹, l, _, _, _, a', by separate, lE', wE' ▸ pos', (t.unit.mul (isUnit_inv a.unit)).mul a'.unit, by rw [wE']; simp, ?_⟩
  rw [← map_add]
  refine (φ.host h ρ.ergodic).mult_of_fresh (z := (E, p)) lE' (wE' ▸ pos') (by separate) fun x m ap => ?_
  split_apart
  change _ ∈ S Y 𝒰 _
  convert a.form (b.mul a' (by separate)).mult ((φ.data h).twist m a.isLine (by separate) (one_mul _).symm (by ac_rfl)) using 1
  · simp only [map_add, add_sub_cancel_right]
  · rw [mul_assoc, mul_assoc, comm p⁻¹ (p' * x)]; simp only [mul_assoc]

variable {ρ}

theorem Iso.mult (a : ρ.Iso L D q) : φ.Mult L D q := fun _ m => by
  simpa [show (1 : Frac Y 𝒰)⁻¹ = 1 from Ring.inverse_one _] using ρ.iso_one.form a m

theorem Iso.mul_inv_mem_of_iso_of_mem_hom (a : ρ.Iso L D q) (m : f ∈ φ.Hom L 1) : f * q⁻¹ ∈ S Y 𝒰 (-D) := by simpa using a.form ρ.iso_one m

end Hodge
end Mapped
end SteinbergForms.Cover
