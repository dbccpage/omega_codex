import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.CongruentPairs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.RationalMatrixGroups

noncomputable section
namespace RankTwoForms.Integers.Orbits.Apart
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology
open NumberField.HeightOneSpectrum (adicAbv)
open scoped MatrixGroups Nat

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ξ ε c h : ℝ} {s w : Leg} {a b : SL(2, Frac)} (Y : Rules W)

theorem eventually_unit {x : Fld} (n : x ≠ 0) : ∀ᶠ p : RayPrime in cofinite, adicAbv Fld p.ideal x = 1 := by
  have k {a : FldInt} (n : a ≠ 0) : ∀ᶠ p : RayPrime in cofinite, adicAbv Fld p.ideal a = 1 := (eventually_notMem n).mono fun p => (p.ideal.adicAbv_coe_eq_one_iff _ _).2
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective FldInt x
  filter_upwards [k (a := a) (by simp_all), k (a := b) (by simp_all)] with p u v
  rw [map_div₀, u, v, div_one]

variable (W) in
theorem congruent_direction (l : (w : ℝ) ≤ s) (k : 0 ≤ h) {v : Fld} (n : v ≠ 0) (u u' v' : Fld) : ∀ᶠ p : RayPrime in cofinite, ∀ m, p.gen ∣ m →
    v + m * v' ≠ 0 ∧ ∀ B, Congruent W (power W p (h * w)) h ⟨B, s, w, datum.emb (u / v)⟩ ⟨B, s, w, datum.emb ((u + m * u') / (v + m * v'))⟩ := by
  have le (x : Fld) : ∀ᶠ p : RayPrime in cofinite, adicAbv Fld p.ideal x ≤ 1 := (em (x = 0)).elim (by simp +contextual) fun n => (eventually_unit n).mono fun _ => le_of_eq
  filter_upwards [eventually_unit n, eventually_unit (x := ⌊(s : ℝ) / w⌋₊ !) (mod_cast Nat.factorial_ne_zero _), le v', le (u / v), le (u * v' - v * u')] with p one fact a b c m d
  have small : adicAbv Fld p.ideal m ≤ Real.exp (-Real.log p) := by
    simpa using abs_le_of_mem (𝔭 := p.ideal) (x := m) (j := 1) (by simpa using (p.gen_dvd_iff.1 d).1)
  have den : adicAbv Fld p.ideal (v + m * v') = 1 := Eq.trans (b := adicAbv Fld p.ideal v) (h₂ := one) <| IsNonarchimedean.add_eq_left_of_lt (f := adicAbv Fld p.ideal) (by simp) (by
    grw [one, map_mul, a, small]; simpa using log_prime_pos p) (p.ideal.isNonarchimedean_adicAbv _)
  have z : v + m * v' ≠ 0 := fun e => by simp [e] at den
  refine ⟨z, fun B => (Exact.of_close datum.emb {p.ideal} (fun _ => Real.log p) l k ?_).congruent.of_le (by simpa [powerAt] using power_le_powerAt (by positivity))⟩
  simp only [Finset.mem_singleton, forall_eq]
  refine ⟨(log_prime_pos p).le, fun j o => le_trans (le_mul_of_one_le_left (apply_nonneg (adicAbv Fld p.ideal) _) ?_) (abs_choose_le b j), ?_⟩
  · obtain ⟨i, e⟩ := Nat.factorial_dvd_factorial (Nat.le_floor o)
    grw [← fact, e, Nat.cast_mul, map_mul, NumberField.HeightOneSpectrum.adicAbv_natCast_le_one _ _ i, mul_one]; rfl
  · change adicAbv Fld _ _ ≤ adicAbv Fld _ _ * _
    grw [show u / v - (u + m * u') / (v + m * v') = m * (u * v' - v * u') / v / (v + m * v') by field, map_div₀, map_div₀, den, one, fact, map_mul, c]
    simpa using small

structure Ray where
  B : G
  (s w : Leg)
  (u v : Fld)
  le : (w : ℝ) ≤ s

namespace Ray
variable (x : Ray)

def problem : Problem := ⟨x.B, x.s, x.w, datum.emb (x.u / x.v)⟩
@[simps] def act (a : SL(2, Frac)) : Ray := { x with B := x.B * ofRat a, u := (a 1 1).1 * x.u - (a 0 1).1 * x.v, v := (a 0 0).1 * x.v - (a 1 0).1 * x.u }
@[simps] def shift (t : Fld) : Ray := { x with u := x.u + t }
@[simps] def flip : Ray := { x with B := x.B * fricke, u := -x.v, v := auxMu * x.u }
def Good (ξ : ℝ) : Prop := (x.u ≠ 0 ∧ x.v ≠ 0) ∧ Y.ex x.problem ≤ ξ

@[simp] theorem act_one : x.act 1 = x := by simp [act]
theorem act_mul : x.act (a * b) = (x.act a).act b := by simp only [act, mul_entry, map_mul, mul_assoc]; congr 1 <;> simp <;> ring

theorem flip_act : x.flip.act a = (x.act (reflect a)).flip := by
  have : (auxMu : Fld) ≠ 0 := by simp
  simp only [act, flip, mul_assoc, fricke_mul_ofRat]; congr 1 <;> simp <;> grind

theorem near {γ} (g : γ ∈ Γ₀) (m : x.v ≠ 0) (n : (x.act (toRat γ)).v ≠ 0) : Near 0 (x.act (toRat γ)).problem x.problem := .basis (.of γ (mem_Γ₀.1 g)) x.le <| by
  simp only [IntMat.mat_of, intEmb, RingHom.comp_apply, ← map_mul, ← map_add]; congr 1; field_simp; simp; ring

theorem near_flip (n : x.u ≠ 0 ∧ x.v ≠ 0) : Near 0 x.flip.problem x.problem := .basis .fricke x.le <| by
  simp only [intEmb, RingHom.comp_apply, ← map_mul, ← map_add]; congr 1; simp; field [n.1, n.2, show (auxMu : Fld) ≠ 0 by simp]

theorem eventually_good (n : x.v ≠ 0) (h : ∀ᶠ α in cofinite, Y.ex ⟨x.B * ofRat a, x.s, x.w, α⟩ ≤ ξ) : ∀ᶠ t in cofinite, ((x.shift t).act a).Good Y ξ := by
  have ne {u v : Fld} (h : ¬(u = 0 ∧ v = 0)) : ∀ᶠ t in cofinite, u * x.v - v * (x.u + t) ≠ 0 := Set.Subsingleton.finite fun p a p' b => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred] at a b; grind
  have det : (a 0 0).1 * (a 1 1).1 - (a 0 1).1 * (a 1 0).1 = 1 := congrArg Prod.fst (det_eq a)
  filter_upwards [ne (u := (a 0 0).1) (v := (a 1 0).1) (by grind), (eventually_cofinite.1 ((eventually_cofinite_ne 0).and (datum.emb.injective.tendsto_cofinite.eventually h))).eventually_all.2
    fun β _ => ne (u := β * (a 0 0).1 + (a 0 1).1) (v := β * (a 1 0).1 + (a 1 1).1) (by grind)] with t z c
  refine not_not.1 fun n => c (_ / _) (mt (.imp_left div_ne_zero_iff.1) n) ?_
  have := div_mul_cancel₀ ((x.shift t).act a).u z
  simp only [act_u, act_v, shift_u, shift_v] at this ⊢; linear_combination this

end Ray

theorem exists_shift (o : 0 < ξ) (e : 0 < ε) : ∃ h > 0, ∀ (x : Ray) b {c}, x.v ≠ 0 → (x.act b).v ≠ 0 → Pair Y h (c + ε) x.problem (x.act b).problem →
    ∀ z : Fld, ∀ᶠ p : RayPrime in cofinite, ∀ m, p.gen ∣ m → ((x.shift (m * z)).act b).v ≠ 0 ∧ Pair Y ξ c (x.shift (m * z)).problem ((x.shift (m * z)).act b).problem := by
  obtain ⟨h, o, up⟩ := exists_up Y o e
  refine ⟨h, o, fun x b c n n' pair z => ?_⟩
  filter_upwards [up pair _ (mul_pos o x.w.pos), congruent_direction W x.le o.le n x.u z 0,
    congruent_direction W x.le o.le n' (x.act b).u ((b 1 1).1 * z) (-(b 1 0).1 * z)] with p up u v m d
  refine ⟨ne_of_eq_of_ne (by simp; ring) (v m d).1, up (by simpa [Ray.problem] using (u m d).2 x.B) ?_⟩
  have e : ((x.shift (m * z)).act b).u / ((x.shift (m * z)).act b).v = ((x.act b).u + m * ((b 1 1).1 * z)) / ((x.act b).v + m * (-(b 1 0).1 * z)) := by simp; ring
  exact (e ▸ (v m d).2 (x.act b).B :)

def idle : Subgroup SL(2, Frac) where
  carrier := {b | ∀ a, ∀ ε > 0, ∃ ξ > 0, ∃ S : Finset SL(2, Frac), ∀ x : Ray, (∀ a ∈ S, (x.act a).Good Y ξ) → dist (Y.val (x.act a).problem) (Y.val (x.act (a * b)).problem) < ε}
  one_mem' _ _ e := ⟨1, one_pos, ∅, by simp [e]⟩
  inv_mem' {b} h a := by simpa only [inv_mul_cancel_right, dist_comm] using h (a * b⁻¹)
  mul_mem' {b c} h k a ε e := by
    classical
    obtain ⟨⟨ξ, p, S, h⟩, ξ', q, T, k⟩ := And.intro (h a _ (half_pos e)) (k (a * b) _ (half_pos e))
    refine ⟨_, lt_min p q, S ∪ T, fun x g => ?_⟩
    rw [← mul_assoc, ← add_halves ε]
    exact (dist_triangle ..).trans_lt (add_lt_add (h x fun a m => (g a (by simp [m])).imp_right (by grind)) (k x fun a m => (g a (by simp [m])).imp_right (by grind)))

theorem toRat_mem_valueStabiliser (γ) (m : γ ∈ Γ₀) : toRat γ ∈ idle Y := fun a ε e => open Classical in ⟨1, one_pos, {a, a * toRat γ}, fun x g => by
  rwa [x.act_mul, Y.val_eq ((x.act a).near m (g a (by simp)).1.2 (x.act_mul ▸ (g _ (by simp)).1.2)), dist_self]⟩

theorem reflect_mem_valueStabiliser (b) (m : b ∈ idle Y) : reflect b ∈ idle Y := fun a ε e => by
  classical
  obtain ⟨ξ, o, S, h⟩ := m (reflect a) ε e
  refine ⟨ξ, o, {a, a * reflect b} ∪ S.image reflect, fun x g => ?_⟩
  replace h := h x.flip fun c m => by
    obtain ⟨n, l⟩ := g _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))
    rw [x.flip_act]
    generalize x.act _ = y at n l
    exact ⟨by simpa using n.symm, (Y.ex_eq (y.near_flip n)).trans_le l⟩
  rwa [x.flip_act, x.flip_act, reflect_mul, reflect_reflect, Y.val_eq (Ray.near_flip _ (g a (by simp)).1), Y.val_eq (Ray.near_flip _ (g (a * reflect b) (by simp)).1)] at h

variable {Y} in
theorem mem_stabiliser_of_not_differs (tri : (b 0 1).1 = 0) (n : ¬Differs Y (ofRat b)) : b ∈ idle Y := fun a ε e => by
  classical
  contrapose! n
  refine ⟨_, half_pos e, fun ξ o => ?_⟩
  obtain ⟨h, o, up⟩ := exists_shift Y o (half_pos e)
  obtain ⟨x, g, far⟩ := n h o {a, a * b}
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Ray.act_mul] at g far
  generalize x.act a = x at g far
  obtain ⟨d, d0, conj⟩ := exists_conj b
  obtain ⟨u, v, v0, e⟩ := IsFractionRing.div_surjective FldInt (x.u / x.v)
  replace v0 := nonZeroDivisors.ne_zero v0
  obtain ⟨p, up, -, i, j, k⟩ := ((up x b (c := ε / 2) g.1.1.2 g.2.1.2 ⟨g.1.2, g.2.2, by simpa⟩ (x.u)).and_frequently (frequently_coprime (mul_ne_zero d0 v0))).exists
  obtain ⟨z, pair⟩ := up (-i * p.gen) (by simp)
  obtain ⟨γ, mem, comm⟩ := conj (upper (d * (j * u))) (by simp [Fin.forall_fin_two])
  have v1 : (x.shift ((-i * p.gen : FldInt) * x.u)).v ≠ 0 := g.1.1.2
  have u0 : ((x.shift ((-i * p.gen : FldInt) * x.u)).act (toRat (upper (d * (j * u))))).u = 0 := by
    rw [div_eq_div_iff (by simpa) g.1.1.2] at e
    replace k := congrArg (algebraMap FldInt Fld) k
    simp [NumberField.RingOfIntegers.coe_eq_algebraMap] at k ⊢; grind
  generalize x.shift _ = y at z pair v1 u0
  have b0 : (b 0 0).1 ≠ 0 := fun e => by simpa [e, tri] using congrArg Prod.fst (det_eq b)
  have v2 : (y.act (toRat (upper (d * (j * u))))).v ≠ 0 := by simpa
  replace comm := congrArg y.act comm
  simp only [Ray.act_mul] at comm
  have near := y.near (by simp [mem_Γ₀]) v1 v2
  generalize y.act (toRat _) = y' at u0 v2 comm near
  replace pair := pair.congr near ((y.act b).near mem z (by simp [← comm, u0, b0, v2]))
  exact ⟨y'.B, _, _, y'.le, by simpa [← comm, Ray.problem, u0, tri] using pair⟩

end RankTwoForms.Integers.Orbits.Apart
