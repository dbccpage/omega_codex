import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.IntermediateStatements
import Gln.Results.Clauses.LFunctions.LanglandsLifts.BrauerNesbittUnitary

set_option autoImplicit false

open Function

noncomputable section
namespace MainClauses.ArithmeticGeometry.Twist
open Lift (U)
namespace Clifford

theorem core {H Δ V A : Type} [Group H] [Group Δ] [Group V] [Group A] (q : H →* Δ) (hq : Surjective q) (f : H → V) (e : A →* V) (he : Injective e)
    (hc : ∀ a v, v * e a = e a * v) (fm : ∀ a b, q a = 1 → q b = 1 → f (a * b) = f a * f b)
    (hu : ∀ g, ∃ u, ∀ m, q m = 1 → u * f m = f (g * m * g⁻¹) * u) (sch : ∀ v, (∀ m, q m = 1 → f m * v = v * f m) → ∃ a, v = e a) :
    ∃ (c : Δ → Δ → A) (R : H → V), (∀ x, c 1 x = 1 ∧ c x 1 = 1) ∧ (∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) ∧ R 1 = 1 ∧
      (∀ m g, q m = 1 → R (m * g) = f m * R g) ∧ ∀ g h, R g * R h = e (c (q g) (q h)) * R (g * h) := by
  have f1 : f 1 = 1 := by simpa using fm 1 1 (map_one q) (map_one q)
  have h0 : ∀ x, ∃ (s : H) (u : V), q s = x ∧ (∀ m, q m = 1 → u * f m = f (s * m * s⁻¹) * u) ∧ (x = 1 → s = 1 ∧ u = 1) := fun x => by
    by_cases h : x = 1
    · exact ⟨1, 1, by simp [h], fun m _ => by simp, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨s, rfl⟩ := hq x
      obtain ⟨u, hu⟩ := hu s
      exact ⟨s, u, rfl, hu, fun e => absurd e h⟩
  choose s u hs hsu h1 using h0
  obtain ⟨R, hR⟩ : ∃ R : H → V, ∀ g, R g = f (g * (s (q g))⁻¹) * u (q g) := ⟨_, fun _ => rfl⟩
  have r1 : R 1 = 1 := by simp [hR, h1 1 rfl, f1]
  have left : ∀ m g, q m = 1 → R (m * g) = f m * R g := fun m g h => by
    rw [hR, hR, map_mul, h, one_mul, mul_assoc m, fm _ _ h (by simp [hs]), mul_assoc]
  have cj : ∀ g m, q m = 1 → R g * f m = f (g * m * g⁻¹) * R g := fun g m h => by
    rw [hR, mul_assoc, hsu _ _ h, ← mul_assoc, ← mul_assoc, ← fm _ _ (by simp [hs]) (by simp [h]), ← fm _ _ (by simp [h]) (by simp [hs])]
    congr 2; group
  have right : ∀ g m, q m = 1 → R (g * m) = R g * f m := fun g m h => by
    rw [cj g m h, ← left _ _ (by simp [h]), inv_mul_cancel_right]
  have h2 : ∀ g h, ∃ a, R g * R h = e a * R (g * h) := fun g h => by
    obtain ⟨a, ha⟩ := sch ((R (g * h))⁻¹ * (R g * R h)) fun m hm => by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, cj _ _ hm, mul_assoc, mul_inv_cancel_left, mul_assoc (R g), cj _ _ hm, ← mul_assoc (R g),
        cj _ _ (by simp [hm]), mul_assoc (f _)]
      congr 2; group
    exact ⟨a, by rw [← hc, ← ha, mul_inv_cancel_left]⟩
  choose c hc0 using h2
  have key : ∀ g h, R g * R h = e (c (s (q g)) (s (q h))) * R (g * h) := fun g h => by
    have a : q (g * (s (q g))⁻¹) = 1 := by simp [hs]
    have b : q ((s (q h))⁻¹ * h) = 1 := by simp [hs]
    calc R g * R h = f (g * (s (q g))⁻¹) * (R (s (q g)) * R (s (q h))) * f ((s (q h))⁻¹ * h) := by
          rw [← mul_assoc, ← left _ _ a, mul_assoc, ← right _ _ b, inv_mul_cancel_right, mul_inv_cancel_left]
      _ = _ := by
          rw [hc0, ← mul_assoc, hc, mul_assoc (e _), ← left _ _ a, mul_assoc (e _), ← right _ _ b]
          congr 2; group
  refine ⟨fun x y => c (s x) (s y), R, fun x => ?_, fun x y z => ?_, r1, left, key⟩
  · obtain ⟨g, rfl⟩ := hq x
    have a := key 1 g
    have b := key g 1
    rw [r1, one_mul, one_mul, map_one, right_eq_mul] at a
    rw [r1, mul_one, mul_one, map_one, right_eq_mul] at b
    exact ⟨he (a.trans e.map_one.symm), he (b.trans e.map_one.symm)⟩
  · obtain ⟨g, rfl⟩ := hq x
    obtain ⟨h, rfl⟩ := hq y
    obtain ⟨k, rfl⟩ := hq z
    have a := mul_assoc (R g) (R h) (R k)
    rw [key g h, key h k, mul_assoc, key, ← mul_assoc (R g), hc, mul_assoc _ (R g), key g, mul_assoc g, ← mul_assoc (e _), ← mul_assoc (e _), ← map_mul e, ← map_mul e,
      map_mul q, map_mul q] at a
    exact he (mul_right_cancel a)

def scalar (n : ℕ) : Circle →* U n where
  toFun c := ⟨(c : ℂ) • 1, Matrix.mem_unitaryGroup_iff.2 (by
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_smul])⟩
  map_one' := Subtype.ext (one_smul _ _)
  map_mul' a b := Subtype.ext (by
    show ((a * b : Circle) : ℂ) • (1 : Matrix _ _ ℂ) = ((a : ℂ) • 1) * ((b : ℂ) • 1)
    rw [smul_mul_smul_comm, one_mul, Circle.coe_mul])

end Clifford

theorem s_clifford : St_clifford := by
  classical
  intro Z Δ _ _ _ _ H M q n r hle ho hq hk hr hi ht
  let j : Fin n := ⟨0, hi.1⟩
  obtain ⟨f, hf⟩ : ∃ f : H → U n, ∀ (g : H) (h : g.val ∈ M), f g = r ⟨g, h⟩ :=
    ⟨fun g => if h : g.val ∈ M then r ⟨g, h⟩ else 1, fun g h => dite_eq_left h⟩
  obtain ⟨c, R, c1, c2, r1, left, key⟩ := Clifford.core q hq f (Clifford.scalar n)
    (fun a b h => Circle.ext (by simpa [Clifford.scalar] using congrFun (congrFun (congrArg Subtype.val h) j) j))
    (fun a v => Subtype.ext (by
      show v.val * ((a : ℂ) • 1) = ((a : ℂ) • 1) * v.val
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]))
    (fun a b ha hb => by
      rw [hf _ ((hk _).1 ha), hf _ ((hk _).1 hb), hf _ ((hk _).1 (by rw [map_mul, ha, hb, mul_one])), ← map_mul r]; rfl)
    (fun g => by
      have mem : ∀ m : M, g.val * m * g.val⁻¹ ∈ M := fun m =>
        (hk (g * ⟨m, hle m.2⟩ * g⁻¹)).1 (by simp only [map_mul, (hk ⟨m, hle m.2⟩).2 m.2, mul_one, map_inv, mul_inv_cancel])
      obtain ⟨u, hu⟩ := Lift.s_unitary M n r (r.comp (MonoidHom.mk' (fun m => ⟨_, mem m⟩) fun a b => Subtype.ext (by simp [mul_assoc])))
        fun m => ht g g.2 ⟨_, mem m⟩ m (by simp [mul_assoc])
      refine ⟨u, fun m hm => ?_⟩
      rw [hf _ ((hk _).1 hm), hf (g * m * g⁻¹) (mem ⟨m, (hk _).1 hm⟩)]
      exact (eq_mul_inv_iff_mul_eq.1 (hu ⟨m, (hk _).1 hm⟩)).symm)
    (fun v hv => by
      obtain ⟨a, ha⟩ := hi.scalar v.val fun m => by
        have := hv ⟨m, hle m.2⟩ ((hk _).2 m.2)
        rw [hf _ m.2] at this
        exact congrArg Subtype.val this
      have h := Matrix.mem_unitaryGroup_iff.1 v.2
      rw [ha, star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.mul_conj] at h
      have h1 : Complex.normSq a = 1 := by simpa using congrFun (congrFun h j) j
      exact ⟨⟨a, mem_sphere_zero_iff_norm.2 (by rw [Complex.norm_def, h1, Real.sqrt_one])⟩, Subtype.ext ha⟩)
  refine ⟨c, R, c1, c2, continuous_iff_continuousAt.2 fun g => ?_, fun x g e => ?_, fun g h => ?_⟩
  · have o : IsOpen {x : H | x.val * g.val⁻¹ ∈ M} := ho.preimage (f := fun x : H => x.val * g.val⁻¹) (by fun_prop)
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (o.mem_nhds (by simp))
    refine ((hr.comp (Continuous.subtype_mk (f := fun x : {x : H | x.val * g.val⁻¹ ∈ M} => x.val.val * g.val⁻¹) (by fun_prop) fun x => x.2)).mul
      (continuous_const (y := R g))).congr fun x => ?_
    have := left (x.val * g⁻¹) g ((hk _).2 x.2)
    rw [inv_mul_cancel_right, hf (x.val * g⁻¹) x.2] at this
    exact this.symm
  · have h : g.val ∈ M := e ▸ x.2
    rw [← mul_one g, left _ _ ((hk _).2 h), r1, mul_one, hf _ h]
    exact congrArg r (Subtype.ext e)
  · refine (congrArg Subtype.val (key g h)).trans ?_
    show ((c (q g) (q h) : ℂ) • 1) * (R (g * h)).val = _
    rw [smul_mul_assoc, one_mul]

end MainClauses.ArithmeticGeometry.Twist
