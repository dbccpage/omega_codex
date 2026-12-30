import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.GrunwaldWang.Local
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalComparison
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.PairOrbit

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

variable [Datum] {v : Place F} {α : Type*} {φ : (Full D)ˣ → α} {h k : (Full D)ˣ}

def Full.Scalar (h : (Full D)ˣ) : Prop :=
  (∀ w x, Commute x ((realSplit D ∅ w).mat h)) ∧ ∀ v : Place F, (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ x, Commute x (Addr.fin v (Finset.notMem_empty v) h.1)

variable (φ) in
def Unsigned : Prop := ℓ = 2 → 8 ∣ n → ∃ k, (∀ g, φ (g * k) = φ g) ∧ Full.Scalar k ∧
  ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → Away.fin v (Finset.notMem_empty v) (reducedNorm₂ k.1) = 2 ^ (n / 2)

variable (φ) in
structure Fixed : Prop where
  central (z g) : φ (central z * g) = φ g
  ramified {v : Place F} (g) {k} : (ℓ : 𝓞 F) ∈ v.asIdeal → reducedNorm₂ (Units.val k) = 1 → φ (g * Addr.unitAt v (Finset.notMem_empty _) k) = φ g

theorem not_isSquare_two (e : ℓ = 2) : ¬IsSquare (2 : F) := fun ⟨r, h⟩ => by
  have := congrArg (fun x => (embL 0 x).valuation) ((congrArg (Nat.cast (R := F)) e).trans (h.trans (sq r).symm))
  simp at this; omega

theorem mem_of_two (l : (ℓ : 𝓞 F) ∈ v.asIdeal) (t : (2 : 𝓞 F) ∈ v.asIdeal) : ℓ = 2 := by_contra fun e =>
  have ⟨a, b, q⟩ := ((Nat.coprime_primes Fact.out Nat.prime_two).2 e).cast (R := 𝓞 F)
  v.isPrime.one_notMem (q ▸ add_mem (v.asIdeal.mul_mem_left a l) (v.asIdeal.mul_mem_left b t))

namespace Fixed

variable (f : Fixed φ)
include f

theorem of_trivial (T : Finset (Place F)) (r : Adelic.realUnit ∅ • h.1 = Adelic.realUnit ∅ • 1) (a : ∀ v ∉ T, ∀ o, Addr.fin v o h.1 = 1)
    (b : ∀ v ∈ T, (ℓ : 𝓞 F) ∈ v.asIdeal ∧ reducedNorm₂ (Addr.fin v (Finset.notMem_empty v) h.1) = 1) (g) : φ (g * h) = φ g := by
  induction T using Finset.cons_induction generalizing h g with
  | empty => rw [show h = 1 from Units.ext (Addr.ext_fin r fun v o => (a v o o).trans (map_one _).symm), mul_one]
  | cons w T out ih =>
    have o := Finset.notMem_empty w
    let u := Units.map (Addr.fin w o).toMonoidHom h
    have e {v} (z : v ≠ w) (o') : Addr.fin v o' (Addr.unitAt w o u⁻¹ * h).1 = Addr.fin v o' h.1 := by
      rw [Units.val_mul, map_mul, Addr.fin_unitAt_ne _ _ z, one_mul]
    rw [← f.ramified g (k := u) (b w (by simp)).1 (b w (by simp)).2, ← ih (h := Addr.unitAt w o u⁻¹ * h) _ _ _ (g * Addr.unitAt w o u)]
    · simp [mul_assoc]
    · rw [Units.val_mul, ← smul_mul_assoc, Addr.realUnit_smul_unitAt, smul_mul_assoc, one_mul, r]
    · intro v t o'
      obtain rfl | z := eq_or_ne v w
      · rw [Units.val_mul, map_mul, Addr.fin_unitAt]; exact u.inv_mul
      · exact (e z o').trans (a v (by simp [z, t]) o')
    · exact fun v t => by rw [e (ne_of_mem_of_not_mem t out)]; exact b v (by simp [t])

theorem of_pow (s : Full.Scalar h) (e : ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → ∃ b, b ^ n = Away.fin v (Finset.notMem_empty v) (reducedNorm₂ h.1)) (g) :
    φ (g * h) = φ g := by
  obtain ⟨T, t⟩ : ∃ T : Finset (Place F), ∀ v, v ∈ T ↔ (ℓ : 𝓞 F) ∈ v.asIdeal := by
    simpa using (Ideal.finite_factors (I := .span {(ℓ : 𝓞 F)}) (by simp [NeZero.ne])).exists_finset
  choose! b e using e
  let c := algebraMap F FullAdeleRing (n : F)⁻¹ * trd h.1
  have key {K : Type} [Field K] (ψ : FullAdeleRing →+* K) {r} (e : ψ (trd h.1) = n * r) : ψ c = r := by
    rw [map_mul, e, ← mul_assoc, ← map_natCast (ψ.comp (algebraMap F FullAdeleRing)) n, ← RingHom.comp_apply, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 n_ne_zero), map_one, one_mul]
  obtain ⟨z, p, q, r⟩ : ∃ z : FullAdeleRing, Away.inf z = Away.inf c ∧ (∀ v ∉ T, ∀ o, Away.fin v o z = Away.fin v o c) ∧ ∀ v ∈ T, ∀ o, Away.fin v o z = b v := by
    refine ⟨c + ∑ v ∈ T, Scal.single ∅ v (b v - Away.fin v (Finset.notMem_empty v) c), by simp, fun v m o => ?_, fun v m o => ?_⟩ <;> rw [map_add, map_sum]
    · exact add_eq_left.2 (Finset.sum_eq_zero fun w k => Scal.fin_single_ne o (ne_of_mem_of_not_mem k m).symm _)
    · rw [Finset.sum_eq_single_of_mem v m fun w _ k => Scal.fin_single_ne o k.symm _, Scal.fin_single, add_sub_cancel]
  replace p (w) : (realSplit D ∅ w).mat (algebraMap FullAdeleRing _ z) = (realSplit D ∅ w).mat h := by
    obtain ⟨r, e⟩ := Matrix.mem_range_scalar_of_commute_single fun _ _ _ => s.1 w _
    rw [Split.mat_algebraMap, val_realSplit, p, ← val_realSplit (B := D), key (r := r) _ (by rw [← Split.trace_mat, ← e]; simp)]; exact e
  replace q (v) (m : v ∉ T) (o) : Addr.fin v o (algebraMap FullAdeleRing _ z) = Addr.fin v o h.1 := by
    obtain ⟨r, e⟩ := Alg.exists_eq_algebraMap fun _ => (s.2 v ((t v).not.1 m) _).eq
    rw [Addr.fin_algebraMap, q v m, key (r := r) _ (by rw [← Addr.reducedTrace_finiteComponent, e, reducedTrace_algebraMap₃]), e]
  obtain ⟨z, rfl⟩ : IsUnit z := by
    rw [← isUnit_pow_iff n_ne_zero, ← reducedNorm_algebraMap₅ (B := D)]
    convert (unitReducedNorm h).isUnit using 1
    refine Scal.ext_real (B := D) (fun w => by rw [val_unitNrd, ← Split.det_mat, p, Split.det_mat]) fun v o => ?_
    by_cases m : v ∈ T
    · rw [reducedNorm_algebraMap₅, map_pow, r v m, e v ((t v).1 m), val_unitNrd]
    · rw [← Addr.reducedNorm_finiteComponent, q v m, Addr.reducedNorm_finiteComponent, val_unitNrd]
  have one {A : Type} [Ring A] (ψ : Full D →+* A) (e : ψ (algebraMap FullAdeleRing _ z) = ψ h) : ψ (SteinbergForms.central z⁻¹ * h).1 = 1 := by
    rw [Units.val_mul, map_mul, ← e, val_central, ← map_mul, ← map_mul, z.inv_mul, map_one, map_one]
  rw [← f.central z⁻¹, (show Commute (SteinbergForms.central z⁻¹) g from Units.ext (Algebra.commutes z⁻¹.1 g.1)).left_comm]
  refine f.of_trivial T ?_ (fun v m o => one _ (q v m o)) (fun v m => ⟨(t v).1 m, ?_⟩) g
  · rw [← realAddr_realMat, one realMat (funext p), ← realAddr_realMat, map_one realMat]
  · rw [Addr.reducedNorm_finiteComponent, Units.val_mul, map_mul, map_mul, ← e v ((t v).1 m), ← r v m (Finset.notMem_empty v), val_central, reducedNorm_algebraMap₅,
      map_pow, ← mul_pow, ← map_mul, z.inv_mul, map_one, one_pow]

theorem of_rational (u : Unsigned φ) (s : Full.Scalar h) {a : F} (e : ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → Away.fin v (Finset.notMem_empty v) (reducedNorm₂ h.1) = algebraMap F _ a)
    (e' : ∀ᶠ v in cofinite, Away.fin v (Finset.notMem_empty v) (reducedNorm₂ h.1) = algebraMap F _ a) (g) : φ (g * h) = φ g := by
  have loc : ∀ᶠ v : Place F in cofinite, ∃ b : v.adicCompletion F, b ^ n = algebraMap F _ a := by
    filter_upwards [e', eventually_norm_nat F (NeZero.ne ℓ)] with v e l
    refine (Alg.exists_eq_algebraMap fun _ => (s.2 v (fun k => ((norm_int_lt_iff v _).2 k).ne (by simpa using l)) _).eq).imp fun r q => ?_
    rw [← e, ← Addr.reducedNorm_finiteComponent, q, reducedNorm_algebraMap₅]
  obtain two | two := ne_or_eq ℓ 2
  · exact f.of_pow s (fun v m => e v m ▸ Wang.pow_of_odd n_ne_zero loc fun k => two (mem_of_two m k)) g
  obtain ⟨b, rfl | ⟨d, rfl⟩⟩ := Wang.pow_of_two n_ne_zero loc (not_isSquare_two two)
  · exact f.of_pow s (fun v m => ⟨algebraMap F _ b, by rw [e v m, map_pow]⟩) g
  obtain ⟨k, p, t, q⟩ := u two d
  rw [← p g, ← f.of_pow (h := k⁻¹ * h) ⟨fun w x => ?_, fun v m x => ?_⟩ (fun v m => ⟨algebraMap F _ b, ?_⟩) (g * k), mul_assoc, mul_inv_cancel_left]
  · rw [Units.val_mul, map_mul]; exact (Commute.units_inv_right (u := (realSplit D ∅ w).glAt k) (t.1 w x)).mul_right (s.1 w x)
  · rw [Units.val_mul, map_mul]; exact (Commute.units_inv_right (u := Units.map (Addr.fin v _).toMonoidHom k) (t.2 v m x)).mul_right (s.2 v m x)
  · have := e v m
    rw [← mul_inv_cancel_left k h, Units.val_mul, map_mul, map_mul, q v m, map_mul (algebraMap F _), map_pow, map_pow, map_ofNat, mul_comm] at this
    exact (mul_right_cancel₀ (pow_ne_zero _ two_ne_zero) this).symm

theorem of_central (u : Unsigned φ) {p : ℕ} [Fact p.Prime] (P : SplitPrime D p) {a : F} (e : reducedNorm₂ h.1 = algebraMap F FullAdeleRing a)
    (c : ∀ (L : Type) [NontriviallyNormedField L] (t : Split D P.Scal L), t.Central (Units.map (Alg.map (FullAdeleRing.away _)).toMonoidHom h)) (g) :
    φ (g * h) = φ (g * P.full.gl (P.full.glAt h)) := by
  have i := P.isAt_split (Finset.notMem_empty _)
  have q {v} (z : v ≠ P.place) (o) : Addr.fin v o (P.full.gl (P.full.glAt h)⁻¹ * h).1 = Addr.fin v o h.1 := by
    rw [Units.val_mul, map_mul, i.fin_gl o z, one_mul]
  have r {v} (z : v ≠ P.place) (o) : Away.fin v o (reducedNorm₂ (P.full.gl (P.full.glAt h)⁻¹ * h).1) = algebraMap F _ a := by
    rw [← Addr.reducedNorm_finiteComponent, q z, Addr.reducedNorm_finiteComponent, e, Away.fin_algebraMap]
  refine Eq.trans (by simp [mul_assoc]) (f.of_rational u (h := P.full.gl (P.full.glAt h)⁻¹ * h) ⟨fun w x => ?_, fun v m x => ?_⟩
    (fun v m => r (by rintro rfl; exact P.ell_notMem m) _) ((eventually_cofinite_ne P.place).mono fun v z => r z _) _)
  · obtain ⟨z, k⟩ := c ℂ (realSplit D _ w)
    have (y : Full D) : (realSplit D ∅ w).mat y = (realSplit D {P.place} w).mat (Alg.map (FullAdeleRing.away _) y) := by
      induction y using Alg.induction with
      | add _ _ a b => simp only [map_add, a, b]
      | smul => simp [realSplit_of, val_realSplit]
    rw [Units.val_mul, map_mul, (i.apart_real w).symm.mat_gl, one_mul, (this _).trans k]; exact Algebra.commute_algebraMap_right ..
  obtain rfl | z := eq_or_ne v P.place
  · rw [i.mat_eq_iff (y := 1) |>.1 (by rw [Units.val_mul, map_mul, Split.mat_gl, map_one]; exact (P.full.glAt h).inv_mul), map_one]; exact .one_right x
  obtain ⟨ρ⟩ := nonempty_algEquiv D m
  have o := Finset.notMem_singleton.2 z
  obtain ⟨t, k⟩ := c _ (.ofAlgEquiv o ρ)
  rw [q z, show Addr.fin v _ h.1 = Addr.fin v o (Alg.map (FullAdeleRing.away _) h.1) from Alg.ext_coord fun i => by simp [Alg.coord_map],
    show Addr.fin v o (Alg.map (FullAdeleRing.away _) h.1) = _ from ρ.injective (k.trans (ρ.commutes t).symm)]
  exact Algebra.commute_algebraMap_right ..

end SteinbergForms.Fixed
