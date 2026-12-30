import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.SemisimpleMatrices

open Matrix
open IsNilpotent (exp)

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {k n m : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem unipotent_mul {R : Type} [Ring R] {a b : R} (h : Commute a b) (ha : IsNilpotent (a - 1)) (hb : IsNilpotent (b - 1)) :
    IsNilpotent (a * b - 1) := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by noncomm_ring
  have c : Commute (a - 1) b := h.sub_left (Commute.one_left b)
  rw [e]
  exact ((c.mul_left (Commute.refl b)).sub_right (Commute.one_right _)).isNilpotent_add (c.isNilpotent_mul_right ha) hb

theorem unipotent_pow {R : Type} [Ring R] {a : R} (ha : IsNilpotent (a - 1)) (j : ℕ) : IsNilpotent (a ^ j - 1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; exact unipotent_mul (Commute.pow_self a j) ih ha

theorem commute_of_commute_unipotent_pow {R : Type} [Ring R] [Algebra k R] {u X : R} (hu : IsNilpotent (u - 1)) {j : ℕ} (pos : 0 < j)
    (h : u ^ j * X = X * u ^ j) : u * X = X * u := by
  set A : Module.End k R := LinearMap.mulLeft k u with hA
  set B : Module.End k R := LinearMap.mulRight k u with hB
  have AB : Commute A B := LinearMap.commute_mulLeft_right u u
  have nA : IsNilpotent (A - 1) := by
    have e : A - 1 = LinearMap.mulLeft k (u - 1) := by
      ext y
      simp [hA, sub_mul]
    rw [e]
    exact (LinearMap.isNilpotent_mulLeft_iff k _).2 hu
  have nB : IsNilpotent (B - 1) := by
    have e : B - 1 = LinearMap.mulRight k (u - 1) := by
      ext y
      simp [hB, mul_sub]
    rw [e]
    exact (LinearMap.isNilpotent_mulRight_iff k _).2 hu
  have cm : ∀ a b c d : ℕ, Commute (A ^ a * B ^ b) (A ^ c * B ^ d) := fun a b c d =>
    ((Commute.pow_pow_self A a c).mul_right (AB.pow_pow a d)).mul_left ((AB.symm.pow_pow b c).mul_right (Commute.pow_pow_self B b d))
  have nS : IsNilpotent (∑ i ∈ Finset.range j, (A ^ i * B ^ (j - 1 - i) - 1)) :=
    Commute.isNilpotent_sum (fun i _ => unipotent_mul (AB.pow_pow _ _) (unipotent_pow nA _) (unipotent_pow nB _))
      (fun i i' _ _ => ((cm _ _ _ _).sub_right (Commute.one_right _)).sub_left (Commute.one_left _))
  have uj : IsUnit ((j : ℕ) : Module.End k R) := by
    have : IsUnit ((j : ℕ) : k) := (Nat.cast_ne_zero.2 pos.ne').isUnit
    simpa using this.map (algebraMap k (Module.End k R))
  have uS : IsUnit (∑ i ∈ Finset.range j, A ^ i * B ^ (j - 1 - i)) := by
    have := nS.isUnit_add_right_of_commute uj (Nat.cast_commute j _).symm
    rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one, sub_add_cancel] at this
  have inj := ((Module.End.isUnit_iff _).1 uS).1
  have z : (∑ i ∈ Finset.range j, A ^ i * B ^ (j - 1 - i)) ((A - B) X) = 0 := by
    rw [← Module.End.mul_apply, AB.geom_sum₂_mul, hA, hB, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h, sub_self]
  have z' : (A - B) X = 0 := inj (z.trans (map_zero _).symm)
  rw [hA, hB, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at z'
  exact sub_eq_zero.1 z'

omit [CharZero k] in
theorem intertwine_semisimple_part [IsAlgClosed k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {f g s t X : Module.End k V}
    (fs : Commute f s) (hs : s.IsSemisimple) (ns : IsNilpotent (f - s)) (gt : Commute g t) (ht : t.IsSemisimple) (nt : IsNilpotent (g - t))
    (h : X * f = g * X) : X * s = t * X := by
  have key : ∀ μ : k, f.maxGenEigenspace μ ≤ LinearMap.ker (X * s - t * X) := by
    intro μ v hv
    have hw : X v ∈ g.maxGenEigenspace μ := by
      obtain ⟨i, hi⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
      refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨i, ?_⟩
      have sc : SemiconjBy X (f - μ • 1) (g - μ • 1) := by
        rw [SemiconjBy, mul_sub, sub_mul, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      rw [← Module.End.mul_apply, ← (sc.pow_right i).eq, Module.End.mul_apply, hi, map_zero]
    have a : s v = μ • v := Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hv fs hs.isFinitelySemisimple ns
    have b : t (X v) = μ • X v := Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hw gt ht.isFinitelySemisimple nt
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, a, b, map_smul, sub_self]
  have top : ⊤ ≤ LinearMap.ker (X * s - t * X) := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    exact iSup_le key
  exact sub_eq_zero.1 (LinearMap.ker_eq_top.1 (top_le_iff.1 top))

theorem exists_unipotent_part [IsAlgClosed k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {f : Module.End k V} (unit : IsUnit f) :
    ∃ u : Module.End k V, IsNilpotent (u - 1) ∧ (u = 1 → f.IsSemisimple) ∧
      ∀ (X : Module.End k V) (j : ℕ) (c : k), 0 < j → c ≠ 0 → X * f ^ j = c • (f ^ j * X) → u * X = X * u := by
  obtain ⟨N, hN, s, hs, nil, ss, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := f)
  have fN : Commute f N := Algebra.commute_of_mem_adjoin_self hN
  have fs : Commute f s := Algebra.commute_of_mem_adjoin_self hs
  have Ns : Commute N s := Algebra.commute_of_mem_adjoin_singleton_of_commute hs fN.symm
  have us : IsUnit s := by
    have := nil.neg.isUnit_add_right_of_commute unit fN.symm.neg_left
    have e' : -N + f = s := by rw [neg_add_eq_iff_eq_add]; exact e
    rwa [e'] at this
  obtain ⟨S, rfl⟩ := us
  obtain ⟨u, hu⟩ : ∃ u : Module.End k V, u = ↑S⁻¹ * f := ⟨_, rfl⟩
  have fe : f = ↑S * u := by rw [hu, Units.mul_inv_cancel_left]
  have Su : Commute (↑S : Module.End k V) u := by
    rw [hu]
    exact ((Commute.refl (↑S : Module.End k V)).units_inv_right).mul_right fs.symm
  have nu : IsNilpotent (u - 1) := by
    have e' : u - 1 = ↑S⁻¹ * N := by
      have : f - ↑S = N := sub_eq_iff_eq_add.2 e
      rw [hu, ← this, mul_sub, Units.inv_mul]
    rw [e']
    exact Ns.symm.units_inv_left.isNilpotent_mul_left nil
  refine ⟨u, nu, fun h => by rw [fe, h, mul_one]; exact ss, fun X j c pos hc h => ?_⟩
  have fj : f ^ j = (↑S : Module.End k V) ^ j * u ^ j := by rw [← Su.mul_pow, ← fe]
  have nj : IsNilpotent (f ^ j - (↑S : Module.End k V) ^ j) := by
    have e' : f ^ j - (↑S : Module.End k V) ^ j = (↑S : Module.End k V) ^ j * (u ^ j - 1) := by rw [mul_sub, mul_one, ← fj]
    rw [e']
    exact ((Su.pow_pow j j).sub_right (Commute.one_right _)).isNilpotent_mul_left (unipotent_pow nu j)
  have cj : Commute (f ^ j) ((↑S : Module.End k V) ^ j) := fs.pow_pow j j
  have hS : X * (↑S : Module.End k V) ^ j = (c • (↑S : Module.End k V) ^ j) * X :=
    intertwine_semisimple_part (f := f ^ j) (g := c • f ^ j) cj (ss.pow j) nj ((cj.smul_left c).smul_right c)
      (Module.End.IsSemisimple_smul c (ss.pow j)) (by rw [← smul_sub]; exact nj.smul c) (by rw [h, smul_mul_assoc])
  refine commute_of_commute_unipotent_pow (k := k) nu pos ?_
  rw [fj, ← mul_assoc, hS, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc] at h
  exact ((S.isUnit.pow j).mul_left_cancel (smul_right_injective _ hc h)).symm

theorem exists_nilpotent_part [IsAlgClosed k] {Φ : Matrix n n k} (unit : IsUnit Φ) : ∃ ν : Matrix n n k, IsNilpotent ν ∧ (ν = 0 → IsSemisimple Φ) ∧
    ∀ (X : Matrix n n k) (j : ℕ) (c : k), 0 < j → c ≠ 0 → X * Φ ^ j = c • (Φ ^ j * X) → Commute ν X := by
  obtain ⟨u, nu, ss, comm⟩ := exists_unipotent_part (unit.map (Matrix.toLinAlgEquiv' (R := k) (n := n)))
  obtain ⟨U, rfl⟩ := (Matrix.toLinAlgEquiv' (R := k) (n := n)).surjective u
  refine ⟨U - 1, ?_, fun h => ?_, fun X j c pos hc h => ?_⟩
  · have := nu.map (Matrix.toLinAlgEquiv' (R := k) (n := n)).symm
    rwa [map_sub, map_one, AlgEquiv.symm_apply_apply] at this
  · exact ss (by rw [sub_eq_zero.1 h, map_one])
  · have := comm (Matrix.toLinAlgEquiv' X) j c pos hc (by rw [← map_pow, ← map_mul, ← map_mul, h, map_smul])
    rw [← map_mul, ← map_mul] at this
    have c' : Commute U X := (Matrix.toLinAlgEquiv' (R := k) (n := n)).injective this
    exact c'.sub_left (Commute.one_left X)

theorem trace_mul_eq_zero {Φ ν : Matrix n n k} (unit : IsUnit Φ) (nil : IsNilpotent ν) (comm : ∀ X, Commute X Φ → Commute ν X)
    (Z : Submodule k (Matrix n n k)) (keeps : ∀ x ∈ Z, Φ * x * Φ⁻¹ ∈ Z)
    (once : ∀ x ∈ Z, Φ * (Φ * x * Φ⁻¹ - x) * Φ⁻¹ - (Φ * x * Φ⁻¹ - x) = 0 → Φ * x * Φ⁻¹ - x = 0) : ∀ x ∈ Z, (ν * x).trace = 0 := by
  have det : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).1 unit
  let T : Module.End k (Matrix n n k) := LinearMap.mulRight k Φ⁻¹ ∘ₗ LinearMap.mulLeft k Φ - LinearMap.id
  have hT : ∀ x, T x = Φ * x * Φ⁻¹ - x := fun _ => rfl
  have maps : ∀ x ∈ Z, T x ∈ Z := fun x hx => by rw [hT]; exact Z.sub_mem (keeps x hx) hx
  let T' : Module.End k Z := T.restrict maps
  have hT' : ∀ x : Z, (T' x : Matrix n n k) = Φ * x * Φ⁻¹ - x := fun _ => rfl
  have dis : Disjoint (LinearMap.range T') (LinearMap.ker T') := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨y, rfl⟩ hy
    have h := congrArg Subtype.val (LinearMap.mem_ker.1 hy)
    rw [hT', hT'] at h
    exact Subtype.ext ((hT' y).trans (once y y.2 h))
  have top := Submodule.eq_top_of_disjoint _ _ (LinearMap.finrank_range_add_finrank_ker T').ge dis
  intro x hx
  obtain ⟨_, ⟨y, rfl⟩, z, hz, e⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := (⟨x, hx⟩ : Z))))
  have e' : x = (Φ * y * Φ⁻¹ - y) + z := (congrArg Subtype.val e).symm
  have hz' : Φ * z * Φ⁻¹ - z = 0 := (hT' z).symm.trans (congrArg Subtype.val (LinearMap.mem_ker.1 hz))
  have cz : Commute (z : Matrix n n k) Φ := by
    have := congrArg (· * Φ) (sub_eq_zero.1 hz')
    simp only [Matrix.nonsing_inv_mul_cancel_right _ _ det] at this
    exact this.symm
  have t1 : (ν * (z : Matrix n n k)).trace = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent ((comm _ cz).isNilpotent_mul_right nil)).eq_zero
  have t2 : (ν * (Φ * (y : Matrix n n k) * Φ⁻¹)).trace = (ν * (y : Matrix n n k)).trace := by
    rw [← mul_assoc, ← mul_assoc, (comm Φ (Commute.refl Φ)).eq, Matrix.trace_mul_comm, mul_assoc Φ, Matrix.nonsing_inv_mul_cancel_left _ _ det]
  rw [e', mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub, t1, t2, sub_self, add_zero]

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
