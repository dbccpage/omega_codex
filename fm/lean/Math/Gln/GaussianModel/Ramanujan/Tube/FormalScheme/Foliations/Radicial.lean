import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.Defs

namespace RamanujanBound.Tube.Radicial
open TensorProduct
variable {A C M : Type} [CommRing A] [CommRing C] [Algebra A C] [Module.Finite A C] [AddCommGroup M] [Module A M]

theorem exists_smul_mem (f : C →ₗ[A] M) (z : f 1 = 0) {q : PrimeSpectrum A} (m : q ∈ Module.support A C) {c : C}
    (h : c ⊗ₜ[A] 1 = 1 ⊗ₜ c) : ∃ s ∉ q.asIdeal, s • f c ∈ (q.asIdeal • ⊤ : Submodule A M) := by
  let K := q.asIdeal.ResidueField
  let N : Submodule A M := q.asIdeal • ⊤
  have : Nontrivial (K ⊗[A] C) := (Module.mem_support_iff_nontrivial_residueField_tensorProduct q).1 m
  obtain ⟨μ, e⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := K ⊗[A] C))
  let l := TensorProduct.mk (A ⧸ q.asIdeal) K (M ⧸ N)
  have : l (μ (1 ⊗ₜ c)) (N.mkQ (f 1)) = l (μ 1) (N.mkQ (f c)) :=
    congrArg (lift ((l.restrictScalars₁₂ A A).compl₁₂ (μ.restrictScalars A ∘ₗ TensorProduct.mk A K C 1) (N.mkQ ∘ₗ f))) h
  rw [z, e, map_zero, map_zero, eq_comm, IsLocalizedModule.eq_zero_iff (nonZeroDivisors (A ⧸ q.asIdeal))] at this
  obtain ⟨⟨⟨s⟩, n⟩, e⟩ := this
  exact ⟨s, fun m => nonZeroDivisors.ne_zero n (Ideal.Quotient.eq_zero_iff_mem.2 m), (Submodule.Quotient.mk_eq_zero N).1 e⟩

theorem exists_mul_pow_mem {J q : Ideal A} (h : q ∈ J.minimalPrimes) {x : A} (m : x ∈ q) : ∃ s ∉ q, ∃ n : ℕ, s * x ^ n ∈ J := by
  have := h.1.1
  by_contra! H
  obtain ⟨r, pr, l, d⟩ := J.exists_le_prime_disjoint (q.primeCompl ⊔ .powers x) <| Set.disjoint_right.2 fun y m => by
    obtain ⟨s, o, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 m
    exact H s o n
  exact Set.disjoint_left.1 d (h.2 ⟨pr, l⟩ (fun y m => by_contra fun n => Set.disjoint_left.1 d m (Submonoid.mem_sup_left n)) m)
    (Submonoid.mem_sup_right (Submonoid.mem_powers x))

theorem exists_pow (p : ℕ) [hp : Fact p.Prime] [CharDvd C p] (h : ∀ c : C, ∃ n : ℕ, (c ^ p ^ n) ⊗ₜ[A] 1 = 1 ⊗ₜ (c ^ p ^ n)) (c : C) :
    ∃ (n : ℕ) (a : A), algebraMap A C a = c ^ p ^ n := by
  let B : Submodule A C :=
    { carrier := {c | ∃ (n : ℕ) (a : A), algebraMap A C a = c ^ p ^ n}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := fun {x y} ⟨n, a, e⟩ ⟨m, b, f⟩ => ⟨n + m, a ^ p ^ m + b ^ p ^ n, by
        rw [← frob_apply C, map_add, map_add, map_pow, map_pow, e, f, frob_apply, frob_apply]; ring⟩
      smul_mem' := fun s x ⟨n, a, e⟩ => ⟨n, s ^ p ^ n * a, by simp [Algebra.smul_def, mul_pow, e]⟩ }
  have root {s t : A} {x : C} {n : ℕ} (d : t ∣ s ^ p ^ n) (z : t • B.mkQ (x ^ p ^ n) = 0) : s • B.mkQ x = 0 := by
    obtain ⟨u, d⟩ := d
    have : B.mkQ ((s • x) ^ p ^ n) = 0 := by rw [smul_pow, map_smul, d, mul_comm, mul_smul, z, smul_zero]
    obtain ⟨m, a, e⟩ := (Submodule.Quotient.mk_eq_zero B).1 this
    exact (Submodule.Quotient.mk_eq_zero B).2 ⟨n + m, a, by rw [e, pow_add, pow_mul]⟩
  by_contra H
  have : Module.annihilator A (C ⧸ B) ≠ ⊤ := fun e =>
    H ((Submodule.Quotient.mk_eq_zero B).1 ((Module.annihilator_eq_top_iff.1 e).elim _ _))
  obtain ⟨q, min⟩ := Ideal.nonempty_minimalPrimes this
  have pr := min.1.1
  have m : ⟨q, pr⟩ ∈ Module.support A (C ⧸ B) := Module.mem_support_iff_of_finite.2 min.1.2
  have : q • ⊤ ≤ Submodule.torsion' A (C ⧸ B) q.primeCompl := Submodule.smul_le.2 fun x m y _ => by
    obtain ⟨y, rfl⟩ := B.mkQ_surjective y
    obtain ⟨s, o, n, m⟩ := exists_mul_pow_mem min m
    refine ⟨⟨s, o⟩, (mul_smul s x _).symm.trans (root (n := n) ?_ (Module.mem_annihilator.1 m _))⟩
    rw [mul_pow]
    exact mul_dvd_mul (dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)) (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le)
  obtain ⟨⟨x⟩, ne⟩ := Module.mem_support_iff'.1 m
  obtain ⟨n, e⟩ := h x
  obtain ⟨s, o, m⟩ := exists_smul_mem B.mkQ ((Submodule.Quotient.mk_eq_zero B).2 ⟨0, 1, by simp⟩)
    (Module.support_subset_of_surjective _ B.mkQ_surjective m) e
  obtain ⟨t, z⟩ := this m
  exact ne (t * s) (pr.mul_notMem t.2 o) (root (dvd_pow_self _ (pow_ne_zero n hp.out.ne_zero)) ((mul_smul ..).trans z))

end RamanujanBound.Tube.Radicial
