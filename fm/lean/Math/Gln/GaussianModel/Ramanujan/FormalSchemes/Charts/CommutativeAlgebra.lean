import Mathlib

namespace RamanujanBound.Formal.Chart

open DirectSum

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {I J : Ideal R} {f u v : R}

theorem exists_mul_mem [IsNoetherianRing R] (h : ∀ N, f ∈ J ⊔ I ^ N) : ∃ r ∈ I, (1 - r) * f ∈ J := by
  obtain ⟨r, e⟩ := (I.mem_iInf_smul_pow_eq_bot_iff (J.mkQ f)).1 <| (Submodule.mem_iInf _).2 fun N => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h N)
    rw [map_add, show J.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).2 ha, zero_add, ← mul_one b, ← smul_eq_mul, map_smul]
    exact Submodule.smul_mem_smul hb trivial
  exact ⟨r, r.2, by rw [sub_mul, one_mul]; exact (Submodule.Quotient.eq J).1 e.symm⟩

theorem mem_of_forall_pow [IsNoetherianRing R] (l : I ≤ Ideal.jacobson ⊥) (h : ∀ N, f ∈ J ⊔ I ^ N) : f ∈ J := by
  obtain ⟨r, m, e⟩ := exists_mul_mem h
  exact (J.unit_mul_mem_iff_mem (by simpa [neg_add_eq_sub] using Ideal.mem_jacobson_bot.1 (l m) (-1))).1 e

variable (k) in
theorem mem_radical [IsAlgClosed k] [t : Algebra.FiniteType k (R ⧸ I)] (l : I ≤ J) (h : ∀ φ : R →ₐ[k] k, J ≤ RingHom.ker φ → φ f = 0) :
    f ∈ J.radical := by
  have : Algebra.FiniteType k (R ⧸ J) := .of_surjective (Ideal.Quotient.factorₐ k l) (Ideal.Quotient.factor_surjective l)
  have := isJacobsonRing_of_finiteType (A := k) (B := R ⧸ J)
  obtain ⟨N, e⟩ : Ideal.Quotient.mk J f ∈ Ideal.radical ⊥ := by
    rw [Ideal.radical_eq_jacobson]
    refine Ideal.mem_sInf.2 fun M ⟨_, _⟩ => ?_
    let _ := Ideal.Quotient.field M
    have := finite_of_finite_type_of_isJacobsonRing k ((R ⧸ J) ⧸ M)
    let ψ : (R ⧸ J) ⧸ M →ₐ[k] k := IsAlgClosed.lift
    refine Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero ψ).1 ?_)
    exact h (ψ.comp ((Ideal.Quotient.mkₐ k M).comp (Ideal.Quotient.mkₐ k J))) fun a m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m]
  exact ⟨N, Ideal.Quotient.eq_zero_iff_mem.1 e⟩

variable {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] {n : ℤ}

theorem mul_mem {a b c : ℤ} (h : u ∈ 𝒜 a) (h' : v ∈ 𝒜 b) (e : a + b = c := by first | rfl | (push_cast; ring)) : u * v ∈ 𝒜 c :=
  e ▸ SetLike.mul_mem_graded h h'

theorem pow_mem (h : u ∈ 𝒜 n) (m : ℕ) : u ^ m ∈ 𝒜 (m * n) := SetLike.pow_mem_graded m h

theorem exists_coeffs {ι : Type*} [Fintype ι] {g : ι → R} {e : ι → ℤ} (hg : ∀ i, g i ∈ 𝒜 (e i)) (hf : f ∈ 𝒜 n)
    (m : f ∈ Ideal.span (.range g)) : ∃ a : ι → R, (∀ i, a i ∈ 𝒜 (n - e i)) ∧ ∑ i, a i * g i = f := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  refine ⟨fun i => decompose 𝒜 (a i) (n - e i), fun i => Subtype.prop _, ?_⟩
  rw [← decompose_of_mem_same 𝒜 hf, ← GradedRing.proj_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← coe_decompose_mul_add_of_right_mem 𝒜 (hg i), sub_add_cancel]; rfl

theorem inv_mem (m : u ∈ 𝒜 n) (h : u * v = 1) : v ∈ 𝒜 (-n) := by
  have := coe_decompose_mul_add_of_left_mem 𝒜 (b := v) (j := -n) m
  rw [h, add_neg_cancel, decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)] at this
  rw [left_inv_eq_right_inv ((mul_comm ..).trans h) this.symm]
  exact Subtype.prop _

theorem zpow_mem {u : Rˣ} (m : u.1 ∈ 𝒜 1) (n : ℤ) : (u ^ n).1 ∈ 𝒜 n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using pow_mem m n
  · exact inv_mem (u := (u ^ n).1) (by simpa using pow_mem m n) (by rw [zpow_neg, zpow_natCast, Units.mul_inv])

theorem coe_mem_map {J : Ideal (𝒜 0)} {f : 𝒜 0} : f.1 ∈ J.map (algebraMap (𝒜 0) R) ↔ f ∈ J := by
  refine ⟨fun h => ?_, Ideal.mem_map_of_mem _⟩
  suffices ∀ g ∈ J.map (algebraMap (𝒜 0) R), ∀ a, decompose 𝒜 (a * g) 0 ∈ J by simpa using this _ h 1
  intro g h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, h, rfl⟩ := h
    intro a
    convert J.mul_mem_left (decompose 𝒜 a 0) h
    exact Subtype.ext (coe_decompose_mul_add_of_right_mem 𝒜 (i := 0) g.2)
  | zero => simp
  | add _ _ _ _ h h' => exact fun a => by simpa [mul_add] using add_mem (h a) (h' a)
  | smul b _ _ h => exact fun a => by rw [smul_eq_mul, ← mul_assoc]; exact h _

theorem map_comap (h : ∀ n, ∃ u ∈ 𝒜 n, ∃ v ∈ 𝒜 (-n), u * v = 1) (hJ : J.IsHomogeneous 𝒜) :
    (J.comap (algebraMap (𝒜 0) R)).map (algebraMap (𝒜 0) R) = J := by
  classical
  refine Ideal.map_comap_le.antisymm fun f m => ?_
  rw [← sum_support_decompose 𝒜 f]
  refine sum_mem fun n _ => ?_
  obtain ⟨u, -, v, hv, e⟩ := h n
  refine (Ideal.mul_unit_mem_iff_mem _ (.of_mul_eq_one_right _ e)).1 ?_
  exact (coe_mem_map (f := ⟨_, mul_mem (decompose 𝒜 f n).2 hv⟩)).2 (J.mul_mem_right v (hJ n m))

theorem exists_retraction {u : Rˣ} (m : u.1 ∈ 𝒜 1) : ∃ π : R →ₐ[k] 𝒜 0, ∀ n, ∀ f ∈ 𝒜 n, π f = f * (u ^ (-n)).1 := by
  let π (n) : 𝒜 n →ₗ[k] 𝒜 0 := (LinearMap.mulRight k (u ^ (-n)).1).restrict fun f h => mul_mem h (zpow_mem m (-n))
  refine ⟨(toAlgebra k (fun n => 𝒜 n) π (Subtype.ext ?_) fun {i j} a b => Subtype.ext ?_).comp (decomposeAlgEquiv 𝒜).toAlgHom, fun n f h => ?_⟩
  · show 1 * _ = (1 : R); simp
  · show a.1 * b.1 * _ = a.1 * _ * (b.1 * _)
    rw [neg_add, zpow_add, Units.val_mul]; ring
  · show (toAddMonoid (fun n => (π n).toAddMonoidHom) (decompose 𝒜 f)).1 = _
    rw [decompose_of_mem 𝒜 h, toAddMonoid_of]; rfl

end RamanujanBound.Formal.Chart
