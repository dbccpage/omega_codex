import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Inert
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Main

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open MvPowerSeries NumberField Matrix Formal Filter QPlace
open scoped Classical
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] {P : QPlace} {φ : Qbar →+* Qbar}
  [IsCMField M] {A : Torus V ι} (α : A.Power κ M) {Λ : Submodule ℤ V} [Λ.IsLattice ℚ]

theorem exists_frame {p : ℕ} (q : p.Prime) (h : ∀ x, IsIntegral ℤ x → ∀ a ∈ Λ, Λ.mkQ (α.act x a) ∈ tame Λ p) : ∃ b, α.Frame Λ p b := by
  let : Module M V := .compHom V α.act
  let I : Ideal ℤ := .span {(p : ℤ)}
  have : I.IsPrime := (Ideal.span_singleton_prime (mod_cast q.ne_zero)).2 (Nat.prime_iff_prime_int.1 q)
  let S := Algebra.algebraMapSubmonoid (𝓞 M) I.primeCompl
  have nz : S ≤ nonZeroDivisors _ := algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ I.primeCompl_le_nonZeroDivisors
  let R := Localization.subalgebra.ofField M S nz
  have : IsDedekindDomain R := IsLocalization.isDedekindDomain _ nz R
  have : IsPrincipalIdealRing R := IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 M) I (by simpa [I] using q.ne_zero)
  have mem {x} : x ∈ R ↔ IntegralAt p x := by
    have c {k : ℕ} : k.Coprime p ↔ (k : ℤ) ∉ I := by simp [I, Ideal.mem_span_singleton, Int.natCast_dvd_natCast, Nat.coprime_comm, q.coprime_iff_not_dvd]
    constructor
    · rintro ⟨a, _, ⟨k, n, rfl⟩, rfl⟩
      have z : k ≠ 0 := by rintro rfl; simp at n
      obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg <;> refine ⟨k, c.2 (by simpa using n), ?_⟩ <;>
        simpa [mul_left_comm (k : M), show k ≠ 0 by omega] using! a.2
    · rintro ⟨k, n, i⟩
      have z : k ≠ 0 := by rintro rfl; simp [q.ne_one] at n
      exact ⟨⟨_, i⟩, k, ⟨k, c.1 n, by simp⟩, (eq_mul_inv_iff_mul_eq₀ (by simpa)).2 (by rw [map_natCast]; exact mul_comm ..)⟩
  let L : Submodule R V := ⟨((tame Λ p).comap Λ.mkQ.toAddMonoidHom).toAddSubmonoid, fun x a m => by
    obtain ⟨k, c, i⟩ := mem.1 x.2
    obtain ⟨l, d, m⟩ := mk_mem_tame.1 m
    obtain ⟨n, e, m⟩ := mk_mem_tame.1 (h _ i _ m)
    exact mk_mem_tame.2 ⟨n * (l * k), e.mul_left (d.mul_left c), show _ • α.act x a ∈ Λ by simpa [mul_smul, smul_comm k] using m⟩⟩
  have le : (Λ : Set V) ⊆ L := fun a m => mk_mem_tame.2 ⟨1, by simp, by simpa⟩
  have : L.IsLattice M := by
    obtain ⟨s, rfl⟩ := Submodule.IsLattice.fg (A := ℚ) (M := Λ)
    refine ⟨⟨s, (Submodule.span_le.2 (Submodule.subset_span.trans le)).antisymm fun a m => ?_⟩, Submodule.eq_top_iff'.2 fun a =>
      Submodule.span_mono le (Submodule.span_subset_span ℚ M _ (by rw [Submodule.IsLattice.span_eq_top]; trivial))⟩
    obtain ⟨k, c, m⟩ := mk_mem_tame.1 m
    have z : k ≠ 0 := by rintro rfl; simp [q.ne_one] at c
    convert Submodule.smul_mem _ (⟨(k : M)⁻¹, mem.2 ⟨k, c, by simp [z, isIntegral_one]⟩⟩ : R) (Submodule.span_subset_span ℤ R _ m) using 1
    rw [← Nat.cast_smul_eq_nsmul M]; exact (inv_smul_smul₀ (Nat.cast_ne_zero.2 z : (k : M) ≠ 0) a).symm
  obtain ⟨a, s⟩ := α.exists_basis
  let a : Module.Basis κ M V := .ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination M a) ⟨α.combine_injective s, s⟩).symm
  have b : Module.Basis κ R L := (Module.Free.chooseBasis R L).reindex (((Module.Free.chooseBasis R L).extendOfIsLattice M).indexEquiv a)
  refine ⟨b.extendOfIsLattice M, fun a => ⟨_, (b.extendOfIsLattice M).sum_repr a⟩, fun x => ⟨fun m k => ?_, fun i =>
    L.sum_mem fun k _ => L.smul_mem ⟨_, mem.2 (i k)⟩ (by simp)⟩⟩
  rw [(b.extendOfIsLattice M).linearIndependent.eq_coords_of_eq (f := x) (g := fun k => b.repr ⟨_, m⟩ k)
    ((congrArg Subtype.val (b.sum_repr ⟨_, m⟩)).symm.trans (by rw [Submodule.coe_sum]; simp only [Module.Basis.extendOfIsLattice_apply]; rfl)) k]
  exact mem.1 (Subtype.prop _)

theorem exists_family {T : Type*} [Nonempty T] {Q : (M →+* Qbar) → T → Prop} (h : ∀ i, ∃ x, Q (α.type i) x) : ∃ c : _ → T, ∀ i, Q (α.type i) (c (α.type i)) :=
  ⟨fun σ => Classical.epsilon (Q σ), fun i => Classical.epsilon_spec (h i)⟩

variable [A.Algebraic]

theorem exists_curves (s : P.Separates M) (f : P.Frobenius 1 φ) : ∃ c, α.Curves φ P c := by
  obtain e | ⟨⟨H⟩⟩ := isEmpty_or_nonempty (α.Host P)
  · exact ⟨fun σ j => 1 / P.p ^ α.steps φ σ j, by simp, fun _ _ _ => ⟨1, by simp [P.prime.ne_zero]⟩, fun fr ⟨X⟩ => e.elim ⟨_, _, fr, X⟩⟩
  · obtain ⟨c, h⟩ := α.exists_family (Q := fun σ β => β ∈ numbers ℕ ∧ α.Top φ P σ β) (H.exists_top s f)
    exact ⟨_, H.curves s f (h · |>.2) (h · |>.1)⟩

theorem large_matrix {T : Matrix ι ι Qbar} (u : IsUnit T) : ∀ᶠ P in large, ∃ U : (Matrix ι ι P.ring)ˣ, U.1.map P.ring.subtype = T := by
  obtain ⟨T', e⟩ := u.exists_right_inv
  have a (T : Matrix ι ι Qbar) : ∀ᶠ P in large, ∃ U : Matrix ι ι P.ring, U.map P.ring.subtype = T :=
    (eventually_all.2 fun i => eventually_all.2 fun j => large_mem (T i j)).mono fun P h => ⟨fun i j => ⟨_, h i j⟩, rfl⟩
  filter_upwards [a T, a T']
  rintro P ⟨U, rfl⟩ ⟨U', rfl⟩
  exact ⟨.mkOfMulEqOne U U' (map_injective P.ring.subtype_injective (Matrix.map_mul.trans (by rw [e]; simp))), rfl⟩

theorem eventually_curves : ∃ N, ∀ P : QPlace, N ≤ P.p → ∀ φ, P.Frobenius 1 φ → ∃ c, α.Curves φ P c ∧ ∀ i, c (α.type i) 0 = 1 := by
  obtain ⟨Λ, _⟩ : ∃ Λ : Submodule ℤ V, Λ.IsLattice ℚ := let ⟨s, h⟩ := A.finite.fg_top; ⟨.span ℤ s, ⟨s, rfl⟩, by simpa⟩
  obtain ⟨b, h⟩ := α.exists_basis
  obtain ⟨N, fr⟩ := α.eventually_frame Λ h
  rw [← eventually_large]
  filter_upwards [eventually_large.2 ⟨N, fun P l => fr _ l P.prime⟩, large_separates M, large_matrix (α.isUnit_base h),
    large_of_lt (eventually_model A Λ), large_of_lt (Model.eventually_jacobian A Λ)] with P fr s ⟨U, u⟩ ⟨X⟩ j φ f
  obtain ⟨_, ⟨J, rfl⟩, j⟩ := j X
  let H := Host.mk Λ b fr X
  have l : H.lie = (U⁻¹ * J).1.map P.ring.subtype := by
    have := (α.isUnit_base h).invertible
    exact (inv_mul_eq_iff_eq_mul_of_invertible (α.base b) ..).2 (by rw [← u, ← Matrix.map_mul, ← j]; simp)
  obtain ⟨c, h⟩ := α.exists_family (Q := fun σ β => β ∈ numbers ℕ ∧ α.Top φ P σ β ∧ β 0 = 1) fun i => by
    obtain ⟨β, g, n, e⟩ := H.exists_good s f ((U⁻¹ * J)⁻¹.1 · i) i
    replace e : β 0 = ((U⁻¹ * J).1 * (U⁻¹ * J)⁻¹.1).map P.ring.subtype i i := by rw [e, l, Matrix.map_mul (L := (U⁻¹ * J).1)]; rfl
    rw [Units.mul_inv] at e
    exact ⟨β, n, H.top g fun k => by rw [l, e]; exact (P.v_le _).trans (by simp), by simp [e]⟩
  exact ⟨_, H.curves s f (h · |>.2.1) (h · |>.1), fun i => by simp [h i]⟩

include α in
variable (Λ) in
theorem eventually_flat : ∃ N, ∀ P : QPlace, N ≤ P.p → Nonempty (Model A Λ P) → ∃ X : Model A Λ P, ∀ i, X.log i - .X i ∈ deep ι Qbar P.p := by
  obtain ⟨b, h⟩ := α.exists_basis
  obtain ⟨N, fr⟩ := α.eventually_frame Λ h
  rw [← eventually_large]
  filter_upwards [eventually_large.2 ⟨N, fun P l => fr _ l P.prime⟩, eventually_large.2 α.eventually_curves, large_matrix (α.isUnit_base h)] with P fr c ⟨U, u⟩ x
  obtain ⟨φ, f⟩ := P.exists_frobenius
  obtain ⟨c, h, o⟩ := c φ f
  obtain ⟨X, n⟩ := h.exists_model fr x
  obtain ⟨Y, e, -⟩ := X.exists_change (.ofMatrix U⁻¹.1) (by rw [Germ.jacobian_ofMatrix]; exact Units.isUnit _)
    (show ((Germ.ofMatrix U⁻¹.1).map P.ring.subtype).Defined by rw [Germ.map_ofMatrix]; exact Germ.defined_ofMatrix _)
  refine ⟨Y, fun i => ?_⟩
  have : X.log i - Germ.ofMatrix (α.base b) i ∈ deep ι Qbar P.p := by
    rw [α.normal_iff.1 n, Germ.ofMatrix_comp_apply, Germ.ofMatrix_apply, ← Finset.sum_sub_distrib]
    exact sum_mem fun k _ => by simpa [o, smul_sub] using Submodule.smul_of_tower_mem _ (α.base b i k) (α.normalLog_sub_mem (φ := φ) (c := c) (P := P) k)
  replace := ((Germ.ofMatrix U⁻¹.1).map P.ring.subtype).pull_deep this
  rw [map_sub, ← Germ.comp_apply, ← e, ← Germ.comp_apply, ← u, Germ.map_ofMatrix, Germ.ofMatrix_comp, ← Matrix.map_mul, Units.mul_inv] at this
  simpa using this

variable (Λ) in
theorem eventually_ordinary : ∃ N, ∀ P : QPlace, N ≤ P.p → (∀ i x, IsIntegral ℤ x → P.v (α.type i x - α.type i x ^ P.p) < 1) → ∀ X : Model A Λ P,
    ∃ a : Matrix ι ι P.ring, IsUnit a ∧ ∀ i d, d.degree ≤ P.p → coeff d (X.log i - ∑ j, ((a i j).1 / P.p) • .X j ^ P.p) ∈ P.ring := by
  obtain ⟨b, h⟩ := α.exists_basis
  obtain ⟨N, fr⟩ := α.eventually_frame Λ h
  rw [← eventually_large]
  filter_upwards [eventually_large.2 ⟨N, fun P l => fr _ l P.prime⟩, eventually_large.2 α.eventually_curves, large_matrix (α.isUnit_base h),
    large_separates M] with P fr c ⟨U, u⟩ s t X
  obtain ⟨φ, f⟩ := P.exists_frobenius
  obtain ⟨c, h, o⟩ := c φ f
  replace t i j : turn φ j (α.type i) = α.type i := Function.iterate_fixed ((s.turn_eq_iff f (j := 1)).2 fun x => by
    rw [pow_one, ← map_pow]; exact (P.res_eq_res.2 (t i x x.2)).symm) j
  choose w e using fun i => h.unit i 1 ⟨i, (t i 1).symm⟩
  simp only [t, o, steps_type, pow_one, mul_one, ← eq_div_iff P.p_ne_zero] at e
  obtain ⟨Y, n⟩ := h.exists_model fr ⟨X⟩
  obtain ⟨⟨_, ψ, _, _⟩, ⟨-, l, -⟩⟩ := X.exists_extends Y (.id A) fun _ => id
  replace l : Y.log.comp (ψ.map P.ring.subtype) = X.log := by simpa using l
  have uψ : IsUnit (jacobian ψ) := by
    obtain ⟨χ, k⟩ := Y.exists_extends X (.id A) fun _ => id
    have : ψ.comp χ.germ = .id := Y.log_cancel (by simpa [← Germ.comp_assoc, l] using k.log)
    exact .of_mul_eq_one (jacobian χ.germ) (by rw [← Germ.jacobian_comp, this, Germ.jacobian_id])
  have a k : α.normalLog φ P c k - (.X k + c (α.type k) 1 • .X k ^ P.p) ∈ deep ι Qbar (P.p + 1) := mem_deep.2 fun d l => by
    simp only [map_sub, map_add, coeff_smul, coeff_X, coeff_X_pow, normalLog_apply]
    obtain ⟨i, j, rfl⟩ | z := em (∃ i j, Finsupp.single i (P.p ^ j) = d)
    · have : j ≤ 1 := (Nat.pow_le_pow_iff_right P.prime.one_lt).1 (by simpa [Nat.lt_succ_iff] using l)
      simp only [coeff_series, t, and_comm (a := α.col i = _), ← index_eq_iff]
      interval_cases j <;> by_cases e : k = i <;> simp [Finsupp.single_eq_single_iff, e, o, Ne.symm, P.prime.ne_one, P.prime.ne_zero]
    · simp [coeff_series_eq_zero z, show d ≠ .single k 1 from fun e => z ⟨k, 0, e.symm⟩, show d ≠ .single k P.p from fun e => z ⟨k, 1, by simp [e]⟩]
  have g k d (l : d.degree ≤ P.p) : (P.p : P.ring) ∣ coeff d (ψ k ^ P.p) - ∑ j, jacobian ψ k j ^ P.p * coeff d (.X j ^ P.p) := by
    let q := Ideal.Quotient.mk (.span {(P.p : P.ring)})
    have := CharP.quotient P.ring P.p (P.not_isUnit_iff.2 P.v_lt)
    have := mem_deep.1 (Germ.pull_mem_deep (x := .pow P.p) (fun i => pow_mem_deep (n := 1) (by simp) _) ((ψ.map q).sub_linear_mem k)) d
      (by have := P.prime.pos; omega)
    replace := congrArg (frobenius _ P.p) this
    rw [← coeff_map, map_sub, map_sub, Germ.pow_pull, map_frobenius_expand] at this
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    rw [Germ.map_apply, ← map_pow, map_sub, coeff_map] at this
    simpa [Germ.ofMatrix_apply, q, frobenius_def, coeff_X_pow, apply_ite q, P.prime.ne_zero] using this
  refine ⟨U * diagonal (w · |>.1) * (jacobian ψ).map (· ^ P.p), (U.isUnit.mul (by simp [Pi.isUnit_iff])).mul ?_, fun i d le => ?_⟩
  · rw [isUnit_iff_isUnit_det] at uψ ⊢
    refine .of_map P.res _ ?_
    convert uψ.map ((frobenius _ P.p).comp P.res) using 1
    rw [RingHom.map_det, RingHom.map_det]; rfl
  choose r g using (g · d le)
  convert (∑ k, U.1 i k * (coeff d (ψ k) + w k * r k)).2 using 1
  rw [← l, α.normal_iff.1 n, Germ.comp_assoc, Germ.ofMatrix_comp_apply, ← u]
  have m j : (U.1 * diagonal (w · |>.1) * (jacobian ψ).map (· ^ P.p)) i j = ∑ k, U.1 i k * w k * jacobian ψ k j ^ P.p := by rw [Matrix.mul_apply]; simp
  simp only [map_sub, map_sum, coeff_smul, m, AddSubmonoidClass.coe_finsetSum, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have a := mem_deep.1 ((ψ.map P.ring.subtype).pull_deep (a k)) d (by omega)
  have g := congrArg P.ring.subtype (sub_eq_iff_eq_add.1 (g k))
  simp only [map_sub, map_add, map_smul, map_pow, Germ.pull_X, sub_eq_zero, Germ.map_apply] at a
  simp only [map_add, map_sum, map_mul, ← coeff_map, map_pow, map_X] at g
  rw [Germ.comp_apply, a, g, e]
  simp [mul_add, Finset.mul_sum, div_mul_eq_mul_div, ← mul_div_assoc, mul_assoc, mul_left_comm _ (P.p : Qbar), P.prime.ne_zero]; ring

end SteinbergForms.Abelian.Torus.Power
