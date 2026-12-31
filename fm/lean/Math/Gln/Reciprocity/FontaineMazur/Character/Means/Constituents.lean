import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open Module Finset Function

namespace FontaineMazurTheory.Character

variable {k G : Type} [Field k] [Group G] {θ τ f : G → k}

theorem exists_eq_sum_smul_of (a : MonoidAlgebra k G) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → k) (g : ι → G), a = ∑ i, c i • MonoidAlgebra.of k G (g i) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact ⟨Unit, inferInstance, 1, fun _ => g, by simp⟩
  | add a b ha hb =>
    obtain ⟨ι, _, c, g, rfl⟩ := ha
    obtain ⟨κ, _, d, h, rfl⟩ := hb
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim g h, by simp⟩
  | smul r a ha =>
    obtain ⟨ι, _, c, g, rfl⟩ := ha
    exact ⟨ι, inferInstance, fun i => r * c i, g, by simp only [smul_sum, mul_smul]⟩

theorem IsIrreducibleTrace.exists_algHom (h : IsIrreducibleTrace ⊤ θ) :
    ∃ (n : ℕ) (φ : MonoidAlgebra k G →ₐ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k),
      Surjective φ ∧ ∀ g, θ g = (φ (MonoidAlgebra.of k G g)).trace := by
  obtain ⟨n, pos, ρ, span, eq⟩ := h.exists_rep
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 pos
  let φ := MonoidAlgebra.lift k _ G (ρ.comp Subgroup.topEquiv.symm.toMonoidHom)
  have e (g : (⊤ : Subgroup G)) : φ (MonoidAlgebra.of k G g) = ρ g := MonoidAlgebra.lift_of ..
  refine ⟨n, φ, (LinearMap.range_eq_top (f := φ.toLinearMap)).1 ?_, fun g => ?_⟩
  · rw [eq_top_iff, ← span, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨_, e g⟩
  · rw [e ⟨g, trivial⟩, ← eq]

theorem exists_one_of_map_eq_zero {A B C : Type} [Ring A] [Ring B] [Ring C] [IsSimpleRing B] (φ : A →+* B)
    (ψ : A →+* C) (onto : Surjective φ) {a : A} (ne : φ a ≠ 0) (zero : ψ a = 0) : ∃ b, φ b = 1 ∧ ψ b = 0 := by
  let I : TwoSidedIdeal B := .mk' {x | ∃ b, φ b = x ∧ ψ b = 0} ⟨0, by simp⟩
    (by rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩; exact ⟨a + b, by simp [ha, hb]⟩)
    (by rintro _ ⟨a, rfl, ha⟩; exact ⟨-a, by simp [ha]⟩)
    (by rintro x _ ⟨b, rfl, hb⟩; obtain ⟨a, rfl⟩ := onto x; exact ⟨a * b, by simp [hb]⟩)
    (by rintro _ x ⟨b, rfl, hb⟩; obtain ⟨a, rfl⟩ := onto x; exact ⟨b * a, by simp [hb]⟩)
  have mem (x : B) : x ∈ I ↔ ∃ b, φ b = x ∧ ψ b = 0 := TwoSidedIdeal.mem_mk' ..
  exact (mem 1).1 (IsSimpleRing.one_mem_of_ne_zero_mem I ne ((mem _).2 ⟨a, rfl, zero⟩))

theorem exists_separating {A : Type} [Ring A] [Algebra k A] {n m : ℕ}
    {φ : A →ₐ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k} {ψ : A →ₐ[k] Matrix (Fin (m + 1)) (Fin (m + 1)) k}
    (hφ : Surjective φ) (hψ : Surjective ψ) {a : A} (ne : (φ a).trace ≠ (ψ a).trace) :
    ∃ b, φ b = 1 ∧ ψ b = 0 := by
  by_contra no
  have ker : RingHom.ker φ = RingHom.ker ψ := by
    ext a
    simp only [RingHom.mem_ker]
    refine ⟨fun h => by_contra fun h' => ?_, fun h => by_contra fun h' => ?_⟩
    · obtain ⟨b, h₁, h₀⟩ : ∃ b, ψ b = 1 ∧ φ b = 0 := exists_one_of_map_eq_zero ψ.toRingHom φ.toRingHom hψ h' h
      exact no ⟨1 - b, by simp [h₁, h₀]⟩
    · exact no (exists_one_of_map_eq_zero φ.toRingHom ψ.toRingHom hφ h' h)
  let e := (Ideal.quotientKerAlgEquivOfSurjective hφ).symm.trans
    ((Ideal.quotientEquivAlgOfEq k ker).trans (Ideal.quotientKerAlgEquivOfSurjective hψ))
  have : e (φ a) = ψ a := by simp [e]
  exact ne (by rw [← this, Matrix.trace_map])

theorem IsIrreducibleTrace.eigen_of_mem_translates (h : IsIrreducibleTrace ⊤ θ) {N : Subgroup G} (hN : N.Normal)
    (χ : G →* k) (mem : f ∈ translates θ) (ne : f ≠ 0) (eigen : ∀ g ∈ N, ∀ x, f (g * x) = χ g * f x) :
    ∀ g ∈ N, ∀ x, θ (g * x) = χ g * θ x := by
  obtain ⟨n, φ, onto, eq⟩ := h.exists_algHom
  obtain ⟨A, hA⟩ : ∃ A, ∀ x, f x = (A * φ (MonoidAlgebra.of k G x)).trace := by
    clear ne eigen
    induction mem using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨φ (MonoidAlgebra.of k G g), fun x => by simp only [eq, map_mul]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h h' => obtain ⟨A, h⟩ := h; obtain ⟨B, h'⟩ := h'; exact ⟨A + B, by simp [h, h', add_mul]⟩
    | smul c _ _ h => obtain ⟨A, h⟩ := h; exact ⟨c • A, by simp [h]⟩
  intro g hg
  set B := φ (MonoidAlgebra.of k G g) - χ g • 1 with hB
  have key (a b) : (A * φ a * B * φ b).trace = 0 := by
    induction a using MonoidAlgebra.induction_on with
    | add _ _ h h' => simp [mul_add, add_mul, h, h']
    | smul _ _ h => simp [h]
    | of y =>
      induction b using MonoidAlgebra.induction_on with
      | add _ _ h h' => simp only [map_add, mul_add, Matrix.trace_add, h, h', add_zero]
      | smul _ _ h => simp only [map_smul, mul_smul_comm, Matrix.trace_smul, h, smul_zero]
      | of x =>
        have := eigen _ (hN.conj_mem g hg y) (y * x)
        rw [map_mul χ, mul_comm (χ _) (χ _), ← map_mul χ, inv_mul_cancel_left, mul_assoc, inv_mul_cancel_left] at this
        simp only [hA, map_mul, ← mul_assoc] at this
        simp only [hB, mul_sub, sub_mul, Matrix.trace_sub, this, mul_smul_comm, smul_mul_assoc, mul_one,
          Matrix.trace_smul, smul_eq_mul, sub_self]
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! zero
    obtain rfl : A = 0 := Matrix.ext zero
    exact ne (funext fun x => by simp [hA])
  have : B = 0 := by
    ext l m
    obtain ⟨a, ha⟩ := onto (.single j l 1)
    obtain ⟨b, hb⟩ := onto (.single m i 1)
    have := key a b
    rw [ha, hb, mul_assoc A, mul_assoc A, Matrix.single_mul_mul_single, Matrix.trace_mul_single] at this
    simpa [hij] using this
  intro x
  rw [eq, eq, map_mul, map_mul, sub_eq_zero.1 this]
  simp

theorem exists_finrank_translates_pow_le (τ : G → k) [FiniteDimensional k (translates τ)] :
    ∃ s : ℕ, ∀ n, finrank k (translates (τ ^ n)) ≤ (n + 1) ^ s := by
  obtain ⟨s, v, span⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    ((Submodule.fg_iff_finiteDimensional (translates τ)).2 ‹_›)
  refine ⟨s, fun n => ?_⟩
  let u (e : Fin s → Fin (n + 1)) := ∏ i, v i ^ (e i : ℕ)
  have le : translates (τ ^ n) ≤ .span k (Set.range u) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (span ▸ translate_mem τ g)
    change (fun x => τ (g * x)) ^ n ∈ Submodule.span k _
    rw [← hc, Fintype.sum_pow]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [prod_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fun i => ⟨#{j | p j = i}, Nat.lt_succ_of_le (card_finset_fin_le _)⟩, ?_⟩)
    rw [← prod_fiberwise' univ p v]
    simp only [u, prod_const]
  have := FiniteDimensional.span_of_finite k (Set.finite_range u)
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card u).trans (by simp))

variable [CharZero k]

theorem linearIndepOn_irreducible : LinearIndepOn k id {θ : G → k | IsIrreducibleTrace ⊤ θ} := by
  classical
  choose n φ onto eq using fun θ : {θ : G → k | IsIrreducibleTrace ⊤ θ} => IsIrreducibleTrace.exists_algHom θ.2
  refine linearIndependent_iff'.2 fun s c sum θ mem => ?_
  have zero (a) : ∑ i ∈ s, c i * (φ i a).trace = 0 := by
    induction a using MonoidAlgebra.induction_on with
    | of g => simp only [← eq]; simpa using congrFun sum g
    | add _ _ h h' => simp [mul_add, sum_add_distrib, h, h']
    | smul r _ h => simp [mul_left_comm _ r, ← mul_sum, h]
  obtain ⟨a, one, rest⟩ : ∃ a, φ θ a = 1 ∧ ∀ i ∈ s, i ≠ θ → φ i a = 0 := by
    clear sum mem zero
    induction s using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert j s _ ih =>
      obtain ⟨a, one, rest⟩ := ih
      by_cases ne : j = θ
      · exact ⟨a, one, (forall_mem_insert ..).2 ⟨(absurd ne ·), rest⟩⟩
      obtain ⟨g, hg⟩ := Function.ne_iff.1 (Subtype.coe_injective.ne (Ne.symm ne))
      rw [eq, eq] at hg
      obtain ⟨b, h₁, h₀⟩ := exists_separating (onto θ) (onto j) hg
      exact ⟨a * b, by simp [one, h₁], (forall_mem_insert ..).2 ⟨by simp [h₀], fun i hi ne => by simp [rest i hi ne]⟩⟩
  have := zero a
  rw [sum_eq_single_of_mem θ mem fun i hi ne => by simp [rest i hi ne], one] at this
  simpa [Nat.cast_add_one_ne_zero] using this

variable [IsAlgClosed k]

open Classical in
theorem sq_rank_le_card_pairs {ι : Type} [Fintype ι] {θ : ι → G → k} (irr : ∀ i, IsIrreducibleTrace ⊤ (θ i)) {R : ℕ}
    (hR : ∑ i, θ i 1 = R) : R ^ 2 ≤ finrank k (translates (∑ i, θ i)) ^ 3 * ∑ i, #{j | θ j = θ i} := by
  have tr (s : Finset ι) : IsTrace ⊤ (∑ i ∈ s, θ i) :=
    sum_induction _ _ (fun _ _ => IsTrace.add) isTrace_zero fun i _ => (irr i).isTrace
  have := (tr univ).finiteDimensional
  set M := translates (∑ i, θ i)
  have mem (i) : θ i ∈ M := IsSummand.mem_translates (H := ⊤)
    ⟨(irr i).isTrace, by rw [← sum_erase_eq_sub (mem_univ i)]; exact tr _⟩
  have le (i) : translates (θ i) ≤ M := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)
    refine Submodule.span_le (p := M.comap (LinearMap.funLeft k k (g * ·))).2 (Set.range_subset_iff.2 fun h => ?_) (mem i)
    have := translate_mem (∑ i, θ i) (h * g)
    simp only [mul_assoc] at this
    exact this
  choose r _ one dim using fun i => (irr i).exists_rank
  obtain rfl : ∑ i, r i = R := by simp only [one] at hR; exact_mod_cast hR
  have small (i) : r i ≤ finrank k M := by
    have := Submodule.finrank_mono (le i)
    rw [dim, Subgroup.index_top] at this
    nlinarith
  have few : #(univ.image θ) ≤ finrank k M := by
    rw [← finrank_span_finset_eq_card (R := k) (linearIndepOn_irreducible.mono (by simpa [Set.range_subset_iff] using irr))]
    exact Submodule.finrank_mono (Submodule.span_le.2 (by simpa [Set.range_subset_iff] using mem))
  have pairs : #(univ : Finset ι) ^ 2 ≤ #(univ.image θ) * ∑ i, #{j | θ j = θ i} := by
    rw [sum_comp (fun f => #{j | θ j = f}) θ, card_eq_sum_card_image θ univ]
    simpa [sq] using sq_sum_le_card_mul_sum_sq (s := univ.image θ) (f := fun f => #{j | θ j = f})
  calc (∑ i, r i) ^ 2 ≤ (#(univ : Finset ι) * finrank k M) ^ 2 := by gcongr; exact sum_le_card_nsmul _ _ _ fun i _ => small i
    _ ≤ finrank k M * (∑ i, #{j | θ j = θ i}) * finrank k M ^ 2 := by rw [mul_pow]; grw [pairs, few]
    _ = _ := by ring

end FontaineMazurTheory.Character
