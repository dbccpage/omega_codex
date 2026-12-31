import Mathlib

namespace RamanujanBound.RegularLocal
open IsLocalRing CategoryTheory RingTheory.Sequence Pointwise
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {I J : Ideal R} {l : List R} {a : R} {n : ℕ}

theorem ofList_le : Ideal.ofList l ≤ I ↔ ∀ a ∈ l, a ∈ I := Ideal.span_le

theorem ofList_snoc : Ideal.ofList (l ++ [a]) = .ofList l ⊔ .span {a} := by rw [Ideal.ofList_append, Ideal.ofList_singleton]

theorem isWeaklyRegular_snoc : IsWeaklyRegular M (l ++ [a]) ↔
    IsWeaklyRegular M l ∧ ∀ m, a • m ∈ (Ideal.ofList l • ⊤ : Submodule R M) → m ∈ (Ideal.ofList l • ⊤ : Submodule R M) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff, isSMulRegular_quotient_iff_mem_of_smul_mem]

theorem dim_anti (h : I ≤ J) : ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ I) :=
  ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective h)

theorem dim_succ_le [I.IsPrime] (h : a ∉ I) : ringKrullDim (R ⧸ I ⊔ .span {a}) + 1 ≤ ringKrullDim (R ⧸ I) :=
  ringKrullDim_succ_le_of_surjective _ (Ideal.Quotient.factor_surjective le_sup_left) (r := Ideal.Quotient.mk I a)
    (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 h))
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))

theorem add_le_dim {m : ℕ} (h : n ≤ I.height) (d : m ≤ ringKrullDim (R ⧸ I)) : (m + n : ℕ) ≤ ringKrullDim R := by
  rw [ringKrullDim_quotient, Order.le_krullDim_iff] at d
  obtain ⟨p, rfl⟩ := d
  have h' : n ≤ Order.height p.head.1 := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact h.trans (Ideal.height_mono p.head.2)
  obtain ⟨q, e, rfl⟩ := Order.exists_series_of_le_height _ h'
  exact Order.le_krullDim_iff.2 ⟨q.smash (p.map Subtype.val fun _ _ h => h) e, add_comm _ _⟩

variable [IsLocalRing R]

variable (R M) in
def Depth (n : ℕ) : Prop := ∃ l : List R, l.length = n ∧ (∀ a ∈ l, a ∈ maximalIdeal R) ∧ IsWeaklyRegular M l

variable [IsNoetherianRing R]

variable (R) in
theorem exists_dim : ∃ n : ℕ, ringKrullDim R = n := by
  obtain ⟨n, e⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top (maximalIdeal.isMaximal R).ne_top)
  exact ⟨n, by rw [← maximalIdeal_height_eq_ringKrullDim, ← e]; rfl⟩

theorem nakayama [Module.Finite R M] {N P : Submodule R M} (h : N ≤ P ⊔ maximalIdeal R • N) : N ≤ P :=
  Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian N) (maximalIdeal_le_jacobson _) h

theorem dim_le_sup (m : ∀ a ∈ l, a ∈ maximalIdeal R) : ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ I ⊔ .ofList l) + l.length := by
  classical
  refine (ringKrullDim_le_ringKrullDim_quotient_add_card (l.map (Ideal.Quotient.mk I)).toFinset ?_).trans (add_le_add (le_of_eq ?_) ?_)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb)
    exact Ring.le_comap_jacobson (Ideal.Quotient.mk I) (by rw [ringJacobson_eq_maximalIdeal]; exact m a ha)
  · refine ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq ?_).trans (DoubleQuot.quotQuotEquivQuotSup _ _))
    rw [Ideal.map_ofList, List.coe_toFinset]
  · exact Nat.cast_le.2 ((List.toFinset_card_le _).trans (by simp))

variable [Module.Finite R M]

theorem Depth.le_dim (h : Depth R M n) {z : M} (hz : z ≠ 0) (e : ∀ a ∈ I, a • z = 0) : n ≤ ringKrullDim (R ⧸ I) := by
  obtain ⟨l, rfl, m, r⟩ := h
  induction l generalizing M I with
  | nil =>
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun t => hz (by simpa using e 1 (by simp [t]))
    exact ringKrullDim_nonneg_of_nontrivial
  | cons x l ih =>
    rw [isWeaklyRegular_cons_iff] at r
    rw [List.forall_mem_cons] at m
    obtain ⟨P, hP, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R z hz
    obtain ⟨p, y, hy⟩ := isAssociatedPrime_iff.1 hP
    have mem (a : R) : a ∈ P ↔ a • y = 0 := by simp [hy]
    have y0 : y ≠ 0 := fun h => P.one_notMem (by simp [mem, h])
    let N := Submodule.torsionBySet R M P
    have hN (w : M) : w ∈ N ↔ ∀ a ∈ P, a • w = 0 := by simp [N]
    obtain ⟨w, hw, w0⟩ : ∃ w ∈ N, w ∉ x • (⊤ : Submodule R M) := by
      by_contra! c
      refine y0 (nakayama (N := N) (P := ⊥) (fun w hw => ?_) ((hN y).2 fun a => (mem a).1))
      obtain ⟨v, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 (c w hw)
      refine Submodule.mem_sup_right (Submodule.smul_mem_smul m.1 ((hN v).2 fun a ha => r.1.right_eq_zero_of_smul ?_))
      rw [smul_comm, (hN _).1 hw a ha]
    have := ih (M := QuotSMulTop x M) (I := P ⊔ .span {x}) (z := Submodule.Quotient.mk w) (by simpa using w0) (fun a ha => by
      obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hc
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, add_smul, (hN w).1 hw b hb, zero_add, mul_smul]
      exact Submodule.smul_mem_pointwise_smul _ _ _ trivial) m.2 r.2
    rw [List.length_cons, Nat.cast_succ]
    exact (add_le_add this le_rfl).trans <| (dim_succ_le fun h => y0 (r.1.right_eq_zero_of_smul ((mem x).1 h))).trans <|
      dim_anti fun a ha => le (by simpa using e a ha)

theorem Depth.quotient [Nontrivial M] (h : Depth R M (n + 1)) (m : a ∈ maximalIdeal R) (r : IsSMulRegular M a) :
    Depth R (QuotSMulTop a M) n := by
  obtain ⟨l, e, m', r'⟩ := h
  have lt (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N] : maximalIdeal R • (⊤ : Submodule R N) < ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _)).symm.lt_top
  have s : Module.support R (R ⧸ maximalIdeal R) = PrimeSpectrum.zeroLocus (maximalIdeal R) := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have v := ModuleCat.subsingleton_ext_of_exists_isRegular _ (.of R (R ⧸ maximalIdeal R)) s.le (.of R M) (lt M) l m'
    (.of_isWeaklyRegular_of_mem_maximalIdeal M m' r')
  have := nontrivial_quotSMulTop_of_mem_maximalIdeal M m
  refine (ModuleCat.exists_isRegular_of_exists_subsingleton_ext _ n (.of R (QuotSMulTop a M)) (lt _) (.of R (R ⧸ maximalIdeal R)) s
    fun i hi => ?_).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Abelian.Ext.covariant_sequence_exact₃' (ModuleCat.of R (R ⧸ maximalIdeal R))
      (IsSMulRegular.smulShortComplex_shortExact (M := .of R M) r) i (i + 1) rfl)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.2 (v i (by omega))).eq_zero_of_src _)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.2 (v (i + 1) (by omega))).eq_zero_of_tgt _)

theorem Depth.isWeaklyRegular [Nontrivial M] (h : Depth R M n) (e : I ≤ Module.annihilator R M) (m : ∀ a ∈ l, a ∈ maximalIdeal R)
    (d : ringKrullDim (R ⧸ I ⊔ .ofList l) + l.length ≤ n) : IsWeaklyRegular M l := by
  induction l generalizing M I n with
  | nil => exact .nil ..
  | cons a l ih =>
    rw [List.forall_mem_cons] at m
    rw [Ideal.ofList_cons, ← sup_assoc, List.length_cons, Nat.cast_succ, ← add_assoc] at d
    have d' := (add_le_add (dim_le_sup (I := I ⊔ .span {a}) m.2) (le_refl 1)).trans d
    have : Nontrivial (R ⧸ I ⊔ .span {a}) := Ideal.Quotient.nontrivial_iff.2 <| ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top <|
      sup_le (e.trans (le_maximalIdeal (by simp [Module.annihilator_eq_top_iff, not_subsingleton]))) ((Ideal.span_singleton_le_iff_mem _).2 m.1)
    have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I ⊔ .span {a}))
    obtain ⟨c, hc⟩ := exists_dim (R ⧸ I ⊔ .span {a})
    have lt : c + 1 ≤ n := by rw [hc] at d'; exact_mod_cast d'
    have kill {N : Type} [AddCommGroup N] [Module R N] {z : N} (h : ∀ b ∈ I, b • z = 0) (h' : a • z = 0) : ∀ b ∈ I ⊔ .span {a}, b • z = 0 :=
      show I ⊔ .span {a} ≤ (LinearMap.toSpanSingleton R N z).ker from sup_le h ((Ideal.span_singleton_le_iff_mem _).2 h')
    have r : IsSMulRegular M a := .of_right_eq_zero_of_smul fun z hz => by_contra fun z0 => by
      have := h.le_dim z0 (kill (fun b hb => Module.mem_annihilator.1 (e hb) z) hz)
      rw [hc, Nat.cast_le] at this
      omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by omega)
    have := nontrivial_quotSMulTop_of_mem_maximalIdeal M m.1
    refine .cons r (ih (I := I ⊔ .span {a}) (h.quotient m.1 r) (sup_le ?_ ?_) m.2 ?_)
    · exact e.trans (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _))
    · exact (Ideal.span_singleton_le_iff_mem _).2 (QuotSMulTop.mem_annihilator M a)
    · exact ENat.WithBot.add_le_add_one_right_iff.1 (by rwa [Nat.cast_succ] at d)

end RamanujanBound.RegularLocal
