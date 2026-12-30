import Gln.Reciprocity.FontaineMazur.Local.Parameters.HaarMean
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.OnePrime

noncomputable section

open NumberField Filter Topology MeasureTheory Set
open scoped Pointwise

namespace FontaineMazurTheory.Local.Parameters.Count

variable {Ω : Type} [Field Ω] [CharZero Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {j : ℕ} {φ ψ : 𝔓.group}
  {g z : Gal(Ω/ℚ)} {H : Subgroup Gal(Ω/ℚ)} {U : Set 𝔓.group}

variable (p) in
def Raises (j : ℕ) (g : Gal(Ω/ℚ)) : Prop := ∀ d > 0, ∀ y : 𝓞 Ω, y ^ (p : ℕ) ^ d = y → g⁻¹ • y = y ^ (p : ℕ) ^ j

theorem raises (h : HasDegree j φ) : Raises p j φ.val := fun d pos y e =>
  Groups.artinSchreier_eq 𝔓.mem pos (by rw [← smul_pow', pow_right_comm y, e, sub_self, sub_self]) (h y)

theorem Raises.conj (h : Raises p j g) (x : Gal(Ω/ℚ)) : Raises p j (x⁻¹ * g * x) := fun d pos y e => by
  simp [mul_smul, h d pos (x • y) (by rw [← smul_pow', e])]

theorem Raises.mul_inv (h : Raises p j g) (k : Raises p j z) : Raises p 0 (g * z⁻¹) := fun d pos y e => by
  rw [mul_inv_rev, inv_inv, mul_smul, h d pos y e, ← k d pos y e]; simp

variable (𝔓) in
def decompositionSubgroupAt (x : Gal(Ω/ℚ) ⧸ H) : Subgroup 𝔓.group := (MulAction.stabilizer Gal(Ω/ℚ) x).subgroupOf 𝔓.group

theorem mem_fixer {x : Gal(Ω/ℚ)} : ψ ∈ decompositionSubgroupAt 𝔓 (x : _ ⧸ H) ↔ x⁻¹ * ψ.val * x ∈ H := by
  rw [mul_assoc, ← QuotientGroup.eq]; exact eq_comm

theorem isOpen_fixer (hH : IsOpen (H : Set Gal(Ω/ℚ))) (x : Gal(Ω/ℚ) ⧸ H) : IsOpen (decompositionSubgroupAt 𝔓 x : Set 𝔓.group) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  convert hH.preimage (f := fun ψ : 𝔓.group => x⁻¹ * ψ.val * x) (by fun_prop)
  exact Set.ext fun _ => mem_fixer

theorem mul_fixedCount [Fintype (Gal(Ω/ℚ) ⧸ H)] (f : 𝔓.group → ℂ) (ψ : 𝔓.group) :
    f ψ * fixedCount H ψ.val = ∑ x : _ ⧸ H, (decompositionSubgroupAt 𝔓 x : Set 𝔓.group).indicator f ψ := by
  classical
  rw [fixedCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter, Finset.mul_sum]
  simp [indicator_apply, decompositionSubgroupAt, Subgroup.mem_subgroupOf]

variable (U H) in
def IsDeep : Prop := ∀ x : Gal(Ω/ℚ) ⧸ H, ∀ ι ∈ decompositionSubgroupAt 𝔓 x, HasDegree 0 ι → ι ∈ U

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem eq_one_of_raises (h : HasDegree j φ) (pos : 0 < j) (mem : z ∈ (Subgroup.zpowers φ.val).topologicalClosure)
    (r : Raises p 0 z) : z = 1 := Level.eq_one_of_forall_mem fun N => by
  have d0 := Nat.mul_pos pos (Groups.level_index_pos N)
  have one k := Nat.one_le_pow k p p.2.pos
  have : NeZero ((p : ℕ) ^ (j * N.toSubgroup.index) - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow d0.ne' p.2.one_lt)⟩
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 Ω, IsPrimitiveRoot y ((p : ℕ) ^ (j * N.toSubgroup.index) - 1) :=
    ⟨_, (HasEnoughRootsOfUnity.exists_primitiveRoot Ω ((p : ℕ) ^ (j * N.toSubgroup.index) - 1)).choose_spec.toInteger_isPrimitiveRoot⟩
  have iff k : y ^ (p : ℕ) ^ k = y ↔ j * N.toSubgroup.index ∣ k := by
    rw [← Nat.sub_add_cancel (one k), pow_succ, mul_eq_right₀ (hy.ne_zero this.1), hy.pow_eq_one_iff_dvd, ← Nat.gcd_eq_left_iff_dvd,
      Nat.pow_sub_one_gcd_pow_sub_one, tsub_left_inj (one _) (one _), Nat.pow_right_inj p.2.one_lt, Nat.gcd_eq_left_iff_dvd]
  have fix := (iff _).2 dvd_rfl
  have isOpen : IsOpen {g : Gal(Ω/ℚ) | g⁻¹ • y = y} := by
    simpa [compl_setOf] using (PrimeAbove.isClosed_setOf fun a b => a = y → b ≠ y).isOpen_compl
  have mem : z ∈ closure (range fun k : ℕ => φ.val ^ k) := by rw [← closure_range_zpow_eq_pow]; exact mem
  obtain ⟨_, ⟨e, m⟩, k, rfl⟩ := mem_closure_iff.1 mem _ (isOpen.inter (N.isOpen.preimage (continuous_const_mul z⁻¹)))
    ⟨by simpa using r _ d0 y fix, by simp⟩
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left pos ((iff _).1 ((raises (h.pow k) _ d0 y fix).symm.trans e))
  have : φ.val ^ (N.toSubgroup.index * c) ∈ N.toSubgroup := pow_mul φ.val .. ▸ pow_mem (N.toSubgroup.pow_index_mem _) c
  exact N.toSubgroup.inv_mem_iff.1 ((N.toSubgroup.mul_mem_cancel_right this).1 m)

theorem mem_group_of_conj (h : HasDegree j φ) (k : HasDegree j ψ) (pos : 0 < j) {x : Gal(Ω/ℚ)} (e : x⁻¹ * ψ.val * x = φ.val) :
    x ∈ 𝔓.group := by
  refine Groups.prime_eq_of_products (𝔔' := x • 𝔓.ideal) (σ := ψ.val) (τ := ψ.val) p.2 𝔓.isMaximal
    (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ (𝓞 Ω) x) (p := 𝔓.ideal)) 𝔓.mem ?_ pos pos k (fun y => ?_)
    fun a b _ => ⟨_, 𝔓.isMaximal, 𝔓.mem, ((hasDegree_iff.1 k).pow a).mul ((hasDegree_iff.1 k).pow b)⟩
  · exact map_natCast (MulSemiringAction.toRingHom _ (𝓞 Ω) x) p ▸ Ideal.smul_mem_pointwise_smul x _ _ 𝔓.mem
  · simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← e, mul_smul, smul_sub] using h (x⁻¹ • y)

theorem exists_subgroup (h : HasDegree j φ) (pos : 0 < j) (hU : U ∈ 𝓝 1) {O : Set 𝔓.group} (hO : ∀ x, O ∈ 𝓝 (x⁻¹ * φ * x)) :
    ∃ H : Subgroup Gal(Ω/ℚ), IsOpen (H : Set Gal(Ω/ℚ)) ∧ φ.val ∈ H ∧ IsDeep H U ∧
      ∀ x : _ ⧸ H, ∀ ψ ∈ decompositionSubgroupAt 𝔓 x, HasDegree j ψ → ψ ∈ O := by
  let Z := (Subgroup.zpowers φ.val).topologicalClosure
  have self : φ.val ∈ Z := subset_closure (Subgroup.mem_zpowers _)
  have compact := (isCompact_univ.prod (((𝔓.isClosed_degree 0).sdiff (isOpen_interior (s := U))).union
    ((𝔓.isClosed_degree j).sdiff (isOpen_interior (s := O)))).isCompact).image
    (f := fun a : Gal(Ω/ℚ) × 𝔓.group => a.1⁻¹ * a.2.val * a.1) (by fun_prop)
  obtain ⟨V, hV, sub⟩ := compact_open_separated_mul_right (K := (Z : Set Gal(Ω/ℚ))) isClosed_closure.isCompact
    compact.isClosed.isOpen_compl <| by
      rintro _ m ⟨⟨x, ψ⟩, ⟨-, ⟨deg, out⟩ | ⟨deg, out⟩⟩, rfl⟩ <;> refine out (mem_interior_iff_mem_nhds.2 ?_)
      · obtain rfl : ψ = 1 := by simpa [mul_assoc, inv_mul_eq_one] using eq_one_of_raises h pos m ((raises deg).conj x)
        exact hU
      · have e : x⁻¹ * ψ.val * x = φ.val := mul_inv_eq_one.1 <|
          eq_one_of_raises h pos (Z.mul_mem m (Z.inv_mem self)) (((raises deg).conj x).mul_inv (raises h))
        convert hO ⟨x, mem_group_of_conj h deg pos e⟩⁻¹
        exact Subtype.ext (by simp [← e, mul_assoc])
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
  have miss {g} (m : g ∈ Z ⊔ N.toSubgroup) := sub (a := g) <|
    have ⟨z, hz, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 m
    ⟨z, hz, n, interior_subset (hN hn), e⟩
  refine ⟨Z ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen, Subgroup.mem_sup_left self, ?_, ?_⟩ <;>
    refine QuotientGroup.forall_mk.2 fun x ψ m deg => interior_subset (by_contra fun out => miss (mem_fixer.1 m) ?_)
  exacts [⟨(x, ψ), ⟨trivial, .inl ⟨deg, out⟩⟩, rfl⟩, ⟨(x, ψ), ⟨trivial, .inr ⟨deg, out⟩⟩, rfl⟩]

theorem eq_of_means {f g : 𝔓.group → ℂ} (deg : HasDegree j φ) (pos : 0 < j) (hU : U ∈ 𝓝 1)
    (hf : ∀ x, ∀ᶠ ψ in 𝓝 (x⁻¹ * φ * x), HasDegree j ψ → f ψ = f φ) (hg : ∀ x, ∀ᶠ ψ in 𝓝 (x⁻¹ * φ * x), HasDegree j ψ → g ψ = g φ)
    (h : ∀ H : Subgroup Gal(Ω/ℚ), IsOpen (H : Set Gal(Ω/ℚ)) → IsDeep H U →
      ∫ ψ, f ψ * fixedCount H ψ.val ∂𝔓.measure j = ∫ ψ, g ψ * fixedCount H ψ.val ∂𝔓.measure j) : f φ = g φ := by
  obtain ⟨H, hH, mem, deep, near⟩ := exists_subgroup deg pos hU fun x => (hf x).and (hg x)
  let := @Fintype.ofFinite _ (H.quotient_finite_of_isOpen hH)
  have key (f : 𝔓.group → ℂ) (k : ∀ x : _ ⧸ H, ∀ ψ ∈ decompositionSubgroupAt 𝔓 x, HasDegree j ψ → f ψ = f φ) :
      ∫ ψ, f ψ * fixedCount H ψ.val ∂𝔓.measure j = (∑ x : _ ⧸ H, (𝔓.measure j).real (decompositionSubgroupAt 𝔓 x)) • f φ := by
    simp only [mul_fixedCount, Finset.sum_smul, ← integral_indicator_const _ (isOpen_fixer hH _).measurableSet]
    rw [← integral_finset_sum _ fun x _ => (integrable_const _).indicator (isOpen_fixer hH x).measurableSet]
    exact PrimeAbove.integral_congr fun ψ d => Finset.sum_congr rfl fun x _ => by
      by_cases m : ψ ∈ decompositionSubgroupAt 𝔓 x
      · simp [m, k x ψ m d]
      · simp [m]
  have := h H hH deep
  rw [key f fun x ψ m d => (near x ψ m d).1 d, key g fun x ψ m d => (near x ψ m d).2 d] at this
  refine smul_right_injective ℂ (Finset.sum_pos' (fun _ _ => measureReal_nonneg) ⟨QuotientGroup.mk (s := H) 1, Finset.mem_univ _, ?_⟩).ne' this
  exact ENNReal.toReal_pos (PrimeAbove.measure_ne_zero deg (isOpen_fixer hH _) (mem_fixer.2 (by simpa))) (measure_ne_top _ _)

end FontaineMazurTheory.Local.Parameters.Count
