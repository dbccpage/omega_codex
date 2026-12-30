import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

noncomputable section
namespace GaussianFoundations.Motives
open NumberField Filter Function Topology Arithmetic
variable {p : ℕ} {σ : GalQ} (E : IntermediateField ℚ Qbar)

theorem isArithFrobAt_iff {R G : Type*} [CommRing R] [Group G] [MulSemiringAction G R] (hp : p.Prime) {P : Ideal R} [P.IsPrime] (m : (p : R) ∈ P)
    {g : G} : IsArithFrobAt ℤ g P ↔ ∀ x, g • x - x ^ p ∈ P := by
  rw [IsArithFrobAt, AlgHom.IsArithFrobAt, ← (liesOver hp m).over, Int.card_ideal_quot]; rfl

section
variable [IsGalois ℚ E]

abbrev GalQ.res : GalQ →* Gal(E/ℚ) := AlgEquiv.restrictNormalHom E

theorem GalQ.res_surjective : Surjective (GalQ.res E) := AlgEquiv.restrictNormalHom_surjective _

theorem GalQ.res_eq_one : GalQ.res E σ = 1 ↔ σ ∈ E.fixingSubgroup := SetLike.ext_iff.1 E.restrictNormalHom_ker σ

theorem GalQ.res_smul (σ : GalQ) (x : 𝓞 E) : algebraMap _ (𝓞 Qbar) (GalQ.res E σ • x) = σ • algebraMap _ (𝓞 Qbar) x :=
  RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply E σ x)

theorem IsFrobenius.res (h : IsFrobenius p σ) : ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p : 𝓞 E) ∈ P ∧ ∀ x, GalQ.res E σ • x - x ^ p ∈ P :=
  let ⟨𝔭, _, m, k⟩ := h
  ⟨𝔭.under _, inferInstance, by simpa, fun x => by simpa [GalQ.res_smul] using k _⟩

theorem InInertia.res (h : InInertia p σ) : ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p : 𝓞 E) ∈ P ∧ ∀ x, GalQ.res E σ • x - x ∈ P :=
  let ⟨𝔭, _, m, k⟩ := h
  ⟨𝔭.under _, inferInstance, by simpa, fun x => by simpa [GalQ.res_smul] using k _⟩

theorem IsFrobMod.res (h : IsFrobMod p σ) (u : inertia p ≤ E.fixingSubgroup) :
    ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p : 𝓞 E) ∈ P ∧ ∀ x, GalQ.res E σ • x - x ^ p ∈ P :=
  let ⟨_, h, m⟩ := h
  (GalQ.res E).eq_iff.2 ((GalQ.res_eq_one E).2 (u m)) ▸ h.res E

variable {E} {P : Ideal (𝓞 E)} [P.IsPrime] {τ : Gal(E/ℚ)}

theorem Arithmetic.exists_lift (hp : p.Prime) (m : (p : 𝓞 E) ∈ P) (k : ℕ) (h : ∀ x, τ • x - x ^ p ^ k ∈ P) :
    ∃ σ, GalQ.res E σ = τ ∧ ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, σ • x - x ^ p ^ k ∈ 𝔭 := by
  obtain ⟨𝔭, i, ⟨rfl⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 Qbar) P
  replace m : (p : 𝓞 Qbar) ∈ 𝔭 := by simpa using m
  obtain ⟨σ, rfl⟩ := GalQ.res_surjective E τ
  obtain ⟨ψ, s, e⟩ := exists_pow_hom hp m k
  obtain ⟨g, hg, c⟩ := exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed E) (φ := (Ideal.Quotient.mk 𝔭).comp (MulSemiringAction.toRingHom _ _ σ))
    (Ideal.Quotient.mk_surjective.comp (MulAction.surjective σ)) s fun x f => by
      have n : (x : Qbar) ∈ E := (InfiniteGalois.fixedField_fixingSubgroup E).le fun g => congrArg Subtype.val (f g g.2)
      obtain ⟨y, rfl⟩ : ∃ y : 𝓞 E, algebraMap _ _ y = x := ⟨⟨⟨x, n⟩, (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩, rfl⟩
      exact (Ideal.Quotient.eq.2 (by simpa [GalQ.res_smul] using h y)).trans (e _).symm
  exact ⟨σ * g, by simp [(GalQ.res_eq_one E).2 hg], 𝔭, i, m, fun x => Ideal.Quotient.eq.1 (by rw [← e, ← c, mul_smul]; rfl)⟩

theorem exists_isFrobenius_lift (hp : p.Prime) (m : (p : 𝓞 E) ∈ P) (h : ∀ x, τ • x - x ^ p ∈ P) : ∃ σ, GalQ.res E σ = τ ∧ IsFrobenius p σ := by
  simpa only [pow_one, IsFrobenius] using exists_lift (τ := τ) hp m 1 (by simpa)

theorem exists_inInertia_lift (hp : p.Prime) (m : (p : 𝓞 E) ∈ P) (h : ∀ x, τ • x - x ∈ P) : ∃ σ, GalQ.res E σ = τ ∧ InInertia p σ := by
  simpa only [pow_zero, pow_one, InInertia] using exists_lift (τ := τ) hp m 0 (by simpa)

variable (E) [NumberField E]

theorem inertia_le_iff_isUnramifiedAt (hp : p.Prime) :
    inertia p ≤ E.fixingSubgroup ↔ ∀ (P : Ideal (𝓞 E)) (_ : P.IsPrime), (p : 𝓞 E) ∈ P → Algebra.IsUnramifiedAt ℤ P := by
  have := Fact.mk hp
  have k (P : Ideal (𝓞 E)) [P.IsPrime] (m : (p : 𝓞 E) ∈ P) : Algebra.IsUnramifiedAt ℤ P ↔ ∀ τ ∈ P.inertia Gal(E/ℚ), τ = 1 := by
    have := liesOver hp m
    rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdxIn_eq_ramificationIdx (.span {(p : ℤ)}) P Gal(E/ℚ),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ)) _ P, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  rw [inertia_le E.fixingSubgroup_isClosed]
  refine ⟨fun h P _ m => (k P m).2 fun τ i => ?_, fun h σ i => ?_⟩
  · obtain ⟨σ, rfl, j⟩ := exists_inInertia_lift hp m i
    exact (GalQ.res_eq_one E).2 (h σ j)
  · obtain ⟨P, _, m, i⟩ := i.res E
    exact (GalQ.res_eq_one E).1 ((k P m).1 (h P _ m) _ i)

theorem inertia_le_iff_not_dvd (hp : p.Prime) : inertia p ≤ E.fixingSubgroup ↔ ¬(p : ℤ) ∣ discr E := by
  rw [inertia_le_iff_isUnramifiedAt E hp, not_dvd_discr_iff_forall_mem E (𝓞 E) (Nat.prime_iff_prime_int.1 hp)]; simp

end

theorem GalQ.exists_field {U : Set GalQ} (h : U ∈ 𝓝 1) : ∃ E : IntermediateField ℚ Qbar, NumberField E ∧ IsGalois ℚ E ∧ ↑E.fixingSubgroup ⊆ U :=
  let ⟨E, _, _, k⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qbar U).1 h
  ⟨E, {}, {}, k⟩

theorem eventually_inertia_subset {U : Set GalQ} (h : U ∈ 𝓝 1) : ∀ᶠ p : ℕ in atTop, p.Prime → ↑(inertia p) ⊆ U := by
  obtain ⟨E, _, _, k⟩ := GalQ.exists_field h
  filter_upwards [eventually_gt_atTop (discr E).natAbs] with p l hp σ m
  exact k ((inertia_le_iff_not_dvd E hp).2 (fun d => l.not_ge (Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero E))) m)

theorem eventually_inertia_le [FiniteDimensional ℚ E] : ∀ᶠ p : ℕ in atTop, p.Prime → inertia p ≤ E.fixingSubgroup :=
  eventually_inertia_subset (E.fixingSubgroup_isOpen.mem_nhds (one_mem _))

theorem eventually_primes_iff {Q : ℕ → Prop} : (∀ᶠ p : Nat.Primes in cofinite, Q p) ↔ ∀ᶠ p : ℕ in atTop, p.Prime → Q p := by
  rw [← Nat.cofinite_eq_atTop]
  exact ⟨fun h => (Set.Finite.image Subtype.val h).subset fun p k => ⟨⟨p, (Classical.not_imp.1 k).1⟩, (Classical.not_imp.1 k).2, rfl⟩,
    fun h => (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually h).mono fun p k => k p.2⟩

theorem GalQ.fixedField_spec (H : Subgroup GalQ) [n : H.Normal] (o : IsOpen (H : Set GalQ)) :
    NumberField (IntermediateField.fixedField H) ∧ IsGalois ℚ (IntermediateField.fixedField H) ∧ (IntermediateField.fixedField H).fixingSubgroup = H := by
  have e : (IntermediateField.fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
  obtain ⟨_, g⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (IntermediateField.fixedField H)).1 (by rw [e]; exact ⟨o, n⟩)
  exact ⟨{}, g, e⟩

end GaussianFoundations.Motives
