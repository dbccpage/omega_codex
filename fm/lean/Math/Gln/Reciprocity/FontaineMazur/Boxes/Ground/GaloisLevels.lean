import Gln.Reciprocity.FontaineMazur.Character.Galois.Inertia
import Gln.Reciprocity.FontaineMazur.Marks.Places

noncomputable section

open NumberField Finset Real FontaineMazurTheory.Primes
open FontaineMazurTheory.Traces.Galois (restrict restrict_surjective)

namespace FontaineMazurTheory.Boxes

variable {Ω : Type} [Field Ω] [CharZero Ω] {bad : Finset ℕ} {U H : Subgroup Gal(Ω/ℚ)} {p : ℕ}
  {Λ Λ' : DepthSpace}

structure IsLevel (bad : Finset ℕ) (U : Subgroup Gal(Ω/ℚ)) : Prop where
  normal : U.Normal
  isOpen : IsOpen (U : Set Gal(Ω/ℚ))
  inertia_le : Character.inertiaOutside Ω bad ≤ U

theorem isLevel_top : IsLevel bad (⊤ : Subgroup Gal(Ω/ℚ)) := ⟨inferInstance, isOpen_univ, le_top⟩

theorem IsLevel.mono (h : IsLevel bad U) [H.Normal] (le : U ≤ H) : IsLevel bad H :=
  ⟨‹_›, Subgroup.isOpen_mono le h.isOpen, h.inertia_le.trans le⟩

theorem IsLevel.inf (h : IsLevel bad U) (k : IsLevel bad H) : IsLevel bad (U ⊓ H) :=
  have := h.normal
  have := k.normal
  ⟨inferInstance, h.isOpen.inter k.isOpen, le_inf h.inertia_le k.inertia_le⟩

variable (Ω) in
structure InnerField where
  carrier : Type
  [field : Field carrier]
  [numberField : NumberField carrier]
  [isGalois : IsGalois ℚ carrier]
  [algebra : Algebra carrier Ω]

attribute [instance] InnerField.field InnerField.numberField InnerField.isGalois InnerField.algebra

instance : CoeSort (InnerField Ω) Type := ⟨InnerField.carrier⟩

variable [IsGalois ℚ Ω]

theorem exists_innerField (U : Subgroup Gal(Ω/ℚ)) :
    ∃ F : InnerField Ω, U.Normal → IsOpen (U : Set Gal(Ω/ℚ)) → (restrict Ω F).ker = U := by
  by_cases h : U.Normal ∧ IsOpen (U : Set Gal(Ω/ℚ))
  · obtain ⟨F, _, _, _, _, eq⟩ := Traces.Galois.exists_field U (hU := h.1) h.2
    exact ⟨⟨F⟩, fun _ _ => eq⟩
  · obtain ⟨F, _, _, _, _, -⟩ := Traces.Galois.exists_field (⊤ : Subgroup Gal(Ω/ℚ)) isOpen_univ
    exact ⟨⟨F⟩, fun a b => (h ⟨a, b⟩).elim⟩

def fieldOf (U : Subgroup Gal(Ω/ℚ)) : InnerField Ω := (exists_innerField U).choose

theorem ker_fieldOf (normal : U.Normal) (isOpen : IsOpen (U : Set Gal(Ω/ℚ))) :
    (restrict Ω (fieldOf U)).ker = U := (exists_innerField U).choose_spec normal isOpen

variable {F L : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω] [Field L] [NumberField L]
  [IsGalois ℚ L] [Algebra L Ω]

namespace IsLevel

variable (h : IsLevel bad U)
include h

theorem ker : (restrict Ω (fieldOf U)).ker = U := ker_fieldOf h.normal h.isOpen

theorem restrict_eq_iff {g k : Gal(Ω/ℚ)} :
    restrict Ω (fieldOf U) g = restrict Ω (fieldOf U) k ↔ g⁻¹ * k ∈ U := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, h.ker]

theorem index_eq : U.index = Fintype.card Gal(fieldOf U/ℚ) := by
  conv_lhs => rw [← h.ker]
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (restrict_surjective Ω _), Subgroup.card_top,
    Nat.card_eq_fintype_card]

theorem finiteIndex : U.FiniteIndex := ⟨h.index_eq ▸ Fintype.card_ne_zero⟩

theorem ramified_subset (le : U ≤ (restrict Ω F).ker) : ramified F ⊆ bad :=
  (Character.inertiaOutside_le_ker_iff F).1 (h.inertia_le.trans le)

theorem notMem_ramified (good : p ∉ bad) : p ∉ ramified (fieldOf U) :=
  fun mem => good (h.ramified_subset h.ker.ge mem)

end IsLevel

variable (Ω bad) in
theorem exists_conductor_le : ∃ C : ℕ, ∀ {U : Subgroup Gal(Ω/ℚ)} {c : ℝ}, IsLevel bad U → 2 ≤ c →
    log U.index ≤ c →
    2 ≤ C * c ∧ (∀ p ∈ bad, (p : ℝ) < C * c) ∧ logRootDiscr (fieldOf U) ≤ C * c := by
  refine ⟨∑ p ∈ bad, (p + 1) + 1, fun {U c} h two le => ?_⟩
  have nonneg : (0 : ℝ) ≤ ∑ p ∈ bad, ((p : ℝ) + 1) := by positivity
  push_cast
  refine ⟨by nlinarith, fun p hp => ?_, (logRootDiscr_le_sum _).trans ?_⟩
  · have : (p : ℝ) + 1 ≤ ∑ p ∈ bad, ((p : ℝ) + 1) :=
      single_le_sum (f := fun p : ℕ => (p : ℝ) + 1) (fun _ _ => by positivity) hp
    nlinarith
  · rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← h.index_eq]
    calc _ ≤ ∑ p ∈ bad, (log p + log U.index) :=
          sum_le_sum_of_subset_of_nonneg (h.ramified_subset h.ker.ge) fun _ _ _ => by positivity
      _ ≤ ∑ p ∈ bad, ((p : ℝ) + 1) * c := sum_le_sum fun p _ => by
          nlinarith [log_le_self (Nat.cast_nonneg (α := ℝ) p), Nat.cast_nonneg (α := ℝ) p]
      _ ≤ _ := by rw [← sum_mul]; linarith

omit [IsGalois ℚ Ω] in
theorem mem_ker_restrict {g : Gal(Ω/ℚ)} :
    g ∈ (restrict Ω F).ker ↔ ∀ x : F, g (algebraMap F Ω x) = algebraMap F Ω x := by
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff]
  refine forall_congr' fun x => ?_
  rw [← AlgEquiv.restrictNormal_commutes g F x, (algebraMap F Ω).injective.eq_iff]
  rfl

theorem exists_ringHom_of_ker_le (le : (restrict Ω L).ker ≤ (restrict Ω F).ker) :
    ∃ i : F →+* L, ∀ x, algebraMap L Ω (i x) = algebraMap F Ω x := by
  have key (x : F) : ∃ y, algebraMap L Ω y = algebraMap F Ω x := by
    change _ ∈ (IsScalarTower.toAlgHom ℚ L Ω).fieldRange
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IsScalarTower.toAlgHom ℚ L Ω).fieldRange]
    exact fun g => mem_ker_restrict.1 (le (mem_ker_restrict.2 fun y => g.2 ⟨_, y, rfl⟩)) x
  choose i hi using key
  have inj := (algebraMap L Ω).injective
  exact ⟨⟨⟨⟨i, inj (by simp [hi])⟩, fun _ _ => inj (by simp [hi])⟩, inj (by simp [hi]),
    fun _ _ => inj (by simp [hi])⟩, hi⟩

instance instCountableSubtypeSubgroupAlgEquivRatAndNormalIsOpenCoe : Countable {U : Subgroup Gal(Ω/ℚ) // U.Normal ∧ IsOpen (U : Set Gal(Ω/ℚ))} := by
  have : Countable Ω := Set.countable_univ_iff.1
    ((Algebraic.countable ℚ Ω).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  refine ((Set.countable_range fun x : Ω => MulAction.stabilizer Gal(Ω/ℚ) x).mono ?_).to_subtype
  rintro U ⟨normal, isOpen⟩
  obtain ⟨F, _, _, _, _, rfl⟩ := Traces.Galois.exists_field U isOpen
  let b := Field.powerBasisOfFiniteOfSeparable ℚ F
  refine ⟨algebraMap F Ω b.gen, Subgroup.ext fun g => ?_⟩
  rw [mem_ker_restrict]
  refine ⟨fun h x => ?_, fun h => h _⟩
  exact congr($(b.algHom_ext (f := g.toAlgHom.comp (IsScalarTower.toAlgHom ℚ F Ω))
    (g := IsScalarTower.toAlgHom ℚ F Ω) h) x)

variable (Ω) in
theorem exists_liftFrob (p : ℕ) (g : Gal(F/ℚ)) :
    ∃ φ, restrict Ω F φ = g ∧ (p ∉ ramified F → 0 < law F p g → IsFrobenius p φ) := by
  by_cases h : p ∉ ramified F ∧ 0 < law F p g
  · have frob := isFrobenius_frob Ω (prime_of_law_ne_zero h.2.ne')
    obtain ⟨τ, eq⟩ := frob.exists_conj_eq h.1 h.2
    exact ⟨_, eq, fun _ _ => frob.conj τ⟩
  · exact (restrict_surjective Ω F g).imp fun _ eq => ⟨eq, fun a b => (h ⟨a, b⟩).elim⟩

variable (Ω) in
def liftFrob (p : ℕ) (g : Gal(F/ℚ)) : Gal(Ω/ℚ) := (exists_liftFrob Ω p g).choose

@[simp] theorem restrict_liftFrob (p : ℕ) (g : Gal(F/ℚ)) : restrict Ω F (liftFrob Ω p g) = g :=
  (exists_liftFrob Ω p g).choose_spec.1

theorem isFrobenius_liftFrob (good : p ∉ ramified F) {g : Gal(F/ℚ)} (pos : 0 < law F p g) :
    IsFrobenius p (liftFrob Ω p g) := (exists_liftFrob Ω p g).choose_spec.2 good pos

variable (Ω) in
def toClosure : Ω →+* AlgebraicClosure ℚ := (IsAlgClosed.lift : Ω →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom

variable (Ω F) in
def _root_.FontaineMazurTheory.Places.galoisIn (V : Places Λ) : PlaceDepths V.primes (ramified F) (law F) :=
  (V.field ((toClosure Ω).comp (algebraMap F Ω))).galois

theorem _root_.FontaineMazurTheory.Places.galoisIn_map (V : Places Λ) (φ : DepthHom Λ Λ') :
    (V.map φ).galoisIn Ω F = (V.galoisIn Ω F).map φ := FieldDepths.galois_map _ φ

open Classical in
theorem _root_.FontaineMazurTheory.Places.galoisIn_eq_sum (V : Places Λ) (le : (restrict Ω L).ker ≤ (restrict Ω F).ker)
    (good : p ∉ ramified L) (g : Gal(F/ℚ)) :
    V.galoisIn Ω F p g = ∑ k : Gal(L/ℚ) with restrict Ω F (liftFrob Ω p k) = g, V.galoisIn Ω L p k := by
  obtain ⟨i, hi⟩ := exists_ringHom_of_ker_le le
  letI := i.toAlgebra
  have tower : IsScalarTower F L Ω := .of_algebraMap_eq fun x => (hi x).symm
  have eq (k : Gal(L/ℚ)) : restrict Ω F (liftFrob Ω p k) = AlgEquiv.restrictNormalHom F k :=
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply F L _).trans (congrArg _ (restrict_liftFrob p k))
  simp only [eq, Places.galoisIn]
  rw [← V.galois_comp _ good, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]

end FontaineMazurTheory.Boxes
