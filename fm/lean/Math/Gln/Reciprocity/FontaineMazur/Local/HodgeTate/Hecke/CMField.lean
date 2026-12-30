import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Defs

noncomputable section

open NumberField IntermediateField FontaineMazurTheory.Character
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Hodge.ComplexMultiplicationCharacters

variable {F : Type} [Field F] [NumberField F]

structure IsConjugation (c : Gal(F/ℚ)) : Prop where
  ne_one : c ≠ 1
  apply : ∀ (e : F →+* ℂ) x, e (c x) = conj (e x)

theorem IsConjugation.card_eq [IsGalois ℚ F] {c : Gal(F/ℚ)} (h : IsConjugation c) :
    2 * Fintype.card (InfinitePlace F) = Fintype.card Gal(F/ℚ) := by
  have : IsTotallyComplex F := ⟨fun v => InfinitePlace.isComplex_iff.2 fun real => h.ne_one <| AlgEquiv.ext fun x =>
    v.embedding.injective ((h.apply _ x).trans (DFunLike.congr_fun (ComplexEmbedding.isReal_iff.1 real) x))⟩
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, ← Nat.card_eq_fintype_card (α := Gal(F/ℚ)),
    IsGalois.card_aut_eq_finrank, IsTotallyComplex.finrank, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]

variable (F) in
def part : IntermediateField ℚ F where
  carrier := {x | ∃ y, ∀ e : F →+* ℂ, e y = conj (e x)}
  mul_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, fun e => by simp [h, k]⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, fun e => by simp [h, k]⟩
  algebraMap_mem' r := ⟨r, fun e => by simp⟩
  inv_mem' _ := fun ⟨a, h⟩ => ⟨a⁻¹, fun e => by simp [h]⟩

theorem conj_of_sq {z : ℂ} (h : z ^ 2 = -1) : conj z = -z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans Complex.I_sq.symm) with rfl | rfl <;> simp

theorem mem_part {x : F} (h : x ^ 2 = -1) : x ∈ part F :=
  ⟨-x, fun e => by rw [map_neg, conj_of_sq (by simpa using congrArg e h)]⟩

theorem exists_part [IsGalois ℚ F] {i : F} (hi : i ^ 2 = -1) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
    (j : E →+* F) (c : Gal(E/ℚ)), IsConjugation c ∧ ∀ x ∈ part F, ∃ y, j y = x := by
  obtain ⟨E, _, _, galois, j, range⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (j : E →+* F),
      ∀ x, x ∈ part F ↔ ∃ y, j y = x := by
    have normal := (normal_iff_forall_map_le' (K := part F)).2 fun g => by
      rintro _ ⟨x, ⟨y, h⟩, rfl⟩
      exact ⟨g y, fun e => h (e.comp g.toRingHom)⟩
    exact ⟨part F, _, inferInstance, { to_normal := normal }, (part F).val.toRingHom, fun x => ⟨fun m => ⟨⟨x, m⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ y.2⟩⟩
  let := j.toAlgebra
  obtain ⟨e₀⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨c, hc⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) (e₀.comp j) (ComplexEmbedding.conjugate (e₀.comp j))
    (Subsingleton.elim ..)
  replace hc x : e₀ (j (c.symm x)) = conj (e₀ (j x)) := DFunLike.congr_fun hc x
  refine ⟨E, _, _, galois, j, c.symm, ⟨fun one => ?_, fun e x => ?_⟩, fun x => (range x).1⟩
  · obtain ⟨x, rfl⟩ := (range i).1 (mem_part hi)
    have sq : e₀ (j x) ^ 2 = -1 := by simpa using congrArg e₀ hi
    have := hc x
    rw [one, AlgEquiv.one_apply, conj_of_sq sq] at this
    grind
  obtain ⟨y, h⟩ := (range _).2 ⟨x, rfl⟩
  obtain rfl := e₀.injective ((hc x).trans (h e₀).symm)
  rw [← ComplexEmbedding.lift_comp_algebraMap F e]
  exact h (ComplexEmbedding.lift F e)

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_galois {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (j : F →+* k) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (j' : E →+* k), Set.range j ⊆ Set.range j' := by
  have closure := Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := F) (L := k) fun _ => IsAlgClosed.splits _
  have normal := closure.normal
  have fin := normalClosure.is_finiteDimensional ℚ F k
  have : NumberField (normalClosure ℚ F k) := { to_finiteDimensional := fin }
  exact ⟨normalClosure ℚ F k, _, this, { to_normal := normal }, (normalClosure ℚ F k).val.toRingHom,
    fun x m => ⟨⟨x, j.toRatAlgHom.fieldRange_le_normalClosure m⟩, rfl⟩⟩

theorem exists_field {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {s : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} (finite : s.Finite)
    (h : ∀ τ ∈ s, ∃ bad H w, IsArithmetic bad H w τ) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (j : E →+* PadicAlgCl ℓ) (c : Gal(E/ℚ)), IsConjugation c ∧ (∀ τ ∈ s, HasTracesIn j.fieldRange τ) ∧
        ∀ x, x ^ 2 = -1 → x ∈ j.fieldRange := by
  have := finite.to_subtype
  choose bad H w ar using fun τ : s => h τ τ.2
  choose E₀ fin values using fun τ => (ar τ).exists_field
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl ℓ) two_pos
  have fin' := adjoin.finiteDimensional (IsIntegral.of_pow (R := ℚ) (x := i) two_pos (hi ▸ isIntegral_one.neg))
  have all := finiteDimensional_iSup_of_finite (t := E₀)
  have : NumberField ↥((⨆ τ, E₀ τ) ⊔ ℚ⟮i⟯) := { to_finiteDimensional := finiteDimensional_sup (⨆ τ, E₀ τ) ℚ⟮i⟯ }
  obtain ⟨F, _, _, _, j, sub⟩ := exists_galois ((⨆ τ, E₀ τ) ⊔ ℚ⟮i⟯).val.toRingHom
  obtain ⟨z, (e : j z = i)⟩ := sub ⟨⟨i, le_sup_right (a := ⨆ τ, E₀ τ) (mem_adjoin_simple_self ℚ i)⟩, rfl⟩
  have hz : z ^ 2 = -1 := j.injective (by simp [e, hi])
  obtain ⟨E, _, _, galois, j', c, hc, range⟩ := exists_part hz
  have mem {x} (m : x ∈ part F) : j x ∈ (j.comp j').fieldRange := (range x m).imp fun _ => congrArg j
  refine ⟨E, _, _, galois, j.comp j', c, hc, Subtype.forall'.2 fun τ => ⟨bad τ, fun p φ hφ n => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨_, k⟩ := values τ F j (fun x m => sub ⟨⟨x, le_sup_left (b := ℚ⟮i⟯) (le_iSup E₀ τ m)⟩, rfl⟩) p
    obtain ⟨a, b, ea, eb⟩ := (k φ hφ).2 n
    rw [ea]
    refine mem ⟨b, fun e => ?_⟩
    obtain ⟨σ, rfl⟩ := exists_complexEmbedding j e
    rw [RingHom.comp_apply, RingHom.comp_apply, ← ea, ← eb, (ar τ).conj_eq σ hφ, map_mul, map_pow, map_natCast]
  · have m := e ▸ mem (mem_part hz)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx.trans hi.symm) with k | k <;> rw [k]
    exacts [m, neg_mem m]

end FontaineMazurTheory.Local.Hodge.ComplexMultiplicationCharacters
