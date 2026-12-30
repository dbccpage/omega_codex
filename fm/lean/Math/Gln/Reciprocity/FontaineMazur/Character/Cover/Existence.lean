import Gln.Reciprocity.FontaineMazur.Character.Cover.OnePrime
import Gln.Reciprocity.FontaineMazur.Character.Cover.Sheets.Main

namespace FontaineMazurTheory.Character

theorem IsList.exists_isCover {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {Q : Type} [Group Q] [Finite Q] {bad : Finset ℕ} {q : Gal(Ω/ℚ) →* Q} {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ}
    {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} (h : IsList bad q w list) (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ (K : Type) (_ : Group K) (_ : SheetGroup K) (law : Cover.FrobeniusLaw K) (π : K →* Q) (f : _),
      IsCover σ bad q w list law π f := by
  rcases list.eq_empty_or_nonempty with rfl | ne
  · have irr : IsIrreducibleTrace ⊤ (1 : Gal(Ω/ℚ) → PadicAlgCl ℓ) :=
      isIrreducibleTrace_of_irreducible one_pos 1
        (fun W _ => (is_simple_module_of_finrank_eq_one (K := PadicAlgCl ℓ) (by simp)).eq_bot_or_eq_top W) (by simp) (by simp)
    have h' : IsList bad q 0 {(1 : Gal(Ω/ℚ) → PadicAlgCl ℓ)} := ⟨h.ell_mem, h.onto, h.isOpen, h.inertia_le, Set.finite_singleton _,
      by rintro _ rfl; exact ⟨⊤, le_top, isArithmetic_trivial h.ell_mem, irr⟩, by rintro _ rfl _; rfl, fun _ _ _ => rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, R⟩ := h'.exists_readsList σ
    obtain ⟨K, _, _, law, π, f, c⟩ := R.exists_isCover h' (Set.singleton_nonempty _)
    exact ⟨K, _, _, law, π, f, c.onto, c.isOpen, c.hasCurve, nofun, nofun, nofun, nofun,
      fun p => (c.frobenius p).mono fun _ ⟨φ, good, image, _⟩ => ⟨φ, good, image, nofun⟩⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, R⟩ := h.exists_readsList σ
    exact R.exists_isCover h ne

end FontaineMazurTheory.Character
