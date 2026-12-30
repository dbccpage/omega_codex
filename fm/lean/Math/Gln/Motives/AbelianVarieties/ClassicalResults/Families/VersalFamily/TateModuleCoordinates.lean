import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange IsForm IsRootSystem law homAsPoint specAlongRingHom)

namespace TateModuleCoords
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {M : Type} [Group M] (S : Coord ℓ (g + g) M)

theorem cpt_add (a b : HomologyBasisIndex g → ℚ_[ℓ]) : cpt S (a + b) = cpt S a * cpt S b :=
  map_mul S.p (.ofAdd (a ∘ finSumFinEquiv.symm)) (.ofAdd (b ∘ finSumFinEquiv.symm))

theorem cpt_eq_one (a : HomologyBasisIndex g → ℚ_[ℓ]) : cpt S a = 1 ↔ ∀ i, ‖a i‖ ≤ 1 :=
  (S.ker _).trans ⟨fun h i => by simpa using h (finSumFinEquiv i), fun h _ => h _⟩

theorem cpt_eq_iff (a b : HomologyBasisIndex g → ℚ_[ℓ]) : cpt S a = cpt S b ↔ ‖a - b‖ ≤ 1 := by
  have h := cpt_add S (a - b) b
  rw [sub_add_cancel] at h
  rw [pi_norm_le_iff_of_nonneg zero_le_one, ← cpt_eq_one S, h, mul_eq_right]

theorem cpt_comp (x : Fin (g + g) → ℚ_[ℓ]) : cpt S (x ∘ finSumFinEquiv) = S.p (.ofAdd x) :=
  congrArg (fun z => S.p (.ofAdd z)) (funext fun i => congrArg x (finSumFinEquiv.apply_symm_apply i))

theorem cpt_range (y : M) : (∃ a, cpt S a = y) ↔ ∃ m : ℕ, y ^ ℓ ^ m = 1 :=
  Iff.trans ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨_, (cpt_comp S x.toAdd).trans h⟩⟩ (S.range y)

theorem norm_mulVec {m n : Type} [Fintype n] (F : Matrix m n ℤ_[ℓ]) {b : n → ℚ_[ℓ]} (hb : ∀ i, ‖b i‖ ≤ 1) (i : m) :
    ‖(F.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ b) i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (F i j).2).trans (hb j)

theorem cancel {n : Type} [Fintype n] [DecidableEq n] {F G : Matrix n n ℤ_[ℓ]} (h : G * F = 1) (b : n → ℚ_[ℓ]) :
    G.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ F.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ b = b := by
  have e : (G * F).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = G.map (↑) * F.map (↑) := Matrix.map_mul (f := PadicInt.Coe.ringHom)
  rw [mulVec_mulVec, ← e, h, Matrix.map_one _ PadicInt.coe_zero PadicInt.coe_one, one_mulVec]

theorem comp_comp (a : HomologyBasisIndex g → ℚ_[ℓ]) : (a ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = a :=
  funext fun i => congrArg a (finSumFinEquiv.symm_apply_apply i)

theorem exists_change (F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) (hF : IsUnit F) :
    ∃ T : Coord ℓ (g + g) M, ∀ a, cpt T a = cpt S (F.map (↑) *ᵥ a) := by
  obtain ⟨u, rfl⟩ := hF
  let p : Multiplicative (Fin (g + g) → ℚ_[ℓ]) →* M :=
    MonoidHom.mk' (fun x => cpt S (u.val.map (↑) *ᵥ (x.toAdd ∘ finSumFinEquiv))) fun x y => by
      rw [← cpt_add, ← mulVec_add]
      rfl
  have hp : ∀ a : HomologyBasisIndex g → ℚ_[ℓ], p (.ofAdd (a ∘ finSumFinEquiv.symm)) = cpt S (u.val.map (↑) *ᵥ a) := fun a =>
    congrArg (fun z => cpt S (u.val.map (↑) *ᵥ z)) (comp_comp a)
  refine ⟨⟨p, fun x => (cpt_eq_one S _).trans ⟨fun h i => ?_, fun h => norm_mulVec _ fun i => h _⟩, fun y => ?_⟩, hp⟩
  · have h1 := norm_mulVec u.inv h (finSumFinEquiv.symm i)
    rw [cancel u.inv_val] at h1
    simpa using h1
  · rw [← cpt_range S]
    refine ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨.ofAdd ((u.inv.map (↑) *ᵥ a) ∘ finSumFinEquiv.symm), ?_⟩⟩
    rw [hp, cancel u.val_inv, h]

theorem eq_zero_of_norm_div {x : ℚ_[ℓ]} (h : ∀ j : ℕ, ‖x / (ℓ : ℚ_[ℓ]) ^ j‖ ≤ 1) : x = 0 := by
  by_contra h0
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) (Padic.norm_p_lt_one (p := ℓ))
  have h1 := h j
  have h2 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 h2) j)] at h1
  exact hj.not_ge h1

theorem matrix_unique {g' : ℕ} (F F' : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g') ℤ_[ℓ]) (h : ∀ (a : HomologyBasisIndex g' → ℤ) (j : ℕ),
    cpt S (F.map (↑) *ᵥ fun i => a i / ℓ ^ j) = cpt S (F'.map (↑) *ᵥ fun i => a i / ℓ ^ j)) : F = F' := by
  refine Matrix.ext fun i j => Subtype.ext (sub_eq_zero.1 (eq_zero_of_norm_div fun m => ?_))
  have h1 := (norm_le_pi_norm _ i).trans ((cpt_eq_iff S _ _).1 (h (Pi.single j 1) m))
  have e : (fun i => (((Pi.single j 1 : HomologyBasisIndex g' → ℤ) i : ℤ) : ℚ_[ℓ]) / (ℓ : ℚ_[ℓ]) ^ m) = Pi.single j (((ℓ : ℚ_[ℓ]) ^ m)⁻¹) := by
    funext i'
    by_cases hi : i' = j
    · subst hi
      simp
    · simp [hi]
  rw [e] at h1
  have e' : ∀ G : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g') ℤ_[ℓ], (G.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ Pi.single j (((ℓ : ℚ_[ℓ]) ^ m)⁻¹)) i =
      (G i j : ℚ_[ℓ]) * ((ℓ : ℚ_[ℓ]) ^ m)⁻¹ := fun G => dotProduct_single _ _ _
  rwa [Pi.sub_apply, e', e', ← sub_mul, ← div_eq_mul_inv] at h1

theorem exists_matrix {g' : ℕ} {M' : Type} [Group M'] (T : Coord ℓ (g' + g') M') (u : M →* M') :
    ∃ F : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ], ∀ a, cpt T (F.map (↑) *ᵥ a) = u (cpt S a) := by
  obtain ⟨⟨F, hF, -⟩, hi, -⟩ := MainClauses.AbelianCuspForms.lift ℓ _ _ M M' S T u
  refine ⟨Matrix.of fun i j => ⟨F (finSumFinEquiv i) (finSumFinEquiv j), hi F hF _ _⟩, fun a => ?_⟩
  exact (congrArg (cpt T) (submatrix_mulVec_equiv F a finSumFinEquiv finSumFinEquiv)).trans ((cpt_comp T _).trans (hF _))

end TateModuleCoords

open TateModuleCoords in
theorem lift (ℓ : ℕ) [Fact ℓ.Prime] : HomomorphismMatrix ℓ := fun _ _ _ S =>
  ⟨cpt_add S, cpt_eq_iff S, cpt_range S, exists_change S, fun _ => matrix_unique S, fun _ _ _ T u => exists_matrix S T u⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
