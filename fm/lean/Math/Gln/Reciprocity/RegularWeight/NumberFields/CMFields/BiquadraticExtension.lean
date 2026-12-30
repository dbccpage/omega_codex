import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
section

open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace DeRhamReciprocity.FixedFieldConjugation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La TotallyRealFunctoriality.V4

variable {t : ℕ} {X : Zb}

theorem fix_mul (hX : X ^ 2 - X + (t : Zb) = 0) (a b : G) :
    (a * b) • X = X ↔ (a • X = X ↔ b • X = X) := by
  have hn := ne_half hX
  rcases smul_eq hX b with e | e <;> rcases smul_eq hX a with f | f <;>
    simp [mul_smul, e, f, hn, smul_sub]

theorem fix_inv (a : G) : a⁻¹ • X = X ↔ a • X = X := by
  rw [inv_smul_eq_iff, eq_comm]

theorem conj_fix (hX : X ^ 2 - X + (t : Zb) = 0) (g h : G) (hh : h • X = X) : (g * h * g⁻¹) • X = X := by
  rw [fix_mul hX, fix_mul hX, fix_inv]; tauto

theorem fd_k (F : Fld) [NumberField F] [IsCMField F] {q₁ t₁ q₂ t₂ : ℕ} {X₁ X₂ : Zb}
    (h₁ : X₁ ^ 2 - X₁ + (t₁ : Zb) = 0) (h₂ : X₂ ^ 2 - X₂ + (t₂ : Zb) = 0) (e₁ : q₁ + 1 = 4 * t₁)
    (e₂ : q₂ + 1 = 4 * t₂) (p₁ : q₁.Prime) (p₂ : q₂.Prime) (z₁ : 0 < t₁) (z₂ : 0 < t₂) (m₁ : q₁ % 8 = 7)
    (hne : q₁ ≠ q₂) : PolarisedDeformation.Fd ((F ⊔ RootQuadraticField X₁) ⊔ RootQuadraticField X₂) := by
  obtain ⟨E, hE⟩ : ∃ E : Fld, E = F ⊔ RootQuadraticField X₁ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fld, k = E ⊔ RootQuadraticField X₂ := ⟨_, rfl⟩
  rw [← hE, ← hk]
  have fE : FiniteDimensional ℚ E := hE ▸ inferInstance
  have fk : FiniteDimensional ℚ k := hk ▸ inferInstance
  have nE := nf E
  have nk := nf k
  have lk : E ≤ k := hk ▸ le_sup_left
  have Gk : Gal k = Gal E ⊓ Gal (RootQuadraticField X₂) := by rw [hk, Gal_sup]
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  have gE : Good E := hE ▸ (good_F F (Or.inr inferInstance)).sup (good_Q h₁ z₁)
  have gk : Good k := hk ▸ gE.sup (good_Q h₂ z₂)
  have ck : IsCMField k := cm_of_good k gk hc fun m => complexConj_notMem_gal_rootQuadraticField hc h₂ z₂ (by rw [Gk] at m; exact m.2)
  have x₁ : (X₁ : Qb) ∈ k := lk (hE ▸ (le_sup_right : RootQuadraticField X₁ ≤ F ⊔ RootQuadraticField X₁) root_mem_rootQuadraticField)
  have x₂ : (X₂ : Qb) ∈ k := hk ▸ (le_sup_right : RootQuadraticField X₂ ≤ E ⊔ RootQuadraticField X₂) root_mem_rootQuadraticField
  obtain ⟨Fp, hFp⟩ := ex_plus (k := k) inferInstance (Or.inr ck)
  have unr : AutomorphicTensorProduct.IsUnramifiedCMField k := (BaseChangeAndInduction.Q.unramifiedCM_iff_inertia_le hFp).2 fun P hP g hg => by
    by_contra gk
    by_cases a : (q₁ : Zb) ∈ P
    · exact moves hFp hc h₂ z₂ x₂ hg.2 gk (inertia_smul_root_eq h₂ e₂ (two_notMem p₁ p₂ hne a) hg.1)
    · exact moves hFp hc h₁ z₁ x₁ hg.2 gk (inertia_smul_root_eq h₁ e₁ a hg.1)
  have y₁ : 2 * (X₁ : Qb) - 1 ∈ k := sub_mem (mul_mem (ofNat_mem k 2) x₁) (one_mem k)
  have y₂ : 2 * (X₂ : Qb) - 1 ∈ k := sub_mem (mul_mem (ofNat_mem k 2) x₂) (one_mem k)
  refine (PolarisedDeformation.fd_iff k).2 ⟨⟨ck, unr⟩, ⟨IntermediateField.adjoin ℚ {2 * (X₁ : Qb) - 1},
    ⟨q₁, _, p₁.pos, sq_y h₁ e₁, rfl⟩, IntermediateField.adjoin_simple_le_iff.2 y₁,
    q₁, _, m₁, IntermediateField.mem_adjoin_simple_self ℚ _, sq_y h₁ e₁⟩,
    ⟨q₁ * q₂, (2 * (X₁ : Qb) - 1) * (2 * (X₂ : Qb) - 1), not_sq p₁ p₂ hne, mul_mem y₁ y₂, by
      rw [mul_pow, sq_y h₁ e₁, sq_y h₂ e₂]; push_cast; ring⟩⟩

end DeRhamReciprocity.FixedFieldConjugation
end
end
section

open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace DeRhamReciprocity.BiquadraticExtensionCM
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La TotallyRealFunctoriality.V4 DeRhamReciprocity.FixedFieldConjugation

theorem up_main (F Y : Fld) [NumberField F] [IsCMField F] (fY : FiniteDimensional ℚ Y) :
    ∃ K : Fld, PolarisedDeformation.Fd K ∧ GalOver F K ∧ LinearlyDisjointFromGalois F K Y := by
  have fFY : FiniteDimensional ℚ (F ⊔ Y : Fld) := inferInstance
  have nFY := nf (F ⊔ Y)
  obtain ⟨T, hT0, hTA⟩ := exists_A (F ⊔ Y)
  obtain ⟨q₁, t₁, -, p₁, e₁, d₁, z₁, m₁⟩ := ex_q T 0 hT0
  obtain ⟨q₂, t₂, l₂, p₂, e₂, d₂, z₂, -⟩ := ex_q T q₁ hT0
  have hne : q₁ ≠ q₂ := l₂.ne
  obtain ⟨X₁, h₁⟩ := exists_root t₁
  obtain ⟨X₂, h₂⟩ := exists_root t₂
  obtain ⟨P₁, hP₁, a₁⟩ := ex_P p₁
  obtain ⟨P₂, hP₂, a₂⟩ := ex_P p₂
  have b₁ : (T : Zb) ∉ P₁ := fun h => q_notMem e₁ d₁ h a₁
  have b₂ : (T : Zb) ∉ P₂ := fun h => q_notMem e₂ d₂ h a₂
  obtain ⟨g₁, i₁, n₁⟩ := exists_mem_Ine_not_mem_Gal_Qf h₁ e₁ p₁ a₁
  obtain ⟨g₂, i₂, n₂⟩ := exists_mem_Ine_not_mem_Gal_Qf h₂ e₂ p₂ a₂
  have f₁ : g₁ ∈ Gal (F ⊔ Y) := hTA P₁ hP₁ b₁ i₁
  have f₂ : g₂ ∈ Gal (F ⊔ Y) := hTA P₂ hP₂ b₂ i₂
  rw [Gal_sup, Subgroup.mem_inf] at f₁ f₂
  have r₁ : g₁ • X₂ = X₂ := inertia_smul_root_eq h₂ e₂ (two_notMem p₁ p₂ hne a₁) i₁
  have r₂ : g₂ • X₁ = X₁ := inertia_smul_root_eq h₁ e₁ (two_notMem p₂ p₁ hne.symm a₂) i₂
  have n₁' : ¬ g₁ • X₁ = X₁ := fun e => n₁ (mem_gal_rootQuadraticField_iff.2 e)
  have n₂' : ¬ g₂ • X₂ = X₂ := fun e => n₂ (mem_gal_rootQuadraticField_iff.2 e)
  have Gk : ∀ g, g ∈ Gal ((F ⊔ RootQuadraticField X₁) ⊔ RootQuadraticField X₂) ↔ g ∈ Gal F ∧ g • X₁ = X₁ ∧ g • X₂ = X₂ := fun g => by
    rw [Gal_sup, Gal_sup]; simp only [Subgroup.mem_inf, mem_gal_rootQuadraticField_iff, and_assoc]
  refine ⟨_, fd_k F h₁ h₂ e₁ e₂ p₁ p₂ z₁ z₂ m₁ hne,
    ⟨le_sup_left.trans le_sup_left, fun g hg h hh => ?_⟩, fun g hg => ?_⟩
  · rw [Gk] at hh ⊢
    exact ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), conj_fix h₁ g h hh.2.1, conj_fix h₂ g h hh.2.2⟩
  · have key : ∀ s : G, s ∈ Gal F → s ∈ Gal Y → (g * s⁻¹) • X₁ = X₁ → (g * s⁻¹) • X₂ = X₂ →
        ∃ h ∈ Gal ((F ⊔ RootQuadraticField X₁) ⊔ RootQuadraticField X₂), h⁻¹ * g ∈ Gal Y := fun s sF sY u₁ u₂ =>
      ⟨g * s⁻¹, (Gk _).2 ⟨mul_mem hg (inv_mem sF), u₁, u₂⟩, by
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]; exact sY⟩
    by_cases c₁ : g • X₁ = X₁ <;> by_cases c₂ : g • X₂ = X₂
    · exact key 1 (one_mem _) (one_mem _) (by simpa using c₁) (by simpa using c₂)
    · exact key g₂ f₂.1 f₂.2 (by rw [fix_mul h₁, fix_inv]; tauto) (by rw [fix_mul h₂, fix_inv]; tauto)
    · exact key g₁ f₁.1 f₁.2 (by rw [fix_mul h₁, fix_inv]; tauto) (by rw [fix_mul h₂, fix_inv]; tauto)
    · exact key (g₁ * g₂) (mul_mem f₁.1 f₂.1) (mul_mem f₁.2 f₂.2)
        (by rw [fix_mul h₁, fix_inv, fix_mul h₁]; tauto) (by rw [fix_mul h₂, fix_inv, fix_mul h₂]; tauto)

end DeRhamReciprocity.BiquadraticExtensionCM
end
end
section

namespace DeRhamReciprocity

theorem fdUp_holds : FdUp := fun F Y hF fY _ => by
  obtain ⟨nF, cF⟩ := hF
  obtain ⟨K, h1, h2, h3⟩ := BiquadraticExtensionCM.up_main F Y fY
  exact ⟨K, h1, Relation.ReflTransGen.single h2, h3⟩

end DeRhamReciprocity

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.InducedUnramified₂
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F.InductionSymmetricPowerStatements

theorem max_smul' (g : G) {R : Ideal Zb} (h : R.IsMaximal) : (g • R).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

theorem off_smul' (g : G) {B : Finset ℕ} {P : Ideal Zb} (h : Off B P) : Off B (g • P) := fun p a b c => h p a b (by
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 c
  rwa [show g⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p] at this)

theorem inv_mul_mul_mem_inertia (s g : G) {P : Ideal Zb} (h : g ∈ Ine P) : s⁻¹ * g * s ∈ Ine (s⁻¹ • P) := by
  have h' : ∀ x : Zb, g • x - x ∈ P := h
  show ∀ x : Zb, (s⁻¹ * g * s) • x - x ∈ s⁻¹ • P
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, ← mul_smul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul, mul_smul]
  exact h' (s • x)

theorem inducedUnramifiedAlmostEverywhere_holds : InducedUnramifiedAlmostEverywhere := by
  intro p N d _ L M I _ σ e Z B hL hM hLM hR hI hZ hZu
  obtain ⟨B0, hB0⟩ := hZu
  obtain ⟨B1, hB1⟩ := DworkFamily.CharacterTwistImage.ram_B hM.1.fd
  refine ⟨B0 ∪ B1, fun P hP hoff g hg => ?_⟩
  have hgI := (Subgroup.mem_inf.1 hg).1
  have hgL := (Subgroup.mem_inf.1 hg).2
  have key : ∀ i, (σ i)⁻¹ * g * σ i ∈ Gal M ∧ Z ((σ i)⁻¹ * g * σ i) = 1 := by
    intro i
    have hQ := max_smul' (σ i)⁻¹ hP
    have hoffQ := off_smul' (σ i)⁻¹ hoff
    have hIQ := inv_mul_mul_mem_inertia (σ i) g hgI
    have hM' := hB1 _ hQ (fun q hq => hoffQ q (Finset.mem_union_right _ hq)) hIQ
    exact ⟨hM', hB0 _ hQ (fun q hq => hoffQ q (Finset.mem_union_left _ hq)) _ (Subgroup.mem_inf.2 ⟨hIQ, hM'⟩)⟩
  refine Units.ext (Matrix.ext fun s t => ?_)
  rw [hI g hgL s t, Units.val_one, Matrix.one_apply]
  by_cases hst : (e s).1 = (e t).1
  · rw [← hst, if_pos (key _).1, (key _).2, Units.val_one, Matrix.one_apply]
    by_cases h2 : (e s).2 = (e t).2
    · rw [if_pos h2, if_pos (e.injective (Prod.ext hst h2))]
    · rw [if_neg h2, if_neg fun h => h2 (by rw [h])]
  · rw [if_neg, if_neg fun h => hst (by rw [h])]
    intro hm
    apply hst
    have h1 : (σ (e s).1)⁻¹ * σ (e t).1 ∈ Gal M := by
      have := mul_mem (inv_mem (key (e s).1).1) hm
      simpa [mul_assoc] using this
    obtain ⟨i, -, hu⟩ := hR.2 (σ (e t).1) (hR.1 _)
    have a1 := hu (e t).1 (by simp [one_mem])
    have a2 := hu (e s).1 h1
    rw [a1, a2]

end DeRhamReciprocity.F.InducedUnramified₂
end
end
