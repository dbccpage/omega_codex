import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CharacterHodgeTateWeights

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility
namespace StepDataExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}
open EichlerShimuraIwahori EichlerShimuraIwahori.ShrunkSubgroupWeightSum EichlerShimuraIwahori.LocalCharacterIngredients EichlerShimuraIwahori.CharacterDataExistence

theorem exists_step_ingredients (hC : SemistableCompatibility.T.CrystallineCharacterLaws₂ p) (hL : SemistableCompatibility.T.SemistableLocalLaws) {H : Subgroup (Γ p)} {C : LRep p m}
    {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ} {χ' χ : Fin n₀ → Γ p → (Qp p)ˣ} {c Ks : ℕ} {cls : Γ p → Fin Ks}
    {H₁ : Subgroup (Γ p)} {γ : Fin m → Qp p} {β : ℕ → Qp p} {blk lev : Fin m → ℕ} (l₁ : H₁ ≤ H)
    (o₁ : IsOpen (H₁ : Set (Γ p))) (gC₁ : SemistableCompatibility.IsRealisedByMonodromyDatum H₁ C J G) (gD₁ : SemistableCompatibility.HasGoodDatumOnOpenSubgroups H₁ C J G γ)
    (ch₁ : ∀ H' ≤ H₁, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → SemistableCompatibility.ChainC H' f C γ blk lev)
    (γeq : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (genβ : SemistableCompatibility.BlockEigenvaluesIndependent β) (mB : Monotone blk)
    (mL : ∀ j j', blk j = blk j' → j < j' → lev j < lev j')
    (hT' : SemistableCompatibility.IsAdmissibleCharacterTuple H m G χ') (hT : SemistableCompatibility.IsAdmissibleCharacterTuple H m G χ)
    (hcls : ∀ δ, ∀ s ∈ H, cls (δ * s) = cls δ) :
    ∃ I : LocalChoiceData H C J G χ' χ c Ks cls, I.γ = γ ∧ I.β = β ∧ I.blk = blk ∧ I.lev = lev := by
  obtain ⟨hN, hW, -⟩ := hL p
  obtain ⟨a', chr', -, inj', brk', sep'⟩ := hT'
  obtain ⟨a, chr, -, inj, brk, sep⟩ := hT
  have hs' : ∀ δ, SeparatedOrderedWeights.WeightsSeparated m G (a' δ) := fun δ => sep'.elim Or.inl fun h => Or.inr (h δ)
  have hs : ∀ δ, SeparatedOrderedWeights.WeightsSeparated m G (a δ) := fun δ => sep.elim Or.inl fun h => Or.inr (h δ)
  have iv' : ∀ δ, ∀ s ∈ H, a' (δ * s) = a' δ := fun δ s h => (CharacterHodgeTateInvariance.wt_same chr' (CharacterHodgeTateInvariance.sameEmbedding_mul_of_mem₂ δ h)).symm
  have iv : ∀ δ, ∀ s ∈ H, a (δ * s) = a δ := fun δ s h => (CharacterHodgeTateInvariance.wt_same chr (CharacterHodgeTateInvariance.sameEmbedding_mul_of_mem₂ δ h)).symm
  choose b' hb' using fun x => CharacterHodgeTateInvariance.exists_crystallineChar_of_chr hC hN chr' x
  obtain ⟨H₂, l₂, o₂, P₂⟩ := shrink (ι := Fin Ks × Fin n₀)
    (fun i K => K ≤ H₁ ∧ ∃ ψ b, SemistableCompatibility.IsIntegralCrystallineCharacter K ψ b (auxiliaryDerivationDatum cls a' a i.1 i.2) ∧ ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧
      ∀ g ∈ K, ((ψ g : (Qp p)ˣ) : Qp p) ∈ OE E ∧ (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE E)
    (fun i K K' h hl ho => by
      obtain ⟨hK, ψ, b, hψ, E, hE, hv⟩ := h
      exact ⟨hl.trans hK, ψ, b, CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup hψ hl ho, E, hE, fun g hg => hv g (hl hg)⟩)
    (fun i K hK => by
      obtain ⟨K', hl, ho, ψ, b, hψ, hv⟩ := hC.wt (K ⊓ H₁) (auxiliaryDerivationDatum cls a' a i.1 i.2) (hK.inter o₁)
        (fun δ s h => dth_mul_right_of_mem (H := K ⊓ H₁) cls (fun δ s (h : s ∈ K ⊓ H₁) => hcls δ s (l₁ h.2))
          (fun δ s (h : s ∈ K ⊓ H₁) => iv' δ s (l₁ h.2)) (fun δ s (h : s ∈ K ⊓ H₁) => iv δ s (l₁ h.2)) i.1 i.2 δ h)
      exact ⟨K', hl.trans inf_le_left, ho, hl.trans inf_le_right, ψ, b, hψ, hv⟩)
    H₁ o₁
  choose ψθ bθ hθ E hE hv using fun i => (P₂ i).2
  obtain ⟨H₃, l₃, o₃, P₃⟩ := shrink (ι := Fin m)
    (fun j K => ∃ ψ e, SemistableCompatibility.IsIntegralCrystallineCharacter K ψ (γ j) e ∧ ∀ δ δ', Classicality.SameFixedFieldEmbedding K δ δ' → e δ = e δ')
    (fun j K K' h hl ho => by
      obtain ⟨ψ, e, hψ, he⟩ := h
      exact ⟨ψ, e, CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup hψ hl ho, fun δ δ' hk => he δ δ' (CharacterHodgeTateInvariance.sameEmbedding_mono₂ hl hk)⟩)
    (fun j K hK => by
      obtain ⟨K', hl, ho, ψ, e, hψ, he⟩ := hC.frb K (γ j) hK (gam_ne hC hW o₁ ch₁ j)
      exact ⟨K', hl, ho, ψ, e, hψ, he⟩)
    H₂ o₂
  choose ζ ez hζ hez using P₃
  obtain ⟨u, hu1, hgen⟩ := GenericUnitsExistence.gen_units (fun (s : Fin (Ks + 1)) x => cb b' (fun k x => bθ (k, x)) s.val x) β genβ
  choose υ hυ using fun x => hC.unr H₃ (u x) o₃ (hu1 x)
  obtain ⟨H', l', f, T, π, emb, cg⟩ := hC.nrm H₃ (Ks * n₀) c (fun i => ψθ (finProdFinEquiv.symm i))
    (fun i => bθ (finProdFinEquiv.symm i)) (fun i => auxiliaryDerivationDatum cls a' a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) o₃
    (fun i => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hθ _) l₃ o₃)
    (fun i δ s h => dth_mul_right_of_mem cls (fun δ s h => hcls δ s (l₁ (l₂ (l₃ h)))) (fun δ s h => iv' δ s (l₁ (l₂ (l₃ h))))
      (fun δ s h => iv δ s (l₁ (l₂ (l₃ h)))) _ _ δ h)
  have hl : H' ≤ H := l'.trans (l₃.trans (l₂.trans l₁))
  have ho := emb.op
  have : ∀ i, FiniteDimensional ℚ_[p] (E i) := hE
  exact ⟨{
    H' := H', le := hl, op := ho, γ := γ, β := β, blk := blk, lev := lev,
    gC := SemistableMonotone.goodC_of_le_of_isOpen gC₁ (l'.trans (l₃.trans l₂)) ho,
    gD := SemistableMonotone.goodD_of_le gD₁ (l'.trans (l₃.trans l₂)),
    chain := fun H'' h'' o'' f hf => ch₁ H'' (h''.trans (l'.trans (l₃.trans l₂))) o'' f hf,
    γeq := γeq, genβ := genβ, mB := mB, mL := mL, a' := a', a := a, chr' := chr', chr := chr, inj' := inj', inj := inj,
    brk' := brk', notBreak := brk, sep' := hs', sep := hs, b' := b', hb' := fun x => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hb' x) hl ho,
    υ := υ, u := u, hυ := fun x => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hυ x) l' ho,
    θ := fun k x => ψθ (k, x), bθ := fun k x => bθ (k, x),
    hθ := fun k x => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hθ (k, x)) (l'.trans l₃) ho,
    Eθ := ⨆ i, E i, fEθ := inferInstance,
    vθ := fun k x g hg => ⟨mem_integers_of_le (le_iSup E (k, x)) (hv (k, x) g (l₃ (l' hg))).1,
      mem_integers_of_le (le_iSup E (k, x)) (hv (k, x) g (l₃ (l' hg))).2⟩,
    ζ := ζ, ez := ez, hζ := fun j => CrystallineCharacterProducts.crystallineChar_restrict_openSubgroup (hζ j) l' ho,
    eqOfSameRestriction := fun j δ δ' hk => hez j δ δ' (CharacterHodgeTateInvariance.sameEmbedding_mono₂ l' hk),
    gen := fun s hs => hgen ⟨s, by omega⟩, f := f, T := T, π := π, emb := emb,
    cong := fun k x => by simpa using cg (finProdFinEquiv (k, x)) }, rfl, rfl, rfl, rfl⟩

end
end StepDataExistence
end SemistableCompatibility
