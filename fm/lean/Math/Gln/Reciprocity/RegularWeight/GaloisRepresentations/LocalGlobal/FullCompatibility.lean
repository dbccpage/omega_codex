import Gln.Reciprocity.RegularWeight.Statements.EndStatements.CompatibilityFromGenericity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.SphericalPlaces
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP

def ExponentsWithinHalf {l : SymmetricPowerDeduction.Loc} (φ : l.Par) : Prop := ∃ c : ℝ, ∀ a ∈ φ, |a.2 - c| < 1 / 2

theorem of_exponentsWithinHalf {l : SymmetricPowerDeduction.Loc} {φ : l.Par} (h : ExponentsWithinHalf φ) : SymmetricPowerDeduction.Loc.Unlinked φ := by
  obtain ⟨c, hc⟩ := h
  rintro a ha b hb ⟨-, k, h1, -, h2, h3⟩
  have := abs_lt.1 (hc a ha); have := abs_lt.1 (hc b hb)
  have h3 : (l.len a.1 : ℝ) + 1 ≤ k + l.len b.1 := by exact_mod_cast h3
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  linarith

theorem eq_of_unlinked_of_cuspidalSupport_eq (h10 : PhiModuleTheory.N.MonodromyRankComparison) {l : SymmetricPowerDeduction.Loc} (hL : l.Laws) (hS : PhiModuleTheory.N.SegInj l) (hd : ∀ a, 0 < l.dim (l.cu a))
    {φ ψ : l.Par} (hs : SymmetricPowerDeduction.Loc.sup φ = SymmetricPowerDeduction.Loc.sup ψ) (uφ : SymmetricPowerDeduction.Loc.Unlinked φ) (uψ : SymmetricPowerDeduction.Loc.Unlinked ψ) : φ = ψ :=
  (h10 l φ ψ hL hS hd hs uψ).2 fun k =>
    le_antisymm ((h10 l φ ψ hL hS hd hs uψ).1 k) ((h10 l ψ φ hL hS hd hs.symm uφ).1 k)

theorem segInj (x : Pt) : PhiModuleTheory.N.SegInj (locOf x) := by
  intro a b h1 h2
  have h1' : ((a.1, 0) : IrrF x) = (b.1, 0) := h1
  have e1 : a.1 = b.1 := (Prod.mk.inj h1').1
  have e2 : a.2 + 1 = b.2 + 1 := h2
  exact Prod.ext e1 (by omega)

def SupTr : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) (φ : Par x),
  IsRep (Gal x.k) r → (l : Zb) ∉ x.P → (∀ g ∈ x.W, ι (gen r g).val.trace = chP x φ g) →
  SymmetricPowerDeduction.Loc.sup (wdPar x ι (fun g => (gen r g).val)) = SymmetricPowerDeduction.Loc.sup φ

theorem dimPos {l : SymmetricPowerDeduction.Loc} (hL : l.Laws) (a : l.Irr) : 0 < l.dim (l.cu a) :=
  lt_of_lt_of_le (hL.len_pos _) (hL.len_le _)

def WeilDeligneExponentsWithinHalf : Prop := RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP => ExponentsWithinHalf (wdPar (π.pt P hP) ι (fun g => (gen r g).val))

def ExponentBoundOfReciprocity : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → St.GaloisRepresentationGeometric k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k → WeilDeligneExponentsWithinHalf

theorem lgFull_of (h10 : PhiModuleTheory.N.MonodromyRankComparison) (hL : ∀ x : Pt, (locOf x).Laws) (hT : SupTr)
    (hR : RegularReciprocity.SphericalLocalCompatibility.RegularAlgebraicParameterBound) (hS : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) (hE : WeilDeligneExponentsWithinHalf) : RegularReciprocity.LocalGlobal₂.LocalGlobalFull₂ := by
  intro l m _ ι π r P hP hm hn hra hat hl
  exact eq_of_unlinked_of_cuspidalSupport_eq h10 (hL _) (segInj _) (dimPos (hL _))
    (hT l m (π.pt P hP) ι r (π.normalizedTwistParameter P hP) hat.1.1 hl (hS l m ι π r P hP hm hn hra hat hl))
    (of_exponentsWithinHalf (hE l m ι π r P hP hm hn hra hat hl)) (of_exponentsWithinHalf (hR m π P hP hm hra))

theorem fullOf_of (h10 : PhiModuleTheory.N.MonodromyRankComparison) (hL : ∀ x : Pt, (locOf x).Laws) (hT : SupTr)
    (hR : RegularReciprocity.SphericalLocalCompatibility.RegularAlgebraicParameterBound) (hB : ExponentBoundOfReciprocity) : RegularReciprocity.LocalGlobal₂.FullOf := fun k a b c d e =>
  lgFull_of h10 hL hT hR d (hB k a b c d e)

end RegularReciprocity.FullCompatibilityAwayFromP
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP

def ResExp : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x y : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)), x.IsLocalExtension y →
  IsRep (Gal x.k) r → (l : Zb) ∉ x.P →
  ∀ a ∈ wdPar x ι (fun g => (gen r g).val), ∃ b ∈ wdPar y ι (fun g => (gen r g).val), b.2 = a.2

theorem exponentsWithinHalf_of_le (h : ResExp) {l m : ℕ} [Fact l.Prime] {x y : Pt} {ι : Ql l ≃+* ℂ} {r : Rep m (Ol l)}
    (hle : x.IsLocalExtension y) (hr : IsRep (Gal x.k) r) (hl : (l : Zb) ∉ x.P)
    (e : ExponentsWithinHalf (wdPar y ι fun g => (gen r g).val)) : ExponentsWithinHalf (wdPar x ι fun g => (gen r g).val) := by
  obtain ⟨c, hc⟩ := e
  refine ⟨c, fun a ha => ?_⟩
  obtain ⟨b, hb, e⟩ := h l m x y ι r hle hr hl a ha
  rw [← e]; exact hc b hb

def PotentialExponentsWithinHalf : Prop := RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP =>
  ∃ y : Pt, (π.pt P hP).IsLocalExtension y ∧ ExponentsWithinHalf (wdPar y ι (fun g => (gen r g).val))

def PotentialExponentBoundOfReciprocity : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → St.GaloisRepresentationGeometric k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k → PotentialExponentsWithinHalf

theorem exponentBoundOfReciprocity_of_potential (h : ResExp) (e : PotentialExponentBoundOfReciprocity) : ExponentBoundOfReciprocity := fun k a b c d f l m _ ι π r P hP hm hn hra hat hl => by
  obtain ⟨y, hy, he⟩ := e k a b c d f l m ι π r P hP hm hn hra hat hl
  exact exponentsWithinHalf_of_le h hy hat.1.1 hl he

theorem piece (h10 : PhiModuleTheory.N.MonodromyRankComparison) (hL : ∀ x : Pt, (locOf x).Laws) (hT : SupTr) (hR : RegularReciprocity.SphericalLocalCompatibility.RegularAlgebraicParameterBound)
    (hS : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) (P : Ideal Zb)
    (hP : P.IsMaximal) (hm : 0 < m) (hn : Nice π.k) (hra : π.π.IsRegularAlgebraic) (hat : AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π l ι r) (hl : (l : Zb) ∉ P)
    (hu : SymmetricPowerDeduction.Loc.Unlinked (wdPar (π.pt P hP) ι (fun g => (gen r g).val))) :
    wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP ∧
      ExponentsWithinHalf (wdPar (π.pt P hP) ι (fun g => (gen r g).val)) := by
  have e := eq_of_unlinked_of_cuspidalSupport_eq h10 (hL _) (segInj _) (dimPos (hL _))
    (hT l m (π.pt P hP) ι r (π.normalizedTwistParameter P hP) hat.1.1 hl (hS l m ι π r P hP hm hn hra hat hl)) hu
    (of_exponentsWithinHalf (hR m π P hP hm hra))
  exact ⟨e, e ▸ hR m π P hP hm hra⟩

def GenericImpliesUnlinked : Prop := ∀ (l m : ℕ) [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)), IsRep (Gal x.k) r →
  (l : Zb) ∉ x.P → PhiModuleTheory.N.HasNoCyclotomicTwistIntertwiner x (fun g => (gen r g).val) → SymmetricPowerDeduction.Loc.Unlinked (wdPar x ι (fun g => (gen r g).val))

def SplitK : Prop := RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP =>
  ∃ y : Pt, (π.pt P hP).IsLocalExtension y ∧ ∃ c : ℝ,
    ∀ a ∈ wdPar y ι (fun g => (gen r g).val), ∃ (m' : ℕ) (π' : AutomorphicRepresentationsGL.FC m') (σ : Rep m' (Ol l)),
      0 < m' ∧ Nice π'.k ∧ π'.π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π' l ι σ ∧
      PhiModuleTheory.N.HasNoCyclotomicTwistIntertwiner (π'.pt P hP) (fun g => (gen σ g).val) ∧
      (∀ b ∈ π'.normalizedTwistParameter P hP, |b.2 - c| < 1 / 2) ∧
      ∃ b ∈ wdPar (π'.pt P hP) ι (fun g => (gen σ g).val), b.2 = a.2

theorem potentialExponentsWithinHalf_of_splitK (h10 : PhiModuleTheory.N.MonodromyRankComparison) (hL : ∀ x : Pt, (locOf x).Laws) (hT : SupTr) (hR : RegularReciprocity.SphericalLocalCompatibility.RegularAlgebraicParameterBound)
    (hS : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) (hU : GenericImpliesUnlinked) (hs : SplitK) : PotentialExponentsWithinHalf := by
  intro l m _ ι π r P hP hm hn hra hat hl
  obtain ⟨y, hle, c, hc⟩ := hs l m ι π r P hP hm hn hra hat hl
  refine ⟨y, hle, c, fun a ha => ?_⟩
  obtain ⟨m', π', σ, hm', hK', hτ, hσ, g1, hcτ, b, hb, e⟩ := hc a ha
  have hp := piece h10 hL hT hR hS ι π' σ P hP hm' hK' hτ hσ hl (hU l m' (π'.pt P hP) ι σ hσ.1.1 hl g1)
  rw [← e]
  rw [hp.1] at hb
  exact hcτ b hb

def GlobalSplittingOfReciprocity : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → St.GaloisRepresentationGeometric k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k → SplitK

theorem fullOf_of_split (h10 : PhiModuleTheory.N.MonodromyRankComparison) (hL : ∀ x : Pt, (locOf x).Laws) (hT : SupTr) (hR : RegularReciprocity.SphericalLocalCompatibility.RegularAlgebraicParameterBound)
    (hU : GenericImpliesUnlinked) (hX : ResExp) (hs : GlobalSplittingOfReciprocity) : RegularReciprocity.LocalGlobal₂.FullOf :=
  fullOf_of h10 hL hT hR (exponentBoundOfReciprocity_of_potential hX fun k a b c d e => potentialExponentsWithinHalf_of_splitK h10 hL hT hR d hU (hs k a b c d e))

end RegularReciprocity.FullCompatibilityAwayFromP
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP

def SumExp : Prop := ∀ (l n : ℕ) [Fact l.Prime] (y : Pt) (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) (t : ℕ) (d : Fin t → ℕ)
  (σ : ∀ i, Rep (d i) (Ol l)), IsRep (Gal y.k) ρ → (∀ i, IsRep (Gal y.k) (σ i)) → (l : Zb) ∉ y.P →
  RegularReciprocity.IsSum (Gal y.k) (gen ρ) (fun i => gen (σ i)) →
  ∀ a ∈ wdPar y ι (fun g => (gen ρ g).val), ∃ i, ∃ b ∈ wdPar y ι (fun g => (gen (σ i) g).val), b.2 = a.2

def RkOne : Prop := ∀ (l n : ℕ) [Fact l.Prime] (y : Pt) (σ : Rep n (Ol l)), n = 1 → IsRep (Gal y.k) σ → (l : Zb) ∉ y.P →
  PhiModuleTheory.N.HasNoCyclotomicTwistIntertwiner y (fun g => (gen σ g).val)

def AutomorphicCliffordDecomposition (k : RegularReciprocity.St.Kind) : Prop := RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP =>
  ∃ y : Pt, (π.pt P hP).IsLocalExtension y ∧ ∃ (c : ℝ) (t : ℕ) (d : Fin t → ℕ) (σ : ∀ i, Rep (d i) (Ol l)) (π' : ∀ i, AutomorphicRepresentationsGL.FC (d i)),
    RegularReciprocity.IsSum (Gal y.k) (gen r) (fun i => gen (σ i)) ∧ ∀ i, (π' i).pt P hP = y ∧ 0 < d i ∧ Nice (π' i).k ∧
      (π' i).π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (π' i) l ι (σ i) ∧ (∀ b ∈ (π' i).normalizedTwistParameter P hP, |b.2 - c| < 1 / 2) ∧
      (d i = 1 ∨ ∃ (μ : HTw l), IsCMNumberField₂ y.k ∧ (∀ z : Qb, z ^ (2 * l) = 1 → z ∈ y.k) ∧ 2 ≤ d i ∧
        RegularReciprocity.St.RegGeom k y.k μ (gen (σ i)) ∧ RegularReciprocity.St.IrrInf y.k (gen (σ i)) ∧ RegularReciprocity.St.IsPureWeight ι μ)

theorem isRep_mono {l m : ℕ} [Fact l.Prime] {H H' : Subgroup G} {r : Rep m (Ol l)} (h : IsRep H r) (le : H' ≤ H) :
    IsRep H' r := ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono le⟩

theorem splitK_of (k : RegularReciprocity.St.Kind) (hG : RegularReciprocity.LocalGlobal₂.GnC k) (hS : SumExp) (h1 : RkOne) (hD : AutomorphicCliffordDecomposition k) : SplitK := by
  intro l m _ ι π r P hP hm hn hra hat hl
  obtain ⟨y, hle, c, t, d, σ, π', hsum, hi⟩ := hD l m ι π r P hP hm hn hra hat hl
  have hyl : (l : Zb) ∉ y.P := hle.2 ▸ hl
  have hk : ∀ i, (π' i).k = y.k := fun i => congrArg Pt.k (hi i).1
  refine ⟨y, hle, c, fun a ha => ?_⟩
  obtain ⟨i, b, hb, e⟩ := hS l m y ι r t d σ (isRep_mono hat.1.1 (Gal_anti hle.1))
    (fun i => hk i ▸ (hi i).2.2.2.2.1.1.1) hyl hsum a ha
  obtain ⟨hpt, hd, hn', hra', hat', hc, hg⟩ := hi i
  refine ⟨d i, π' i, σ i, hd, hn', hra', hat', ?_, hc, ?_⟩
  · rw [hpt]
    rcases hg with e1 | ⟨μ, hC, hmu, h2, hreg, hirr, hpure⟩
    · exact h1 l (d i) y (σ i) e1 (hk i ▸ hat'.1.1) hyl
    · exact hG l (d i) y.k ι μ (gen (σ i)) y hC hmu h2 hreg hirr hpure rfl hyl
  · rw [hpt]; exact ⟨b, hb, e⟩

def CoreD : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → St.GaloisRepresentationGeometric k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k → AutomorphicCliffordDecomposition k

theorem coreS_of (hS : SumExp) (h1 : RkOne) (hD : CoreD) : GlobalSplittingOfReciprocity := fun k a b c d e =>
  splitK_of k e hS h1 (hD k a b c d e)

end RegularReciprocity.FullCompatibilityAwayFromP
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP

def IsPureOfWeight₂ {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (w : ℤ) (μ : HTw l) : Prop :=
  ∀ j j' : Qb →+* Ql l, (∀ x, ι (j' x) = star (ι (j x))) → μ j' = (μ j).map (w - ·)

def AttachedRegularGeometricPure (k : RegularReciprocity.St.Kind) : Prop := RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP =>
  ∃ μ : HTw l, RegularReciprocity.St.RegGeom k π.k μ (gen r) ∧ RegularReciprocity.St.IsPureWeight ι μ

def CliffordDecompositionOverCM (k : RegularReciprocity.St.Kind) : Prop := RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP =>
  ∀ μ : HTw l, RegularReciprocity.St.RegGeom k π.k μ (gen r) → RegularReciprocity.St.IsPureWeight ι μ →
  ∃ y : Pt, (π.pt P hP).IsLocalExtension y ∧ Nice y.k ∧ IsCMNumberField₂ y.k ∧ (∀ z : Qb, z ^ (2 * l) = 1 → z ∈ y.k) ∧
    ∃ (w : ℤ) (t : ℕ) (d : Fin t → ℕ) (σ : ∀ i, Rep (d i) (Ol l)) (μ' : Fin t → HTw l),
      RegularReciprocity.IsSum (Gal y.k) (gen r) (fun i => gen (σ i)) ∧ ∀ i, 0 < d i ∧ IsRep (Gal y.k) (σ i) ∧
        AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal y.k) (gen (σ i)) ∧ RegularReciprocity.St.RegGeom k y.k (μ' i) (gen (σ i)) ∧
        RegularReciprocity.St.IrrInf y.k (gen (σ i)) ∧ IsPureOfWeight₂ ι w (μ' i)

def PiecesAutomorphic (k : RegularReciprocity.St.Kind) : Prop := ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (y : Pt) (P : Ideal Zb) (hP : P.IsMaximal)
  (σ : Rep n (Ol l)) (μ : HTw l), y.P = P → 0 < n → Nice y.k → IsCMNumberField₂ y.k → IsRep (Gal y.k) σ →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal y.k) (gen σ) → RegularReciprocity.St.RegGeom k y.k μ (gen σ) → RegularReciprocity.St.IrrInf y.k (gen σ) → RegularReciprocity.St.IsPureWeight ι μ →
  ∃ π' : AutomorphicRepresentationsGL.FC n, π'.pt P hP = y ∧ π'.π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π' l ι σ

def CentreA (k : RegularReciprocity.St.Kind) : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (y : Pt) (P : Ideal Zb)
  (hP : P.IsMaximal) (w : ℤ) (t : ℕ) (d : Fin t → ℕ) (σ : ∀ i, Rep (d i) (Ol l)) (μ' : Fin t → HTw l)
  (π' : ∀ i, AutomorphicRepresentationsGL.FC (d i)), (l : Zb) ∉ P → (∀ i, 0 < d i ∧ (π' i).pt P hP = y ∧ (π' i).π.IsRegularAlgebraic ∧
    AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (π' i) l ι (σ i) ∧ RegularReciprocity.St.RegGeom k y.k (μ' i) (gen (σ i)) ∧ IsPureOfWeight₂ ι w (μ' i)) →
  ∃ c : ℝ, ∀ i, ∀ b ∈ (π' i).normalizedTwistParameter P hP, |b.2 - c| < 1 / 2

theorem automorphicCliffordDecomposition_of_pieces (k : RegularReciprocity.St.Kind) (hG : AttachedRegularGeometricPure k) (hD : CliffordDecompositionOverCM k) (hA : PiecesAutomorphic k) (hC : CentreA k) : AutomorphicCliffordDecomposition k := by
  intro l m _ ι π r P hP hm hn hra hat hl
  obtain ⟨μ, hreg, hpure⟩ := hG l m ι π r P hP hm hn hra hat hl
  obtain ⟨y, hle, hN, hNC, hmu, w, t, d, σ, μ', hsum, hi⟩ := hD l m ι π r P hP hm hn hra hat hl μ hreg hpure
  have hyP : y.P = P := hle.2.symm
  have hA' : ∀ i, ∃ π'' : AutomorphicRepresentationsGL.FC (d i), π''.pt P hP = y ∧ π''.π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π'' l ι (σ i) := fun i =>
    hA l (d i) ι y P hP (σ i) (μ' i) hyP (hi i).1 hN hNC (hi i).2.1 (hi i).2.2.1 (hi i).2.2.2.1 (hi i).2.2.2.2.1
      ⟨w, (hi i).2.2.2.2.2⟩
  choose π' hπ' using hA'
  obtain ⟨c, hc⟩ := hC l ι y P hP w t d σ μ' π' hl fun i =>
    ⟨(hi i).1, (hπ' i).1, (hπ' i).2.1, (hπ' i).2.2, (hi i).2.2.2.1, (hi i).2.2.2.2.2⟩
  refine ⟨y, hle, c, t, d, σ, π', hsum, fun i => ⟨(hπ' i).1, (hi i).1, ?_, (hπ' i).2.1, (hπ' i).2.2, hc i, ?_⟩⟩
  · rw [show (π' i).k = y.k from congrArg Pt.k (hπ' i).1]; exact hN
  · by_cases h1 : d i = 1
    · exact Or.inl h1
    · exact Or.inr ⟨μ' i, hNC, hmu, by have := (hi i).1; omega, (hi i).2.2.2.1, (hi i).2.2.2.2.1, ⟨w, (hi i).2.2.2.2.2⟩⟩

def GlobalCompatibilityInputs : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → St.GaloisRepresentationGeometric k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k →
  AttachedRegularGeometricPure k ∧ CliffordDecompositionOverCM k ∧ PiecesAutomorphic k ∧ CentreA k

theorem decomposition_of_globalCompatibilityInputs (h : GlobalCompatibilityInputs) : CoreD := fun k a b c d e =>
  have hh := h k a b c d e
  automorphicCliffordDecomposition_of_pieces k hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

end RegularReciprocity.FullCompatibilityAwayFromP
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP

def IsRegularGeometricOfKind (k : RegularReciprocity.St.Kind) {l m : ℕ} [Fact l.Prime] (π : AutomorphicRepresentationsGL.FC m) (r : Rep m (Ol l)) : Prop :=
  ∃ μ : HTw l, RegularReciprocity.St.RegGeom k π.k μ (gen r)

def AttachedWeightsPure (k : RegularReciprocity.St.Kind) : Prop := RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP =>
  ∀ μ : HTw l, RegularReciprocity.St.RegGeom k π.k μ (gen r) → RegularReciprocity.St.IsPureWeight ι μ

def RegularGeometricDecomposition (k : RegularReciprocity.St.Kind) : Prop := RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP => IsRegularGeometricOfKind k π r →
  ∃ y : Pt, (π.pt P hP).IsLocalExtension y ∧ ∃ (c : ℝ) (t : ℕ) (d : Fin t → ℕ) (σ : ∀ i, Rep (d i) (Ol l)) (π' : ∀ i, AutomorphicRepresentationsGL.FC (d i)),
    RegularReciprocity.IsSum (Gal y.k) (gen r) (fun i => gen (σ i)) ∧ ∀ i, (π' i).pt P hP = y ∧ 0 < d i ∧ Nice (π' i).k ∧
      (π' i).π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple (π' i) l ι (σ i) ∧ (∀ b ∈ (π' i).normalizedTwistParameter P hP, |b.2 - c| < 1 / 2) ∧
      (d i = 1 ∨ ∃ (μ : HTw l), IsCMNumberField₂ y.k ∧ (∀ z : Qb, z ^ (2 * l) = 1 → z ∈ y.k) ∧ 2 ≤ d i ∧
        RegularReciprocity.St.RegGeom k y.k μ (gen (σ i)) ∧ RegularReciprocity.St.IrrInf y.k (gen (σ i)) ∧ RegularReciprocity.St.IsPureWeight ι μ)

theorem regularGeometricDecomposition_of (k : RegularReciprocity.St.Kind) (hG : AttachedWeightsPure k) (hD : CliffordDecompositionOverCM k) (hA : PiecesAutomorphic k) (hC : CentreA k) : RegularGeometricDecomposition k := by
  intro l m _ ι π r P hP hm hn hra hat hl ⟨μ, hreg⟩
  have hpure := hG l m ι π r P hP hm hn hra hat hl μ hreg
  obtain ⟨y, hle, hN, hNC, hmu, w, t, d, σ, μ', hsum, hi⟩ := hD l m ι π r P hP hm hn hra hat hl μ hreg hpure
  have hyP : y.P = P := hle.2.symm
  have hA' : ∀ i, ∃ π'' : AutomorphicRepresentationsGL.FC (d i), π''.pt P hP = y ∧ π''.π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π'' l ι (σ i) := fun i =>
    hA l (d i) ι y P hP (σ i) (μ' i) hyP (hi i).1 hN hNC (hi i).2.1 (hi i).2.2.1 (hi i).2.2.2.1 (hi i).2.2.2.2.1
      ⟨w, (hi i).2.2.2.2.2⟩
  choose π' hπ' using hA'
  obtain ⟨c, hc⟩ := hC l ι y P hP w t d σ μ' π' hl fun i =>
    ⟨(hi i).1, (hπ' i).1, (hπ' i).2.1, (hπ' i).2.2, (hi i).2.2.2.1, (hi i).2.2.2.2.2⟩
  refine ⟨y, hle, c, t, d, σ, π', hsum, fun i => ⟨(hπ' i).1, (hi i).1, ?_, (hπ' i).2.1, (hπ' i).2.2, hc i, ?_⟩⟩
  · rw [show (π' i).k = y.k from congrArg Pt.k (hπ' i).1]; exact hN
  · by_cases h1 : d i = 1
    · exact Or.inl h1
    · exact Or.inr ⟨μ' i, hNC, hmu, by have := (hi i).1; omega, (hi i).2.2.2.1, (hi i).2.2.2.2.1, ⟨w, (hi i).2.2.2.2.2⟩⟩

theorem fullCompatibilityRegularGeometric_of (k : RegularReciprocity.St.Kind) (h10 : PhiModuleTheory.N.MonodromyRankComparison) (hL : ∀ x : Pt, (locOf x).Laws) (hT : SupTr)
    (hR : RegularReciprocity.SphericalLocalCompatibility.RegularAlgebraicParameterBound) (hS : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) (hU : GenericImpliesUnlinked) (hX : ResExp) (hG : RegularReciprocity.LocalGlobal₂.GnC k) (hS1 : SumExp)
    (h1 : RkOne) (hD : RegularGeometricDecomposition k) : RegularReciprocity.LocalGlobal₂.FullCompatibilityRegularGeometric k := by
  intro l m _ ι π r P hP hm hn hra hat hl hrg
  obtain ⟨y, hle, c, t, d, σ, π', hsum, hi⟩ := hD l m ι π r P hP hm hn hra hat hl hrg
  have hyl : (l : Zb) ∉ y.P := hle.2 ▸ hl
  have hk : ∀ i, (π' i).k = y.k := fun i => congrArg Pt.k (hi i).1
  have hE : ExponentsWithinHalf (wdPar y ι fun g => (gen r g).val) := by
    refine ⟨c, fun a ha => ?_⟩
    obtain ⟨i, b, hb, e⟩ := hS1 l m y ι r t d σ (isRep_mono hat.1.1 (Gal_anti hle.1))
      (fun i => hk i ▸ (hi i).2.2.2.2.1.1.1) hyl hsum a ha
    obtain ⟨hpt, hd, hn', hra', hat', hc, hg⟩ := hi i
    have g1 : PhiModuleTheory.N.HasNoCyclotomicTwistIntertwiner ((π' i).pt P hP) (fun g => (gen (σ i) g).val) := by
      rw [hpt]
      rcases hg with e1 | ⟨μ, hC, hmu, h2, hreg, hirr, hpure⟩
      · exact h1 l (d i) y (σ i) e1 (hk i ▸ hat'.1.1) hyl
      · exact hG l (d i) y.k ι μ (gen (σ i)) y hC hmu h2 hreg hirr hpure rfl hyl
    have hp := piece h10 hL hT hR hS ι (π' i) (σ i) P hP hd hn' hra' hat' hl
      (hU l (d i) ((π' i).pt P hP) ι (σ i) hat'.1.1 hl g1)
    have hb' : ∃ b' ∈ (π' i).normalizedTwistParameter P hP, b'.2 = b.2 := by
      rw [← hp.1, hpt]; exact ⟨b, hb, rfl⟩
    obtain ⟨b', hb', e'⟩ := hb'
    rw [← e, ← e']; exact hc b' hb'
  exact eq_of_unlinked_of_cuspidalSupport_eq h10 (hL _) (segInj _) (dimPos (hL _))
    (hT l m (π.pt P hP) ι r (π.normalizedTwistParameter P hP) hat.1.1 hl (hS l m ι π r P hP hm hn hra hat hl))
    (of_exponentsWithinHalf (exponentsWithinHalf_of_le hX hle hat.1.1 hl hE)) (of_exponentsWithinHalf (hR m π P hP hm hra))

def FullCompatibilityGlobalInputs : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k →
  AttachedWeightsPure k ∧ CliffordDecompositionOverCM k ∧ PiecesAutomorphic k ∧ CentreA k

theorem fullOfK_of (h10 : PhiModuleTheory.N.MonodromyRankComparison) (hL : ∀ x : Pt, (locOf x).Laws) (hT : SupTr) (hR : RegularReciprocity.SphericalLocalCompatibility.RegularAlgebraicParameterBound)
    (hU : GenericImpliesUnlinked) (hX : ResExp) (hS1 : SumExp) (h1 : RkOne) (h : FullCompatibilityGlobalInputs) : RegularReciprocity.LocalGlobal₂.FullOfK := fun k a b c d =>
  have hh := h k a b c d
  fullCompatibilityRegularGeometric_of k h10 hL hT hR c hU hX d hS1 h1 (regularGeometricDecomposition_of k hh.1 hh.2.1 hh.2.2.1 hh.2.2.2)

def AttachedSemisimpleRegularGeometric : Prop := ∀ k, St.GaloisRepExistsAlmostEverywhere → St.GaloisRepresentationGeometric k → RegularReciprocity.LocalGlobal₂.AllG fun l m _ ι π r P hP => IsRegularGeometricOfKind k π r

theorem fullUp_of (h : AttachedSemisimpleRegularGeometric) : RegularReciprocity.LocalGlobal₂.FullUp := fun k a b f l m _ ι π r P hP hm hn hra hat hl =>
  f l m ι π r P hP hm hn hra hat hl (h k a b l m ι π r P hP hm hn hra hat hl)

theorem fullOf_of_K (h1 : RegularReciprocity.LocalGlobal₂.FullOfK) (h2 : RegularReciprocity.LocalGlobal₂.FullUp) : RegularReciprocity.LocalGlobal₂.FullOf := fun k a b c d e =>
  h2 k a c (h1 k a b d e)

end RegularReciprocity.FullCompatibilityAwayFromP
end
end
