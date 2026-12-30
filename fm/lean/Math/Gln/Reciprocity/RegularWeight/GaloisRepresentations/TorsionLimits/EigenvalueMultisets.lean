import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.ResiduesSeparateBlocks
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.TraceFormNondegenerate
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
section

open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EigenvalueMultisetRestriction

theorem gal_anti {A B : Fld} (h : B ≤ A) : Gal A ≤ Gal B := by
  intro σ hσ
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  exact fun x hx => hσ x (h hx)

theorem eig_card {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    (eig A).card = m := by
  rw [eig, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem eig_prod {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    (eig A).prod = A.det := (Matrix.det_eq_prod_roots_charpoly A).symm

def scaled {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (t : K) : Multiset K :=
  (eig A).map (· * t)

theorem scaled_card {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (t : K) :
    (scaled A t).card = m := by
  rw [scaled, Multiset.card_map, eig_card]

theorem scaled_prod {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (t : K) :
    (scaled A t).prod = A.det * t ^ m := by
  rw [scaled, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, eig_prod, eig_card]

theorem scaled_ne_zero {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (A : GL (Fin m) K) (t : Kˣ) :
    (0 : K) ∉ scaled A.val t := by
  intro h
  have h1 := Multiset.prod_eq_zero h
  rw [scaled_prod] at h1
  exact mul_ne_zero (Matrix.isUnits_det_units A).ne_zero (pow_ne_zero _ t.ne_zero) h1

theorem scaled_scaled {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (t s : K) :
    scaled A (t * s) = (scaled A t).map (· * s) := by
  rw [scaled, scaled, Multiset.map_map]
  congr 1
  funext y
  simp [mul_assoc]

def resHom {M : Type} [Group M] (H : Subgroup G) (r : G → M) (hr : IsHom H r) : H →* M :=
  MonoidHom.mk' (fun g => r g) (fun a b => hr a a.2 b b.2)

theorem hom_frob {M : Type} [Group M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) {g x h : G}
    (hg : g ∈ H) (hx : x ∈ H) (hh : h ∈ H) (h1 : r h = 1) (e : ℕ) :
    r (g * x ^ e * h)⁻¹ = (r x)⁻¹ ^ e * r g⁻¹ := by
  have key : (g * x ^ e * h)⁻¹ = (((⟨g, hg⟩ : H) * ⟨x, hx⟩ ^ e * ⟨h, hh⟩)⁻¹ : H) := by simp
  have hf : ∀ y : H, r y = resHom H r hr y := fun _ => rfl
  have hh' : resHom H r hr ⟨h, hh⟩ = 1 := h1
  have hg' : r g⁻¹ = resHom H r hr (⟨g, hg⟩ : H)⁻¹ := by rw [← hf]; rfl
  rw [key, hf, hg', map_inv, map_mul, map_mul, map_pow, hh', mul_one, mul_inv_rev, inv_pow, map_inv]
  rfl

theorem hom_mul_inv {M : Type} [Group M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : r (a * b)⁻¹ = r b⁻¹ * r a⁻¹ := by
  rw [mul_inv_rev]
  exact hr _ (H.inv_mem hb) _ (H.inv_mem ha)

end EigenvalueMultisetRestriction
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open AdelicSymplecticBasics (Pl)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralValueRayProducts

variable {K : Type} [Field K] {L : Fld} [NumberField L] {T : Finset (Pl L)} {e : Pl L → ℕ} {N : Fld}
  {c : Pl L → K} {q : Pl L}

def RayClassMultiplicativeHypotheses (T : Finset (Pl L)) (e : Pl L → ℕ) (c : Pl L → K) (q : Pl L) : Prop :=
  (∀ (d : Pl L →₀ ℤ) (γ : Lˣ), (∀ w ∈ d.support, w ∉ T ∧ w ≠ q) → IsPrincipalWithDivisor T e 1 d γ → (d.prod fun w n => c w ^ n) = 1) ∧
    ∀ w, w ∉ T → w ≠ q → c w ≠ 0

def cMod (T : Finset (Pl L)) (c : Pl L → K) (q : Pl L) (w : Pl L) : K := if w ∉ T ∧ w ≠ q then c w else 1

theorem cMod_ne (hc : RayClassMultiplicativeHypotheses T e c q) (w : Pl L) : cMod T c q w ≠ 0 := by
  unfold cMod
  split_ifs with h
  · exact hc.2 w h.1 h.2
  · exact one_ne_zero

theorem ray_prod (hR : IsRay T e N) (hc : RayClassMultiplicativeHypotheses T e c q) (k : ℕ) (w : Fin k → Pl L) (φ : Fin k → G) (n : Fin k → ℤ)
    (hw : ∀ i, w i ∉ T ∧ w i ≠ q ∧ FrAt (w i) (φ i)) (hp : (List.ofFn fun i => φ i ^ n i).prod ∈ Gal N) :
    ∏ i, c (w i) ^ n i = 1 := by
  obtain ⟨g, -, hg1, hray⟩ := hR.2.2.2.2 1
  have hg : g = 1 := hg1 (fun v _ => rfl)
  obtain ⟨γ, hγ⟩ := hray k w φ n (fun i => ⟨(hw i).1, (hw i).2.2⟩) (by rw [hg, inv_one, one_mul]; exact hp)
  have hsupp : ∀ u ∈ (∑ i, Finsupp.single (w i) (n i)).support, u ∉ T ∧ u ≠ q := by
    intro u hu
    have h1 := Finsupp.support_finsetSum hu
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := Finsupp.support_single_subset hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact ⟨(hw i).1, (hw i).2.1⟩
  have h1 := hc.1 _ γ hsupp hγ
  rw [Finsupp.prod_congr (g2 := fun u n => cMod T c q u ^ n) (fun u hu => by
    rw [cMod, if_pos (hsupp u hu)])] at h1
  rw [← Finsupp.prod_finsetSum_index (fun a => zpow_zero _)
    (fun a b1 b2 => zpow_add₀ (cMod_ne hc a) b1 b2)] at h1
  rw [← h1]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Finsupp.prod_single_index (zpow_zero _), cMod, if_pos ⟨(hw i).1, (hw i).2.1⟩]

theorem ray_two (hR : IsRay T e N) (hc : RayClassMultiplicativeHypotheses T e c q) {w₁ w₂ : Pl L} {φ₁ φ₂ : G}
    (h₁ : w₁ ∉ T ∧ w₁ ≠ q ∧ FrAt w₁ φ₁) (h₂ : w₂ ∉ T ∧ w₂ ≠ q ∧ FrAt w₂ φ₂) (hp : φ₁⁻¹ * φ₂ ∈ Gal N) :
    c w₁ = c w₂ := by
  have h := ray_prod hR hc 2 ![w₁, w₂] ![φ₁, φ₂] ![-1, 1] (fun i => by fin_cases i <;> assumption)
    (by simpa using hp)
  simp only [Fin.prod_univ_two] at h
  simp at h
  have h0 := hc.2 w₁ h₁.1 h₁.2.1
  field_simp at h
  exact h.symm

theorem ray_three (hR : IsRay T e N) (hc : RayClassMultiplicativeHypotheses T e c q) {w₁ w₂ w₃ : Pl L} {φ₁ φ₂ φ₃ : G}
    (h₁ : w₁ ∉ T ∧ w₁ ≠ q ∧ FrAt w₁ φ₁) (h₂ : w₂ ∉ T ∧ w₂ ≠ q ∧ FrAt w₂ φ₂)
    (h₃ : w₃ ∉ T ∧ w₃ ≠ q ∧ FrAt w₃ φ₃) (hp : φ₁ * φ₂ * φ₃⁻¹ ∈ Gal N) :
    c w₁ * c w₂ = c w₃ := by
  have h := ray_prod hR hc 3 ![w₁, w₂, w₃] ![φ₁, φ₂, φ₃] ![1, 1, -1] (fun i => by fin_cases i <;> assumption)
    (by simpa [mul_assoc] using hp)
  simp only [Fin.prod_univ_three] at h
  simp at h
  have h0 := hc.2 w₃ h₃.1 h₃.2.1
  field_simp at h
  exact h

end CentralValueRayProducts
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ResidualCentralCharacterKey

theorem key_out {K : Type} [Field K] [IsAlgClosed K] {L : Fld} [NumberField L] [IsCMField L] {m l₂ : ℕ} {T Z : Finset (Pl L)}
    {e : Pl L → ℕ} {N L₁ : Fld} {ρ ρ' : G → GL (Fin m) K} {θ θ' : G → Kˣ} {c : Pl L → K} {x : G} {q : Pl L}
    (hR : IsRay T e N) (hc : CentralValueRayProducts.RayClassMultiplicativeHypotheses T e c q) (hl : l₂.Prime) (hch : (2 * m).choose m ≤ l₂) (hml : m < l₂)
    (hρ : IsHom (Gal L) ρ) (hρ' : IsHom (Gal L) ρ') (hθ : IsHom (Gal L) θ) (hθ' : IsHom (Gal L) θ')
    (sρ : LocalLiftingRing.Sm (Gal L) ρ) (sρ' : LocalLiftingRing.Sm (Gal L) ρ') (sθ : LocalLiftingRing.Sm (Gal L) θ) (sθ' : LocalLiftingRing.Sm (Gal L) θ')
    (hL₁ : FiniteDimensional ℚ L₁) (hxL : x ∈ Gal L) (hxN : x ∈ Gal N) (hx1 : x ∈ Gal L₁)
    (hρx : ρ x = 1) (hρ'x : ρ' x = 1) (hθx : θ x = 1) (hθ'x : IsPrimitiveRoot (θ' x : K) l₂)
    (hEig : ∀ w φ, w ∉ Z → cP w ≠ w → FrAt w φ → φ ∉ Gal L₁ → ∃ a : Multiset K, a.card = m ∧ a.prod = c w ∧
      a ≤ (eig (ρ φ⁻¹).val).map (· * (θ φ⁻¹ : K)) + (eig (ρ' φ⁻¹).val).map (· * (θ' φ⁻¹ : K)))
    (hDen : ∀ g ∈ Gal L, ∀ M : Fld, FiniteDimensional ℚ M → ∃ w φ, w ∉ Z ∧ w ∉ T ∧ w ≠ q ∧ cP w ≠ w ∧ FrAt w φ ∧
      g⁻¹ * φ ∈ Gal M)
    {g : G} (hg : g ∈ Gal L) (hg1 : g ∉ Gal L₁) {w' : Pl L} {φ' : G} (hw' : w' ∉ T ∧ w' ≠ q ∧ FrAt w' φ')
    (hgφ : g⁻¹ * φ' ∈ Gal N) :
    c w' = (ρ g⁻¹).val.det * (θ g⁻¹ : K) ^ m := by
  obtain ⟨Mr, hMr, hr⟩ := sρ
  obtain ⟨Mr', hMr', hr'⟩ := sρ'
  obtain ⟨Mt, hMt, ht⟩ := sθ
  obtain ⟨Mt', hMt', ht'⟩ := sθ'
  have := hR.1
  let M : Fld := N ⊔ L₁ ⊔ Mr ⊔ Mr' ⊔ Mt ⊔ Mt'
  have hMf : FiniteDimensional ℚ M := inferInstance
  have gN : Gal M ≤ Gal N := EigenvalueMultisetRestriction.gal_anti
    (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_left))))
  have gL₁ : Gal M ≤ Gal L₁ := EigenvalueMultisetRestriction.gal_anti
    (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))))
  have gMr : Gal M ≤ Gal Mr := EigenvalueMultisetRestriction.gal_anti (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right)))
  have gMr' : Gal M ≤ Gal Mr' := EigenvalueMultisetRestriction.gal_anti (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
  have gMt : Gal M ≤ Gal Mt := EigenvalueMultisetRestriction.gal_anti (le_sup_of_le_left le_sup_right)
  have gMt' : Gal M ≤ Gal Mt' := EigenvalueMultisetRestriction.gal_anti le_sup_right
  have hζ : IsPrimitiveRoot ((θ' x : K)⁻¹) l₂ := hθ'x.inv
  have hxe : ∀ n : ℕ, x ^ n ∈ Gal L := fun n => (Gal L).pow_mem hxL n
  have hP := pigeonholeProduct_holds K m l₂ (EigenvalueMultisetRestriction.scaled (ρ g⁻¹).val (θ g⁻¹)) (EigenvalueMultisetRestriction.scaled (ρ' g⁻¹).val (θ' g⁻¹))
    ((θ' x : K)⁻¹) (c w') hl hch hml hζ (EigenvalueMultisetRestriction.scaled_card _ _) (EigenvalueMultisetRestriction.scaled_card _ _)
    (EigenvalueMultisetRestriction.scaled_ne_zero _ _) (EigenvalueMultisetRestriction.scaled_ne_zero _ _) ?_
  · rw [hP, EigenvalueMultisetRestriction.scaled_prod]
  intro n
  obtain ⟨w, φ, hZ, hT, hq, hcP, hF, hM⟩ := hDen (g * x ^ n) ((Gal L).mul_mem hg (hxe n)) M hMf
  have hφL : φ ∈ Gal L := by obtain ⟨P, -, hP⟩ := hF; exact hP.1
  obtain ⟨h, hhM, hφ⟩ : ∃ h ∈ Gal M, φ = g * x ^ n * h := ⟨_, hM, by group⟩
  subst hφ
  have hhL : h ∈ Gal L := by
    have : h = (g * x ^ n)⁻¹ * (g * x ^ n * h) := by group
    rw [this]
    exact (Gal L).mul_mem ((Gal L).inv_mem ((Gal L).mul_mem hg (hxe n))) hφL
  have hφ1 : g * x ^ n * h ∉ Gal L₁ := by
    intro h1
    apply hg1
    have : g = g * x ^ n * h * h⁻¹ * (x ^ n)⁻¹ := by group
    rw [this]
    exact (Gal L₁).mul_mem ((Gal L₁).mul_mem h1 ((Gal L₁).inv_mem (gL₁ hhM)))
      ((Gal L₁).inv_mem ((Gal L₁).pow_mem hx1 n))
  have hcw : c w' = c w := CentralValueRayProducts.ray_two hR hc hw' ⟨hT, hq, hF⟩ (by
    have : φ'⁻¹ * (g * x ^ n * h) = (g⁻¹ * φ')⁻¹ * (x ^ n * h) := by group
    rw [this]
    exact (Gal N).mul_mem ((Gal N).inv_mem hgφ) ((Gal N).mul_mem ((Gal N).pow_mem hxN n) (gN hhM)))
  obtain ⟨a, ha, hap, hale⟩ := hEig w _ hZ hcP hF hφ1
  refine ⟨a, ha, ?_, by rw [hcw, hap]⟩
  have e1 : ρ (g * x ^ n * h)⁻¹ = ρ g⁻¹ := by
    rw [EigenvalueMultisetRestriction.hom_frob hρ hg hxL hhL (hr h hhL (gMr hhM)) n, hρx]; simp
  have e2 : ρ' (g * x ^ n * h)⁻¹ = ρ' g⁻¹ := by
    rw [EigenvalueMultisetRestriction.hom_frob hρ' hg hxL hhL (hr' h hhL (gMr' hhM)) n, hρ'x]; simp
  have e3 : θ (g * x ^ n * h)⁻¹ = θ g⁻¹ := by
    rw [EigenvalueMultisetRestriction.hom_frob hθ hg hxL hhL (ht h hhL (gMt hhM)) n, hθx]; simp
  have e4 : (θ' (g * x ^ n * h)⁻¹ : K) = (θ' g⁻¹ : K) * (θ' x : K)⁻¹ ^ n := by
    rw [EigenvalueMultisetRestriction.hom_frob hθ' hg hxL hhL (ht' h hhL (gMt' hhM)) n]
    push_cast
    ring
  rw [e1, e2, e3, e4] at hale
  rw [← EigenvalueMultisetRestriction.scaled_scaled]
  exact hale

end ResidualCentralCharacterKey
end Classicality
end
end
section

open NumberField CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality

theorem residualCentralCharacter_holds : Classicality.T.ResidualCentralCharacter := by
  intro K _ _ L _ _ m l₂ T Z e N L₁ ρ ρ' θ θ' c x q Q hR hl hch hml hρ hρ' hθ hθ' sρ sρ' sθ sθ' hL₁ hGO hthree
    hqT hQ hxI hx1 hρx hρ'x hθx hθ'x hc1 hc0 hEig hDen w φ hwT hwq hF hun
  have hc : CentralValueRayProducts.RayClassMultiplicativeHypotheses T e c q := ⟨hc1, hc0⟩
  have hxL : x ∈ Gal L := (Subgroup.mem_inf.mp hxI).2
  have hxN : x ∈ Gal N := hR.2.1 q Q hqT hQ hxI
  have hNf : FiniteDimensional ℚ N := hR.1
  have frL : ∀ {u : Pl L} {ψ : G}, FrAt u ψ → ψ ∈ Gal L := fun {u ψ} hu => by
    obtain ⟨P, -, hP⟩ := hu
    exact hP.1
  have ko : ∀ g ∈ Gal L, g ∉ Gal L₁ → ∀ w' φ', (w' ∉ T ∧ w' ≠ q ∧ FrAt w' φ') → g⁻¹ * φ' ∈ Gal N →
      c w' = (ρ g⁻¹).val.det * (θ g⁻¹ : K) ^ m := fun g hg hg1 w' φ' hw' hgφ =>
    ResidualCentralCharacterKey.key_out hR hc hl hch hml hρ hρ' hθ hθ' sρ sρ' sθ sθ' hL₁ hxL hxN hx1 hρx hρ'x hθx hθ'x hEig hDen
      hg hg1 hw' hgφ
  have Dmul : ∀ σ ∈ Gal L, ∀ γ ∈ Gal L, (ρ (σ * γ)⁻¹).val.det * (θ (σ * γ)⁻¹ : K) ^ m =
      ((ρ σ⁻¹).val.det * (θ σ⁻¹ : K) ^ m) * ((ρ γ⁻¹).val.det * (θ γ⁻¹ : K) ^ m) := by
    intro σ hσ γ hγ
    rw [EigenvalueMultisetRestriction.hom_mul_inv hρ hσ hγ, EigenvalueMultisetRestriction.hom_mul_inv hθ hσ hγ, Units.val_mul, Matrix.det_mul, Units.val_mul,
      mul_pow]
    ring
  have kall : ∀ γ ∈ Gal L, ∀ w' φ', (w' ∉ T ∧ w' ≠ q ∧ FrAt w' φ') → γ⁻¹ * φ' ∈ Gal N →
      c w' = (ρ γ⁻¹).val.det * (θ γ⁻¹ : K) ^ m := by
    intro γ hγ w' φ' hw' hgφ
    obtain ⟨σ, hσ, hσ1, hσγ⟩ := hthree γ hγ
    have hσγL : σ * γ ∈ Gal L := (Gal L).mul_mem hσ hγ
    obtain ⟨u, ψ, -, huT, huq, -, huF, huN⟩ := hDen σ hσ N hNf
    obtain ⟨v, χ, -, hvT, hvq, -, hvF, hvN⟩ := hDen (σ * γ) hσγL N hNf
    have h1 := ko σ hσ hσ1 u ψ ⟨huT, huq, huF⟩ huN
    have h2 := ko (σ * γ) hσγL hσγ v χ ⟨hvT, hvq, hvF⟩ hvN
    have h3 := CentralValueRayProducts.ray_three hR hc ⟨huT, huq, huF⟩ hw' ⟨hvT, hvq, hvF⟩ (by
      have : ψ * φ' * χ⁻¹ = (σ * (σ⁻¹ * ψ) * σ⁻¹) *
          ((σ * γ) * ((γ⁻¹ * φ') * ((σ * γ)⁻¹ * χ)⁻¹) * (σ * γ)⁻¹) := by group
      rw [this]
      refine (Gal N).mul_mem (hR.2.2.2.1 σ hσ _ (Subgroup.mem_inf.mpr ⟨?_, huN⟩))
        (hR.2.2.2.1 _ hσγL _ (Subgroup.mem_inf.mpr ⟨?_, ?_⟩))
      · exact (Gal L).mul_mem ((Gal L).inv_mem hσ) (frL huF)
      · exact (Gal L).mul_mem ((Gal L).mul_mem ((Gal L).inv_mem hγ) (frL hw'.2.2))
          ((Gal L).inv_mem ((Gal L).mul_mem ((Gal L).inv_mem hσγL) (frL hvF)))
      · exact (Gal N).mul_mem hgφ ((Gal N).inv_mem hvN))
    have h0 : (ρ σ⁻¹).val.det * (θ σ⁻¹ : K) ^ m ≠ 0 := h1 ▸ hc0 u huT huq
    rw [← h3, h1, Dmul σ hσ γ hγ] at h2
    exact mul_left_cancel₀ h0 h2
  exact kall φ (frL hF) w φ ⟨hwT, hwq, hF⟩ (by rw [inv_mul_cancel]; exact (Gal N).one_mem)

end Classicality

end
end
section

open NumberField Filter Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UltralimitBoundDefs
def GaloisSequenceSubgroup (L : Fld) : Subgroup (ℕ → G) where
  carrier := {γ | ∀ n, γ n ∈ Gal L}
  mul_mem' ha hb n := (Gal L).mul_mem (ha n) (hb n)
  one_mem' n := (Gal L).one_mem
  inv_mem' ha n := (Gal L).inv_mem (ha n)

def ApproximationHypothesis (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (U : Ultrafilter ℕ) (S : ℕ → Set (Pl L)) (N : ℕ)
    (t : (ℕ → G) → Ql l) (a : ℕ → Ql l) (j : Qb →+* Ql l) (Φ : PadicHodge.LRep l N → (ℕ → Ql l) → Prop) : Prop :=
  ∀ K : ℕ, ∃ x : ℕ → G → Ql l, (∀ᶠ n in (U : Filter ℕ), ∃ (J : Type) (_ : Fintype J) (σ : J → Rep N (Ol l)) (b : J → ℕ → Ql l),
      (∀ i, IsRep (Gal L) (σ i) ∧ (∀ (w : Pl L) P', w ∉ S n → TameTaylorWilesSystems.Ov w P' → Unram L P' (σ i)) ∧ (∀ e, ‖b i e‖ ≤ 1) ∧
        Φ (PadicHodge.localPullbackRep j (σ i)) (b i)) ∧
      ∀ Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l),
        (∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ i) g).val.trace) (b i)) Q = 0) →
        ‖MvPolynomial.aeval (Sum.elim (fun g : Gal L => x n g) a) Q‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ), ‖x n (γ n) - t γ‖ ≤ ‖(l : Ql l)‖ ^ K

def BdE (l : ℕ) [Fact l.Prime] (t : (ℕ → G) → Ql l) (a : ℕ → Ql l) : Prop :=
  ∃ E : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E ∧ (∀ γ, t γ ∈ LocalLiftingRing.OE E) ∧ ∀ i, a i ∈ LocalLiftingRing.OE E

def IsGivenByTraceForm {l : ℕ} [Fact l.Prime] (L : Fld) {N : ℕ} (t : (ℕ → G) → Ql l) (r : (ℕ → G) → GL (Fin N) (Ql l)) : Prop :=
  ∃ (s : ℕ) (g : Fin s → ℕ → G) (C : Fin s → Matrix (Fin N) (Fin N) (Ql l)), (∀ i n, g i n ∈ Gal L) ∧
    ∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val = ∑ i, t (γ * g i) • C i
end UltralimitBoundDefs
namespace T
open UltralimitBoundDefs
def ULimTr : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (U : Ultrafilter ℕ) (S : ℕ → Set (Pl L)) (N : ℕ)
  (t : (ℕ → G) → Ql l) (a : ℕ → Ql l) (j : Qb →+* Ql l) (Φ : PadicHodge.LRep l N → (ℕ → Ql l) → Prop),
  BdE l t a → ApproximationHypothesis l L U S N t a j Φ →
  ∀ Q : MvPolynomial (GaloisSequenceSubgroup L) ℤ, (∀ (K : Type) [Field K] [CharZero K] (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) K),
    MvPolynomial.eval (fun g => (ρ g).trace) (Q.map (Int.castRingHom K)) = 0) →
    MvPolynomial.eval (fun γ : GaloisSequenceSubgroup L => t γ) (Q.map (Int.castRingHom (Ql l))) = 0
def ULimFin : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) (N : ℕ) (t : (ℕ → G) → Ql l) (E : LocalLiftingRing.Cf l)
  (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l)), FiniteDimensional ℚ_[l] E → (∀ γ, t γ ∈ LocalLiftingRing.OE E) →
  (∀ g, (ρ g).trace = t g) → AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ →
  ∃ r : (ℕ → G) → GL (Fin N) (Ql l), (∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b) ∧
    (∃ E : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ a, (∀ n, a n ∈ Gal L) → ∀ i j, (r a).val i j ∈ LocalLiftingRing.OE E) ∧
    IsSemisimpleOnSequences L r ∧ (∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val.trace = t γ) ∧ IsGivenByTraceForm L t r
def ULimInt : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (U : Ultrafilter ℕ) (S : ℕ → Set (Pl L)) (N : ℕ)
  (t : (ℕ → G) → Ql l) (a : ℕ → Ql l) (j : Qb →+* Ql l) (Φ : PadicHodge.LRep l N → (ℕ → Ql l) → Prop) (r : (ℕ → G) → GL (Fin N) (Ql l)),
  BdE l t a → ApproximationHypothesis l L U S N t a j Φ →
  (∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b) →
  (∃ E : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ a, (∀ n, a n ∈ Gal L) → ∀ i j, (r a).val i j ∈ LocalLiftingRing.OE E) →
  (∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val.trace = t γ) → IsGivenByTraceForm L t r → IsInternalSequenceRep L U S r
def ULimLoc : Prop := LocFin → ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (U : Ultrafilter ℕ) (S : ℕ → Set (Pl L)) (N : ℕ)
  (t : (ℕ → G) → Ql l) (a : ℕ → Ql l) (P : Ideal Zb) (j : Qb →+* Ql l) (Φ : PadicHodge.LRep l N → (ℕ → Ql l) → Prop)
  (r : (ℕ → G) → GL (Fin N) (Ql l)), P.IsMaximal → PadicHodge.Ind j P → BdE l t a → ApproximationHypothesis l L U S N t a j Φ → IsInternalSequenceRep L U S r →
  (∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val.trace = t γ) → IsGivenByTraceForm L t r →
  IsIntegralRepOverFiniteExt (PadicHodge.localGaloisComap j L P) (fun g => r fun _ => PadicHodge.res j g) ∧ IsRelationLimit (PadicHodge.localGaloisComap j L P) (fun g => r fun _ => PadicHodge.res j g) a Φ
end T
end Classicality
end
end
section

open Filter
open CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PolynomialClosenessVanishing

theorem polyClose {σ : Type} {l : ℕ} [Fact l.Prime] (Q : MvPolynomial σ ℤ) (f g : σ → Ql l) (ε : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) (hfg : ∀ i, ‖f i - g i‖ ≤ ε) (he : 0 ≤ ε) :
    ‖MvPolynomial.eval₂ (Int.castRingHom (Ql l)) f Q‖ ≤ 1 ∧
      ‖MvPolynomial.eval₂ (Int.castRingHom (Ql l)) f Q - MvPolynomial.eval₂ (Int.castRingHom (Ql l)) g Q‖ ≤ ε := by
  induction Q using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.eval₂_C, sub_self, norm_zero, he, and_true]
    exact AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (intCast_mem (Ol l).toSubring z)
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1), ?_⟩
    rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.2 hq.2)
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, norm_mul]
    refine ⟨mul_le_one₀ hp.1 (norm_nonneg _) (hf i), ?_⟩
    have : MvPolynomial.eval₂ (Int.castRingHom (Ql l)) f p * f i - MvPolynomial.eval₂ (Int.castRingHom (Ql l)) g p * g i =
      MvPolynomial.eval₂ (Int.castRingHom (Ql l)) f p * (f i - g i) +
        (MvPolynomial.eval₂ (Int.castRingHom (Ql l)) f p - MvPolynomial.eval₂ (Int.castRingHom (Ql l)) g p) * g i := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_mul hp.1 (hfg i) (norm_nonneg _) zero_le_one).trans (by simp)
    · exact (mul_le_mul hp.2 (hg i) (norm_nonneg _) he).trans (by simp)

end PolynomialClosenessVanishing
end Classicality

namespace Classicality
namespace PolynomialClosenessVanishing
open UltralimitBoundDefs

theorem mem_Dl_iff_forall_mem_gal {L : Fld} {γ : ℕ → G} : γ ∈ GaloisSequenceSubgroup L ↔ ∀ n, γ n ∈ Gal L := Iff.rfl

def rh {l N : ℕ} [Fact l.Prime] {L : Fld} (σ : Rep N (Ol l)) (h : IsHom (Gal L) σ) (n : ℕ) :
    GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l) where
  toFun γ := (gen σ (γ.1 n)).val
  map_one' := by simp [h.gen.one]
  map_mul' γ δ := by
    simp only [Subgroup.coe_mul, Pi.mul_apply]
    rw [h.gen _ (mem_Dl_iff_forall_mem_gal.1 γ.2 n) _ (mem_Dl_iff_forall_mem_gal.1 δ.2 n)]; exact Units.val_mul _ _

theorem norm_l_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have : ((l : ℚ_[l]) : Ql l) = (l : Ql l) := by simp
  rw [← this, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem zero_of_small {l : ℕ} [Fact l.Prime] (z : Ql l) (h : ∀ K : ℕ, ‖z‖ ≤ ‖(l : Ql l)‖ ^ K) : z = 0 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_l_lt l)
  exact norm_le_zero_iff.1 (ge_of_tendsto' ht h)

end PolynomialClosenessVanishing
end Classicality

namespace Classicality
open UltralimitBoundDefs PolynomialClosenessVanishing
open scoped Classical
theorem uLimTr_holds : T.ULimTr := by
  intro l _ L _ U S N t a j Φ hE hX Q hQ
  obtain ⟨E, -, ht, -⟩ := hE
  have htn : ∀ γ, ‖t γ‖ ≤ 1 := fun γ => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (ht γ).2
  rw [MvPolynomial.eval_map]
  refine zero_of_small _ fun K => ?_
  obtain ⟨x, hx1, hx2⟩ := hX K
  have hv : ∀ᶠ n in (U : Filter ℕ), ∀ γ ∈ Q.vars, ‖x n (γ.1 n) - t γ‖ ≤ ‖(l : Ql l)‖ ^ K :=
    (Filter.eventually_all_finset _).2 fun γ _ => hx2 γ.1 γ.2
  obtain ⟨n, ⟨J, _, σ, b, hσ, hrel⟩, hvn⟩ := (hx1.and hv).exists
  have conv : ∀ w : Gal L ⊕ ℕ → Ql l, MvPolynomial.aeval w
      (MvPolynomial.rename (fun γ : GaloisSequenceSubgroup L => (Sum.inl ⟨γ.1 n, γ.2 n⟩ : Gal L ⊕ ℕ)) (Q.map (Int.castRingHom (Ol l)))) =
      MvPolynomial.eval₂ (Int.castRingHom (Ql l)) (fun γ : GaloisSequenceSubgroup L => w (Sum.inl ⟨γ.1 n, γ.2 n⟩)) Q := by
    intro w
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
  have h1 := hrel _ fun i => by
    rw [conv]
    have := hQ (Ql l) (rh (σ i) (hσ i).1.1 n)
    rw [MvPolynomial.eval_map] at this
    simpa [rh] using this
  rw [conv] at h1
  simp only [Sum.elim_inl] at h1
  set f : GaloisSequenceSubgroup L → Ql l := fun γ => if γ ∈ Q.vars then x n (γ.1 n) else t γ with hfdef
  have hf : MvPolynomial.eval₂ (Int.castRingHom (Ql l)) f Q =
      MvPolynomial.eval₂ (Int.castRingHom (Ql l)) (fun γ : GaloisSequenceSubgroup L => x n (γ.1 n)) Q := by
    refine MvPolynomial.eval₂_congr _ _ _ fun {i c} hi hc => ?_
    have : i ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, (MvPolynomial.mem_support_iff).2 hc, hi⟩
    simp [hfdef, this]
  have hfg : ∀ γ, ‖f γ - t γ‖ ≤ ‖(l : Ql l)‖ ^ K := fun γ => by
    by_cases h : γ ∈ Q.vars
    · simpa [hfdef, h] using hvn γ h
    · simp [hfdef, h]
  have hfn : ∀ γ, ‖f γ‖ ≤ 1 := fun γ => by
    have : f γ = (f γ - t γ) + t γ := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hfg γ).trans
      (pow_le_one₀ (norm_nonneg _) (norm_l_lt l).le)) (htn γ))
  have hc := (polyClose Q f (fun γ => t γ) _ hfn (fun γ => htn γ) hfg (by positivity)).2
  rw [hf] at hc
  have : MvPolynomial.eval₂ (Int.castRingHom (Ql l)) (fun γ : GaloisSequenceSubgroup L => t γ) Q =
      MvPolynomial.eval₂ (Int.castRingHom (Ql l)) (fun γ : GaloisSequenceSubgroup L => x n (γ.1 n)) Q +
      (MvPolynomial.eval₂ (Int.castRingHom (Ql l)) (fun γ : GaloisSequenceSubgroup L => t γ) Q -
        MvPolynomial.eval₂ (Int.castRingHom (Ql l)) (fun γ : GaloisSequenceSubgroup L => x n (γ.1 n)) Q) := by ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
  rw [norm_sub_rev]; exact hc
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace StableSubspaceGramExpansion
open UltralimitBoundDefs

theorem stab_iff {l N : ℕ} [Fact l.Prime] {L : Fld} (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l))
    (V : Submodule (Ql l) (Fin N → Ql l)) :
    (∀ a ∈ Set.range ρ, ∀ v ∈ V, a *ᵥ v ∈ V) ↔ ∀ g, WeilDeligneTheory.Stab (ρ g) V := by
  constructor
  · intro h g v hv; exact h _ ⟨g, rfl⟩ v hv
  · rintro h _ ⟨g, rfl⟩ v hv; exact h g v hv

theorem gram {l N : ℕ} [Fact l.Prime] {L : Fld} (t : (ℕ → G) → Ql l) (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l))
    (htr : ∀ g, (ρ g).trace = t g) (hss : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ) :
    ∃ (s : ℕ) (g : Fin s → GaloisSequenceSubgroup L) (C : Fin s → Matrix (Fin N) (Fin N) (Ql l)),
      ∀ γ : GaloisSequenceSubgroup L, ρ γ = ∑ i, t (γ.1 * (g i).1) • C i := by
  have h1 : (1 : Matrix (Fin N) (Fin N) (Ql l)) ∈ Set.range ρ := ⟨1, ρ.map_one⟩
  have hm : ∀ a ∈ Set.range ρ, ∀ b ∈ Set.range ρ, a * b ∈ Set.range ρ := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, ρ.map_mul a b⟩
  obtain ⟨b, C, hb, hC, hB⟩ := FramedDeformation.CrystallineBox.TraceFormBound.bound h1 hm fun V hV => by
    obtain ⟨W, hW, hc⟩ := hss V ((stab_iff ρ V).1 hV)
    exact ⟨W, (stab_iff ρ W).2 hW, hc⟩
  set V := Submodule.span (Ql l) (Set.range ρ)
  let Φ : V →ₗ[Ql l] (b → Ql l) := LinearMap.pi fun Z =>
    (Matrix.traceLinearMap (Fin N) (Ql l) (Ql l)) ∘ₗ (LinearMap.mulLeft (Ql l) Z.1) ∘ₗ V.subtype
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have := hB X.1 X.2 0 le_rfl fun Z hZ => by
      have := congrFun hX ⟨Z, hZ⟩
      simp [Φ] at this; simp [this]
    ext i j
    simpa using this i j
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective Φ (LinearMap.ker_eq_bot.2 hΦ)
  have hg : ∀ Z : b, ∃ g : GaloisSequenceSubgroup L, ρ g = Z.1 := fun Z => hb Z.2
  choose g hg using hg
  let e := (Fintype.equivFin b).symm
  refine ⟨Fintype.card b, fun i => g (e i), fun i => (Ψ (Pi.single (e i) 1)).1, fun γ => ?_⟩
  have hγ : ρ γ ∈ V := Submodule.subset_span ⟨γ, rfl⟩
  have key : (⟨ρ γ, hγ⟩ : V) = Ψ (Φ ⟨ρ γ, hγ⟩) := (LinearMap.congr_fun hΨ _).symm
  have hv : Φ ⟨ρ γ, hγ⟩ = ∑ Z, (Φ ⟨ρ γ, hγ⟩ Z) • Pi.single Z 1 := (Finset.univ_sum_single _).symm.trans
    (Finset.sum_congr rfl fun Z _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one])
  have := congrArg Subtype.val key
  rw [hv, map_sum] at this
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul] at this
  refine this.trans ?_
  refine (Fintype.sum_equiv e.symm _ _ fun Z => ?_).trans rfl
  simp only [Equiv.apply_symm_apply, Φ]
  congr 1
  simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply]
  rw [← hg Z, Matrix.trace_mul_comm, ← map_mul, htr]
  rfl

end StableSubspaceGramExpansion
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Matrix Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IntegerRingSpanFinite
open UltralimitBoundDefs

variable {l N : ℕ} [Fact l.Prime] {L : Fld}

theorem mem_PH_integers_of_mem_DR_integers {E : LocalLiftingRing.Cf l} {x : Ql l} (h : x ∈ LocalLiftingRing.OE E) : x ∈ PadicHodge.OE E :=
  ⟨h.1, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 h.2⟩

theorem fg_span (E : LocalLiftingRing.Cf l) [FiniteDimensional ℚ_[l] E] (t : (ℕ → G) → Ql l) (ht : ∀ γ, t γ ∈ LocalLiftingRing.OE E)
    (ρ : GaloisSequenceSubgroup L →* Matrix (Fin N) (Fin N) (Ql l)) {s : ℕ} (g : Fin s → GaloisSequenceSubgroup L) (C : Fin s → Matrix (Fin N) (Fin N) (Ql l))
    (hG : ∀ γ : GaloisSequenceSubgroup L, ρ γ = ∑ i, t (γ.1 * (g i).1) • C i) :
    ∃ S : Finset (Matrix (Fin N) (Fin N) (Ql l)), (S : Set _) ⊆ Set.range ρ ∧
      ∀ γ, ρ γ ∈ Submodule.span ℤ_[l] (S : Set (Matrix (Fin N) (Fin N) (Ql l))) := by
  let e := Module.Free.chooseBasis ℤ_[l] (PadicHodge.OE E)
  let M : Submodule ℤ_[l] (Matrix (Fin N) (Fin N) (Ql l)) :=
    Submodule.span ℤ_[l] (Set.range fun p : Fin s × Module.Free.ChooseBasisIndex ℤ_[l] (PadicHodge.OE E) =>
      ((e p.2 : PadicHodge.OE E) : Ql l) • C p.1)
  have hM : M.FG := Submodule.fg_span (Set.finite_range _)
  have hx : ∀ x : PadicHodge.OE E, (x : Ql l) = ∑ k, e.repr x k • ((e k : PadicHodge.OE E) : Ql l) := fun x => by
    have := congrArg (PadicHodge.OE E).val (e.sum_repr x)
    rw [map_sum] at this
    simpa using this.symm
  have hle : Submodule.span ℤ_[l] (Set.range ρ) ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    rw [hG γ]
    refine sum_mem fun i _ => ?_
    have h := hx ⟨_, mem_PH_integers_of_mem_DR_integers (ht (γ.1 * (g i).1))⟩
    simp only at h
    rw [h, Finset.sum_smul]
    refine sum_mem fun k _ => ?_
    rw [smul_assoc]
    exact M.smul_mem _ (Submodule.subset_span ⟨(i, k), rfl⟩)
  obtain ⟨S, hS, hsp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (hM.of_le hle)
  exact ⟨S, hS, fun γ => hsp ▸ Submodule.subset_span ⟨γ, rfl⟩⟩

end IntegerRingSpanFinite
end Classicality
end
end
