import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.InducedData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedMonodromy
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamPairMonodromy
open DeRhamInducedPairSetup DeRhamReciprocity.N.ShiftedWeightsNodup DeRhamReciprocity.N.InducedLocalCharacter DeRhamReciprocity.N.LocalCharacterTransport
variable {p : ℕ} [Fact p.Prime]

theorem stab_iff {H : Subgroup G} {U : Set (Ideal Zb)} (hU : ∀ P ∈ U, ∀ g ∈ H, g • P ∈ U) {g : G} (hg : g ∈ H)
    (Q : Ideal Zb) : g⁻¹ • Q ∈ U ↔ Q ∈ U := by
  constructor
  · intro h
    have := hU _ h g hg
    rwa [smul_inv_smul] at this
  · intro h
    exact hU _ h _ (inv_mem hg)

theorem spec_inv {M₀ M' : Fld} {B₀ : Finset ℕ} {U : Set (Ideal Zb)} (hS : Spec p M₀ M' B₀ U) (hle : M₀ ≤ M') :
    ∀ P ∈ U, ∀ g ∈ Gal M', g • P ∈ U := by
  rcases hS with ⟨hd, _⟩ | ⟨P₀, _, _, rfl⟩
  · intro P hP g hg
    exact hd.inv P hP g (gal_anti (show kp M' ≤ M' from inf_le_left) hg)
  · rintro P ⟨hmax, h, hh, hP⟩ g hg
    refine ⟨DeRhamReciprocity.F.GaloisTranslatesOfPrimes.smul_max g hmax, g * h, mul_mem (gal_anti ((show kp M₀ ≤ M₀ from inf_le_left).trans hle) hg) hh, ?_⟩
    rw [hP, mul_smul]

theorem productCharacter_inv_smul {s : ℕ} (U : Fin s → Set (Ideal Zb)) (k : Fin s → ℕ) (g : G) (Q : Ideal Zb)
    (h : ∀ t, g⁻¹ • Q ∈ U t ↔ Q ∈ U t) : wz U k (g⁻¹ • Q) = wz U k Q := by
  simp only [wz, symPowerCharacterAtPlace, h]

theorem sum_prod_const {c c₂ : ℕ} (F : Fin c → Multiset ℤ) :
    ∑ x : Fin c × Fin c₂, F x.1 = c₂ • ∑ i, F i := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.smul_sum]

theorem productRepresentative_inv_smul {c c₂ : ℕ} (σ₁ : Fin c → G) (σ₂ : Fin c₂ → G) (x : Fin c × Fin c₂) (P : Ideal Zb) :
    (prG σ₁ σ₂ x)⁻¹ • P = (σ₂ x.2)⁻¹ • ((σ₁ x.1)⁻¹ • P) := by
  simp only [prG, mul_inv_rev, mul_smul]

end DeRhamPairMonodromy
open DeRhamInducedPairSetup DeRhamReciprocity.N.ShiftedWeightsNodup DeRhamReciprocity.N.InducedLocalCharacter DeRhamReciprocity.N.LocalCharacterTransport DeRhamPairMonodromy

theorem DeRhamPairMonodromy.ioMon_holds : DeRhamInducedPairSetup.DeRhamInducedMonodromy := by
  intro p n _ ι K Y Y' μ r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ Q _ _ _ _ _ _ a b e' ρ B S _ hP P hPm hp
  have inn := S.inn.old
  have tl := inn.sharedTransfer
  have fr := S.fr₂
  have fd₂ := S.fd₂
  have fM : FiniteDimensional ℚ (M ⊔ Q.L₂ : Fld) := inferInstance
  have fX : FiniteDimensional ℚ (M₁ ⊔ Q.L₁ : Fld) := inferInstance
  have hKL : K ≤ Q.L₂ := tl.avoidFieldsTransfer.2.2.2.1 K Q.L₂ Y fr.extL
  have rl : IsRep (loc Q.L₂ P) r := rep_mono (inf_le_right.trans (gal_anti hKL)) S.hr.rep
  obtain ⟨β, hβ⟩ := (inn.jordanTypeFirst p).1 n Q.L₂ P r fd₂ hPm hp rl
  have hx : HasJordanCharacter Q.L₂ P r (blockWeights₃ β) := ⟨β, hβ, rfl⟩
  have leX : (M₁ ⊔ Q.L₁ : Fld) ≤ M ⊔ Q.L₂ := sup_le_sup S.fr.le S.le₂
  have hKM : K ≤ (M ⊔ Q.L₂ : Fld) := tl.avoidFieldsTransfer.2.2.2.1 K _ Y fr.extM
  have hr2 : IsRep (Gal Q.L₂) r := rep_mono (gal_anti hKL) S.hr.rep
  have hrM : IsRep (Gal (M ⊔ Q.L₂)) r := rep_mono (gal_anti hKM) S.hr.rep
  have hθ : IsRep (Gal (M ⊔ Q.L₂)) (c1 (D.θ a b e')) := (fr.residuallyTrivialCharacters₂.aut a b e').choose_spec.1.att.1
  have hX0 : IsRep (Gal (M ⊔ Q.L₂)) Q.X₀ := rep_mono (gal_anti leX) S.repX
  have hXk : IsRep (Gal (M ⊔ Q.L₂)) (xTw Q a b e') := hP.2.2.2.2.1
  have hZk : IsRep (Gal (M ⊔ Q.L₂)) (zTw Q a b e') := hP.2.2.2.2.2
  have hT : IsRep (Gal (M ⊔ Q.L₂)) (tn r (xTw Q a b e')) := PolarisedDeformation.kf.isRep_tensorRep_of_isRep hrM hXk
  have h1 : HasJordanCharacter Q.L₂ P ρ (∑ x : DeRhamInducedPairPreparation.InductionIndex D, multisetSumset (blockWeights₃ β) (wz D.Uw D.k ((prG Q.σ₁₂ Q.σ₂₂ x)⁻¹ • P))) := by
    refine hasMonodromyWeights_induced inn.jordanTypeFirst _ fd₂ fM fr.fl2.gal hPm hp fr.fl2.cosetRepresentatives hP.1 hP.2.1 hT fun i => ?_
    have hs : prG Q.σ₁₂ Q.σ₂₂ i ∈ Gal Q.L₂ := fr.fl2.cosetRepresentatives.1 i
    have hm := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.smul_max (prG Q.σ₁₂ Q.σ₂₂ i)⁻¹ hPm
    have hq := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.prime_not_mem_smul_ideal (prG Q.σ₁₂ Q.σ₂₂ i)⁻¹ hp
    have h1' : HasJordanCharacter Q.L₂ ((prG Q.σ₁₂ Q.σ₂₂ i)⁻¹ • P) r (blockWeights₃ β) := hasMonodromyWeights_inv_smul inn.jordanTypeFirst fd₂ hPm hp hs hr2 hx
    have h2' := hasMonodromyWeights_mono inn.jordanTypeFirst fd₂ le_sup_right fM hm hq hr2 h1'
    have jw : HasJordanCharacter (M₁ ⊔ Q.L₁) ((prG Q.σ₁₂ Q.σ₂₂ i)⁻¹ • P) Q.X₀
        (wz D.Uw D.k ((prG Q.σ₁₂ Q.σ₂₂ i)⁻¹ • P)) := by
      have := S.xp.jw _ hm
      unfold HasMonodromyCharacter at this
      rwa [if_neg hq] at this
    have h4 := hasMonodromyWeights_mono inn.jordanTypeFirst fX leX fM hm hq S.repX jw
    have jt := inn.jordanTypeHypothesis inn.jordanTypeFirst inn.lefschetzClebschGordan p (M ⊔ Q.L₂) _ fM hm hq
    have h5 := (jt.2.2.1 (dX D) Q.X₀ (D.θ a b e') _ (rep_loc hX0) (rep_loc hθ) h4).1
    exact jt.1 n (dX D) r (xTw Q a b e') (blockWeights₃ β) _ (rep_loc hrM) (rep_loc hXk) h2' h5
  have leM : (M₁ ⊔ Q.L₂ : Fld) ≤ M ⊔ Q.L₂ := fr.le
  have hY : ∀ t, IsRep (Gal (M ⊔ Q.L₂)) (D.Yb t) := fun t =>
    rep_mono (gal_anti leM) (fr.blk t).2.choose_spec.aut.att.1
  have productStatement₂ : IsPrd (Gal (M ⊔ Q.L₂)) (D.θ a b e') D.Yb (curveFirstExponents n D.k) Q.eZ (zTw Q a b e') := by
    intro g hg u v
    have h0 := S.Z₀.1 g (gal_anti leX hg) u v
    simp only [zTw, TensorProductLifting.tw, TensorProductLifting.dg, Units.val_mul, Matrix.diagonal_mul] at h0 ⊢
    rw [h0, Units.val_one, one_mul]
  have h2 : HasJordanCharacter Q.L₂ P B (∑ x : DeRhamInducedPairPreparation.InductionIndex D, wz D.Ub (curveFirstExponents n D.k) ((prG Q.σ₁₂ Q.σ₂₂ x)⁻¹ • P)) := by
    refine hasMonodromyWeights_induced inn.jordanTypeFirst _ fd₂ fM fr.fl2.gal hPm hp fr.fl2.cosetRepresentatives hP.2.2.1 hP.2.2.2.1 hZk fun i => ?_
    have hm := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.smul_max (prG Q.σ₁₂ Q.σ₂₂ i)⁻¹ hPm
    have hq := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.prime_not_mem_smul_ideal (prG Q.σ₁₂ Q.σ₂₂ i)⁻¹ hp
    have hnz : ∀ t, InertiaImageInfinite (M ⊔ Q.L₂) ((prG Q.σ₁₂ Q.σ₂₂ i)⁻¹ • P) (D.Yb t) ↔ (prG Q.σ₁₂ Q.σ₂₂ i)⁻¹ • P ∈ D.Ub t :=
      fun t => ((S.inn.blkEx p ι).2 (M₁ ⊔ Q.L₂) (D.Ub t) (D.ab t) (D.bb t) (D.Yb t) _ fr.fl1.fdM
        (fr.blk t).2.choose_spec (M ⊔ Q.L₂) fr.fl2.fdM leM).choose_spec.nz _ hm hq
    exact (inn.jordanTypeHypothesis inn.jordanTypeFirst inn.lefschetzClebschGordan p (M ⊔ Q.L₂) _ fM hm hq).2.2.2 (D.s + 1) D.rk (D.θ a b e') D.Yb (curveFirstExponents n D.k) Q.eZ
      (zTw Q a b e') D.Ub hθ hY hZk productStatement₂ hnz
  have lab := fr.lab
  have hg : ∀ y, Q.σ₂₂ y ∈ Gal (M₁ ⊔ Q.L₂) := fun y => fr.cosetRepresentatives.1 y
  have hw : ∀ x : DeRhamInducedPairPreparation.InductionIndex D, wz D.Uw D.k ((prG Q.σ₁₂ Q.σ₂₂ x)⁻¹ • P) = wz D.Uw D.k ((Q.σ₁₂ x.1)⁻¹ • P) := by
    intro x
    rw [productRepresentative_inv_smul]
    exact productCharacter_inv_smul _ _ _ _ fun t => stab_iff (spec_inv (lab.spw t) lab.le) (hg x.2) _
  have hb : ∀ x : DeRhamInducedPairPreparation.InductionIndex D, wz D.Ub (curveFirstExponents n D.k) ((prG Q.σ₁₂ Q.σ₂₂ x)⁻¹ • P) =
      wz D.Ub (curveFirstExponents n D.k) ((Q.σ₁₂ x.1)⁻¹ • P) := by
    intro x
    rw [productRepresentative_inv_smul]
    refine productCharacter_inv_smul _ _ _ _ fun t => ?_
    refine Fin.cases ?_ (fun t' => ?_) t
    · exact stab_iff (H := Gal (M₁ ⊔ Q.L₂)) (fun P' hP' g hg' => lab.plE.inv P' hP' g (gal_anti lab.le hg')) (hg x.2) _
    · exact stab_iff (spec_inv (lab.spb t') lab.le) (hg x.2) _
  have hxa : HasMonodromyCharacter Q.L₂ P r (blockWeights₃ β) := by
    unfold HasMonodromyCharacter; rw [if_neg hp]; exact hx
  have heq : (∑ x : DeRhamInducedPairPreparation.InductionIndex D, wz D.Ub (curveFirstExponents n D.k) ((prG Q.σ₁₂ Q.σ₂₂ x)⁻¹ • P)) =
      ∑ x : DeRhamInducedPairPreparation.InductionIndex D, multisetSumset (blockWeights₃ β) (wz D.Uw D.k ((prG Q.σ₁₂ Q.σ₂₂ x)⁻¹ • P)) := by
    simp only [hw, hb]
    rw [sum_prod_const (fun i => wz D.Ub (curveFirstExponents n D.k) ((Q.σ₁₂ i)⁻¹ • P)),
      sum_prod_const (fun i => multisetSumset (blockWeights₃ β) (wz D.Uw D.k ((Q.σ₁₂ i)⁻¹ • P))), lab.tc P hPm _ hxa]
  rw [heq] at h2
  exact (inn.jordanTypeHypothesis inn.jordanTypeFirst inn.lefschetzClebschGordan p Q.L₂ P fd₂ hPm hp).2.1 _ ρ B _ (rep_mono inf_le_right hP.2.1)
    (rep_mono inf_le_right hP.2.2.2.1) h1 h2

end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
namespace SeparationBaseChange

variable {p : ℕ} [Fact p.Prime]

theorem gal_le {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := IntermediateField.fixingSubgroup_le h

theorem sep_up {K K' : Fld} [FiniteDimensional ℚ K'] {A A' : Rep 2 (Ol p)} (hs : Sep K A A') :
    Sep K' A A' := by
  intro N hN
  obtain ⟨g, hg, h1, h2⟩ := hs (K' ⊔ N) inferInstance
  exact ⟨g, gal_le le_sup_right hg, h1, h2⟩

theorem auxiliary_eq {s D : ℕ} {H : Subgroup G} {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ}
    {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z Z' : Rep D (Ol p)} (h : IsPrd H θ Y k e Z) (h' : IsPrd H θ Y k e Z') :
    ∀ g ∈ H, Z g = Z' g := by
  intro g hg
  exact Units.ext (Matrix.ext fun u v => by rw [h g hg u v, h' g hg u v])

theorem isInducedRep_congr {I : Type} {N d : ℕ} {L M : Fld} {σ : I → G} {e : Fin N ≃ I × Fin d} {Z Z' : Rep d (Ol p)}
    {B : Rep N (Ol p)} (hZ : ∀ g ∈ Gal M, Z g = Z' g) (h : IsInducedInBasis L M σ e Z B) : IsInducedInBasis L M σ e Z' B := by
  intro g hg s t
  rw [h g hg s t]
  split_ifs with hh
  · rw [hZ _ hh]
  · rfl

theorem rep_congr {d : ℕ} {H : Subgroup G} {Z Z' : Rep d (Ol p)} (hR : IsRep H Z) (hZ : ∀ g ∈ H, Z g = Z' g) :
    IsRep H Z' := by
  refine ⟨fun a ha b hb => ?_, hR.2.congr fun x hx => ?_⟩
  · rw [← hZ _ (H.mul_mem ha hb), ← hZ _ ha, ← hZ _ hb]
    exact hR.1 a ha b hb
  · simp only [gen, hZ x hx]

theorem rep_mono {d : ℕ} {H H' : Subgroup G} {Z : Rep d (Ol p)} (h : H' ≤ H) (hR : IsRep H Z) : IsRep H' Z :=
  ⟨fun a ha b hb => hR.1 a (h ha) b (h hb), hR.2.mono fun _ hx => h hx⟩

theorem isSymProduct_twist {s D : ℕ} {H : Subgroup G} {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ}
    {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z : Rep D (Ol p)} (h : IsPrd H (fun _ => 1) Y k e Z) :
    IsPrd H θ Y k e (TensorProductLifting.tw Z θ) := by
  intro g hg u v
  simp only [TensorProductLifting.tw, TensorProductLifting.dg, Units.val_mul, Matrix.diagonal_mul, h g hg u v, Units.val_one, one_mul]

end SeparationBaseChange
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
