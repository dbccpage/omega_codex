import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.TowerAscent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.LocalStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.DistinctWeightSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.LocalPairs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.PurityAndConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.DecompositionRootsOfUnity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.InducedData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.TensorPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.InducedWeights
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace IntegralTensorConjugation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamWeightShiftStatements DeRhamStepExistence BlockDiagonalUnits TwistedPullbackConjugation BlockDiagonalLocalForm

variable {p : ℕ} [Fact p.Prime]

theorem intl_side {c N : ℕ} {σ₁ : Fin c → G} {σ₂ : Fin (2 * (c * N)) → G} {X : Rep N (Ol p)} {ψ : G → (Ol p)ˣ}
    {j : Qb →+* Ql p} {H₂ H' : Subgroup (Γ p)} {θl : Fin c → Fin (2 * (c * N)) → Γ p → (Qp p)ˣ}
    (eB : Fin (c * (2 * (c * N)) * N) ≃ (Fin c × Fin (2 * (c * N))) × Fin N)
    (hlink : LinkT j σ₁ σ₂ ψ H₂ θl) (h2 : H' ≤ H₂) :
    IsIntegralRepOn H' (fun γ => bdU eB (fun x => SemistableCompatibility.I.twL (θl x.1 x.2) (xl j σ₁ X x.1) γ)) := by
  intro γ hγ s t
  rw [blockDiagonalUnit_apply]
  split_ifs
  · have hθ := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (hlink (eB s).1.1 (eB s).1.2 γ (h2 hγ))
    simp only [PadicHodge.dgL, Matrix.diagonal_apply_eq] at hθ
    have b1 : ‖((θl (eB s).1.1 (eB s).1.2 γ : (Qp p)ˣ) : Qp p)‖ ≤ 1 := by
      rw [hθ]; exact PadicHodge.integral_pullback₅ ⊤ _ γ trivial 0 0
    have b2 : ‖((xl j σ₁ X (eB s).1.1 γ : GL (Fin N) (Qp p)) : Matrix (Fin N) (Fin N) (Qp p)) (eB s).2 (eB t).2‖ ≤ 1 :=
      PadicHodge.integral_pullback₅ ⊤ X γ trivial _ _
    show ‖((θl (eB s).1.1 (eB s).1.2 γ : Qp p) • ((xl j σ₁ X (eB s).1.1 γ : GL (Fin N) (Qp p)) :
      Matrix (Fin N) (Fin N) (Qp p))) (eB s).2 (eB t).2‖ ≤ 1
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_one₀ b1 (norm_nonneg _) b2
  · simp

theorem tens_conj {n m : ℕ} {j : Qb →+* Ql p} {ρ : Rep n (Ol p)} {A : Rep m (Ol p)} {ρl : LRep p n}
    {Y : GL (Fin n) (Qp p)} {γ : Γ p} (h : PadicHodge.localPullbackRep j ρ γ = Y * ρl γ * Y⁻¹) :
    PadicHodge.localPullbackRep j (tn ρ A) γ = SemistableCompatibility.KroneckerProductRank.kroneckerUnit Y 1 * SemistableCompatibility.TensorRepresentationFamily.tensorRepRight ρl (PadicHodge.localPullbackRep j A) γ * (SemistableCompatibility.KroneckerProductRank.kroneckerUnit Y 1)⁻¹ := by
  apply Units.ext
  have hg : (gen (tn ρ A) (PadicHodge.res j γ)).val =
      SemistableCompatibility.reindexedKronecker₂ (gen ρ (PadicHodge.res j γ)).val (gen A (PadicHodge.res j γ)).val := by
    ext i k
    simp [gen, tn, SemistableCompatibility.reindexedKronecker₂, Matrix.kroneckerMap_apply]
    rfl
  have h' := congrArg Units.val h
  simp only [PadicHodge.localPullbackRep, Units.val_mul] at h'
  show (gen (tn ρ A) (PadicHodge.res j γ)).val = _
  rw [hg, h']
  simp only [Units.val_mul, SemistableCompatibility.KroneckerProductRank.kroU_val_eq_kro, SemistableCompatibility.KroneckerProductRank.kroU_inv_val, SemistableCompatibility.TensorRepresentationFamily.tR_val, SemistableCompatibility.KroneckerProductRank.kronecker_mul_kronecker₃, inv_one,
    Units.val_one, Matrix.mul_one, Matrix.one_mul, PadicHodge.localPullbackRep]

end IntegralTensorConjugation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace LocalFormThirdPart
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamWeightShiftStatements DeRhamStepExistence BlockDiagonalUnits BlockDiagonalLocalForm IntegralTensorConjugation

variable {p : ℕ} [Fact p.Prime]

theorem tr_side (hS : SemistableCompatibility.T.SemistableLocalLaws) {n m n' : ℕ} {j : Qb →+* Ql p} {ρ : Rep n (Ol p)} {A : Rep m (Ol p)}
    {ρl : LRep p n} {Y : GL (Fin n) (Qp p)} {H' H₀ : Subgroup (Γ p)} (ho : IsOpen (H' : Set (Γ p)))
    (sX : ∀ γ ∈ H', PadicHodge.localPullbackRep j ρ γ = Y⁻¹ * ρl γ * Y) (iX : IsIntegralRepOn H' ρl) (h h' : n * m = n')
    {J : Matrix (Fin n') (Fin n') ℤ} {τ : LRep p n'} (s0 : SSt H₀ τ) (t0 : SemistableCompatibility.TyL J H₀ τ) (i0 : IsIntegralRepOn H₀ τ)
    (hr : SemistableCompatibility.OrbitConnected J (h' ▸ SemistableCompatibility.TensorRepresentationFamily.tensorRepRight ρl (PadicHodge.localPullbackRep j A) : LRep p n') τ) :
    SemistableCompatibility.OrbitConnected J (PadicHodge.localPullbackRep j (h ▸ tn ρ A : Rep n' (Ol p))) τ := by
  rw [PullbackCastConjugation.pull_cast h j]
  have hIA : IsIntegralRepOn H' (SemistableCompatibility.TensorRepresentationFamily.tensorRepRight ρl (PadicHodge.localPullbackRep j A)) := fun g hg i k =>
    SemistableCompatibility.TensorRepresentationFamily.norm_kro_le_one (iX g hg) (PadicHodge.integral_pullback₅ ⊤ A g trivial) i k
  have hc : ∀ g ∈ H', PadicHodge.localPullbackRep j (tn ρ A) g =
      SemistableCompatibility.KroneckerProductRank.kroneckerUnit Y⁻¹ 1 * SemistableCompatibility.TensorRepresentationFamily.tensorRepRight ρl (PadicHodge.localPullbackRep j A) g * (SemistableCompatibility.KroneckerProductRank.kroneckerUnit Y⁻¹ 1)⁻¹ :=
    fun g hg => tens_conj (by rw [inv_inv]; exact sX g hg)
  exact PullbackCastConjugation.tr_cast hS h ho _ hIA (PadicHodge.integral_pullback₅ _ _) hc s0 t0 i0 hr

theorem localBlockFormTransport_of (hS : SemistableCompatibility.T.SemistableLocalLaws) : LocalBlockFormTransport := by
  intro p c N m _ ι L M₁ M _ σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H P j hm hp hj a b e H₂ θl hH₂ hlink
    N'' eB ρ B hρ hB hρr hBr h
  obtain rfl : N'' = c * (2 * (c * N)) * N := by simpa using Fintype.card_congr eB
  have : FiniteDimensional ℚ L := H.fl.fdL.1.fd
  refine ⟨PadicHodge.localGaloisComap j L P, LarsenPink.isOpen_localGaloisSubgroup hj L, fun H' h2 h3 ho => ?_⟩
  have sX := side H.rX H.fl H.cosetRepresentatives H.le hρ hm hp hlink h2 h3
  have sX' := side H.rX' H.fl H.cosetRepresentatives H.le hB hm hp hlink h2 h3
  have iX := intl_side (X := X) eB hlink h2
  have iX' := intl_side (X := X') eB hlink h2
  refine ⟨eB, _, _, SemistableCompatibility.TensorRepresentationFamily.tensorRepRight (fun γ => bdU eB (fun x => SemistableCompatibility.I.twL (θl x.1 x.2) (xl j σ₁ X x.1) γ)) (PadicHodge.localPullbackRep j A),
    SemistableCompatibility.TensorRepresentationFamily.tensorRepRight (fun γ => bdU eB (fun x => SemistableCompatibility.I.twL (θl x.1 x.2) (xl j σ₁ X' x.1) γ)) (PadicHodge.localPullbackRep j A),
    fun g _ s t => by rw [blockDiagonalUnit_apply]; split_ifs <;> rfl, fun g _ s t => by rw [blockDiagonalUnit_apply]; split_ifs <;> rfl,
    fun g _ => SemistableCompatibility.TensorRepresentationFamily.tR_val _ _ g, fun g _ => SemistableCompatibility.TensorRepresentationFamily.tR_val _ _ g, ?_⟩
  intro h' Jc τ H₀ s0 t0 i0
  exact ⟨fun hr => tr_side hS ho sX iX h h' s0 t0 i0 hr, fun hr => tr_side hS ho sX' iX' h h' s0 t0 i0 hr⟩

end LocalFormThirdPart
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N DeRhamWeightShiftStatements EventuallyThreeParameters LocalPairStatements DeRhamStepExistence

theorem stG_of (hN : InducedWeightsEventuallyNodup) (hP : LocalPairAtPlace) (hO : FinitelyManyPlacesSuffice) : StG := by
  intro p c N m _ ι L M₁ M _ σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA hc hN0 hm h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have H : DeRhamLocalHypotheses p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA :=
    ⟨hc, hN0, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  obtain ⟨S, hS, hcov⟩ := hO p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H
  have hL := eventually_triple_forall_mem_list (fun x : Ideal Zb × (Qb →+* Ql p) => fun a b e =>
    StAt p c N m L M σ₁ σ₂ θ X X' A a b e x.1 x.2) S fun x hx =>
      hP p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H x.1 x.2 (hS x hx).1 (hS x hx).2.1 (hS x hx).2.2
  obtain ⟨a, b, e, hb, hbe, hnd, hst⟩ :=
    exists_of_eventually_triple (eventually_triple_and (hN p c N m ι L M₁ M σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA H) hL) ((2 * (c * N)) * (c * (2 * (c * N))))
  refine ⟨a, b, e, hb, ?_, ?_⟩
  · have ht : 0 < t := H.ch.pos
    have : t * b * (2 * (c * N)) * (c * (2 * (c * N))) = t * (b * ((2 * (c * N)) * (c * (2 * (c * N))))) := by ring
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left hbe ht
  · intro N'' eB ρ B hρ hB hρr hBr
    refine ⟨hnd, fun h P j hPm hPp hj => ?_⟩
    obtain ⟨x, hxS, hx⟩ := hcov P j hPm hPp hj
    exact hx a b e (hst x hxS) N'' eB ρ B hρ hB hρr hBr h

theorem stG_of_parts (hF : ∀ (p : ℕ) [Fact p.Prime], LocalPairFin p) (hTa : TwistSemistableIntegral) (hX : LocalFormAtEmbedding) (hPn : LocalPairNumericalHyp) (hN : InducedWeightsEventuallyNodup) (hO : FinitelyManyPlacesSuffice) : StG :=
  stG_of hN (WeightShiftLocalReduction.localPairAtPlace_of hF hTa hX hPn) hO

theorem stG_of_leaves (hF : ∀ (p : ℕ) [Fact p.Prime], LocalPairFin p) (hTa : TwistSemistableIntegral) (h1 : LocalFirstStageAtEmbedding) (h2 : LocalCharactersAndGrid) (h3 : LocalBlockFormTransport) (hPn : LocalPairNumericalHyp)
    (hN : InducedWeightsEventuallyNodup) (hO : FinitelyManyPlacesSuffice) : StG :=
  stG_of_parts hF hTa (WeightShiftLocalForm.localFormAtEmbedding_of h1 h2 h3) hPn hN hO

theorem stG_of_leaves' (hS : SemistableCompatibility.T.SemistableLocalLaws) (hF : ∀ (p : ℕ) [Fact p.Prime], LocalPairFin p) (h1 : LocalFirstStageAtEmbedding) (h2 : LocalCharactersAndGrid) (h3 : LocalBlockFormTransport)
    (hPn : LocalPairNumericalHyp) (hN : InducedWeightsEventuallyNodup) (hO : FinitelyManyPlacesSuffice) : StG :=
  stG_of_leaves hF (WeightShiftInertialType.twistSemistableIntegral_of hS) h1 h2 h3 hPn hN hO

theorem stG_of_leaves3 (hS : SemistableCompatibility.T.SemistableLocalLaws) (hF : ∀ (p : ℕ) [Fact p.Prime], LocalPairFin p) (h1 : LocalFirstStageAtEmbedding) (h2 : LocalCharactersAndGrid)
    (hPn : LocalPairNumericalHyp) (hN : InducedWeightsEventuallyNodup) (hO : FinitelyManyPlacesSuffice) : StG :=
  stG_of_leaves' hS hF h1 h2 (LocalFormThirdPart.localBlockFormTransport_of hS) hPn hN hO

end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace LocalPairNumericalBounds

theorem localPairNumericalHyp_aux : LocalPairStatements.LocalPairNumericalHyp := by
  intro p _ c N m t μ μ' νAl uP ht hinj ⟨C, hC⟩ hnd
  have hM : ∀ γ w, ∀ x ∈ μ w γ, |x| ≤ C := fun γ w x hx =>
    hC w γ x (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hx))))
  have hM' : ∀ γ w, ∀ x ∈ μ' w γ, |x| ≤ C := fun γ w x hx =>
    hC w γ x (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx))))
  have hT : ∀ γ, ∀ (w : Fin c), ∀ x ∈ νAl γ, |x| ≤ C := fun γ w x hx => hC w γ x (Multiset.mem_add.mpr (Or.inr hx))
  have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
  refine ⟨(4 * C).toNat + 1, fun a ha => ?_⟩
  have hta : (a : ℤ) ≤ ((t * a : ℕ) : ℤ) := by
    push_cast; nlinarith [(Nat.cast_nonneg a : (0 : ℤ) ≤ a)]
  have haC : 4 * C < a := by
    have h1 := Int.self_le_toNat (4 * C)
    have h2 : (((4 * C).toNat : ℕ) : ℤ) + 1 ≤ a := by exact_mod_cast ha
    linarith
  have hta0 : (0 : ℤ) ≤ ((t * a : ℕ) : ℤ) := Nat.cast_nonneg _
  have hu : ∀ w w', w ≠ w' → 4 * C < |((t * a : ℕ) : ℤ) * uP w - ((t * a : ℕ) : ℤ) * uP w'| := by
    intro w w' hne
    rw [← mul_sub, abs_mul, abs_of_nonneg hta0]
    have : 1 ≤ |uP w - uP w'| := Int.one_le_abs (sub_ne_zero.mpr (hinj.ne hne))
    nlinarith
  have hU : ∀ w, |((t * a : ℕ) : ℤ) * uP w| ≤ ((t * a : ℕ) : ℤ) * ∑ i, |uP i| := fun w => by
    rw [abs_mul, abs_of_nonneg hta0]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => abs_nonneg (uP i)) (Finset.mem_univ w)) hta0
  refine ⟨(4 * C + 2 * (((t * a : ℕ) : ℤ) * ∑ i, |uP i|) +
    4 * (2 * (m : ℤ) * ((c : ℤ) * N)) * ((c : ℤ) * N)).toNat + 1, fun b hb _ => ?_⟩
  have hbG : 4 * C + 2 * (((t * a : ℕ) : ℤ) * ∑ i, |uP i|) +
      4 * (2 * (m : ℤ) * ((c : ℤ) * N)) * ((c : ℤ) * N) < ((2 * t * b : ℕ) : ℤ) := by
    have h1 := Int.self_le_toNat (4 * C + 2 * (((t * a : ℕ) : ℤ) * ∑ i, |uP i|) +
      4 * (2 * (m : ℤ) * ((c : ℤ) * N)) * ((c : ℤ) * N))
    have h2 : (((4 * C + 2 * (((t * a : ℕ) : ℤ) * ∑ i, |uP i|) +
      4 * (2 * (m : ℤ) * ((c : ℤ) * N)) * ((c : ℤ) * N)).toNat : ℕ) : ℤ) + 1 ≤ b := by exact_mod_cast hb
    have h3 : (b : ℤ) ≤ ((2 * t * b : ℕ) : ℤ) := by
      push_cast; nlinarith [(Nat.cast_nonneg b : (0 : ℤ) ≤ b)]
    linarith
  refine ⟨t * b * (c * N + 2) + 1, fun e he δ₁ δ₂ hδ => ?_⟩
  refine ⟨fun γ x hx y hy => ?_, fun γ x hx y hy => ?_, fun γ => ⟨?_, ?_⟩, fun γ => ?_⟩
  · obtain ⟨h1, h2⟩ := TwistedWeightBlockBounds.bound_tw (fun w => μ w γ) (νAl γ) _ C _ (hM γ) (hT γ) hU x hx
    obtain ⟨h3, h4⟩ := TwistedWeightBlockBounds.bound_tw (fun w => μ w γ) (νAl γ) _ C _ (hM γ) (hT γ) hU y hy
    have : |x - y| ≤ 4 * C + 2 * (((t * a : ℕ) : ℤ) * ∑ i, |uP i|) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · obtain ⟨h1, h2⟩ := TwistedWeightBlockBounds.bound_tw (fun w => μ' w γ) (νAl γ) _ C _ (hM' γ) (hT γ) hU x hx
    obtain ⟨h3, h4⟩ := TwistedWeightBlockBounds.bound_tw (fun w => μ' w γ) (νAl γ) _ C _ (hM' γ) (hT γ) hU y hy
    have : |x - y| ≤ 4 * C + 2 * (((t * a : ℕ) : ℤ) * ∑ i, |uP i|) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · exact TwistedWeightBlockBounds.nodup_tw (fun w => μ w γ) (νAl γ) _ C (hM γ) (hT γ) (fun w => (hnd w γ).1) hu
  · exact TwistedWeightBlockBounds.nodup_tw (fun w => μ' w γ) (νAl γ) _ C (hM' γ) (hT γ) (fun w => (hnd w γ).2) hu
  · rw [hδ γ]
    have h1 : e ≤ t * e := Nat.le_mul_of_pos_left e ht
    have h2 : c * N * (2 * t * b) + 2 * (2 * t * b) < 2 * (t * e) := by nlinarith
    exact_mod_cast h2

end LocalPairNumericalBounds
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace LocalPairStatements

theorem localPairFin_of_pairLoc {p : ℕ} [Fact p.Prime] (hP : SemistableCompatibility.I.T.PairLoc p) : LocalPairFin p := LocalPairFinSpecialisation.localPairFin_of_pairLoc_aux hP

theorem localPairNumericalHyp_holds : LocalPairNumericalHyp := LocalPairNumericalBounds.localPairNumericalHyp_aux

end LocalPairStatements
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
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

namespace SymPowerBlockMove
variable {p n : ℕ} [Fact p.Prime]

open DeRhamReciprocity.N.CosetRepresentativeAscent

theorem mvS : SymPowerBlockMoveStatement.MvS := by
  intro hI p n c s _ K Y L M M₀ r σ B₀ k Ub Uw hr hKL hKM fl lab fY
  have fL := fl.fdL
  have fM := fl.fdM
  have LM : L ≤ M := DeRhamReciprocity.N.GaloisChainAscent.le_of_tower₇ fl.twr
  have := fd_fin fM
  have := fY
  have fN : FiniteDimensional ℚ (M ⊔ Y : Fld) := inferInstance
  obtain ⟨Z, avZ, hNZ, hZ⟩ := hI.old.sharedTransfer.frattiniAvoidField₂ p L Empty (fun _ => 0) (fun i => i.elim) (M ⊔ Y) fL (fun i => i.elim) fN
  refine ⟨Z, avZ, le_sup_right.trans hNZ, le_sup_left.trans hNZ, fun Y' L' hZY hLL => ?_⟩
  have LL : L ≤ L' := DeRhamReciprocity.N.GaloisChainAscent.chain_le hLL.chain
  have fL' := hLL.fd
  have YY : Y ≤ Y' := (le_sup_right.trans hNZ).trans hZY
  have MY : M ≤ Y' := (le_sup_left.trans hNZ).trans hZY
  obtain ⟨σ', rps', hσ⟩ := exists_rps_sup_of_disj fl.cosetRepresentatives LL MY hLL.disj
  have gal := galOver_L fl.gal LL
  have hKL' := ext_L hKL hLL YY
  have fML : Fd (M ⊔ L') := PolarisedDeformation.hf.fd_sup fL fM fL' LM LL
  have KL : K ≤ L := DeRhamReciprocity.N.GaloisChainAscent.chain_le hKL.chain
  refine ⟨σ', hσ, hKL', ext_M hKM hKL' hLL fL fM LM LL MY YY gal, ?_,
    FrameLabelBaseChange.labelledPlacesWithP_compositum hI.old.jordanTypeFirst hI.jordanTypeAtP lab (TowerNormalityConjugate.isRep_mono hr (Gal_anti KL)) fL fL' LL fM fML hσ⟩
  refine ⟨fL', fML, fun z hz => LL (fl.mu z hz), DeRhamReciprocity.N.GaloisChainAscent.tower_sup_of_le fL fL' LL fl.twr, gal,
    galOver_realSubfield_sup_of_le fl.gal' fL' LL, rps', ?_, fl.np, ?_⟩
  · intro g hg
    obtain ⟨h0, ⟨h0L, h0e⟩, hm⟩ := fl.cyc g (Gal_anti LL hg)
    obtain ⟨h, hh, he, hN, -⟩ := hZ L' LL (fd_fin fL') (PolarisedDeformation.hf.disj_mono hLL.disj hZY) h0 h0L
    refine ⟨h, ⟨hh, he.trans h0e⟩, mem_Gal_sup.2 ⟨?_, mul_mem (inv_mem hh) hg⟩⟩
    simpa [mul_assoc] using mul_mem (Gal_anti le_sup_left hN) hm
  · intro P hP h
    obtain ⟨a, b⟩ := fl.spl P hP h
    exact ⟨PolarisedDeformation.hu.spl_mono fL fL' LL a,
      fun x hx => mem_Gal_sup.2 ⟨b (PolarisedDeformation.hu.loc_anti LL P hx), (Subgroup.mem_inf.1 hx).2⟩⟩

end SymPowerBlockMove
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace DeRhamBaseFrame

theorem baseFrameExists_holds : BaseFrameExists := SymPowerBlockInduction.baseFrameExists_of SymPowerBlockMove.mvS

end DeRhamBaseFrame
namespace SymPowerBlockMoveStatement

theorem mvS_holds : MvS := SymPowerBlockMove.mvS

end SymPowerBlockMoveStatement
end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW StBase)
open RegularReciprocity (W0)
namespace WeightGapSeparation

theorem nodup_sumM_of_separated {s t : Multiset ℤ} {C : ℤ} (hs : s.Nodup) (ht : t.Nodup) (hC : ∀ a ∈ s, |a| ≤ C)
    (hg : ∀ b ∈ t, ∀ b' ∈ t, b ≠ b' → 2 * C < |b - b'|) : (multisetSumset s t).Nodup := by
  refine MultisetSumMembership.nodup_sumset_of_injective hs ht fun a ha a' ha' b hb b' hb' he => ?_
  by_cases hbb : b = b'
  · subst hbb; omega
  · have h1 := hg b hb b' hb' hbb
    have h2 := WeightSpread.abs_sub_le_two_mul (hC a ha) (hC a' ha')
    have : b - b' = a' - a := by omega
    rw [this, abs_sub_comm] at h1
    omega

theorem gap_sum {s t : Multiset ℤ} {κ C : ℤ} (hs : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' → κ < |a - a'|) (hC : ∀ a ∈ s, |a| ≤ C)
    (hg : ∀ b ∈ t, ∀ b' ∈ t, b ≠ b' → κ + 2 * C < |b - b'|) :
    ∀ x ∈ multisetSumset s t, ∀ y ∈ multisetSumset s t, x ≠ y → κ < |x - y| := by
  intro x hx y hy hne
  obtain ⟨a, ha, b, hb, rfl⟩ := WeightSpread.exists_add_of_mem_sumset hx
  obtain ⟨a', ha', b', hb', rfl⟩ := WeightSpread.exists_add_of_mem_sumset hy
  by_cases hbb : b = b'
  · subst hbb
    have := hs a ha a' ha' (by intro h; exact hne (by rw [h]))
    have e : a + b - (a' + b) = a - a' := by ring
    rw [e]; exact this
  · have h1 := hg b hb b' hb' hbb
    have h2 := WeightSpread.abs_sub_le_two_mul (hC a ha) (hC a' ha')
    have e : a + b - (a' + b') = (b - b') - (a' - a) := by ring
    rw [e]
    have h3 := abs_sub_abs_le_abs_sub (b - b') (a' - a)
    rw [abs_sub_comm a' a] at h3
    linarith

theorem abs_le_of_mem_sumset {s t : Multiset ℤ} {C C' : ℤ} (hs : ∀ a ∈ s, |a| ≤ C) (ht : ∀ b ∈ t, |b| ≤ C') :
    ∀ x ∈ multisetSumset s t, |x| ≤ C + C' := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := WeightSpread.exists_add_of_mem_sumset hx
  exact (abs_add_le a b).trans (add_le_add (hs a ha) (ht b hb))

theorem abs_bd (s : Multiset ℤ) : ∃ C : ℤ, 0 ≤ C ∧ ∀ x ∈ s, |x| ≤ C :=
  ⟨(s.map abs).sum, Multiset.sum_nonneg fun y hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    exact abs_nonneg z, fun x hx => Multiset.single_le_sum (fun y hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    exact abs_nonneg z) _ (Multiset.mem_map_of_mem abs hx)⟩

theorem card_pi_curveFirstExponents (n s : ℕ) (k : Fin s → ℕ) (hn : 1 ≤ n) :
    Fintype.card (∀ t : Fin (s + 1), Fin (curveFirstExponents n k t + 1)) = n * ∏ t, (k t + 1) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_succ]
  simp only [curveFirstExponents, Fin.cons_zero, Fin.cons_succ]
  rw [Nat.sub_add_cancel hn]

theorem wTh_zero {p n : ℕ} [Fact p.Prime] (D : DeRhamFrameParameters p n) : DeRhamInducedPairSetup.thetaCharacterWeight D 0 0 0 = fun _ => 0 := by
  funext j; simp [DeRhamInducedPairSetup.thetaCharacterWeight]

theorem exists_bound_inducedPair_weights {p n : ℕ} [Fact p.Prime] (D : DeRhamFrameParameters p n) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ j, ∀ x ∈ DeRhamInducedPairSetup.muZ D 0 0 0 j, |x| ≤ C := by
  refine ⟨∑ a : (∀ t : Fin (D.s + 1), Fin (curveFirstExponents n D.k t + 1)),
    |∑ t, (((curveFirstExponents n D.k t : ℤ) - ((a t : ℕ) : ℤ)) * D.ab t + ((a t : ℕ) : ℤ) * D.bb t)|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j x hx => ?_⟩
  simp only [DeRhamInducedPairSetup.muZ, wTh_zero, symPowerProductWeights₂, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hx
  obtain ⟨a, rfl⟩ := hx
  simp only [zero_add]
  exact Finset.single_le_sum (f := fun a : (∀ t : Fin (D.s + 1), Fin (curveFirstExponents n D.k t + 1)) =>
    |∑ t, (((curveFirstExponents n D.k t : ℤ) - ((a t : ℕ) : ℤ)) * D.ab t + ((a t : ℕ) : ℤ) * D.bb t)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

end WeightGapSeparation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
