import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.TensorPurity
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup

def TwistedRepOverCompositum : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ),
  CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q →
  IsRep (Gal (M ⊔ Q.L₂)) (xTw Q k) ∧ AutomorphyLifting.UnrAe (M ⊔ Q.L₂) (xTw Q k) ∧
    (∃ α : Cusp (M ⊔ Q.L₂ : Fld) (Fin Q.d), Aut (M ⊔ Q.L₂) ι Q.u₀ (nuTw Q k) (xTw Q k) α ∧ IsSphericalOverP p α) ∧
    IsPotCrystallineWithWeights (M ⊔ Q.L₂) (nuTw Q k) (xTw Q k) ∧ IsStronglyCyclotomicIrreducible (M ⊔ Q.L₂) (xTw Q k) ∧ TensorPreservesIrreducible (M ⊔ Q.L₂) (xTw Q k) r ∧
    ∀ l, TensorPreservesIrreducible (M ⊔ Q.L₂) (xTw Q k) (τ l)
def InducedTensorRep : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ) (C : ℤ),
  CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → UntwistedWeightBound μ Q C → 4 * C < (k * D.t : ℤ) →
  IsRep (Gal (M ⊔ Q.L₂)) (xTw Q k) → AutomorphyLifting.UnrAe (M ⊔ Q.L₂) (xTw Q k) → IsPotCrystallineWithWeights (M ⊔ Q.L₂) (nuTw Q k) (xTw Q k) →
  TensorPreservesIrreducible (M ⊔ Q.L₂) (xTw Q k) r →
  ∃ ρ : Rep (D.c * (n * Q.d)) (Ol p), IsInducedInBasis Q.L₂ (M ⊔ Q.L₂) Q.σ₂ Q.eN (tn r (xTw Q k)) ρ ∧ IsRep (Gal Q.L₂) ρ ∧
    AutomorphyLifting.UnrAe Q.L₂ ρ ∧ IsPotCrystallineWithWeights Q.L₂ (muRho μ Q k) ρ ∧ IsIrreducibleOnCyclotomicTower Q.L₂ ρ
def InducedRepLocalCharacter : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ) (ρ : Rep (D.c * (n * Q.d)) (Ol p)) (Z : Rep (n * Q.d) (Ol p))
  (B : Rep (D.c * (n * Q.d)) (Ol p)), CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → CrystallineInducedPair r M Q k ρ Z B →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ x, HasJordanCharacter Q.L₂ P r x →
    HasJordanCharacter Q.L₂ P ρ (∑ i, multisetSumset x (wz D.Uw (kw D.s) ((Q.σ₂ i)⁻¹ • P)))
def BlockLocalCharacter : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p))
  (Q : CrystallineInductionData p n D) [NumberField (M ⊔ Q.L₁ : Fld)] [NumberField Q.L₂] [NumberField (M ⊔ Q.L₂ : Fld)] (k : ℕ) (ρ : Rep (D.c * (n * Q.d)) (Ol p)) (Z : Rep (n * Q.d) (Ol p))
  (B : Rep (D.c * (n * Q.d)) (Ol p)), CrystallineInductionFacts ι K Y Y' μ r L M σ κ τ Q → CrystallineInducedPair r M Q k ρ Z B →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → HasJordanCharacter Q.L₂ P B (∑ i, wz D.Ub (kb n D.s) ((Q.σ₂ i)⁻¹ • P))

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup

namespace ShiftedWeightsNodup
variable {p n : ℕ} [Fact p.Prime] {D : CrystallineFrameParameters p}

theorem nodup_sum_shift {I : Type} [Fintype I] (W : Multiset ℤ) (s : I → ℤ) (C : ℤ) (hW : W.Nodup)
    (hC : ∀ x ∈ W, |x| ≤ C) (hs : ∀ i i', i ≠ i' → 2 * C < |s i - s i'|) :
    (∑ i, W.map (· + s i)).Nodup := by
  have key : ∀ S : Finset I, (∑ i ∈ S, W.map (· + s i)).Nodup := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Multiset.nodup_add]
      refine ⟨Multiset.Nodup.map (fun x y h => by simpa using h) hW, ih, ?_⟩
      rw [Multiset.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi, hxi⟩ := Multiset.mem_sum.mp hx'
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨w', hw', he⟩ := Multiset.mem_map.mp hxi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have h1 := hs a i hne
      have h2 := hC w hw
      have h3 := hC w' hw'
      have : s a - s i = w' - w := by linarith
      rw [this] at h1
      rw [abs_le] at h2 h3
      rw [lt_abs] at h1
      omega
  exact key Finset.univ

theorem productWeights_eq_shift (Q : CrystallineInductionData p n D) (k : ℕ) (j : Qb →+* Ql p) :
    muZ Q k j = (muZ Q 0 j).map (· + (k * D.t : ℤ) * D.b j) := by
  simp only [muZ, symPowerProductWeights₂, Multiset.map_map]
  congr 1
  funext x
  simp only [Function.comp, Nat.cast_zero, zero_mul, zero_add]
  ring

theorem productWeights_zero_eq_of_embedding (Q : CrystallineInductionData p n D) (j j' : Qb →+* Ql p) : muZ Q 0 j = muZ Q 0 j' := by
  simp [muZ, symPowerProductWeights₂]

theorem nodup_productWeights_zero (Q : CrystallineInductionData p n D) (j : Qb →+* Ql p)
    (h : (symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (kb n D.s) j).Nodup) : (muZ Q 0 j).Nodup := by
  simpa [muZ] using h

theorem nodup_muBk_of_nodup_muZ (Q : CrystallineInductionData p n D) (k : ℕ) (C : ℤ) (h0 : 0 ≤ C) (hC : ∀ j, ∀ x ∈ muZ Q 0 j, |x| ≤ C)
    (hk : 4 * C < (k * D.t : ℤ)) (hs : ∀ j : Qb →+* Ql p, Function.Injective fun i => D.b (j.comp (Q.σ₂ i : Qb →+* Qb)))
    (hn : ∀ j, (muZ Q 0 j).Nodup) (j : Qb →+* Ql p) : (crystallineBlockWeights Q k j).Nodup := by
  have e : crystallineBlockWeights Q k j = ∑ i, (muZ Q 0 j).map (· + (k * D.t : ℤ) * D.b (j.comp (Q.σ₂ i : Qb →+* Qb))) := by
    simp only [crystallineBlockWeights, inducedWeights]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [productWeights_eq_shift, productWeights_zero_eq_of_embedding Q _ j]
  rw [e]
  refine nodup_sum_shift _ _ C (hn j) (hC j) fun i i' hii => ?_
  have hb : D.b (j.comp (Q.σ₂ i : Qb →+* Qb)) - D.b (j.comp (Q.σ₂ i' : Qb →+* Qb)) ≠ 0 :=
    sub_ne_zero.mpr fun h => hii (hs j h)
  have h1 := Int.one_le_abs hb
  have hkt : (0 : ℤ) ≤ (k * D.t : ℤ) := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hkt]
  nlinarith

theorem rep_mono {m : ℕ} {H H' : Subgroup G} (h : H' ≤ H) {ρ : Rep m (Ol p)} (hr : IsRep H ρ) : IsRep H' ρ :=
  ⟨fun a ha b hb => hr.1 a (h ha) b (h hb), hr.2.mono fun _ hx => h hx⟩

theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := CharactersWithLocalConditions.Gal_anti h

end ShiftedWeightsNodup
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup

namespace InducedRepMonodromyAssembly
open ShiftedWeightsNodup

theorem crystallineInducedRep_of (hx : TwistedRepOverCompositum) (hr : InducedTensorRep) : CrystallineInducedRep := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k C hS hW hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx p n ι K Y Y' μ r D L M σ κ J e τ Q k hS
  obtain ⟨ρ, a, b, c, d, f⟩ := hr p n ι K Y Y' μ r D L M σ κ J e τ Q k C hS hW hk h1 h2 h4 h6
  exact ⟨ρ, a, b, c, d, f, h1, h3, h4, h5, h6, h7⟩

theorem crystallineInducedMonodromy_of (hR : InducedRepLocalCharacter) (hB : BlockLocalCharacter) : CrystallineInducedMonodromy := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k ρ Z B hS hP P hPm hp
  have inn := hS.inn
  have fr := hS.fr₂
  have hKL : K ≤ Q.L₂ := inn.sharedTransfer.avoidFieldsTransfer.2.2.2.1 K Q.L₂ Y fr.extL
  have rl : IsRep (loc Q.L₂ P) r := rep_mono (inf_le_right.trans (gal_anti hKL)) hS.hr.rep
  obtain ⟨β, hβ⟩ := (inn.jordanTypeFirst p).1 n Q.L₂ P r hS.fd₂ hPm hp rl
  have hx : HasJordanCharacter Q.L₂ P r (blockWeights₃ β) := ⟨β, hβ, rfl⟩
  have h1 := hR p n ι K Y Y' μ r D L M σ κ J e τ Q k ρ Z B hS hP P hPm hp _ hx
  have h2 := hB p n ι K Y Y' μ r D L M σ κ J e τ Q k ρ Z B hS hP P hPm hp
  rw [← fr.lab.tc P hPm hp _ hx] at h2
  exact (inn.jordanTypeHypothesis inn.jordanTypeFirst inn.lefschetzClebschGordan p Q.L₂ P hS.fd₂ hPm hp).2.1 _ ρ B _ (rep_mono inf_le_right hP.2.1)
    (rep_mono inf_le_right hP.2.2.2.2.2) h1 h2

end InducedRepMonodromyAssembly
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup

namespace TwistedTensorRep
open ShiftedWeightsNodup
variable {p : ℕ} [Fact p.Prime]

theorem tensor_twist_apply {m d : ℕ} (σ : Rep d (Ol p)) (r : Rep m (Ol p)) (θ : G → (Ol p)ˣ) (g : G) :
    tn σ (TensorProductLifting.tw r θ) g = TensorProductLifting.tw (tn σ r) θ g := by
  apply Units.ext
  ext i j
  simp [tn, TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul, Matrix.kroneckerMap_apply, Matrix.GeneralLinearGroup.kronecker]
  ring

end TwistedTensorRep
open ShiftedWeightsNodup TwistedTensorRep

theorem twistedRepOverCompositum_holds : TwistedRepOverCompositum := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k hS
  have inn := hS.inn
  have tl := inn.sharedTransfer
  have fr := hS.fr₂
  have xp := hS.xp
  have le12 : (M ⊔ Q.L₁ : Fld) ≤ M ⊔ Q.L₂ := sup_le_sup_left hS.le₂ M
  have fM : FiniteDimensional ℚ (M ⊔ Q.L₂ : Fld) := inferInstance
  have fdM := fr.splitFieldPair₃.fdM
  obtain ⟨χ, hχ, hχs⟩ := fr.chf.aut k
  have hθ := hχ.att.1
  have hX : IsRep (Gal (M ⊔ Q.L₂)) Q.X₀ := rep_mono (gal_anti le12) hS.repX
  have PL := (inn.weightsSymmetricTwistProductHyp tl.relT p (M ⊔ Q.L₂) fdM).2.1 Q.d Q.X₀ (D.φ k) Q.ν₀ (fun j => (k * D.t : ℤ) * D.b j) hX hθ
  obtain ⟨α, hα, hαs⟩ := xp.aut
  have hd : 0 < Q.d := by rw [hS.dX]; exact Finset.prod_pos fun t _ => Nat.succ_pos _
  have irr : Irr (Gal (M ⊔ Q.L₂)) (gen Q.X₀) := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.irreducible_of_irreducible_cyclotomicTower (xp.str _ le12 fM)
  have uX : AutomorphyLifting.UnrAe (M ⊔ Q.L₂) Q.X₀ := by
    obtain ⟨B, hB⟩ := hα.att.2
    exact ⟨B, fun P hP ho g hg => (hB P hP ho).2.1 g (inf_le_inf_left _ (gal_anti le12) hg)⟩
  have uθ : AutomorphyLifting.UnrAe (M ⊔ Q.L₂) (c1 (D.φ k)) := by
    obtain ⟨B, hB⟩ := hχ.att.2
    exact ⟨B, fun P hP ho => (hB P hP ho).2.1⟩
  have pX : IsPotCrystallineWithWeights (M ⊔ Q.L₂) Q.ν₀ Q.X₀ := ((tl.relT p Q.d (M ⊔ Q.L₁) Q.X₀ Q.X₀ Q.ν₀ hS.fr₁.splitFieldPair₃.fdM hS.repX
    hS.repX xp.pcr xp.pcr (fun _ _ _ _ _ => Relation.ReflTransGen.refl)).1 _ le12 fdM).1
  obtain ⟨π', hπ', hπ's⟩ := tl.bc p Q.d ι (M ⊔ Q.L₁) (M ⊔ Q.L₂) Q.u₀ Q.ν₀ Q.X₀ α hd hS.fr₁.splitFieldPair₃.fdM fdM le12 hα irr
  obtain ⟨π'', hπ'', hπ''s⟩ := inn.twistDatum₃ p Q.d ι (M ⊔ Q.L₂) Q.u₀ 0 Q.ν₀ (fun j => (k * D.t : ℤ) * D.b j) Q.X₀ (D.φ k)
    π' χ hd fdM hπ' hχ irr
  rw [add_zero] at hπ''
  refine ⟨PL.1, PL.2.1 uX uθ, ⟨π'', hπ'', fun P hP hpP => hπ''s P hP (hπ's P hP (hαs P hP hpP)) (hχs P hP hpP)⟩,
    PL.2.2.1 pX (fr.chf.pcr k), fun N hN fN => (PL.2.2.2.1 N hN).mpr (xp.str N (le12.trans hN) fN),
    PL.2.2.2.2 n r ⟨tensor_twist_apply r Q.X₀ (D.φ k), fun N hN fN => hS.freeR N (le12.trans hN) fN⟩,
    fun l => PL.2.2.2.2 _ (τ l) ⟨tensor_twist_apply (τ l) Q.X₀ (D.φ k), fun N hN fN => (xp.free l) N (le12.trans hN) fN⟩⟩
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup

namespace InducedTensorWeights
open ShiftedWeightsNodup
variable {p : ℕ} [Fact p.Prime]

theorem sumset_shift_right (s t : Multiset ℤ) (c : ℤ) : multisetSumset s (t.map (· + c)) = (multisetSumset s t).map (· + c) := by
  simp only [multisetSumset, Multiset.map_bind, Multiset.map_map]
  congr 1
  funext a
  congr 1
  funext y
  simp [add_assoc]

theorem card_sumset_eq_mul (s t : Multiset ℤ) : (multisetSumset s t).card = s.card * t.card := by
  simp [multisetSumset, Multiset.card_bind]

theorem nodup_sumset_of_gap (s t : Multiset ℤ) (κ : ℤ) (hs : s.Nodup) (ht : t.Nodup)
    (hsp : ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ κ) (hg : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → κ < |x - y|) : (multisetSumset s t).Nodup := by
  unfold multisetSumset
  rw [Multiset.nodup_bind]
  refine ⟨fun a _ => ht.map fun x y h => by simpa using h, Multiset.Nodup.pairwise (fun a ha b hb hab => ?_) hs⟩
  show Disjoint _ _
  rw [Multiset.disjoint_left]
  intro z hz hz'
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨y', hy', he⟩ := Multiset.mem_map.mp hz'
  have hne : y ≠ y' := fun h => hab (by subst h; linarith)
  have h1 := hg y hy y' hy' hne
  have h2 := hsp b hb a ha
  have : y - y' = b - a := by linarith
  rw [this] at h1
  linarith

theorem nodup_sum_shift' {I : Type} [Fintype I] (W : I → Multiset ℤ) (s : I → ℤ) (C : ℤ) (hW : ∀ i, (W i).Nodup)
    (hC : ∀ i, ∀ x ∈ W i, |x| ≤ C) (hs : ∀ i i', i ≠ i' → 2 * C < |s i - s i'|) :
    (∑ i, (W i).map (· + s i)).Nodup := by
  have key : ∀ S : Finset I, (∑ i ∈ S, (W i).map (· + s i)).Nodup := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Multiset.nodup_add]
      refine ⟨Multiset.Nodup.map (fun x y h => by simpa using h) (hW a), ih, ?_⟩
      rw [Multiset.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi, hxi⟩ := Multiset.mem_sum.mp hx'
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨w', hw', he⟩ := Multiset.mem_map.mp hxi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have h1 := hs a i hne
      have h2 := hC a w hw
      have h3 := hC i w' hw'
      have : s a - s i = w' - w := by linarith
      rw [this] at h1
      rw [abs_le] at h2 h3
      rw [lt_abs] at h1
      omega
  exact key Finset.univ

theorem tensor_apply_eq_one_of_both {m d : ℕ} (r : Rep m (Ol p)) (X : Rep d (Ol p)) (g : G) (h1 : r g = 1) (h2 : X g = 1) :
    tn r X g = 1 := by
  apply Units.ext
  simp [tn, h1, h2, Matrix.GeneralLinearGroup.kronecker]

end InducedTensorWeights
open ShiftedWeightsNodup InducedTensorWeights

theorem inducedTensorRep_holds : InducedTensorRep := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k C hS hW hk hX uX pX hF
  have inn := hS.inn
  have tl := inn.sharedTransfer
  have fr := hS.fr₂
  have xp := hS.xp
  have fM : FiniteDimensional ℚ (M ⊔ Q.L₂ : Fld) := inferInstance
  have fdM := fr.splitFieldPair₃.fdM
  have hKM : K ≤ (M ⊔ Q.L₂ : Fld) := tl.avoidFieldsTransfer.2.2.2.1 K _ Y fr.extM
  have hr : IsRep (Gal (M ⊔ Q.L₂)) r := rep_mono (gal_anti hKM) hS.hr.rep
  have hZ : IsRep (Gal (M ⊔ Q.L₂)) (tn r (xTw Q k)) := PolarisedDeformation.kf.isRep_tensorRep_of_isRep hr hX
  have iL := inn.indL tl.win.basic tl.win.hodge tl.brG tl.relT p _ _ Q.L₂ (M ⊔ Q.L₂) (Fin D.c) Q.σ₂ D.B₀ Q.eN _
    fr.splitFieldPair₃ hZ
  obtain ⟨ρ, hρ, hρr⟩ := iL.1
  have I2 := iL.2 ρ hρ hρr
  have uZ : AutomorphyLifting.UnrAe (M ⊔ Q.L₂) (tn r (xTw Q k)) := by
    obtain ⟨B, hB⟩ := hS.hr.unr
    obtain ⟨B', hB'⟩ := uX
    exact ⟨B ∪ B', fun P hP hO g hg => tensor_apply_eq_one_of_both r _ g
      (hB P hP (fun q hq => hO q (Finset.mem_union_left _ hq)) g (inf_le_inf_left _ (gal_anti hKM) hg))
      (hB' P hP (fun q hq => hO q (Finset.mem_union_right _ hq)) g hg)⟩
  have prK := tl.relT p n K r r μ hS.hr.fd hS.hr.rep hS.hr.rep hS.hr.pcr hS.hr.pcr
    (fun _ _ _ _ _ => Relation.ReflTransGen.refl)
  have prM := (prK.1 _ hKM fdM).1
  have pZ : IsPotCrystallineWithWeights (M ⊔ Q.L₂) (fun j => multisetSumset (μ j) (nuTw Q k j)) (tn r (xTw Q k)) :=
    ((tl.relT p n _ r r μ fdM hr hr prM prM (fun _ _ _ _ _ => Relation.ReflTransGen.refl)).2.1 _ _ _ hX pX).1
  have nd0 : ∀ j, (multisetSumset (μ j) (Q.ν₀ j)).Nodup := fun j =>
    nodup_sumset_of_gap _ _ Q.κ₁ (hS.hr.reg j).1 (hS.rX j).1 (hS.κ₁.2 j) (fun x hx y hy hxy => xp.gap j x hx y hy hxy)
  have shift : ∀ j, multisetSumset (μ j) (nuTw Q k j) = (multisetSumset (μ j) (Q.ν₀ j)).map (· + (k * D.t : ℤ) * D.b j) :=
    fun j => sumset_shift_right _ _ _
  have reg : DworkFamily.IsRegularHodgeTate (n * Q.d) (fun j => multisetSumset (μ j) (nuTw Q k j)) := fun j => by
    simp only [shift j]
    exact ⟨(nd0 j).map fun x y h => by simpa using h,
      by rw [Multiset.card_map, card_sumset_eq_mul, (hS.hr.reg j).2, (hS.rX j).2]⟩
  have nodR : ∀ j, (inducedWeights Q.σ₂ (fun j => multisetSumset (μ j) (nuTw Q k j)) j).Nodup := fun j => by
    simp only [inducedWeights, shift]
    refine nodup_sum_shift' (fun i => multisetSumset (μ (j.comp (Q.σ₂ i : Qb →+* Qb))) (Q.ν₀ (j.comp (Q.σ₂ i : Qb →+* Qb))))
      (fun i => (k * D.t : ℤ) * D.b (j.comp (Q.σ₂ i : Qb →+* Qb))) C (fun i => nd0 _) (fun i => (hW.2 _).1)
      fun i i' hii => ?_
    have hb : D.b (j.comp (Q.σ₂ i : Qb →+* Qb)) - D.b (j.comp (Q.σ₂ i' : Qb →+* Qb)) ≠ 0 :=
      sub_ne_zero.mpr fun h => hii (fr.sgn.1 j h)
    have h1 := Int.one_le_abs hb
    have hkt : (0 : ℤ) ≤ (k * D.t : ℤ) := by positivity
    have h0 := hW.1
    show 2 * C < |(k * D.t : ℤ) * _ - (k * D.t : ℤ) * _|
    rw [← mul_sub, abs_mul, abs_of_nonneg hkt]
    nlinarith
  have irZ : IsIrreducibleOnCyclotomicTower (M ⊔ Q.L₂) (tn r (xTw Q k)) := hF _ le_rfl fM (hS.hr.irr _ hKM fM fr.extM.disj)
  have hd : 0 < n * Q.d := Nat.mul_pos (by have := hS.hr.one; omega)
    (by rw [hS.dX]; exact Finset.prod_pos fun t _ => Nat.succ_pos _)
  exact ⟨ρ, hρ, hρr, I2.1 uZ, I2.2.1 _ pZ, I2.2.2.1 _ hd uZ pZ reg nodR irZ⟩

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup
open ShiftedWeightsNodup

theorem ioBlk_holds : CrystallineInducedBlock := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k C hS hW hk
  have fr := hS.fr₂
  have inn := hS.inn
  have tl := inn.sharedTransfer
  obtain ⟨χ, hχ, hχs⟩ := fr.chf.aut k
  have hθ : IsRep (Gal (M ⊔ Q.L₂)) (c1 (D.φ k)) := hχ.att.1
  have hY : ∀ t, IsRep (Gal (M ⊔ Q.L₂)) (D.Yb t) := fun t => (fr.blk t).2.choose_spec.aut.att.1
  obtain ⟨⟨Z, hZ, hZr, B, hB, hBr⟩, -⟩ := inn.repC p (D.s + 1) (n * Q.d) (D.c * (n * Q.d)) D.c Q.L₂ (M ⊔ Q.L₂)
    (Fin D.c) Q.σ₂ (D.φ k) D.Yb (kb n D.s) Q.eZ Q.eN Q.σ₂ hS.fd₂ le_sup_right inferInstance fr.splitFieldPair₃.cosetRepresentatives hθ hY
  have iL := inn.indL tl.win.basic tl.win.hodge tl.brG tl.relT p _ _ Q.L₂ (M ⊔ Q.L₂) (Fin D.c) Q.σ₂ D.B₀ Q.eN Z
    fr.splitFieldPair₃ hZr
  have hpZ : IsPotCrystallineWithWeights (M ⊔ Q.L₂) (muZ Q k) Z := (inn.weightsSymmetricTwistProductHyp tl.relT p (M ⊔ Q.L₂) fr.splitFieldPair₃.fdM).2.2 (D.s + 1) (n * Q.d)
    (D.φ k) D.Yb (kb n D.s) Q.eZ Z D.ab D.bb (fun j => (k * D.t : ℤ) * D.b j) hθ hY hZr hZ (fr.chf.pcr k)
    (fun t => ⟨(fr.blk t).2.choose_spec.pcr, (fr.blk t).1⟩)
  have hodd : ∃ t, ¬ 2 ∣ kb n D.s t := ⟨Fin.succ ⟨0, fr.s0⟩, by rw [kb, Fin.cons_succ]; norm_num [kw]⟩
  have hnod := nodup_muBk_of_nodup_muZ Q k C hW.1 (fun j => (hW.2 j).2.1) hk fr.sgn.1 (fun j => nodup_productWeights_zero Q j (fr.nod j))
  obtain ⟨Ψ, hΨ, hΨs, hreg, hirr, hgn⟩ := inn.core p (D.s + 1) (n * Q.d) (D.c * (n * Q.d)) ι Q.L₂ (M ⊔ Q.L₂)
    (Fin D.c) Q.σ₂ D.B₀ D.Ub D.Yb (fun t => (fr.blk t).2.choose) D.ab D.bb (D.φ k) χ (fun j => (k * D.t : ℤ) * D.b j)
    (kb n D.s) Q.eZ Q.eN Z B fr.splitFieldPair₃ (fun t => (fr.blk t).2.choose_spec) fr.sep hχ hχs hZ hB hBr hZr hodd
    (fun j => hnod j)
  have hpur : IsPureOverPOpen ι (crystallineExponentSum n D) B := inn.secondBlockPure p (D.s + 1) (n * Q.d) (D.c * (n * Q.d)) ι Q.L₂ (M ⊔ Q.L₂) (Fin D.c)
    Q.σ₂ D.B₀ D.Ub D.Yb (fun t => (fr.blk t).2.choose) D.ab D.bb (D.φ k) χ (fun j => (k * D.t : ℤ) * D.b j)
    (kb n D.s) Q.eZ Q.eN Z B fr.splitFieldPair₃ (fun t => (fr.blk t).2.choose_spec) fr.isPureBlocks hχ hχs hZ hB hBr hZr
  refine ⟨Z, B, hZ, hZr, hB, hBr, hpZ, ⟨Ψ, ?_, hΨs⟩, (iL.2 B hB hBr).2.1 _ hpZ, hreg, hirr, hgn, hpur⟩
  exact hΨ

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup

namespace InducedLocalCharacter
open ShiftedWeightsNodup
variable {p : ℕ} [Fact p.Prime]

theorem blockWeights_sum {I : Type} [Fintype I] (β : I → Multiset ℕ) : blockWeights₃ (∑ i, β i) = ∑ i, blockWeights₃ (β i) := by
  have key : ∀ S : Finset I, blockWeights₃ (∑ i ∈ S, β i) = ∑ i ∈ S, blockWeights₃ (β i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [blockWeights₃]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [blockWeights₃, Multiset.add_bind]
  exact key Finset.univ

theorem hasMonodromyWeights_induced (hj : JTa) {N d : ℕ} {L M : Fld} {P : Ideal Zb} {I : Type} [Fintype I] {σ : I → G}
    {e : Fin N ≃ I × Fin d} {Z : Rep d (Ol p)} {B : Rep N (Ol p)} (x : I → Multiset ℤ) (fL : FiniteDimensional ℚ L)
    (fM : FiniteDimensional ℚ M) (hg : GalOver L M) (hPm : P.IsMaximal) (hp : (p : Zb) ∉ P) (hR : IsCosetRepresentativeSystem L M σ)
    (hI : IsInducedInBasis L M σ e Z B) (hB : IsRep (Gal L) B) (hZ : IsRep (Gal M) Z)
    (h : ∀ i, HasJordanCharacter M ((σ i)⁻¹ • P) Z (x i)) : HasJordanCharacter L P B (∑ i, x i) := by
  choose β hβ hw using h
  refine ⟨∑ i, β i, (hj p).2.2.2.2.2.2 N d L M P I σ e Z B β fL fM hg hPm hp hR hI hB hZ hβ, ?_⟩
  rw [blockWeights_sum]
  exact Finset.sum_congr rfl fun i _ => hw i

end InducedLocalCharacter
open InducedLocalCharacter ShiftedWeightsNodup

theorem blockLocalCharacter_holds : BlockLocalCharacter := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k ρ Z B hS hP P hPm hp
  have inn := hS.inn
  have fr := hS.fr₂
  have fM : FiniteDimensional ℚ (M ⊔ Q.L₂ : Fld) := inferInstance
  have hθ : IsRep (Gal (M ⊔ Q.L₂)) (c1 (D.φ k)) := (fr.chf.aut k).choose_spec.1.att.1
  have hY : ∀ t, IsRep (Gal (M ⊔ Q.L₂)) (D.Yb t) := fun t => (fr.blk t).2.choose_spec.aut.att.1
  refine hasMonodromyWeights_induced inn.jordanTypeFirst _ hS.fd₂ fM fr.splitFieldPair₃.gal hPm hp fr.splitFieldPair₃.cosetRepresentatives hP.2.2.2.2.1 hP.2.2.2.2.2 hP.2.2.2.1 fun i => ?_
  have hm := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.smul_max (Q.σ₂ i)⁻¹ hPm
  have hq := DeRhamReciprocity.F.GaloisTranslatesOfPrimes.prime_not_mem_smul_ideal (Q.σ₂ i)⁻¹ hp
  exact (inn.jordanTypeHypothesis inn.jordanTypeFirst inn.lefschetzClebschGordan p (M ⊔ Q.L₂) _ fM hm hq).2.2.2 (D.s + 1) (n * Q.d) (D.φ k) D.Yb (kb n D.s) Q.eZ Z
    D.Ub hθ hY hP.2.2.2.1 hP.2.2.1 fun t => (fr.blk t).2.choose_spec.nz _ hm hq

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
open InducedPairSetup

namespace LocalCharacterTransport
open ShiftedWeightsNodup
variable {p : ℕ} [Fact p.Prime]

theorem rep_loc {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} (hr : IsRep (Gal K) r) :
    IsRep (loc K P) r := rep_mono (show loc K P ≤ Gal K from inf_le_right) hr

theorem conj_iff {K : Fld} {s : G} (hs : s ∈ Gal K) (g : G) : g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K := by
  refine ⟨fun hg => mul_mem (mul_mem (inv_mem hs) hg) hs, fun hg => ?_⟩
  have h := mul_mem (mul_mem hs hg) (inv_mem hs)
  rwa [show s * (s⁻¹ * g * s) * s⁻¹ = g by group] at h

theorem rep_one {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsHom H r) : r 1 = 1 := by
  have h := hr 1 (one_mem H) 1 (one_mem H)
  rw [one_mul] at h
  exact (mul_eq_left.1 h.symm)

theorem rep_conj {m : ℕ} {K : Fld} {r : Rep m (Ol p)} {s g : G} (hr : IsRep (Gal K) r) (hs : s ∈ Gal K)
    (hg : g ∈ Gal K) : r (s⁻¹ * g * s) = (r s)⁻¹ * r g * r s := by
  have hi : r s⁻¹ = (r s)⁻¹ := by
    have h := hr.1 s⁻¹ (inv_mem hs) s hs
    rw [inv_mul_cancel, rep_one hr.1] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  rw [hr.1 _ (mul_mem (inv_mem hs) hg) _ hs, hr.1 _ (inv_mem hs) _ hg, hi]

theorem isRep_conjRep_of_mem {m : ℕ} {K : Fld} {r : Rep m (Ol p)} {s : G} (hr : IsRep (Gal K) r) (hs : s ∈ Gal K) :
    IsRep (Gal K) (cjR s r) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show r (s⁻¹ * (a * b) * s) = r (s⁻¹ * a * s) * r (s⁻¹ * b * s)
    rw [← hr.1 _ ((conj_iff hs a).1 ha) _ ((conj_iff hs b).1 hb)]
    congr 1
    group
  · have hc : Continuous fun g : G => s⁻¹ * g * s := (continuous_const.mul continuous_id).mul continuous_const
    exact hr.2.comp hc.continuousOn (fun g hg => (conj_iff hs g).1 hg)

theorem hasJordanType_inv_smul (hj : JTa) {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {s : G} {β : Multiset ℕ}
    (fK : FiniteDimensional ℚ K) (hPm : P.IsMaximal) (hp : (p : Zb) ∉ P) (hs : s ∈ Gal K) (hr : IsRep (Gal K) r)
    (h : HasJordanType K P r β) : HasJordanType K (s⁻¹ • P) r β := by
  have hskp : s ∈ Gal (kp K) := gal_anti inf_le_left hs
  rw [(hj p).2.2.2.1 m K P r s fK hPm hp hskp (conj_iff hs) β]
  have rc := isRep_conjRep_of_mem hr hs
  obtain ⟨β', hβ'⟩ := (hj p).1 m K P (cjR s r) fK hPm hp (rep_loc rc)
  have hM : MonEq K P r (cjR s r) := by
    refine ⟨K, gen r s, fK, fun g hg => ?_⟩
    show gen r g = gen r s * gen r (s⁻¹ * g * s) * (gen r s)⁻¹
    simp only [gen]
    rw [rep_conj hr hs hg.2, map_mul, map_mul, map_inv]
    group
  rw [((hj p).2.1 m K P r (cjR s r) β β' fK hPm hp (rep_loc hr) (rep_loc rc) h hβ').2 hM]
  exact hβ'

theorem hasMonodromyWeights_inv_smul (hj : JTa) {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {s : G} {x : Multiset ℤ}
    (fK : FiniteDimensional ℚ K) (hPm : P.IsMaximal) (hp : (p : Zb) ∉ P) (hs : s ∈ Gal K) (hr : IsRep (Gal K) r)
    (h : HasJordanCharacter K P r x) : HasJordanCharacter K (s⁻¹ • P) r x :=
  let ⟨β, hβ, hw⟩ := h
  ⟨β, hasJordanType_inv_smul hj fK hPm hp hs hr hβ, hw⟩

theorem hasMonodromyWeights_mono (hj : JTa) {m : ℕ} {K L : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {x : Multiset ℤ}
    (fK : FiniteDimensional ℚ K) (hKL : K ≤ L) (fL : FiniteDimensional ℚ L) (hPm : P.IsMaximal) (hp : (p : Zb) ∉ P)
    (hr : IsRep (Gal K) r) (h : HasJordanCharacter K P r x) : HasJordanCharacter L P r x :=
  let ⟨β, hβ, hw⟩ := h
  ⟨β, ((hj p).2.2.1 m K L P r β fK hKL fL hPm hp (rep_loc hr)).1 hβ, hw⟩

end LocalCharacterTransport
end DeRhamReciprocity.N
end
end
