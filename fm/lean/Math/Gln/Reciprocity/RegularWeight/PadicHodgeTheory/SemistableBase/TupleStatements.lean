import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.ExteriorPowerPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.CoefficientExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.PeriodSupport
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.SemistablePoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.WeilDeligneFrobenius
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace TupleBaseConditions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TupleExactOrder : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n₀ m G : ℕ) (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)
  (lam : Sg E → Fin m → ℕ) (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (f : ℕ) [NeZero f]
  (ε : ZMod f → AinfWithCoefficients p (OE E)) (α : ZMod f → Fin m → OE E) (ν : ZMod f → Matrix (Fin m) (Fin m) (OE E))
  (cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i) (i : ℕ) (hi : i ≤ n₀ * m) (σ : Sg E) (w : BmaxPlusWithCoefficients p (OE E)) (K : ℕ),
  SemistableCompatibility.OrdMono o → SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs →
  (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun j : Fin m => j.val * G) →
  (∀ σ i hi, ∀ l ∈ (cs σ i hi).1, ∀ l' ∉ (cs σ i hi).1, lam σ l < lam σ l') →
  ¬ xiD p (OE E) ^ (K + 1) ∣ xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) * iota p (OE E) w →
  ∃ s : Sub (n₀ * m) i, ¬ xiD p (OE E) ^ (K + (∑ a, G * (BlockPositionCount.cnt o i a * (BlockPositionCount.cnt o i a - 1) / 2)) + 1) ∣
    xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) *
      iota p (OE E) (cmp i (BlockCopiesTriangular.bT o δ.P) s (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi) * w)

def TupleAdjointNoPeriod : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n₀ m : ℕ) (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m)
  (γ : Fin m → Qp p) (lam : Sg E → Fin m → ℕ) (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
  (f : ℕ) [NeZero f] (ε : ZMod f → AinfWithCoefficients p (OE E)) (α : ZMod f → Fin m → OE E) (ν : ZMod f → Matrix (Fin m) (Fin m) (OE E))
  (cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i) (H H₀ : Subgroup (Γ p)) (ρ₀ : Γ p → GL (Fin m) (OE E))
  (χ : Fin n₀ → Γ p → (Qp p)ˣ) (bb : Fin n₀ → Qp p) (aw : Fin n₀ → Γ p → ℤ) (χ' : Fin n₀ → Γ p → (OE E)ˣ)
  (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (β : ℕ → Qp p) (blk lev : Fin m → ℕ),
  PerChrE p → EichlerShimuraIwahori.Laws p → H ≤ H₀ → Big H E → IsOpen (H : Set (Γ p)) → RDx H f → SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs →
  SemistableCompatibility.GalN δ N H ρ₀ → (∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) → (∀ l, ((∏ j, α j l : OE E) : Qp p) = γ l ^ f) →
  SemistableCompatibility.OrdMono o → (∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H₀ (χ a) (bb a) (aw a)) → (∀ a, ∀ h ∈ H, ((χ' a h : OE E) : Qp p) = χ a h) →
  (∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * BlockCopiesTriangular.bT o (ρ₀ h).val) →
  (∀ j, β (blk j) ≠ 0) → SemistableCompatibility.IsGenericFrobeniusValues bb β → (∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) →
  (∀ g' : ℕ, ¬ HasPer H (cyclotomicTwist₂ 1 (adR ρ₀)) (AlgHom.id ℤ_[p] (OE E)) g' 0) →
  ∀ g' : ℕ, ¬ HasPer H (cyclotomicTwist₂ 1 (adR ρ)) (AlgHom.id ℤ_[p] (OE E)) g' 0

def TupleNonPeriodHypotheses : Prop := ∀ (n₀ m : ℕ) (H : Subgroup (Γ p)) (C : LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
  (γ : Fin m → Qp p) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p) (a : Fin n₀ → Γ p → ℤ)
  (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (IsB : Γ p → Prop) (η : ℕ → Γ p → (Qp p)ˣ) (ew : ℕ → Γ p → ℤ) (g : ℕ)
  (kB : ℕ → Γ p → ℕ) (lo hi : Γ p → ℤ),
  SemistableCompatibility.IsRealisedByMonodromyDatum H C J G → SemistableCompatibility.HasGoodDatumOnOpenSubgroups H C J G γ → (∀ a', SemistableCompatibility.IsIntegralCrystallineCharacter H (χ a') (b a') (a a')) → SemistableCompatibility.OrdMono o →
  (∀ δ, IsB δ → SemistableCompatibility.OrdSort o (fun a' => a a' δ) G) →
  (∀ δ, ¬ IsB δ → Function.Injective fun l : Fin (n₀ * m) => a (o l).1 δ + (o l).2.val * G) →
  (∀ i ≤ n₀ * m, SemistableCompatibility.IsIntegralCrystallineCharacter H (η i) (∏ l : Fin (n₀ * m), if l.val < i then b (o l).1 * γ (o l).2 else 1) (ew i)) →
  (∀ i δ, n₀ * m < i → ew i δ = 0) →
  (∀ δ, ∀ s ∈ H, (IsB (δ * s) ↔ IsB δ) ∧ (∀ a', a a' (δ * s) = a a' δ) ∧ ∀ i, ew i (δ * s) = ew i δ ∧ kB i (δ * s) = kB i δ) →
  (∀ i δ, 1 ≤ i → i ≤ n₀ * m → IsB δ → (kB i δ : ℤ) = g + PeriodModule.partialWeightSum (fun l => a (o l).1 δ + (o l).2.val * G) i - ew i δ) →
  (∀ i δ, ¬ IsB δ → kB i δ = 0) →
  (∀ δ, ¬ IsB δ → ∀ l, lo δ ≤ a (o l).1 δ + (o l).2.val * G ∧ a (o l).1 δ + (o l).2.val * G ≤ hi δ) →
  ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (η' : ℕ → Γ p → (OE E)ˣ), PeriodModule.Big H' E →
    (∀ h ∈ H', toL ρ h = SemistableCompatibility.sumCharTensorOrdered o χ (fun _ => C) h) →
    (∀ i ≤ n₀ * m, ∀ h ∈ H', (((η' i h : (OE E)ˣ) : OE E) : Qp p) = η i h) → (∀ i, n₀ * m < i → η' i = 1) →
    let IsBσ : Sg E → Prop := fun σ => IsB (SemistableCompatibility.dOf σ)
    let kBσ : ℕ → Sg E → ℕ := fun i σ => kB i (SemistableCompatibility.dOf σ)
    let wt : Γ p → Fin (n₀ * m) → ℤ := fun δ l => a (o l).1 δ + (o l).2.val * G
    DeR H' (toL ρ) ∧ (∀ δ, PhiModuleTheory.T.DBs (toL ρ) δ (wt δ)) ∧ (∀ i δ, PhiModuleTheory.T.DBs (chL (η' i)) δ ![ew i δ]) ∧
    (∀ δ σ, Cmp δ σ → (IsBσ σ → StrictMono (wt δ)) ∧ (¬ IsBσ σ → Function.Injective (wt δ))) ∧
    (∀ δ σ, Cmp δ σ → (¬ IsB δ ↔ ¬ IsBσ σ)) ∧ (∀ δ, ¬ IsB δ → PhiModuleTheory.T.IsTauDeRham H' (toL ρ) δ (lo δ) (hi δ)) ∧
    (∀ i σ, ¬ IsBσ σ → kBσ i σ = 0) ∧
    (∀ i δ σ, 1 ≤ i → i ≤ n₀ * m → Cmp δ σ → IsBσ σ → (kBσ i σ : ℤ) = g + partialWeightSum (wt δ) i - ew i δ)

def GaloisFixingSubgroupExists : Prop := ∀ (H' : Subgroup (Γ p)) (E E₀ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₀],
  IsOpen (H' : Set (Γ p)) → ∃ (L : PadicCoeffField p) (H'' : Subgroup (Γ p)) (f : ℕ), FiniteDimensional ℚ_[p] L ∧ E ≤ L ∧ E₀ ≤ L ∧
    H'' ≤ H' ∧ IsOpen (H'' : Set (Γ p)) ∧ Big H'' L ∧ (∀ g ∈ H'', ∀ (σ : Sg L) a, g (σ a) = σ a) ∧ RDx H'' f

end
end TupleBaseConditions
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleWedgeEquivariance TuplePeriodStructure SubsetDiagonalCharacter SubsetCharacterVanishing InitialSubsetPeriod TuplePeriodUniqueness
namespace TupleWeightSum
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}

theorem sum_j (hO : SemistableCompatibility.OrdMono o) (i : ℕ) (a : Fin n₀) :
    ∑ l ∈ (InitialBlockSegments.initialSegment₂ (n₀ * m) i).filter (fun l => (o l).1 = a), (o l).2.val =
      BlockPositionCount.cnt o i a * (BlockPositionCount.cnt o i a - 1) / 2 := by
  have hbij : ∑ l ∈ (InitialBlockSegments.initialSegment₂ (n₀ * m) i).filter (fun l => (o l).1 = a), (o l).2.val =
      ∑ j ∈ Finset.range (BlockPositionCount.cnt o i a), j := by
    refine Finset.sum_bij (fun l _ => (o l).2.val) (fun l hl => ?_) (fun l hl l' hl' h => ?_) (fun j hj => ?_)
      (fun _ _ => rfl)
    · simp only [Finset.mem_filter, InitialBlockSegments.mem_initialSegment_iff] at hl
      rw [Finset.mem_range, ← hl.2]; exact BlockPositionCount.j_lt_cnt hO hl.1
    · simp only [Finset.mem_filter, InitialBlockSegments.mem_initialSegment_iff] at hl hl'
      exact o.injective (Prod.ext (hl.2.trans hl'.2.symm) (Fin.ext h))
    · rw [Finset.mem_range] at hj
      have hm : j < m := by
        by_contra hc; push Not at hc
        have : BlockPositionCount.cnt o i a ≤ m := by
          unfold BlockPositionCount.cnt
          calc _ ≤ (Finset.univ.filter fun l : Fin (n₀ * m) => (o l).1 = a).card :=
                Finset.card_le_card (fun l hl => by simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.2⟩)
            _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card_of_injOn (fun l => (o l).2)
                (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun l hl l' hl' h => by
                  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hl hl'
                  exact o.injective (Prod.ext (hl.trans hl'.symm) h))
            _ = m := by simp
        omega
      refine ⟨o.symm (a, ⟨j, hm⟩), ?_, by simp⟩
      simp only [Finset.mem_filter, InitialBlockSegments.mem_initialSegment_iff, Equiv.apply_symm_apply, and_true]
      exact BlockPositionCount.lt_of_j_lt hO (by simpa using hj)
  rw [hbij, Finset.sum_range_id]

theorem gsum (hO : SemistableCompatibility.OrdMono o) (i G : ℕ) :
    ∑ l ∈ InitialBlockSegments.initialSegment₂ (n₀ * m) i, (((o l).2.val * G : ℕ) : ℤ) =
      ∑ a, ((G * (BlockPositionCount.cnt o i a * (BlockPositionCount.cnt o i a - 1) / 2) : ℕ) : ℤ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun l => (o l).1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_j hO i a]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {γ : Fin m → Qp p} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))}
  {f : ℕ} [NeZero f] {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem initialSum_eq_add (aw : Fin n₀ → Γ p → ℤ) (G i : ℕ) (δ' : Γ p) :
    partialWeightSum (fun l : Fin (n₀ * m) => aw (o l).1 δ' + (o l).2.val * G) i =
      ∑ l ∈ InitialBlockSegments.initialSegment₂ (n₀ * m) i, aw (o l).1 δ' + ∑ l ∈ InitialBlockSegments.initialSegment₂ (n₀ * m) i, (((o l).2.val * G : ℕ) : ℤ) := by
  unfold partialWeightSum
  rw [← Finset.sum_add_distrib, InitialBlockSegments.initialSegment₂, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast; rfl

theorem tuple_exactness (hP : PerChrE p) (hF : EichlerShimuraIwahori.Laws p) (hOD : DeRhamOrderAdditivity p) (hEx : TupleBaseConditions.TupleExactOrder p) {H H₀ : Subgroup (Γ p)}
    (hle : H ≤ H₀) (hB : Big H E)
    (hH : IsOpen (H : Set (Γ p))) (hRD : RDx H f) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) {ρ₀ : Γ p → GL (Fin m) (OE E)}
    (hN : SemistableCompatibility.GalN δ N H ρ₀) (hε : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hα : ∀ l, ((∏ j, α j l : OE E) : Qp p) = γ l ^ f) (hO : SemistableCompatibility.OrdMono o)
    (χ : Fin n₀ → Γ p → (Qp p)ˣ) (bb : Fin n₀ → Qp p) (aw : Fin n₀ → Γ p → ℤ) (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H₀ (χ a) (bb a) (aw a))
    (χ' : Fin n₀ → Γ p → (OE E)ˣ) (hχ' : ∀ a, ∀ h ∈ H, ((χ' a h : OE E) : Qp p) = χ a h)
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val)
    (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (hβ : ∀ j, β (blk j) ≠ 0) (hGB : SemistableCompatibility.IsGenericFrobeniusValues bb β)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hm : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (i : ℕ) (hi : i ≤ n₀ * m) (η : Γ p → (Qp p)ˣ)
    (ew : Γ p → ℤ) (hη : SemistableCompatibility.IsIntegralCrystallineCharacter H₀ η (∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) ew)
    (η' : Γ p → (OE E)ˣ) (hη' : ∀ h ∈ H, ((η' h : OE E) : Qp p) = η h) (g G : ℕ)
    (hlam : ∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun j : Fin m => j.val * G)
    (hcs : ∀ σ i hi, ∀ l ∈ (cs σ i hi).1, ∀ l' ∉ (cs σ i hi).1, lam σ l < lam σ l')
    (kB : Sg E → ℕ) (σ : Sg E) (δ' : Γ p) (hC : Cmp δ' σ)
    (hk : (kB σ : ℤ) = g + partialWeightSum (fun l : Fin (n₀ * m) => aw (o l).1 δ' + (o l).2.val * G) i - ew δ') :
    ¬ HasPer H (twistedExteriorPower₂ i (fun h => (ρ h).val) η') (AlgHom.id ℤ_[p] (OE E)) g (Function.update kB σ (kB σ + 1)) := by
  rintro ⟨x, hx, hx0⟩
  obtain ⟨z0, zi, zp⟩ := per_str hP hF hle hB hH hRD hG hN hε hα hO χ bb aw hχ χ' hχ' ρ hρ β blk lev hβ hGB hγ hm
    hlev i hi η ew hη η' hη' g _ x hx
  set I := SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi with hI
  set Qw := cmp i (bT o δ.Q) with hQw
  set Pw := cmp i (bT o δ.P) with hPw
  set w := (Qw *ᵥ x) I with hw
  set u := (tB p (OE E) ^ δ.c) ^ i with hu
  have hzx : Qw *ᵥ x = fun s => if s = I then w else 0 := funext fun s => by
    by_cases hs : s = I
    · rw [if_pos hs, hs]
    · rw [if_neg hs]; exact z0 s hs
  have hux : ∀ s, Pw s I * w = u * x s := by
    intro s
    have e := congrFun (VectorEquivarianceCancel.pz Pw Qw u (compound_P_mul_compound_Q i) x) s
    rw [hzx] at e
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Pi.smul_apply, smul_eq_mul] at e
    exact e
  have hw0 : w ≠ 0 := by
    intro h0
    apply hx0
    funext s
    have := hux s
    rw [h0, mul_zero] at this
    exact (mem_nonZeroDivisors_iff.1 (t_pow_pow_mem_nonZeroDivisors (δ := δ) i)).2 _ (by rw [mul_comm]; exact this.symm)
  obtain ⟨hc, hfm, hd⟩ := frobeniusMatrix_and_deRhamBasis_prod_mul_inv hF hle hH f hRD χ bb aw hχ χ' hχ' η _ ew hη η' hη' I.1
  have hPS := hP E H f (g + δ.c * i) ε (fun j => ∏ l ∈ I.1, α j (o l).2) (psS o χ' η' I.1) _ _ hB hH hRD hG.eps hε
    (fun j => Finset.prod_ne_zero_iff.2 fun l _ => FrobeniusEigenvalueNonzero.alpha_ne hG j _) hc hfm hd
  have heig := eigenvalue_initialSegment_eq hα bb i hi hη.2.2.1
  obtain ⟨hnn, -, hnd⟩ := (hPS.2.2 heig).2.1 w hw0 (fun h hh => by rw [← DgS_eq]; exact zi h hh)
    (by rw [← prod_dA_eq_sum hG]; exact zp) δ' σ hC
  set K := (((g + δ.c * i : ℕ) : ℤ) + (∑ l ∈ I.1, aw (o l).1 δ' - ew δ')).toNat with hK
  obtain ⟨s, hs⟩ := hEx E n₀ m G o lam δ N f ε α ν cs i hi σ w K hO hG hlam hcs hnd
  apply hs
  have hKz : (K : ℤ) = ((g + δ.c * i : ℕ) : ℤ) + (∑ l ∈ I.1, aw (o l).1 δ' - ew δ') := Int.toNat_of_nonneg hnn
  have hex : K + (∑ a, G * (BlockPositionCount.cnt o i a * (BlockPositionCount.cnt o i a - 1) / 2)) + 1 = δ.c * i + (kB σ + 1) := by
    have h1 := gsum (o := o) hO i G
    have h2 := initialSum_eq_add (o := o) aw G i δ'
    rw [initialSegmentSubset_val_eq] at hKz
    set S := ∑ a, G * (BlockPositionCount.cnt o i a * (BlockPositionCount.cnt o i a - 1) / 2) with hS
    have h1' : (S : ℤ) = ∑ l ∈ InitialBlockSegments.initialSegment₂ (n₀ * m) i, (((o l).2.val * G : ℕ) : ℤ) := by
      rw [hS, Nat.cast_sum]; exact h1.symm
    have : (K : ℤ) + S + 1 = ((δ.c * i : ℕ) : ℤ) + ((kB σ : ℤ) + 1) := by
      rw [hKz, h1', hk, h2]; push_cast; ring
    exact_mod_cast this
  rw [hex, hux s, ExactOrderAscent.iota_mul]
  have hx3 := hx.2.2 σ s
  rw [Function.update_self] at hx3
  obtain ⟨v, -, hv⟩ := (hOD E).1
  have hiu : iota p (OE E) u = (xiD p (OE E) * v) ^ (δ.c * i) := by
    rw [← PadicHodge.coe_bmaxToDeRham_eq_iota (PadicHodge.integers_isCoefficientRing E)] at hv ⊢
    rw [hu, ← pow_mul, map_pow, hv]
  rw [hiu, mul_pow, pow_add]
  calc xiD p (OE E) ^ (δ.c * i) * xiD p (OE E) ^ (kB σ + 1) ∣
        xiD p (OE E) ^ (δ.c * i) * (v ^ (δ.c * i) * (xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) * iota p (OE E) (x s))) :=
          mul_dvd_mul_left _ (Dvd.dvd.mul_left hx3 _)
    _ = _ := by ring

end
end TupleWeightSum
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace TupleIntegralRepresentation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isContinuousRep_congr {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}
    (V V' : Γ p → Matrix ι ι A) (e : ∀ g ∈ H, V' g = V g) (h : Rp H V) : Rp H V' := by
  refine ⟨h.op, by rw [e 1 H.one_mem]; exact h.one, fun a ha b hb => ?_, fun k => ?_⟩
  · rw [e _ (H.mul_mem ha hb), e a ha, e b hb]; exact h.mul a ha b hb
  · obtain ⟨U, hU, hU'⟩ := h.cts k
    exact ⟨U, hU, fun g hg hgH => by rw [e g hgH]; exact hU' g hg hgH⟩

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem isContinuousRep_of_isQpBarRep {H : Subgroup (Γ p)} {n : ℕ} (ρ : Γ p → GL (Fin n) (OE E)) (hr : IsRepL H (toL ρ)) :
    Rp H (fun h => (ρ h).val) := by
  have hE : ∀ g ∈ H, ∀ a b, (toL ρ g).val a b ∈ E := fun g _ a b => ((ρ g).val a b).2.1
  have hn : ∀ g ∈ H, ∀ a b, ‖(toL ρ g).val a b‖ ≤ 1 := fun g _ a b => ((ρ g).val a b).2.2
  refine isContinuousRep_congr _ _ (fun g hg => ?_) (WedgeCloseness.rp_lg_val hr hE hn)
  have e := WedgeCloseness.toQpBarRep_integralModel hr hE hn g hg
  ext a b
  have := congrArg (fun M : GL (Fin n) (Qp p) => M.val a b) e
  simpa [toL] using this.symm

theorem isContinuousRep_character_of_isQpBarRep {H : Subgroup (Γ p)} (η : Γ p → (OE E)ˣ) (hr : IsRepL H (chL η)) :
    Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((η h : (OE E)ˣ) : OE E)) := by
  let ρ : Γ p → GL (Fin 1) (OE E) := fun h => Matrix.GeneralLinearGroup.scalar (Fin 1) (η h)
  have e : toL ρ = chL η := by
    funext g; apply Units.ext; ext a b; fin_cases a; fin_cases b
    simp [ρ, toL, chL, dgL, Matrix.GeneralLinearGroup.scalar]
  refine isContinuousRep_congr _ _ (fun g _ => ?_) (isContinuousRep_of_isQpBarRep ρ (e ▸ hr))
  ext a b; fin_cases a; fin_cases b
  simp [ρ, Matrix.GeneralLinearGroup.scalar]

theorem unit_of (x : OE E) (h : (p : OE E) ∣ x - 1) : IsUnit x := by
  obtain ⟨y, hy⟩ := h
  have hx : ((x : OE E) : Qp p) = 1 + (p : Qp p) * (y : Qp p) := by
    have := congrArg (fun z : OE E => (z : Qp p)) hy
    simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul, SubringClass.coe_natCast] at this
    linear_combination this
  have hp : ‖(p : Qp p) * (y : Qp p)‖ < 1 := by
    rw [norm_mul]
    calc ‖(p : Qp p)‖ * ‖(y : Qp p)‖ ≤ ‖(p : Qp p)‖ * 1 := mul_le_mul_of_nonneg_left y.2.2 (norm_nonneg _)
      _ < 1 := by
        rw [mul_one, show (p : Qp p) = ((p : ℚ_[p]) : Qp p) by simp, PadicAlgCl.norm_extends]
        exact Padic.norm_p_lt_one
  have hn1 : ‖((x : OE E) : Qp p)‖ = 1 := by
    rw [hx]
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : Qp p)) (y := (p : Qp p) * (y : Qp p))
      (by rw [norm_one]; exact hp.ne')
    rw [this, norm_one]; exact max_eq_left hp.le
  have hx0 : ((x : OE E) : Qp p) ≠ 0 := by intro h0; rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
  refine ⟨⟨x, ⟨((x : OE E) : Qp p)⁻¹, inv_mem x.2.1, by rw [norm_inv, hn1, inv_one]⟩, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext; simp [hx0]
  · apply Subtype.ext; simp [hx0]

end
end TupleIntegralRepresentation
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular
namespace TupleIntegralCharacters
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (hm : 0 < m)
  (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin (n₀ * m)) (OE E)) (ρ₀ : Γ p → GL (Fin m) (OE E))
  (h1 : ∀ h ∈ H, ∀ x y, (p : OE E) ∣ ((ρ h).val - 1) x y) (h2 : ∀ h ∈ H, ∀ x y, (p : OE E) ∣ ((ρ₀ h).val - 1) x y)

theorem diag_dvd {n : ℕ} (M : Matrix (Fin n) (Fin n) (OE E)) (h : ∀ x y, (p : OE E) ∣ (M - 1) x y) (x : Fin n) :
    (p : OE E) ∣ M x x - 1 := by
  have := h x x; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this

def integralTupleCharacter (a : Fin n₀) (h : Γ p) : (OE E)ˣ :=
  if hh : h ∈ H then
    (TupleIntegralRepresentation.unit_of _ (diag_dvd _ (h1 h hh) (o.symm (a, ⟨0, hm⟩)))).unit *
      ((TupleIntegralRepresentation.unit_of _ (diag_dvd _ (h2 h hh) ⟨0, hm⟩)).unit)⁻¹
  else 1

variable (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m)
  (hρ : ∀ h ∈ H, toL ρ h = SemistableCompatibility.sumCharTensorOrdered o χ (fun _ => C) h) (hC : ∀ h ∈ H, C h = toL ρ₀ h)

include hρ hC in
theorem ent (h : Γ p) (hh : h ∈ H) (l l' : Fin (n₀ * m)) :
    (((ρ h).val l l' : OE E) : Qp p) =
      if (o l).1 = (o l').1 then (χ (o l).1 h : Qp p) * (((ρ₀ h).val (o l).2 (o l').2 : OE E) : Qp p) else 0 := by
  have e := congrArg (fun M : GL (Fin (n₀ * m)) (Qp p) => M.val l l') (hρ h hh)
  simp only [SemistableCompatibility.TuplePeriodBlocks.sumCharTensorOrdered_apply, hC h hh] at e
  simpa [toL] using e

include hρ hC in
theorem coe_integralTupleCharacter (a : Fin n₀) (h : Γ p) (hh : h ∈ H) : ((integralTupleCharacter o hm H ρ ρ₀ h1 h2 a h : OE E) : Qp p) = χ a h := by
  have e := ent o H ρ ρ₀ χ C hρ hC h hh (o.symm (a, ⟨0, hm⟩)) (o.symm (a, ⟨0, hm⟩))
  simp only [Equiv.apply_symm_apply, if_true] at e
  have hu := (TupleIntegralRepresentation.unit_of _ (diag_dvd _ (h2 h hh) ⟨0, hm⟩))
  have hne : (((ρ₀ h).val ⟨0, hm⟩ ⟨0, hm⟩ : OE E) : Qp p) ≠ 0 := by
    intro h0; apply hu.ne_zero; exact Subtype.ext h0
  simp only [integralTupleCharacter, dif_pos hh, Units.val_mul, Subalgebra.coe_mul, IsUnit.unit_spec, SemistableCompatibility.CompoundMatrixValues.val_inv]
  rw [e]; field_simp

include hρ hC in
theorem rho_eq (h : Γ p) (hh : h ∈ H) :
    (ρ h).val = Matrix.diagonal (fun l => (integralTupleCharacter o hm H ρ ρ₀ h1 h2 (o l).1 h : OE E)) * bT o (ρ₀ h).val := by
  ext l l'
  rw [ent o H ρ ρ₀ χ C hρ hC h hh, Matrix.diagonal_mul, bT_apply_eq_ite]
  split_ifs with hb
  · rw [Subalgebra.coe_mul, coe_integralTupleCharacter o hm H ρ ρ₀ h1 h2 χ C hρ hC _ h hh]
  · simp

end
end TupleIntegralCharacters
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace PeriodSubgroupMonotonicity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H H' : Subgroup (Γ p)}

theorem per_mono (hle : H' ≤ H) (V : Γ p → Matrix ι ι A) (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ) (k : Sg E → ℕ)
    (x : ι → BmaxPlusWithCoefficients p A) (h : Per H V o g k x) : Per H' V o g k x :=
  ⟨h.1, fun h' hh => h.2.1 h' (hle hh), h.2.2⟩

theorem hasPer_mono (hle : H' ≤ H) (V : Γ p → Matrix ι ι A) (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ) (k : Sg E → ℕ)
    (h : HasPer H V o g k) : HasPer H' V o g k := by
  obtain ⟨x, hx, hx0⟩ := h; exact ⟨x, per_mono hle V o g k x hx, hx0⟩

omit [FiniteDimensional ℚ_[p] E] in
theorem jord_of_le_subgroup (hle : H' ≤ H) (V : Γ p → Matrix ι ι A) (g : ℕ) (h : IsFrobeniusJordanBlock H V g) : IsFrobeniusJordanBlock H' V g := by
  obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := h
  exact ⟨x, y, h1, h2, h3, fun h' hh => h4 h' (hle hh), fun h' hh => h5 h' (hle hh)⟩

end
end PeriodSubgroupMonotonicity
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleIntegralCharacters PeriodSubgroupMonotonicity
namespace TupleNonexistenceClauses
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : PadicCoeffField p} [FiniteDimensional ℚ_[p] L] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {γ : Fin m → Qp p} {lam : Sg L → Fin m → ℕ} {δ : Dat lam (inc (le_refl L))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE L))}
  {f : ℕ} [NeZero f] {ε : ZMod f → AinfWithCoefficients p (OE L)} {α : ZMod f → Fin m → OE L} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE L)}
  {cs : Sg L → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem neg_clauses (hP : PerChrE p) (hPF : PerChrF p) (hF : EichlerShimuraIwahori.Laws p) (hOD : DeRhamOrderAdditivity p) (hEx : TupleBaseConditions.TupleExactOrder p)
    (hG2 : TupleBaseConditions.TupleAdjointNoPeriod p) (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hIE : InvEps p)
    {H H' H'' : Subgroup (Γ p)} (hH'H : H' ≤ H) (hH''H' : H'' ≤ H') (hBL : Big H'' L)
    (hH''o : IsOpen (H'' : Set (Γ p))) (hRD : RDx H'' f) (hm : 0 < m) (C : LRep p m) {ρ₀ : Γ p → GL (Fin m) (OE L)}
    (hC : ∀ h ∈ H'', C h = toL ρ₀ h) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) (hN : SemistableCompatibility.GalN δ N H'' ρ₀)
    (hε : ∀ h ∈ H'', ∀ j, (mσ _ h).R (ε j) = ε j) (G : ℕ)
    (hlam : ∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun j : Fin m => j.val * G)
    (hcs : ∀ σ i hi, ∀ l ∈ (cs σ i hi).1, ∀ l' ∉ (cs σ i hi).1, lam σ l < lam σ l')
    (hα : ∀ l, ((∏ j, α j l : OE L) : Qp p) = γ l ^ f) (hO : SemistableCompatibility.OrdMono o)
    (χ : Fin n₀ → Γ p → (Qp p)ˣ) (bb : Fin n₀ → Qp p) (aw : Fin n₀ → Γ p → ℤ) (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (χ a) (bb a) (aw a))
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE L)) (hρ : ∀ h ∈ H', toL ρ h = SemistableCompatibility.sumCharTensorOrdered o χ (fun _ => C) h)
    (hρ1 : ∀ h ∈ H', ∀ x y, (p : OE L) ∣ ((ρ h).val - 1) x y)
    (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (hβ : ∀ j, β (blk j) ≠ 0) (hGB : SemistableCompatibility.IsGenericFrobeniusValues bb β)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hmono : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (η : ℕ → Γ p → (Qp p)ˣ) (ew : ℕ → Γ p → ℤ)
    (hη : ∀ i ≤ n₀ * m, SemistableCompatibility.IsIntegralCrystallineCharacter H (η i) (∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) (ew i))
    (η' : ℕ → Γ p → (OE L)ˣ) (hη' : ∀ i ≤ n₀ * m, ∀ h ∈ H', ((η' i h : OE L) : Qp p) = η i h) (g : ℕ)
    (kB : ℕ → Sg L → ℕ) :
    (∀ i σ, 1 ≤ i → i ≤ n₀ * m → ∀ δ', Cmp δ' σ →
      (kB i σ : ℤ) = g + partialWeightSum (fun l : Fin (n₀ * m) => aw (o l).1 δ' + (o l).2.val * G) i - ew i δ' →
      ¬ HasPer H' (twistedExteriorPower₂ i (fun h => (ρ h).val) (η' i)) (AlgHom.id ℤ_[p] (OE L)) g
        (Function.update (kB i) σ (kB i σ + 1))) ∧
    (∀ i, 1 ≤ i → i ≤ n₀ * m → ¬ IsFrobeniusJordanBlock H' (twistedExteriorPower₂ i (fun h => (ρ h).val) (η' i)) g) ∧
    (∀ i, 1 ≤ i → i ≤ n₀ * m → ∀ x x', Per H' (twistedExteriorPower₂ i (fun h => (ρ h).val) (η' i)) (AlgHom.id ℤ_[p] (OE L)) g 0 x →
      Per H' (twistedExteriorPower₂ i (fun h => (ρ h).val) (η' i)) (AlgHom.id ℤ_[p] (OE L)) g 0 x' →
      ∃ a b : OE L, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB (p := p) _ a * x l) = fun l => BreuilKisin.aB (p := p) _ b * x' l) ∧
    ∀ g' : ℕ, ¬ HasPer H' (cyclotomicTwist₂ 1 (adR ρ)) (AlgHom.id ℤ_[p] (OE L)) g' 0 := by
  have hle : H'' ≤ H := hH''H'.trans hH'H
  have h1 : ∀ h ∈ H'', ∀ x y, (p : OE L) ∣ ((ρ h).val - 1) x y := fun h hh => hρ1 h (hH''H' hh)
  have h2 : ∀ h ∈ H'', ∀ x y, (p : OE L) ∣ ((ρ₀ h).val - 1) x y := fun h hh => hN.one h hh
  have hρ'' : ∀ h ∈ H'', toL ρ h = SemistableCompatibility.sumCharTensorOrdered o χ (fun _ => C) h := fun h hh => hρ h (hH''H' hh)
  set χ' := integralTupleCharacter o hm H'' ρ ρ₀ h1 h2 with hχ'def
  have hχ' : ∀ a, ∀ h ∈ H'', ((χ' a h : OE L) : Qp p) = χ a h :=
    fun a h hh => coe_integralTupleCharacter o hm H'' ρ ρ₀ h1 h2 χ C hρ'' hC a h hh
  have hρd : ∀ h ∈ H'', (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE L)) * bT o (ρ₀ h).val :=
    fun h hh => rho_eq o hm H'' ρ ρ₀ h1 h2 χ C hρ'' hC h hh
  have hη'' : ∀ i ≤ n₀ * m, ∀ h ∈ H'', ((η' i h : OE L) : Qp p) = η i h := fun i hi h hh => hη' i hi h (hH''H' hh)
  refine ⟨fun i σ hi1 hi2 δ' hC' hk hper => ?_, fun i hi1 hi2 hJ => ?_, fun i hi1 hi2 x x' hx hx' => ?_,
    fun g' hper => ?_⟩
  · exact TupleWeightSum.tuple_exactness hP hF hOD hEx hle hBL hH''o hRD hG hN hε hα hO χ bb aw hχ χ' hχ' ρ hρd β blk lev hβ hGB hγ
      hmono hlev i hi2 (η i) (ew i) (hη i hi2) (η' i) (hη'' i hi2) g G hlam hcs (kB i) σ δ' hC' hk
      (hasPer_mono hH''H' _ _ _ _ hper)
  · exact TupleNoJordanBlock.not_jordanBlock hP hPF hF hle hBL hH''o hRD hG hN hε hα hO χ bb aw hχ χ' hχ' ρ hρd β blk lev hβ hGB hγ hmono
      hlev i hi2 (η i) (ew i) (hη i hi2) (η' i) (hη'' i hi2) g (jord_of_le_subgroup hH''H' _ _ hJ)
  · exact TuplePeriodUniqueness.uniq hP hF hle hBL hH''o hRD hG hN hε hα hO χ bb aw hχ χ' hχ' ρ hρd β blk lev hβ hGB hγ hmono hlev
      i hi2 (η i) (ew i) (hη i hi2) (η' i) (hη'' i hi2) g x x' (per_mono hH''H' _ _ _ _ x hx)
      (per_mono hH''H' _ _ _ _ x' hx')
  · exact hG2 L n₀ m o γ lam δ N f ε α ν cs H'' H ρ₀ χ bb aw χ' ρ β blk lev hP hF hle hBL hH''o hRD hG hN hε hα hO hχ
      hχ' hρd hβ hGB hγ (fun g'' => AdjointTwistPeriodVanishing.g2_datum hE hI hIE hBL hH''o hRD hε hG hN g'') g'
      (hasPer_mono hH''H' _ _ _ _ hper)

end
end TupleNonexistenceClauses
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace TupleExistenceClause
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem flag_congr {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {n : ℕ} (ρ ρ' : LRep p n) (f : ℕ)
    (a : Fin (n + 1) → Qp p) (e : ∀ g ∈ H, ρ' g = ρ g) (h : SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f ρ a) : SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f ρ' a := by
  obtain ⟨hS, hW⟩ := h
  refine ⟨((PadicHodge.local_admissibility_laws p).res n H H ρ ρ' 1 1 hH (fun g hg => by simpa using hg) (fun g hg => by simp [e g hg])).2.1 hS,
    fun r N hr => ?_⟩
  have := ((PadicHodge.local_admissibility_laws p).res n H H ρ' ρ 1 1 hH (fun g hg => by simpa using hg) (fun g hg => by simp [e g hg])).2.2.2.2 r N hr
  simp only [inv_one, one_mul, mul_one] at this
  exact hW r N this

theorem initialSum_le_sum_of_strictMono {N : ℕ} (w : Fin N → ℤ) (hw : StrictMono w) (i : ℕ) (s : Sub N i) :
    partialWeightSum w i ≤ ∑ l ∈ s.1, w l := by
  have hi : i ≤ N := by have := Finset.card_le_univ s.1; rw [s.2] at this; simpa using this
  have := (BlockPositionCount.sum_initial_segment_le_of_strictMono Finset.univ (InitialBlockSegments.initialSegment₂ N i) s.1 w (fun a _ b _ hab => hw hab)
    (Finset.subset_univ _) (fun u hu t _ htu => by rw [InitialBlockSegments.mem_initialSegment_iff] at hu ⊢; exact lt_trans htu hu)
    (Finset.subset_univ _) (by
      rw [s.2, ← InitialSubsetPeriod.initialSegmentSubset_val_eq N i hi, (SemistableCompatibility.initialSegmentSubset N i hi).2])).1
  unfold partialWeightSum
  rw [← Finset.sum_filter]
  exact this

theorem cmp_ex {E : PadicCoeffField p} (σ : Sg E) : ∃ δ : Γ p, Cmp δ σ := by
  let τ : Γ p := AlgEquiv.ofBijective (σ.liftNormal (Qp p)) (AlgHom.normal_bijective _ _ _ _)
  refine ⟨τ⁻¹, fun a => ?_⟩
  rw [inv_inv]
  exact (σ.liftNormal_commutes (Qp p) a).symm

theorem cmp_dOf {E : PadicCoeffField p} (σ : Sg E) : Cmp (SemistableCompatibility.dOf σ) σ := Classical.epsilon_spec (cmp_ex σ)

theorem qpBarCharacter_eq_of_coe_eq {E : PadicCoeffField p} (η' : Γ p → (OE E)ˣ) (η : Γ p → (Qp p)ˣ) (H : Subgroup (Γ p))
    (h : ∀ g ∈ H, ((η' g : OE E) : Qp p) = η g) : ∀ g ∈ H, chL η' g = SemistableCompatibility.ch1 η g := by
  intro g hg
  apply Units.ext; apply PeriodDataCongruence.one_ext
  rw [PeriodDataCongruence.ch1_val, ← h g hg]
  simp [chL, dgL]

theorem exist_clause (hW : WSt p) {H H' : Subgroup (Γ p)} (hH'H : H' ≤ H) (hH'o : IsOpen (H' : Set (Γ p)))
    {L : PadicCoeffField p} [FiniteDimensional ℚ_[p] L] (hBL : Big H' L) (f' : ℕ) (hRD' : RDx H' f') {n₀ m : ℕ}
    (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (C : LRep p m) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p)
    (a : Fin n₀ → Γ p → ℤ) (γ : Fin m → Qp p) (G : ℕ) (ρ : Γ p → GL (Fin (n₀ * m)) (OE L))
    (hρ : ∀ h ∈ H', toL ρ h = SemistableCompatibility.sumCharTensorOrdered o χ (fun _ => C) h) (hrep : IsRepL H' (toL ρ))
    (hadm : SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H' f' (SemistableCompatibility.sumCharTensorOrdered o χ fun _ => C) fun l => (b (o l).1 * γ (o l).2) ^ f')
    (hdbs : ∀ δ, PhiModuleTheory.T.DBs (toL ρ) δ (fun l => a (o l).1 δ + (o l).2.val * G))
    (η : ℕ → Γ p → (Qp p)ˣ) (ew : ℕ → Γ p → ℤ)
    (hη : ∀ i ≤ n₀ * m, SemistableCompatibility.IsIntegralCrystallineCharacter H (η i) (∏ l : Fin (n₀ * m), if l.val < i then b (o l).1 * γ (o l).2 else 1) (ew i))
    (η' : ℕ → Γ p → (OE L)ˣ) (hη' : ∀ i ≤ n₀ * m, ∀ h ∈ H', ((η' i h : OE L) : Qp p) = η i h)
    (IsB : Γ p → Prop) (kB : ℕ → Γ p → ℕ) (g : ℕ)
    (hsort : ∀ δ, IsB δ → SemistableCompatibility.OrdSort o (fun a' => a a' δ) G)
    (hinv : ∀ δ, ∀ s ∈ H, (IsB (δ * s) ↔ IsB δ) ∧ (∀ a', a a' (δ * s) = a a' δ) ∧
      ∀ i, ew i (δ * s) = ew i δ ∧ kB i (δ * s) = kB i δ)
    (hkB : ∀ i δ, 1 ≤ i → i ≤ n₀ * m → IsB δ → (kB i δ : ℤ) = g + PeriodModule.partialWeightSum (fun l => a (o l).1 δ + (o l).2.val * G) i - ew i δ)
    (hpole : ∀ i δ (S : Finset (Fin (n₀ * m))), 1 ≤ i → S.card = i → ew i δ ≤ g + ∑ l ∈ S, (a (o l).1 δ + (o l).2.val * G))
    (hkB0 : ∀ i δ, ¬ IsB δ → kB i δ = 0) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n₀ * m) :
    HasPer H' (twistedExteriorPower₂ i (fun h => (ρ h).val) (η' i)) (AlgHom.id ℤ_[p] (OE L)) g (fun σ => kB i (SemistableCompatibility.dOf σ)) := by
  have hC1 : ∀ g ∈ H', chL (η' i) g = SemistableCompatibility.ch1 (η i) g := qpBarCharacter_eq_of_coe_eq (η' i) (η i) H' (hη' i hi2)
  have hcr : Crys H' (chL (η' i)) :=
    PeriodDataCongruence.crys_congr H' hH'o _ _ hC1 (CharacterProductWeights.crys_res hH'o hH'H _ (hη i hi2).1)
  have hfm := (hη i hi2).2.2.2.2 H' hH'H hH'o f' hRD'
  have hA : (∏ l : Fin (n₀ * m), if l.val < i then b (o l).1 * γ (o l).2 else 1) ^ f' =
      ∏ l : Fin (n₀ * m), if l.val < i then (b (o l).1 * γ (o l).2) ^ f' else 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun l _ => by split_ifs <;> simp
  rw [hA] at hfm
  refine hW L H' (n₀ * m) g f' ⟨i, Nat.lt_succ_of_le hi2⟩ ρ (η' i)
    (fun j => ∏ l : Fin (n₀ * m), if l.val < j.val then (b (o l).1 * γ (o l).2) ^ f' else 1)
    (fun δ l => a (o l).1 δ + (o l).2.val * G) (ew i) (fun σ => kB i (SemistableCompatibility.dOf σ)) hBL (TupleIntegralRepresentation.isContinuousRep_of_isQpBarRep ρ hrep) hRD'
    (flag_congr hH'o _ _ f' _ hρ hadm) (by simp)
    ⟨TupleIntegralRepresentation.isContinuousRep_character_of_isQpBarRep (η' i) hcr.1, hcr, PeriodDataCongruence.frobeniusMatrix_of_eqOn H' _ _ f' _ hC1 hfm,
      fun δ => PeriodDataCongruence.deRhamBasis_of_eqOn_open H' hH'o _ _ δ _ hC1 ((hη i hi2).2.2.2.1 δ)⟩ hdbs ?_
  intro δ σ s hC
  have hdσ : Cmp (SemistableCompatibility.dOf σ) σ := cmp_dOf σ
  have hmem := CompatibleEmbeddingCoset.cmp_coset hH'o hBL hC hdσ
  obtain ⟨hIB, ha, hek⟩ := hinv δ _ (hH'H hmem)
  rw [mul_inv_cancel_left] at hIB ha hek
  simp only
  rw [(hek i).2]
  by_cases hb : IsB δ
  · rw [hkB i δ hi1 hi2 hb]
    have := initialSum_le_sum_of_strictMono _ (hsort δ hb) i s
    linarith
  · rw [hkB0 i δ hb]
    have := hpole i δ s.1 hi1 s.2
    push_cast; linarith

end
end TupleExistenceClause
end PeriodModule
end
