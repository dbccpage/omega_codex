import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedForms
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.PolarisedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem nonpolarisedTransferImplication_holds : NonpolarisedTransferImplication := fun hW hG hA hS hGM p _ ι K _ hK =>
  ⟨fun n L _ e μ r π hn hL hKL h hirr => UnpolarisedBaseChangeTensor.bcN hW hG hA hGM p ι K hK n L e μ r π hn hL hKL h hirr,
   fun n m e e' μ μ' r r' π π' hn hm h h' hnd hirr =>
     UnpolarisedBaseChangeTensor.exists_automorphic_tensor_unpolarised hW hG hA hGM p ι K hK n m e e' μ μ' r r' π π' hn hm h h' hnd hirr,
   fun k w a b Y S π h hSym hSr hirr =>
     UnpolarisedSymmetricPower.symN hW hG hA SymmetricPowerCharpoly.symPowerCharpoly_holds hS hGM p ι K hK k w a b Y S π h hSym hSr hirr,
   fun N d M _ I _ σ e w ν Z B π hd hM hKM hR hI hBr h hnd hirr =>
     UnpolarisedInduction.exists_attached_induced hW hG hA hGM p ι K hK N d M I σ e w ν Z B π hd hM hKM hR hI hBr h hnd hirr⟩

end DeRhamReciprocity.N

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.LocalTensorBlocks
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {p : ℕ} [Fact p.Prime]

def jc (γ : PadicHodge.Γ p) (j : Qb →+* Ql p) : Qb →+* Ql p := (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j
def localTensorBlock {d m : ℕ} (j : Qb →+* Ql p) (s : G) (Z : Rep d (Ol p)) (A : Rep m (Ol p)) : PadicHodge.LRep p (d * m) :=
  PadicHodge.localPullbackRep j (tn (InducedRepProperties.InducedLocalBlocks.conjugateRep₂ s Z) A)
def wB {I : Type} (σ : I → G) (ν ν' : HodgeTateWeightFamily p) (b : (Qb →+* Ql p) → ℤ) (j : Qb →+* Ql p) (i : I) : Multiset ℤ :=
  multisetSumset ((ν (j.comp (σ i : Qb →+* Qb))).map (· + b (j.comp (σ i : Qb →+* Qb)))) (ν' j)

def BkL : Prop := ∀ (p : ℕ) [Fact p.Prime] (d m : ℕ) (L M : Fld) (I : Type) [Fintype I] (σ : I → G) (B₀ : Finset ℕ)
  (Z : Rep d (Ol p)) (A : Rep m (Ol p)) (ν ν' : HodgeTateWeightFamily p) (b : (Qb →+* Ql p) → ℤ) (P : Ideal Zb) (j : Qb →+* Ql p),
  SplitFieldPair p L M σ B₀ → IsRep (Gal M) Z → IsRep (Gal L) A → IsPotCrystallineWithWeights M (fun j => (ν j).map (· + b j)) Z → IsPotCrystallineWithWeights L ν' A →
  P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P → ∃ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) ∧
    H ≤ PadicHodge.localGaloisComap j L P ∧ ∀ i, PadicHodge.Crys H (localTensorBlock j (σ i) Z A) ∧ PadicHodge.IsIntegralRepOn H (localTensorBlock j (σ i) Z A) ∧
    ∀ γ, PadicHodge.HasHT H (localTensorBlock j (σ i) Z A) γ (wB σ ν ν' b (jc γ j) i)
def BkS : Prop := ∀ (p : ℕ) [Fact p.Prime], DeRhamReciprocity.F.BlockSumRelation.SumLawP p → ∀ (k n : ℕ) (J : Type) [Fintype J]
  [DecidableEq J] [Nonempty J] (H : Subgroup (PadicHodge.Γ p)) (ρ : J → PadicHodge.LRep p k) (f : Fin n ≃ Σ _ : J, Fin k)
  (τ : PadicHodge.LRep p n), IsOpen (H : Set (PadicHodge.Γ p)) → (∀ g ∈ H, τ g = RegularReciprocity.BlockDiagonalGeometric.bdU f fun i => ρ i g) →
  (∀ i, PadicHodge.Crys H (ρ i) ∧ PadicHodge.IsIntegralRepOn H (ρ i)) →
  PadicHodge.Crys H τ ∧ PadicHodge.IsIntegralRepOn H τ ∧ ∀ γ (W : J → Multiset ℤ), (∀ i, PadicHodge.HasHT H (ρ i) γ (W i)) → PadicHodge.HasHT H τ γ (∑ i, W i)
def BkT : Prop := ∀ (p : ℕ) [Fact p.Prime] (N d m : ℕ) (L M : Fld) (I : Type) [Fintype I] [DecidableEq I]
  (σ : I → G) (B₀ : Finset ℕ) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (B : Rep N (Ol p)) (A : Rep m (Ol p))
  (P : Ideal Zb) (j : Qb →+* Ql p) (i₀ : I), SplitFieldPair p L M σ B₀ → IsRep (Gal M) Z → IsInducedInBasis L M σ e Z B →
  IsRep (Gal L) B → IsRep (Gal L) A → P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
  ∃ (n₂ : ℕ) (h : N * m = d * m + n₂) (f : Fin n₂ ≃ Σ _ : {i // i ≠ i₀}, Fin (d * m))
    (X : GL (Fin (d * m + n₂)) (PadicHodge.Qp p)), ∀ g ∈ PadicHodge.localGaloisComap j L P,
    ((h ▸ PadicHodge.localPullbackRep j (tn B A) : PadicHodge.LRep p (d * m + n₂)) g).val = X.val * Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (localTensorBlock j (σ i₀) Z A g).val 0 0 (RegularReciprocity.BlockDiagonalGeometric.bdU f fun i => localTensorBlock j (σ i.1) Z A g).val) * X⁻¹.val

end DeRhamReciprocity.N.LocalTensorBlocks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F LocalTensorBlocks
namespace WeightSumCastAssembly
variable {p : ℕ} [Fact p.Prime]

theorem ht_cast {a b : ℕ} (h : a = b) (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p a) (γ : PadicHodge.Γ p) (W : Multiset ℤ) :
    PadicHodge.HasHT H (h ▸ ρ : PadicHodge.LRep p b) γ W ↔ PadicHodge.HasHT H ρ γ W := by
  subst h; rfl

theorem cast_cs {a b : ℕ} (h : a = b) (x : Fin b) : Fin.cast h (Fin.cast h.symm x) = x := Fin.ext rfl

theorem exists_eq_add_of_mem_blockWeights {I : Type} {σ : I → G} {ν ν' : HodgeTateWeightFamily p} {b : (Qb →+* Ql p) → ℤ} {j : Qb →+* Ql p} {i : I} {x : ℤ}
    (hx : x ∈ wB σ ν ν' b j i) : ∃ t ∈ ν (j.comp (σ i : Qb →+* Qb)), ∃ v ∈ ν' j,
      x = t + b (j.comp (σ i : Qb →+* Qb)) + v := by
  simp only [wB, multisetSumset, Multiset.mem_bind, Multiset.mem_map] at hx
  obtain ⟨_, ⟨t, ht, rfl⟩, v, hv, rfl⟩ := hx
  exact ⟨t, ht, v, hv, rfl⟩

theorem add_sumset (s t u : Multiset ℤ) : multisetSumset (s + t) u = multisetSumset s u + multisetSumset t u := by
  simp only [multisetSumset, Multiset.add_bind]

theorem finsetSum_sumset {J : Type} (S : Finset J) (x : J → Multiset ℤ) (u : Multiset ℤ) :
    multisetSumset (∑ i ∈ S, x i) u = ∑ i ∈ S, multisetSumset (x i) u := by
  induction S using Finset.induction_on with
  | empty => simp [multisetSumset]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sumset, ih]

theorem localCrystallineClusterBreak_of (h1 : BkL) (h2 : BkS) (h3 : BkT)
    (hS : ∀ (p : ℕ) [Fact p.Prime], DeRhamReciprocity.F.BlockSumRelation.SumLawP p) : SeedBreakStatements.LocalCrystallineClusterBreak := by
  intro hPD _ p _ N d m L M I _ σ B₀ e Z B A ν ν' b C hF hI hd hm hZ hInd hB hA hPZ hPA hSg hND hCν hCν' hsep
    P j hP hpP hj
  have L0 := PadicHodge.local_admissibility_laws p
  obtain ⟨j₁, j₂, i₀, hj₁, hj₂, hord⟩ := hSg.2 P hP hpP
  obtain ⟨γ₁, hγ₁⟩ := (PadicHodge.trans p).conj P j j₁ hj hj₁
  obtain ⟨γ₂, hγ₂⟩ := (PadicHodge.trans p).conj P j j₂ hj hj₂
  have e₁ : jc γ₁ j = j₁ := RingHom.ext fun x => (hγ₁ x).symm
  have e₂ : jc γ₂ j = j₂ := RingHom.ext fun x => (hγ₂ x).symm
  obtain ⟨H, oH, hHle, bl⟩ := h1 p d m L M I σ B₀ Z A ν ν' b P j hF hZ hA hPZ hPA hP hpP hj
  obtain ⟨n₂, h, f, X, hX0⟩ := h3 p N d m L M I σ B₀ e Z B A P j i₀ hF hZ hInd hB hA hP hpP hj
  have hX := fun g (hg : g ∈ H) => hX0 g (hHle hg)
  obtain ⟨i₁, hi₁⟩ := Fintype.exists_ne_of_one_lt_card hI i₀
  haveI : Nonempty {i // i ≠ i₀} := ⟨⟨i₁, hi₁⟩⟩
  have pos1 : 0 < d * m := Nat.mul_pos hd hm
  have hN : N = Fintype.card I * d := by simpa using Fintype.card_congr e
  have pos2 : 0 < n₂ := by
    rw [hN] at h
    have : 2 * (d * m) ≤ Fintype.card I * d * m := by
      have := Nat.mul_le_mul_right (d * m) hI
      nlinarith
    omega
  set ρ₂ : PadicHodge.LRep p n₂ := fun g => RegularReciprocity.BlockDiagonalGeometric.bdU f fun i => localTensorBlock j (σ i.1) Z A g with hρ₂
  have s2 := h2 p (hS p) (d * m) n₂ {i // i ≠ i₀} H (fun i => localTensorBlock j (σ i.1) Z A) f ρ₂ oH (fun g _ => rfl)
    (fun i => ⟨(bl i.1).1, (bl i.1).2.1⟩)
  set M₁ : PadicHodge.Γ p → Multiset ℤ := fun γ => wB σ ν ν' b (jc γ j) i₀ with hM₁
  set M₂ : PadicHodge.Γ p → Multiset ℤ := fun γ => ∑ i : {i // i ≠ i₀}, wB σ ν ν' b (jc γ j) i.1 with hM₂
  have ht1 : ∀ γ, PadicHodge.HasHT H (localTensorBlock j (σ i₀) Z A) γ (M₁ γ) := fun γ => (bl i₀).2.2 γ
  have ht2 : ∀ γ, PadicHodge.HasHT H ρ₂ γ (M₂ γ) := fun γ => s2.2.2 γ _ fun i => (bl i.1).2.2 γ
  have hc : HasTwoWeightClusters H (h ▸ PadicHodge.localPullbackRep j (tn B A) : PadicHodge.LRep p (d * m + n₂)) (localTensorBlock j (σ i₀) Z A) ρ₂ := by
    refine ⟨X, M₁, M₂, γ₁, γ₂, pos1, pos2, hX, (bl i₀).1, s2.1, (bl i₀).2.1, s2.2.1, fun γ => ⟨ht1 γ, ht2 γ⟩,
      ?_, ?_⟩
    · intro x hx y hy
      simp only [hM₁, hM₂, e₁] at hx hy
      obtain ⟨t, ht, v, hv, rfl⟩ := exists_eq_add_of_mem_blockWeights hx
      obtain ⟨i, -, hy⟩ := Multiset.mem_sum.1 hy
      obtain ⟨t', ht', v', hv', rfl⟩ := exists_eq_add_of_mem_blockWeights hy
      have o := (hord i.1 i.2).1
      have sp := hsep j₁ i.1 i₀ i.2
      rw [abs_of_pos (by linarith)] at sp
      have a1 := abs_le.1 (hCν _ t ht); have a2 := abs_le.1 (hCν' _ v hv)
      have a3 := abs_le.1 (hCν _ t' ht'); have a4 := abs_le.1 (hCν' _ v' hv')
      linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
    · intro x hx y hy
      simp only [hM₁, hM₂, e₂] at hx hy
      obtain ⟨t, ht, v, hv, rfl⟩ := exists_eq_add_of_mem_blockWeights hx
      obtain ⟨i, -, hy⟩ := Multiset.mem_sum.1 hy
      obtain ⟨t', ht', v', hv', rfl⟩ := exists_eq_add_of_mem_blockWeights hy
      have o := (hord i.1 i.2).2
      have sp := hsep j₂ i.1 i₀ i.2
      rw [abs_of_neg (by linarith)] at sp
      have a1 := abs_le.1 (hCν _ t ht); have a2 := abs_le.1 (hCν' _ v hv)
      have a3 := abs_le.1 (hCν _ t' ht'); have a4 := abs_le.1 (hCν' _ v' hv')
      linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have hM : ∀ γ, PadicHodge.HasHT H (PadicHodge.localPullbackRep j (tn B A)) γ (M₁ γ + M₂ γ) := by
    intro γ
    have c1 := (bl i₀).1
    have cB := ((hS p) (d * m) n₂ H (localTensorBlock j (σ i₀) Z A) ρ₂).1 c1 s2.1
    have htB := ((hS p) (d * m) n₂ H (localTensorBlock j (σ i₀) Z A) ρ₂).2.2 (L0.cris_dR _ _ _ c1) (L0.cris_dR _ _ _ s2.1) γ _ _
      (ht1 γ) (ht2 γ)
    have R := L0.res (d * m + n₂) H H (BlockSumRelation.localBlockSum (localTensorBlock j (σ i₀) Z A) ρ₂)
      (h ▸ PadicHodge.localPullbackRep j (tn B A) : PadicHodge.LRep p (d * m + n₂)) X 1 oH (fun g hg => by simpa using hg)
      (fun g hg => Units.ext (by
        simp only [inv_one, one_mul, mul_one, Units.val_mul, BlockSumRelation.blockSum_val]; exact hX g hg))
    have R2 := (R.2.2.2.1 (L0.hodgeTateOfDeRham _ _ _ (L0.cris_dR _ _ _ cB))).2 γ (M₁ γ + M₂ γ)
    rw [mul_one] at R2
    exact (ht_cast h H _ γ _).1 (R2.1 htB)
  obtain ⟨χ, a, K, -, rel, chr, hma, γa, γb, hcl⟩ := PairSideConditions.weights_left_right_lt_cast L0 IntegralConjugateBound.conjInt (hS p)
    (BlockSumRelation.relSumP_holds IntegralConjugateBound.near (hS p)) (hPD p) h H (PadicHodge.localPullbackRep j (tn B A)) (localTensorBlock j (σ i₀) Z A) ρ₂
    (fun γ => M₁ γ + M₂ γ) oH hM hc
  have eM : ∀ γ, M₁ γ + M₂ γ = multisetSumset (inducedWeights σ (fun j => (ν j).map (· + b j)) (jc γ j)) (ν' (jc γ j)) := by
    intro γ
    simp only [hM₁, hM₂, inducedWeights, finsetSum_sumset]
    exact (Fintype.sum_eq_add_sum_subtype_ne _ i₀).symm
  refine ⟨K, χ, a, fun x => Sum.elim (fun _ => i₀) (fun y => (f y).1.1) (finSumFinEquiv.symm (Fin.cast h x)),
    i₀, γa, γb, chr, fun γ x y hxy => ?_, rel, fun i => ?_, fun x y hx hy => ?_⟩
  · have nd := hND (jc γ j)
    rw [← eM γ, ← hma γ] at nd
    exact Multiset.inj_on_of_nodup_map nd x (Finset.mem_univ_val x) y (Finset.mem_univ_val y) hxy
  · by_cases hi : i = i₀
    · subst hi
      exact ⟨Fin.cast h.symm (finSumFinEquiv (Sum.inl ⟨0, pos1⟩)), by
        simp only [cast_cs, Equiv.symm_apply_apply, Sum.elim_inl]⟩
    · exact ⟨Fin.cast h.symm (finSumFinEquiv (Sum.inr (f.symm ⟨⟨i, hi⟩, ⟨0, pos1⟩⟩))), by
        simp only [cast_cs, Equiv.symm_apply_apply, Sum.elim_inr, Equiv.apply_symm_apply]⟩
  · refine hcl x y ?_ ?_
    · rcases hxx : finSumFinEquiv.symm (Fin.cast h x) with u | u
      · rfl
      · exfalso; simp only [hxx, Sum.elim_inr] at hx; exact (f u).1.2 hx
    · rcases hyy : finSumFinEquiv.symm (Fin.cast h y) with u | u
      · exfalso; simp only [hyy, Sum.elim_inl] at hy; exact hy rfl
      · rfl

end WeightSumCastAssembly
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F LocalTensorBlocks
namespace BlockNumberingPermutation
variable {p : ℕ} [Fact p.Prime]

def tri {I : Type} [DecidableEq I] (i₀ : I) (k : ℕ) : I × Fin k ≃ Fin k ⊕ (Σ _ : {i // i ≠ i₀}, Fin k) where
  toFun x := if h : x.1 = i₀ then Sum.inl x.2 else Sum.inr ⟨⟨x.1, h⟩, x.2⟩
  invFun := Sum.elim (fun v => (i₀, v)) (fun w => (w.1.1, w.2))
  left_inv := by
    rintro ⟨i, v⟩
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv := by
    rintro (v | ⟨⟨i, hi⟩, v⟩)
    · simp
    · simp [hi]

def eps {I : Type} [DecidableEq I] {N d m : ℕ} (e : Fin N ≃ I × Fin d) (i₀ : I) :
    Fin (N * m) ≃ Fin (d * m) ⊕ (Σ _ : {i // i ≠ i₀}, Fin (d * m)) :=
  (finProdFinEquiv.symm.trans ((e.prodCongr (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl I) finProdFinEquiv).trans (tri i₀ (d * m))))))

theorem eps_apply {I : Type} [DecidableEq I] {N d m : ℕ} (e : Fin N ≃ I × Fin d) (i₀ : I) (s : Fin N) (t : Fin m) :
    eps (m := m) e i₀ (finProdFinEquiv (s, t)) = tri i₀ (d * m) ((e s).1, finProdFinEquiv ((e s).2, t)) := by
  simp [eps]

theorem generic_tensor_apply₂ {m n : ℕ} (r : Rep m (Ol p)) (w : Rep n (Ol p)) (g : G) (s s' : Fin m) (t t' : Fin n) :
    (gen (tn r w) g).val (finProdFinEquiv (s, t)) (finProdFinEquiv (s', t')) =
      (gen r g).val s s' * (gen w g).val t t' := by
  rw [PolarisedDeformation.mt1.gen_tensor_val]
  simp [PolarisedDeformation.mt1.rx, Matrix.kroneckerMap_apply]

theorem cast_val {a b : ℕ} (h : a = b) (ρ : PadicHodge.LRep p a) (g : PadicHodge.Γ p) (u v : Fin b) :
    ((h ▸ ρ : PadicHodge.LRep p b) g).val u v = (ρ g).val (Fin.cast h.symm u) (Fin.cast h.symm v) := by
  subst h; rfl

theorem perm_conj {n : ℕ} (π : Fin n ≃ Fin n) (F : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) :
    π.toPEquiv.toMatrix * F * π.symm.toPEquiv.toMatrix = F.submatrix π π := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl

def permMatrixGL₃ {n : ℕ} (π : Fin n ≃ Fin n) : GL (Fin n) (PadicHodge.Qp p) :=
  ⟨π.toPEquiv.toMatrix, π.symm.toPEquiv.toMatrix, by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext u v; simp [PEquiv.toMatrix_apply, Matrix.one_apply], by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext u v; simp [PEquiv.toMatrix_apply, Matrix.one_apply]⟩

theorem entry {N d m n₂ : ℕ} {L M : Fld} {I : Type} [Fintype I] [DecidableEq I] {σ : I → G} {B₀ : Finset ℕ}
    {e : Fin N ≃ I × Fin d} {Z : Rep d (Ol p)} {B : Rep N (Ol p)} {A : Rep m (Ol p)} {P : Ideal Zb}
    {j : Qb →+* Ql p} (i₀ : I) (hF : SplitFieldPair p L M σ B₀) (hInd : IsInducedInBasis L M σ e Z B) (hP : P.IsMaximal)
    (hpP : (p : Zb) ∈ P) (f : Fin n₂ ≃ Σ _ : {i // i ≠ i₀}, Fin (d * m)) (g : PadicHodge.Γ p) (hg : g ∈ PadicHodge.localGaloisComap j L P)
    (x y : Fin (N * m)) :
    (PadicHodge.localPullbackRep j (tn B A) g).val x y = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (localTensorBlock j (σ i₀) Z A g).val 0 0 (RegularReciprocity.BlockDiagonalGeometric.bdU f fun i => localTensorBlock j (σ i.1) Z A g).val)
      (((eps (m := m) e i₀).trans ((Equiv.sumCongr (Equiv.refl _) f.symm).trans finSumFinEquiv)) x)
      (((eps (m := m) e i₀).trans ((Equiv.sumCongr (Equiv.refl _) f.symm).trans finSumFinEquiv)) y) := by
  have hg' : PadicHodge.res j g ∈ loc L P := hg
  have hspl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L Q ≤ Gal M :=
    fun Q hQ hq => (hF.spl Q hQ (Or.inr hq)).2
  have hbl := InducedRepProperties.InducedLocalBlocks.blk L M σ e Z B hF.cosetRepresentatives hInd _ (Subgroup.mem_inf.1 hg').2
    (fun i => InducedRepProperties.InducedDeRham.diag L M σ hF.cosetRepresentatives hspl P hP hpP _ hg' i)
  obtain ⟨⟨s, t⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨s', t'⟩, rfl⟩ := finProdFinEquiv.surjective y
  have e1 : (PadicHodge.localPullbackRep j (tn B A) g).val = (gen (tn B A) (PadicHodge.res j g)).val := rfl
  have e2 : ∀ i : I, (localTensorBlock j (σ i) Z A g).val = (gen (tn (InducedRepProperties.InducedLocalBlocks.conjugateRep₂ (σ i) Z) A) (PadicHodge.res j g)).val :=
    fun i => rfl
  rw [e1, generic_tensor_apply₂, hbl]
  simp only [Equiv.trans_apply, eps_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    RegularReciprocity.BlockDiagonalGeometric.bd, InducedRepProperties.InducedLocalBlocks.fb, Equiv.sigmaEquivProd_symm_apply, Equiv.sumCongr_apply]
  rcases hs : e s with ⟨i, k⟩
  rcases hs' : e s' with ⟨i', k'⟩
  simp only [Matrix.blockDiagonal'_apply]
  by_cases hi : i = i₀ <;> by_cases hi' : i' = i₀
  · subst hi; subst hi'
    simp [tri, e2, generic_tensor_apply₂]
  · subst hi
    simp [tri, hi', Ne.symm hi']
  · subst hi'
    simp [tri, hi]
  · simp only [tri, hi, hi', dif_neg, not_false_eq_true, Equiv.coe_fn_mk, Sum.map_inr, Matrix.fromBlocks_apply₂₂,
      RegularReciprocity.BlockDiagonalGeometric.bdU, RegularReciprocity.BlockDiagonalGeometric.bd, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply]
    by_cases hii : i = i'
    · subst hii
      simp [e2, generic_tensor_apply₂]
    · have hne : (⟨i, hi⟩ : {i // i ≠ i₀}) ≠ ⟨i', hi'⟩ := fun h => hii (congrArg Subtype.val h)
      simp [hii, hne]

end BlockNumberingPermutation

theorem LocalTensorBlocks.bkT_holds : LocalTensorBlocks.BkT := by
  intro p _ N d m L M I _ _ σ B₀ e Z B A P j i₀ hF hZ hInd hB hA hP hpP hj
  have hc := Fintype.card_congr (BlockNumberingPermutation.eps (m := m) e i₀)
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at hc
  set f : Fin (Fintype.card (Σ _ : {i // i ≠ i₀}, Fin (d * m))) ≃ Σ _ : {i // i ≠ i₀}, Fin (d * m) :=
    (Fintype.equivFin _).symm
  refine ⟨_, hc, f, BlockNumberingPermutation.permMatrixGL₃ ((finCongr hc).symm.trans ((BlockNumberingPermutation.eps (m := m) e i₀).trans
    ((Equiv.sumCongr (Equiv.refl _) f.symm).trans finSumFinEquiv))), fun g hg => ?_⟩
  rw [show ∀ π : Fin (d * m + Fintype.card (Σ _ : {i // i ≠ i₀}, Fin (d * m))) ≃ _,
      (BlockNumberingPermutation.permMatrixGL₃ (p := p) π).val * _ * (BlockNumberingPermutation.permMatrixGL₃ (p := p) π)⁻¹.val = _ from
    fun π => BlockNumberingPermutation.perm_conj π _]
  ext u v
  rw [BlockNumberingPermutation.cast_val, BlockNumberingPermutation.entry i₀ hF hInd hP hpP f g hg]
  rfl

end DeRhamReciprocity.N
end
end
