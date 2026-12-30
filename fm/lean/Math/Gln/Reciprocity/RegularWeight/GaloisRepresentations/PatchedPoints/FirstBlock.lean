import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedGaloisPoint
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.UnramifiedTaylorWilesBlock
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.RightCosetRepresentatives
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.ExactSequenceAnnihilators
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
open IwahoriModel (Rank)
open scoped Classical Matrix

noncomputable section
namespace IntegralDuality.PatchedPointFirstBlock
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem blk_mul {R : Type} [CommRing R] (A B : BlockMatrix₃ m R) (h : A.toBlocks₁₂ = 0) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ := by
  ext i j
  simp only [Matrix.toBlocks₁₁, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type]
  have : ∀ y, A (Sum.inl i) (Sum.inr y) = 0 := fun y => by
    have := congrFun (congrFun h i) y; simpa [Matrix.toBlocks₁₂] using this
  simp [this]

theorem blk_unit (Z : PatchedRingCoordinates D q k) {U : Ultrafilter ℕ} (hZ : Z.A U) (hLF : Gal D.L ≤ Gal D.F) (γ : ℕ → G)
    (hγ : IsSequenceInSubgroup (Gal D.L) γ) : IsUnit (Z.r γ).toBlocks₁₁.det := by
  have hγ' : IsSequenceInSubgroup (Gal D.L) γ⁻¹ := fun n => inv_mem (hγ n)
  have e : Z.r γ * Z.r γ⁻¹ = 1 := by
    rw [← hZ.mul γ γ⁻¹ (fun n => hLF (hγ n)) (fun n => hLF (hγ' n)), mul_inv_cancel, hZ.one]
  have e2 : (Z.r γ).toBlocks₁₁ * (Z.r γ⁻¹).toBlocks₁₁ = 1 := by
    rw [← blk_mul _ _ (hZ.ev γ hγ).1, e]
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  exact Matrix.isUnit_det_of_right_inverse e2

theorem rhoP_val_eq_reindex_toBlocks [Rank] (Z : PatchedRingCoordinates D q k) {U : Ultrafilter ℕ} (hZ : Z.A U) (hLF : Gal D.L ≤ Gal D.F) (ψ : Pt Z.R)
    (hr : Rank.r = m) (γ : ℕ → G) (hγ : IsSequenceInSubgroup (Gal D.L) γ) :
    (ReciprocityAssembly.A.rhoP Z ψ hr γ).val =
      Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r γ).toBlocks₁₁).map ψ) := by
  have hu : IsUnit (Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r γ).toBlocks₁₁).map ψ)).det := by
    rw [Matrix.det_reindex_self]
    have h1 := (blk_unit Z hZ hLF γ hγ).map (ψ : Z.R.R →+* Ql l)
    rw [RingHom.map_det] at h1
    exact h1
  unfold ReciprocityAssembly.A.rhoP
  simp only [dif_pos hu]
  rfl

theorem coeff_esymm {K : Type} [Field K] [IsAlgClosed K] {r : ℕ} (M : Matrix (Fin r) (Fin r) K) {k' : ℕ}
    (hk : k' ≤ r) : M.charpoly.coeff (r - k') = (-1) ^ k' * M.charpoly.roots.esymm k' := by
  have hm := Matrix.charpoly_monic M
  have hd : M.charpoly.natDegree = r := by simpa using Matrix.charpoly_natDegree_eq_dim M
  have hc : Multiset.card M.charpoly.roots = M.charpoly.natDegree :=
    (Polynomial.splits_iff_card_roots).1 (IsAlgClosed.splits _)
  rw [Polynomial.coeff_eq_esymm_roots_of_card hc (by omega), hm.leadingCoeff, hd]
  have : r - (r - k') = k' := by omega
  rw [this, one_mul]
end IntegralDuality.PatchedPointFirstBlock
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing Polynomial
open IwahoriModel (Rank)
open scoped Classical Matrix

noncomputable section
namespace IntegralDuality.GenericityClauseRoots
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem roots_fn {K : Type} [Field K] [IsAlgClosed K] (M : Matrix (Fin m) (Fin m) K) :
    ∃ a : Fin m → K, M.charpoly = ∏ j, (X - C (a j)) ∧ ∀ x ∈ M.charpoly.roots, ∃ j, a j = x := by
  set L := M.charpoly.roots.toList with hL
  have hc : Multiset.card M.charpoly.roots = M.charpoly.natDegree :=
    (Polynomial.splits_iff_card_roots).1 (IsAlgClosed.splits _)
  have hlen : L.length = m := by
    rw [hL, Multiset.length_toList, hc]; simpa using Matrix.charpoly_natDegree_eq_dim M
  refine ⟨fun j => L.get (Fin.cast hlen.symm j), ?_, ?_⟩
  · have e1 : (∏ j : Fin m, (X - C (L.get (Fin.cast hlen.symm j)))) = (L.map fun x => X - C x).prod := by
      rw [← Fin.prod_univ_fun_getElem]
      exact Fintype.prod_equiv (finCongr hlen.symm) _ _ (fun j => by simp)
    rw [e1, hL, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic M) hc).symm
  · intro x hx
    have : x ∈ L := by rw [hL, Multiset.mem_toList]; exact hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 this
    exact ⟨Fin.cast hlen i, by simpa using hi⟩

theorem gen_cl [Rank] (Z : PatchedRingCoordinates D q k) {U : Ultrafilter ℕ} (hZ : Z.A U) (hLF : Gal D.L ≤ Gal D.F) (ψ : Pt Z.R)
    (hr : Rank.r = m) (c : Ql l) (g₀ : G) (hg : ∀ σ : G, σ * g₀ * σ⁻¹ ∈ Gal D.L)
    (h : ∀ (σ : G) (a : Fin m → Ql l), ((Z.r fun _ => σ * g₀ * σ⁻¹).toBlocks₁₁.map ψ).charpoly =
      ∏ j, (X - C (a j)) → ∀ j j', a j ≠ c * a j') (σ : G) :
    ∀ x ∈ Classicality.eig (ReciprocityAssembly.A.rhoP Z ψ hr fun _ => σ * g₀ * σ⁻¹).val,
      ∀ y ∈ Classicality.eig (ReciprocityAssembly.A.rhoP Z ψ hr fun _ => σ * g₀ * σ⁻¹).val, x ≠ c * y := by
  rw [IntegralDuality.PatchedPointFirstBlock.rhoP_val_eq_reindex_toBlocks Z hZ hLF ψ hr _ (fun _ => hg σ), Classicality.eig, Matrix.charpoly_reindex]
  obtain ⟨a, ha, hm⟩ := roots_fn ((Z.r fun _ => σ * g₀ * σ⁻¹).toBlocks₁₁.map ψ)
  intro x hx y hy
  obtain ⟨j, rfl⟩ := hm x hx
  obtain ⟨j', rfl⟩ := hm y hy
  exact h σ a ha j j'
end IntegralDuality.GenericityClauseRoots
end
end
section

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical Pointwise

noncomputable section
namespace IntegralDuality
def LocCl : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (O' : Subring E)
  (LB : LocalDataAtP O') (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v))
  (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LA) (D : GlobalLiftingData l E LB.m) (cx : G) (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison Dc Pd)
  (Gl : PlaceGaloisData pa κa Dc D cx Pd C) (q k : ℕ) (U : Ultrafilter ℕ) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (hr : Rank.r = LB.m),
  D.Ok → Z.A U → AutomorphicRepresentationsGL.IsCx cx →
  (∀ v, ∃ β : GL (Fin LB.m) (Ql l), ∀ γ ∈ Pd.H v,
    ((Z.r fun _ => PadicHodge.res (Gl.jj v) γ).toBlocks₁₁).map ψ * β.val =
      β.val * (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map (ψ.comp Z.f)) →
  ∀ v, ∃ β : GL (Fin LB.m) (Ql l), ∀ γ ∈ Pd.H v,
    (ReciprocityAssembly.A.rhoP Z ψ hr fun _ => PadicHodge.res (Gl.jj v) γ).val.submatrix (Fin.cast hr.symm) (Fin.cast hr.symm) * β.val =
      β.val * (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map ((ψ.comp Z.f : Pt D.R₀) : D.R₀.R →+* Ql l)

def HeckeClauseFirstBlock : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (J : LvJ L Rank.r)
  (S : Finset (AdelicSymplecticBasics.Pl L)) (hA : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l) (Φ : GlobalFieldFrame l L Rank.r) (Θ : ThD l L Rank.r) (N₀ : ℕ)
  (D : GlobalLiftingData l E LB.m) (k : ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n),
  Classicality.GeneralLinearGlobalData 𝒬 J ix → ReciprocityAssembly.A.IsAdmissibleFrame (Λ := Λ) (𝒬 := 𝒬) (U := U) Φ S ix Θ N₀ → D.Ok → Z.A U → D.L = L →
  (∀ n, Function.Injective (ix n)) → (∀ n a, ∃ γ', FrI (ix n a).1 γ' ∧ HkP ix n (ix n a).1 (thn n γ')) →
  (∀ n, DnW ix Q n ⊆ Gal D.L) →
  (∀ γ : ℕ → G, (∀ n, γ n ∈ DnW ix Q n) → ∀ e : Fin LB.m,
    z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) fun n => W.φ n (MvPolynomial.C (thn n (γ n) e))) =
      ψ ((Z.r γ).toBlocks₁₁.charpoly.coeff e)) →
  (∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) (PS E hA) o)) = (o : Ql l)) →
  (∀ f : ∀ n, 𝔇.H n, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z (algebraMap _ (𝔇.Tr l) f) = 0) →
  ∀ (w : ℕ → AdelicSymplecticBasics.Pl L) (k' : ℕ) (i : ∀ n, 𝒬.I n),
    (∀ n, w n ∈ WeightedShifting.ComparisonPlaces₃ l Φ.c Φ.E₀ (WeightedShifting.addTaylorWilesPlaces S (Λ.w n)) ∧ ix n (i n) = (w n, k', true)) → 0 < k' → ∃ φ : ℕ → G,
    (∀ n, FrAt (w n) (φ n)) ∧
    (Φ.χU (fun n => (φ n)⁻¹) : Ql l) ^ (k' * (k' - 1) / 2) * W.heckeRingValue z (fun n => 𝒬.tW _ n (MvPolynomial.X (i n))) =
      (eig (ReciprocityAssembly.A.rhoP Z ψ W.rk.symm fun n => (φ n)⁻¹).val).esymm k'

def DetCl : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (J : LvJ L Rank.r)
  (hA : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l) (D : GlobalLiftingData l E LB.m) (k : ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k)
  (ψ : Pt Z.R) (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n),
  D.Ok → Z.A U → (∀ n, DnW ix Q n ⊆ Gal D.L) →
  (∀ n i, (∀ k : Fin Rank.r, 𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * thn n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1))))) →
  (∀ γ : ℕ → G, (∀ n, γ n ∈ DnW ix Q n) → ∀ e : Fin LB.m,
    z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) fun n => W.φ n (MvPolynomial.C (thn n (γ n) e))) =
      ψ ((Z.r γ).toBlocks₁₁.charpoly.coeff e)) →
  ∀ i (x : ∀ n, 𝒬.WeylInvariantLevelRing _ n), (∀ n, 𝒬.IsElementarySymmetricInvariant _ n i Rank.r (x n)) →
    ‖W.heckeRingValue z x - (ReciprocityAssembly.A.rhoP Z ψ W.rk.symm fun n => ((Q n).φ i)⁻¹).val.det‖ < 1

def IntCl : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (L : Fld) (ψ : Pt Z.R) (hr : Rank.r = m), D.Ok → PatchedPointsInternal Z U Q → D.L = L →
  (∃ E' : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ i j, ψ (Z.r a i j) ∈ LocalLiftingRing.OE E') ∧
  (∀ K : ℕ, ∃ ρ : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l),
    (∀ᶠ n in (U : Filter ℕ),
      (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F ((Q n).P i) P) → ∀ g ∈ Gal L, ∀ h ∈ Ine P ⊓ Gal L,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
    ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) -
      Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r a).toBlocks₁₁).map ψ) : Matrix _ _ (Ql l)))
def IntCl2 : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (L : Fld) [NumberField L] [IsCMField L] (ψ : Pt Z.R) (hr : Rank.r = m) (cx : G),
  D.Ok → Z.A U → PatchedPointsInternal Z U Q → SecondBlockUnramified Z Q → D.L = L → AutomorphicRepresentationsGL.IsCx cx →
  (∃ E' : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ i j, ψ (Z.r a i j) ∈ LocalLiftingRing.OE E') ∧
  (∀ K : ℕ, ∃ ρ : ℕ → G → Matrix (Fin Rank.r) (Fin Rank.r) (Ol l),
    (∀ᶠ n in (U : Filter ℕ),
      (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F ((Q n).P i) P) → ∀ g ∈ Gal L, ∀ h ∈ Ine P ⊓ Gal L,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      ∀ i, ∀ g ∈ Gal L, ∀ h ∈ Ine (cx • (Q n).P i) ⊓ Gal L,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
    ∀ a, IsSequenceInSubgroup (Gal D.L) a → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) -
      Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (((Z.r a).toBlocks₁₁).map ψ) : Matrix _ _ (Ql l)))
end IntegralDuality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical Matrix

noncomputable section
namespace IntegralDuality.PatchedGaloisInputAssembly
theorem galInOf_aux (hG : ReciprocityAssembly.A.PatchedGaloisPointExistence) (hL : ChangeOfWeight.T.GalLoc) (h1 : IntegralDuality.LocCl) (h2 : IntegralDuality.HeckeClauseFirstBlock) (h3 : IntegralDuality.DetCl)
    (h4 : IntegralDuality.IntCl2) : ChangeOfWeight.T.GalInOf := by
  intro l q _ n₀ Rk E L _ _ U _ Λ 𝒬 ix J₀ S hA _ O' _ LB 𝔇 C ϖ s₀ hSlow hAGl
  intro D k ex Q Z ψ z thn cx Pd Cm Gl Φ Θ N₀ Mf ε₀ hinj hIsE hHk hcx hFr hRes hTh hq2 hchi hDok hZA hZC hPI hPQc auxDataAdmissible hDn
    hOut hgen hOv hε0 hε1 hb hpt hnear hlin hnull heta hut hg0
  have hLF : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_le hDok.cm.le
  have hcx' : AutomorphicRepresentationsGL.IsCx cx := hcx ▸ hFr.base.2.2.2
  have hI := h4 l E LB.m q k D Z U Q L ψ C.rk.symm Φ.cx hDok hZA hPI hPQc Gl.hL hFr.base.2.2.2
  refine ⟨Φ, ReciprocityAssembly.A.rhoP Z ψ C.rk.symm, Θ, N₀, Mf, hcx, hRes, hTh, ?_, hq2, hchi, ?_⟩
  · refine hG l E L q U Λ 𝒬 ix J₀ S hA O' LB 𝔇 C z Φ Θ N₀ LB.m k D ex Q Z ψ C.rk.symm ε₀ hFr hDok hZA hZC auxDataAdmissible Gl.hL
      hOut hgen hε0 hε1 ?_ hnear hOv ?_ ?_ heta hut hb hI.1 hI.2
    · exact fun σ => IntegralDuality.GenericityClauseRoots.gen_cl Z hZA hLF ψ C.rk.symm _ Φ.g₀
        (fun σ' => by rw [Gl.hL]; exact hFr.gen.1 σ') hg0 σ
    · exact h2 l E L q U Λ 𝒬 ix J₀ S hA O' LB 𝔇 C z Φ Θ N₀ D k Q Z ψ thn hAGl.gl hFr hDok hZA Gl.hL hinj hHk hDn
        hpt hlin hnull
    · exact h3 l E L q U Λ 𝒬 ix J₀ hA O' LB 𝔇 C z D k Q Z ψ thn hDok hZA hDn hIsE hpt
  · exact h1 l E L O' LB C.LA C.pa C.κa C.D D cx Pd Cm Gl q k U Z ψ C.rk.symm hDok hZA hcx'
      (hL l E L O' LB C.LA C.pa C.κa C.D D cx Pd Cm Gl q k U Z ψ hDok hZA hcx')
end IntegralDuality.PatchedGaloisInputAssembly
end
end
section
open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace IntegralDuality

theorem heckeClauseFirstBlock_of_zLim (hZL : ZLim) : HeckeClauseFirstBlock := by
  intro _ l _ E L _ _ q U Λ 𝒬 ix J S hA _ O' LB 𝔇 W z Φ Θ N₀ D k Q Z ψ thn hG hF hD hZ hL hinj hHk hDn hpt hz1 hz0
    w k' i hw hk'
  choose γ' hγ' using fun n => hHk n (i n)
  have hkr : k' ≤ Rank.r := by
    have := (hG.ops 0 (i 0)).2.2.2.1
    rwa [(hw 0).2] at this
  have hmem : ∀ n, γ' n ∈ DnW ix Q n := fun n => Or.inr ⟨i n, (hγ' n).1⟩
  have hS : IsSequenceInSubgroup (Gal D.L) γ' := fun n => hDn n (hmem n)
  have hco : ∀ n, thn n (γ' n) (Rank.r - k') = (-1) ^ k' * ((Ideal.absNorm (w n).asIdeal : ℕ) : 𝒬.WeylInvariantLevelRing _ n) ^
      (k' * (k' - 1) / 2) * 𝒬.tW _ n (MvPolynomial.X (i n)) := by
    intro n
    obtain ⟨a, ha1, ha2, -, -⟩ := (hγ' n).2
    have hw1 : (ix n (i n)).1 = w n := by rw [(hw n).2]
    let kk : Fin Rank.r := ⟨k' - 1, by omega⟩
    have hkk : (kk : ℕ) + 1 = k' := by simp [kk]; omega
    have hai : a kk = i n := hinj n (by rw [ha1 kk, (hw n).2, hkk])
    have h := ha2 kk
    rw [hai, hkk, hw1] at h
    rw [h, show k' * (k' - 1) / 2 = k' * (kk : ℕ) / 2 by simp [kk]]
  have hLF : Gal D.L ≤ Gal D.F := fun _ h => IntermediateField.fixingSubgroup_le hD.cm.le h
  have hr0 : Rank.r - k' < LB.m := by rw [W.rk]; omega
  have hpt' := hpt γ' hmem ⟨Rank.r - k', hr0⟩
  simp only [hco] at hpt'
  have hlim : Tendsto (fun n => ((Ideal.absNorm (w n).asIdeal : ℕ) : Ql l)) (U : Filter ℕ)
      (nhds ((Φ.χU γ' : Ql l))) := by
    have h1 := hF.chU γ' (fun n => hL ▸ hS n)
    refine h1.congr fun n => ?_
    have hw1 : (ix n (i n)).1 = w n := by rw [(hw n).2]
    have hov : w n ∉ UnitaryTraceFormula.ovP L l := hw1 ▸ (hG.ops n (i n)).1
    obtain ⟨P, hP1, hP2⟩ := (hγ' n).1
    have h2 := hF.chi.2.2 (w n) (γ' n)⁻¹ hov ⟨P, hw1 ▸ hP1, hP2⟩
    rw [inv_inv] at h2
    rw [h2]; simp
  have hN : z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) fun n =>
      (((Ideal.absNorm (w n).asIdeal) ^ (k' * (k' - 1) / 2) : ℕ) : 𝔇.H n)) =
      (Φ.χU γ' : Ql l) ^ (k' * (k' - 1) / 2) := hZL l E U 𝔇.H (fun n => (𝔇.s n).comp (algebraMap (OE E) (PS E hA))) (𝔇.Tr l)
    (algebraMap _ _) z (fun n => (Ideal.absNorm (w n).asIdeal) ^ (k' * (k' - 1) / 2))
    ((Φ.χU γ' : Ql l) ^ (k' * (k' - 1) / 2)) (fun o => hz1 o) hz0 (by simpa using hlim.pow (k' * (k' - 1) / 2))
  have hsplit : (fun n => W.φ n (MvPolynomial.C ((-1) ^ k' * ((Ideal.absNorm (w n).asIdeal : ℕ) : 𝒬.WeylInvariantLevelRing _ n) ^
      (k' * (k' - 1) / 2) * 𝒬.tW _ n (MvPolynomial.X (i n))))) =
      (-1) ^ k' * (fun n => (((Ideal.absNorm (w n).asIdeal) ^ (k' * (k' - 1) / 2) : ℕ) : 𝔇.H n)) *
        fun n => W.φ n (MvPolynomial.C (𝒬.tW _ n (MvPolynomial.X (i n)))) := by
    funext n
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, map_mul, map_pow, map_neg, map_one, map_natCast,
      Nat.cast_pow]
  have e1 : z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) (fun n => W.φ n (MvPolynomial.C ((-1) ^ k' *
      ((Ideal.absNorm (w n).asIdeal : ℕ) : 𝒬.WeylInvariantLevelRing _ n) ^ (k' * (k' - 1) / 2) * 𝒬.tW _ n (MvPolynomial.X (i n)))))) =
      (-1) ^ k' * (Φ.χU γ' : Ql l) ^ (k' * (k' - 1) / 2) * W.heckeRingValue z (fun n => 𝒬.tW _ n (MvPolynomial.X (i n))) := by
    have hm : ∀ a b c : ∀ n, 𝔇.H n, z (algebraMap _ (𝔇.Tr l) (a * b * c)) =
        z (algebraMap _ (𝔇.Tr l) a) * z (algebraMap _ (𝔇.Tr l) b) * z (algebraMap _ (𝔇.Tr l) c) :=
      fun a b c => by simp only [map_mul]
    have hm1 : z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) ((-1) ^ k')) = (-1) ^ k' := by
      simp only [map_pow, map_neg, map_one]
    refine (congrArg (fun f => z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f)) hsplit).trans ((hm _ _ _).trans ?_)
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hm1 hN) rfl
  rw [e1] at hpt'
  have hblk := IntegralDuality.PatchedPointFirstBlock.rhoP_val_eq_reindex_toBlocks Z hZ hLF ψ W.rk.symm γ' hS
  have hes := IntegralDuality.PatchedPointFirstBlock.coeff_esymm (ReciprocityAssembly.A.rhoP Z ψ W.rk.symm γ').val hkr
  have hc : (ReciprocityAssembly.A.rhoP Z ψ W.rk.symm γ').val.charpoly.coeff (Rank.r - k') =
      ψ ((Z.r γ').toBlocks₁₁.charpoly.coeff (Rank.r - k')) := by
    rw [hblk, Matrix.charpoly_reindex]
    exact (congrArg (fun p => Polynomial.coeff p (Rank.r - k'))
      (Matrix.charpoly_map _ (ψ : Z.R.R →+* Ql l))).trans (Polynomial.coeff_map _ _)
  have h := (hpt'.trans hc.symm).trans hes
  rw [mul_assoc] at h
  refine ⟨fun n => (γ' n)⁻¹, fun n => ?_, ?_⟩
  · have hw1 : (ix n (i n)).1 = w n := by rw [(hw n).2]
    obtain ⟨P, hP1, hP2⟩ := (hγ' n).1
    exact ⟨P, hw1 ▸ hP1, hP2⟩
  simp only [inv_inv]
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h
end IntegralDuality
end
end
section

namespace IntegralDuality

theorem hkCl_holds : HeckeClauseFirstBlock := heckeClauseFirstBlock_of_zLim zLim_of

end IntegralDuality

end
section
open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace IntegralDuality

theorem detCl_of : DetCl := by
  intro _ l _ E L _ _ q U Λ 𝒬 ix J hA _ O' LB 𝔇 W z D k Q Z ψ thn hD hZ hDn hE hpt i x hx
  have hv : ∀ n, Function.Injective
      (InvariantRing.val (𝒬.R (maximalIdeal (PS E hA)) n) (NormFunctor.WQ q Rank.r)) := fun n => Subtype.val_injective
  rcases Nat.eq_zero_or_pos Rank.r with h0 | hpos
  · have hx1 : ∀ n, x n = 1 := fun n => by
      apply hv n
      have h1 := hx n
      simp only [GlobalLevelData.IsElementarySymmetricInvariant] at h1
      have e : ∀ {R : Type} [CommRing R] {m' : ℕ} (t : Fin m' → R) (j : ℕ), j = 0 → NormFunctor.elementarySymmetricValue t j = 1 := by
        rintro R _ m' t j rfl; simp [NormFunctor.elementarySymmetricValue]
      rw [h1, map_one, e _ _ h0]
    have hz : W.heckeRingValue z x = 1 := by
      simp only [ConcretePatchedFunctor.heckeRingValue, hx1, map_one]
      exact (congrArg z (map_one _)).trans (map_one z)
    have : IsEmpty (Fin Rank.r) := by rw [h0]; infer_instance
    rw [hz, Matrix.det_isEmpty, sub_self, norm_zero]
    exact one_pos
  · obtain ⟨γ0, hγ0⟩ : ∃ γ0 : ℕ → G, ∀ n, γ0 n = ((Q n).φ i)⁻¹ := ⟨_, fun _ => rfl⟩
    have hmem : ∀ n, γ0 n ∈ DnW ix Q n := fun n => by
      simp only [DnW, Set.mem_ofPred_eq]
      exact Or.inl ⟨i, hγ0 n⟩
    have hxn : ∀ n, x n = (-1) ^ Rank.r * thn n (γ0 n) 0 := fun n => by
      apply hv n
      rw [hγ0 n]
      have h1 := hx n
      have h2 := hE n i ⟨Rank.r - 1, by omega⟩
      have e1 : Rank.r - 1 + 1 = Rank.r := by omega
      simp only [GlobalLevelData.IsElementarySymmetricInvariant, e1, Nat.sub_self] at h1 h2
      exact h1.trans h2.symm
    have hz : W.heckeRingValue z x = (-1) ^ Rank.r * ψ ((Z.r γ0).toBlocks₁₁.charpoly.coeff 0) := by
      have h3 : W.heckeRingValue z (fun n => thn n (γ0 n) 0) = ψ ((Z.r γ0).toBlocks₁₁.charpoly.coeff 0) :=
        hpt γ0 hmem ⟨0, W.rk ▸ hpos⟩
      let Fh : (∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) →+* Ql l :=
        z.comp ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)).comp (RingHom.pi fun n =>
          ((W.φ n).toRingHom.comp (MvPolynomial.C (σ := LB.IwahoriDoubleCoset₃))).comp (Pi.evalRingHom _ n)))
      have hF : ∀ y, W.heckeRingValue z y = Fh y := fun y => rfl
      have hx' : x = (-1) ^ Rank.r * fun n => thn n (γ0 n) 0 := by
        funext n; rw [hxn n]; simp
      rw [← h3, hF, hF, hx', map_mul, map_pow, map_neg, map_one]
    have hLF : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone hD.cm.le
    have hdet : (ReciprocityAssembly.A.rhoP Z ψ W.rk.symm γ0).val.det = ψ ((Z.r γ0).toBlocks₁₁.det) := by
      rw [IntegralDuality.PatchedPointFirstBlock.rhoP_val_eq_reindex_toBlocks Z hZ hLF ψ W.rk.symm γ0 (fun n => hDn n (hmem n)), Matrix.det_reindex_self]
      exact (RingHom.map_det (ψ : Z.R.R →+* Ql l) _).symm
    have hc : ψ ((Z.r γ0).toBlocks₁₁.det) = (-1) ^ Rank.r * ψ ((Z.r γ0).toBlocks₁₁.charpoly.coeff 0) := by
      rw [Matrix.det_eq_sign_charpoly_coeff, map_mul, map_pow, map_neg, map_one, Fintype.card_fin]
      congr 1
      rw [W.rk]
    have hγ0' : (fun n => ((Q n).φ i)⁻¹) = γ0 := (funext hγ0).symm
    rw [hγ0', hz, hdet, hc, sub_self, norm_zero]
    exact one_pos
end IntegralDuality
end

end
