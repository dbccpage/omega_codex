import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.DualComplex
section
open scoped Matrix
open Matrix Polynomial NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.BlockSumRepresentations
section mat
variable {m n : ℕ} {A : Type} [CommRing A]
def finBlockDiag (M : Matrix (Fin m) (Fin m) A) (U : Matrix (Fin n) (Fin n) A) : Matrix (Fin (m + n)) (Fin (m + n)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 U)
theorem finBlockDiag_mul (M M' : Matrix (Fin m) (Fin m) A) (U U' : Matrix (Fin n) (Fin n) A) :
    finBlockDiag M U * finBlockDiag M' U' = finBlockDiag (M * M') (U * U') := by
  simp [finBlockDiag, Matrix.fromBlocks_multiply]
theorem finBlockDiag_one : finBlockDiag (1 : Matrix (Fin m) (Fin m) A) (1 : Matrix (Fin n) (Fin n) A) = 1 := by
  simp [finBlockDiag, Matrix.fromBlocks_one]
theorem finBlockDiag_map {B : Type} [CommRing B] (f : A →+* B) (M : Matrix (Fin m) (Fin m) A) (U : Matrix (Fin n) (Fin n) A) :
    (finBlockDiag M U).map f = finBlockDiag (M.map f) (U.map f) := by
  rw [finBlockDiag, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ f.map_zero,
    Matrix.map_zero _ f.map_zero]; rfl
theorem charpoly_finBlockDiag (M : Matrix (Fin m) (Fin m) A) (U : Matrix (Fin n) (Fin n) A) :
    (finBlockDiag M U).charpoly = M.charpoly * U.charpoly := by
  rw [finBlockDiag, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
theorem finBlockDiag_castAdd_castAdd (M : Matrix (Fin m) (Fin m) A) (U : Matrix (Fin n) (Fin n) A) (i j : Fin m) :
    finBlockDiag M U (Fin.castAdd n i) (Fin.castAdd n j) = M i j := by simp [finBlockDiag]
theorem finBlockDiag_castAdd_natAdd (M : Matrix (Fin m) (Fin m) A) (U : Matrix (Fin n) (Fin n) A) (i : Fin m) (j : Fin n) :
    finBlockDiag M U (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by simp [finBlockDiag]
theorem finBlockDiag_natAdd_castAdd (M : Matrix (Fin m) (Fin m) A) (U : Matrix (Fin n) (Fin n) A) (i : Fin n) (j : Fin m) :
    finBlockDiag M U (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by simp [finBlockDiag]
theorem finBlockDiag_natAdd_natAdd (M : Matrix (Fin m) (Fin m) A) (U : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    finBlockDiag M U (Fin.natAdd m i) (Fin.natAdd m j) = U i j := by simp [finBlockDiag]
end mat
section vec
variable {m n : ℕ} {K : Type} [Field K]
def inL (m n : ℕ) : (Fin m → K) →ₗ[K] (Fin (m + n) → K) where
  toFun y := Fin.append y 0
  map_add' x y := funext fun i => by refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' a x := funext fun i => by refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
def inR (m n : ℕ) : (Fin n → K) →ₗ[K] (Fin (m + n) → K) where
  toFun y := Fin.append 0 y
  map_add' x y := funext fun i => by refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' a x := funext fun i => by refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
def prR (m n : ℕ) : (Fin (m + n) → K) →ₗ[K] (Fin n → K) where
  toFun x j := x (Fin.natAdd m j)
  map_add' x y := rfl
  map_smul' a x := rfl
def prL (m n : ℕ) : (Fin (m + n) → K) →ₗ[K] (Fin m → K) where
  toFun x j := x (Fin.castAdd n j)
  map_add' x y := rfl
  map_smul' a x := rfl
theorem projRight_inclLeft (y : Fin m → K) : prR m n (inL m n y) = 0 := funext fun j => by simp [prR, inL]
theorem projRight_inclRight (y : Fin n → K) : prR m n (inR m n y) = y := funext fun j => by simp [prR, inR]
theorem projLeft_inclLeft (y : Fin m → K) : prL m n (inL m n y) = y := funext fun j => by simp [prL, inL]
theorem decomp (x : Fin (m + n) → K) : x = inL m n (prL m n x) + inR m n (prR m n x) := funext fun i => by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [prL, prR, inL, inR]
theorem finBlockDiag_mulVec_inclLeft (M : Matrix (Fin m) (Fin m) K) (U : Matrix (Fin n) (Fin n) K) (y : Fin m → K) :
    finBlockDiag M U *ᵥ inL m n y = inL m n (M *ᵥ y) := funext fun i => by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [inL, Matrix.mulVec, dotProduct, Fin.sum_univ_add, finBlockDiag_castAdd_castAdd, finBlockDiag_castAdd_natAdd, finBlockDiag_natAdd_castAdd, finBlockDiag_natAdd_natAdd]
theorem finBlockDiag_mulVec_inclRight (M : Matrix (Fin m) (Fin m) K) (U : Matrix (Fin n) (Fin n) K) (y : Fin n → K) :
    finBlockDiag M U *ᵥ inR m n y = inR m n (U *ᵥ y) := funext fun i => by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [inR, Matrix.mulVec, dotProduct, Fin.sum_univ_add, finBlockDiag_castAdd_castAdd, finBlockDiag_castAdd_natAdd, finBlockDiag_natAdd_castAdd, finBlockDiag_natAdd_natAdd]
theorem projRight_finBlockDiag_mulVec (M : Matrix (Fin m) (Fin m) K) (U : Matrix (Fin n) (Fin n) K) (x : Fin (m + n) → K) :
    prR m n (finBlockDiag M U *ᵥ x) = U *ᵥ prR m n x := by
  conv_lhs => rw [decomp x]
  rw [Matrix.mulVec_add, finBlockDiag_mulVec_inclLeft, finBlockDiag_mulVec_inclRight, map_add, projRight_inclLeft, projRight_inclRight, zero_add]
end vec
section rep
variable {m n : ℕ} {A : Type} [CommRing A]
def dS (a : GL (Fin m) A) (b : GL (Fin n) A) : GL (Fin (m + n)) A :=
  ⟨finBlockDiag a.val b.val, finBlockDiag (a⁻¹).val (b⁻¹).val, by
    rw [finBlockDiag_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel]; exact finBlockDiag_one, by
    rw [finBlockDiag_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel]; exact finBlockDiag_one⟩
def repBlockSum₂ (r : AutomorphyLiftingStatement.Rep m A) (c : AutomorphyLiftingStatement.Rep n A) : AutomorphyLiftingStatement.Rep (m + n) A := fun g => dS (r g) (c g)
end rep
section gal
variable {m n l : ℕ} [Fact l.Prime]
theorem genericFibre_repBlockSum (r : Rep m (Ol l)) (c : Rep n (Ol l)) (g : G) :
    (gen (repBlockSum₂ r c) g).val = finBlockDiag (gen r g).val (gen c g).val := finBlockDiag_map _ _ _
theorem continuous_finBlockDiag : Continuous fun x : Matrix (Fin m) (Fin m) (Ql l) × Matrix (Fin n) (Fin n) (Ql l) => finBlockDiag x.1 x.2 := by
  simp only [finBlockDiag, Matrix.reindex_apply]
  refine Continuous.matrix_submatrix ?_ _ _
  exact Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const continuous_snd
theorem isRep_repBlockSum {H : Subgroup G} {r : Rep m (Ol l)} {c : Rep n (Ol l)} (hr : IsRep H r) (hc : IsRep H c) :
    IsRep H (repBlockSum₂ r c) :=
  ⟨fun a ha b hb => Units.ext (by
      show finBlockDiag _ _ = finBlockDiag _ _ * finBlockDiag _ _
      rw [hr.1 a ha b hb, hc.1 a ha b hb, finBlockDiag_mul]; rfl), by
    simp only [genericFibre_repBlockSum]
    exact continuous_finBlockDiag.comp_continuousOn (hr.2.prodMk hc.2)⟩
variable {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ}
theorem frobenius_charpoly_repBlockSum {r : Rep m (Ol l)} {c : Rep n (Ol l)} {P : Ideal Zb} {H H' : ℂ[X]} (F : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r H)
    (F' : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P c H') : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (repBlockSum₂ r c) (H * H') :=
  ⟨fun g hg => Units.ext (by
      show finBlockDiag _ _ = 1
      rw [F.1 g hg, F'.1 g hg]; exact finBlockDiag_one), fun φ hφ => by
    rw [genericFibre_repBlockSum, charpoly_finBlockDiag, Polynomial.map_mul, F.2 φ hφ, F'.2 φ hφ]⟩
end gal
section semis
variable {m n l : ℕ} [Fact l.Prime]
theorem semisimple_of_eq_finBlockDiag {H : Subgroup G} {R₁ : Rep m (Ql l)} {R₂ : Rep n (Ql l)} {T : Rep (m + n) (Ql l)}
    (hT : ∀ g ∈ H, (T g).val = finBlockDiag (R₁ g).val (R₂ g).val) (h1 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R₁) (h2 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R₂) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ H T := by
  intro W hW
  have iL : ∀ g ∈ H, ∀ y, (T g).val *ᵥ inL m n y = inL m n ((R₁ g).val *ᵥ y) := fun g hg y => by
    rw [hT g hg, finBlockDiag_mulVec_inclLeft]
  have iR : ∀ g ∈ H, ∀ y, (T g).val *ᵥ inR m n y = inR m n ((R₂ g).val *ᵥ y) := fun g hg y => by
    rw [hT g hg, finBlockDiag_mulVec_inclRight]
  have pR : ∀ g ∈ H, ∀ x, prR m n ((T g).val *ᵥ x) = (R₂ g).val *ᵥ prR m n x := fun g hg x => by
    rw [hT g hg, projRight_finBlockDiag_mulVec]
  obtain ⟨C₁, c1, k1⟩ := h1 (W.comap (inL m n)) (fun g hg y hy => by
    show inL m n _ ∈ W
    rw [← iL g hg]; exact hW g hg _ hy)
  obtain ⟨C₂, c2, k2⟩ := h2 (W.map (prR m n)) (fun g hg y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨_, hW g hg x hx, pR g hg x⟩)
  refine ⟨C₁.map (inL m n) ⊔ C₂.map (inR m n), fun g hg v hv => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨y, hy, rfl⟩ := ha
    obtain ⟨z, hz, rfl⟩ := hb
    rw [Matrix.mulVec_add, iL g hg, iR g hg]
    exact Submodule.add_mem_sup ⟨_, c1 g hg y hy, rfl⟩ ⟨_, c2 g hg z hz, rfl⟩
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxW hxC
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxC
    obtain ⟨y, hy, rfl⟩ := ha
    obtain ⟨z, hz, rfl⟩ := hb
    have ez : z = 0 := by
      have h := k2.disjoint.le_bot (show z ∈ W.map (prR m n) ⊓ C₂ from
        ⟨⟨_, hxW, by rw [map_add, projRight_inclLeft, projRight_inclRight, zero_add]⟩, hz⟩)
      simpa using h
    subst ez
    have ey : y = 0 := by
      have h := k1.disjoint.le_bot (show y ∈ W.comap (inL m n) ⊓ C₁ from ⟨by simpa using hxW, hy⟩)
      simpa using h
    subst ey
    simp
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx2 : prR m n x ∈ W.map (prR m n) ⊔ C₂ := by rw [k2.sup_eq_top]; trivial
    obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.1 hx2
    obtain ⟨w, hw, rfl⟩ := hu
    set x' := x - w - inR m n c with hx'
    have e' : x' = inL m n (prL m n x') := by
      conv_lhs => rw [decomp x']
      have : prR m n x' = 0 := by rw [hx', map_sub, map_sub, projRight_inclRight, ← huc]; abel
      rw [this, map_zero, add_zero]
    have hy : prL m n x' ∈ W.comap (inL m n) ⊔ C₁ := by rw [k1.sup_eq_top]; trivial
    obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Submodule.mem_sup.1 hy
    have ex : x = (w + inL m n y₁) + (inL m n y₂ + inR m n c) := by
      have : x = x' + w + inR m n c := by rw [hx']; abel
      rw [this, e', ← hy12, map_add]; abel
    rw [ex]
    refine Submodule.add_mem_sup (W.add_mem hw hy₁) ?_
    exact Submodule.add_mem_sup ⟨_, hy₂, rfl⟩ ⟨_, hc, rfl⟩
end semis
section ats
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {m n : ℕ}
theorem atS_blockSum {S : Set (Pl F)} {l₁ l₂ L : Pl F → Multiset ℂ} {r₁ : Rep m (Ol p)} {r₂ : Rep n (Ol p)}
    (h1 : UnitaryTraceFormula.AtS ι E₀ S l₁ r₁) (h2 : UnitaryTraceFormula.AtS ι E₀ S l₂ r₂)
    (hL : ∀ w, UnitaryTraceFormula.NormalizedHeckePolynomial (m + n) w (L w) = UnitaryTraceFormula.NormalizedHeckePolynomial m w (l₁ w) * UnitaryTraceFormula.NormalizedHeckePolynomial n w (l₂ w)) :
    UnitaryTraceFormula.AtS ι E₀ S L (repBlockSum₂ r₁ r₂) :=
  ⟨isRep_repBlockSum h1.1 h2.1, semisimple_of_eq_finBlockDiag (fun g _ => genericFibre_repBlockSum r₁ r₂ g) h1.2.1 h2.2.1, fun w v hw hs => by
    rw [hL w]; exact frobenius_charpoly_repBlockSum (h1.2.2 w v hw hs) (h2.2.2 w v hw hs)⟩
end ats
end WeightedShifting.BlockSumRepresentations
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.FrobeniusTracePolynomial
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ}

lemma ex_pol (M : Matrix (Fin n) (Fin n) (Ql p)) : ∃ Ms, M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Ms :=
  ⟨M.charpoly.roots, by
    have := (IsAlgClosed.splits M.charpoly).eq_prod_roots
    rwa [(Matrix.charpoly_monic _).leadingCoeff, map_one, one_mul] at this⟩

lemma tr_pol {E : Type} [Field E] [IsAlgClosed E] {M : Matrix (Fin n) (Fin n) E} {Ms : Multiset E}
    (h : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Ms) : M.trace = Ms.sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, h, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, roots_multiset_prod_X_sub_C]

lemma charpoly_pow_map_eq_roots_pow {M : Matrix (Fin n) (Fin n) (Ql p)} {A' : Multiset ℂ}
    (h : M.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A') (m : ℕ) :
    (M ^ m).charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (A'.map (· ^ m)) := by
  obtain ⟨Ms, hM⟩ := ex_pol M
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map]
  rw [hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map] at h
  rw [← AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj h]
  simp [Multiset.map_map]

lemma tr_map {M : Matrix (Fin n) (Fin n) (Ql p)} {A' : Multiset ℂ}
    (h : M.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A') : ι M.trace = A'.sum := by
  obtain ⟨Ms, hM⟩ := ex_pol M
  rw [hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map] at h
  rw [← AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj h, tr_pol hM]
  simp [map_multiset_sum]

lemma sum_sh (a b : Multiset ℂ) (c y : ℂ) (m : ℕ) :
    (((a + b.map (· * y)).map (c * ·)).map (· ^ m)).sum =
      ((a.map (c * ·)).map (· ^ m)).sum + y ^ m * ((b.map (c * ·)).map (· ^ m)).sum := by
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
  rw [← Multiset.sum_map_mul_left]
  congr 1
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  ring

lemma hom_gen {H : Subgroup G} {r : Rep n (Ol p)} (h : IsRep H r) : IsHom H (gen r) := fun a ha b hb => by
  simp only [gen, h.1 a ha b hb, map_mul]

def chr {F : Fld} {s : Rep 1 (Ol p)} (h : IsRep (Gal F) s) : ↥(Gal F) →* (Ql p)ˣ :=
  Matrix.GeneralLinearGroup.det.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hom_gen h)).toHomUnits

lemma chr_val {F : Fld} {s : Rep 1 (Ol p)} (h : IsRep (Gal F) s) (g : ↥(Gal F)) :
    ((chr h g : (Ql p)ˣ) : Ql p) = (gen s g).val 0 0 := by
  simp [chr, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH]

lemma tr_frob {F : Fld} [NumberField F] [IsCMField F] {w : Pl F} {P : Ideal Zb} {r : Rep n (Ol p)}
    {lam : Multiset ℂ} (hF : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F P r (UnitaryTraceFormula.NormalizedHeckePolynomial n w lam)) {φ : G} (hφ : IsFrob F P φ) (m : ℕ) :
    ι (((gen r φ⁻¹).val ^ m).trace) =
      ((lam.map ((SymplecticTransfer.qv w : ℂ) ^ (((n : ℂ) - 1) / 2) * ·)).map (· ^ m)).sum :=
  tr_map ι (charpoly_pow_map_eq_roots_pow ι (by rw [hF.2 φ hφ]; exact UnitaryTraceFormula.HeckePolynomialLimits.HP_map _ _ _) m)

end WeightedShifting.FrobeniusTracePolynomial
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.DenseFrobeniusTraceRelation
open FrobeniusTracePolynomial
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

def InverseFrobeniusAtSplitPlaces (F : Fld) [NumberField F] [IsCMField F] (E₀ : Fld) (S : Finset (Pl F)) : Set G :=
  {g | ∃ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w) (φ : G), (w ∉ (S : Set (Pl F)) ∧ UnitarySimilitudeShimura.SplitE E₀ w) ∧
    IsFrob F v.P φ ∧ g = φ⁻¹}

lemma dn_sub (E₀ : Fld) (S : Finset (Pl F)) : InverseFrobeniusAtSplitPlaces F E₀ S ⊆ Gal F := by
  rintro _ ⟨w, v, φ, -, hφ, rfl⟩
  exact inv_mem hφ.1

lemma dn_dense {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base F E₀) (S : Finset (Pl F)) : (Gal F : Set G) ⊆ closure (InverseFrobeniusAtSplitPlaces F E₀ S) :=
  UnitaryTraceFormula.HeckePolynomialLimits.dens hB S.finite_toSet

lemma dn_ne {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base F E₀) (S : Finset (Pl F)) : (InverseFrobeniusAtSplitPlaces F E₀ S).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := dn_dense hB S (one_mem (Gal F))
  rw [h, closure_empty] at this
  exact this

lemma eq_on {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base F E₀) (S : Finset (Pl F)) {X : Type} [TopologicalSpace X] [T2Space X]
    {f f' : G → X} (h : ContinuousOn f (Gal F)) (h' : ContinuousOn f' (Gal F))
    (e : ∀ g ∈ InverseFrobeniusAtSplitPlaces F E₀ S, f g = f' g) : ∀ g ∈ Gal F, f g = f' g := fun g hg =>
  Set.EqOn.of_subset_closure e h h' (dn_sub E₀ S) (dn_dense hB S) hg

lemma continuousOn_character_entry {s : Rep 1 (Ol p)} (hs : IsRep (Gal F) s) :
    ContinuousOn (fun g => (gen s g).val 0 0) (Gal F) :=
  (continuous_id.matrix_elem 0 0).comp_continuousOn hs.2

lemma cont_tr {n : ℕ} {r : Rep n (Ol p)} (hr : IsRep (Gal F) r) :
    ContinuousOn (fun g => (gen r g).val.trace) (Gal F) :=
  continuous_id.matrix_trace.comp_continuousOn hr.2

theorem rel {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base F E₀) {N : ℕ} {S : Finset (Pl F)} {a b : Pl F → Multiset ℂ}
    {z : Pl F → ℂ} {s : Rep 1 (Ol p)} (hs : IsRep (Gal F) s)
    (hz : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P s (X - C (z w)))
    {R : ℕ → Rep (2 * N) (Ol p)}
    (hR : ∀ i ≤ 2 * N + 1, UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (fun w => a w + (b w).map (· * z w ^ i)) (R i))
    {i : ℕ} (hi : i ≤ 2 * N + 1) : ∀ g ∈ Gal F,
    (1 - (gen s g).val 0 0) * ((gen (R 0) g).val.trace - (gen (R i) g).val.trace) =
      (1 - (gen s g).val 0 0 ^ i) * ((gen (R 0) g).val.trace - (gen (R 1) g).val.trace) := by
  have h0 : 0 ≤ 2 * N + 1 := Nat.zero_le _
  have h1 : 1 ≤ 2 * N + 1 := by omega
  refine eq_on hB S (f := fun g => (1 - (gen s g).val 0 0) * ((gen (R 0) g).val.trace - (gen (R i) g).val.trace))
    (f' := fun g => (1 - (gen s g).val 0 0 ^ i) * ((gen (R 0) g).val.trace - (gen (R 1) g).val.trace))
    (((continuousOn_const.sub (continuousOn_character_entry hs)).mul ((cont_tr (hR 0 h0).1).sub (cont_tr (hR i hi).1))))
    (((continuousOn_const.sub ((continuousOn_character_entry hs).pow i)).mul ((cont_tr (hR 0 h0).1).sub (cont_tr (hR 1 h1).1))))
    ?_
  rintro _ ⟨w, v, φ, ⟨hw, hsp⟩, hφ, rfl⟩
  have t : ∀ j ≤ 2 * N + 1, ι ((gen (R j) φ⁻¹).val.trace) =
      (((a w).map ((SymplecticTransfer.qv w : ℂ) ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) * ·)).map (· ^ 1)).sum +
      (z w ^ j) ^ 1 * (((b w).map ((SymplecticTransfer.qv w : ℂ) ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) * ·)).map (· ^ 1)).sum := fun j hj => by
    have := tr_frob ι ((hR j hj).2.2 w v hw hsp) hφ 1
    rw [pow_one, sum_sh] at this
    exact this
  have hv := UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι (hz w v hw hsp) hφ
  apply ι.injective
  simp only [map_mul, map_sub, map_one, map_pow]
  rw [hv, t 0 h0, t i hi, t 1 h1]
  ring

end WeightedShifting.DenseFrobeniusTraceRelation
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.FrobeniusCharpolyRoots
open FrobeniusTracePolynomial
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

lemma gen_pow {n : ℕ} {r : Rep n (Ol p)} (hr : IsRep (Gal F) r) (g : ↥(Gal F)) (m : ℕ) :
    (gen r ((g ^ m : ↥(Gal F)) : G)).val = (gen r (g : G)).val ^ m :=
  map_pow (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hom_gen hr)) g m

lemma character_entry_pow {s : Rep 1 (Ol p)} (hs : IsRep (Gal F) s) (g : ↥(Gal F)) (m : ℕ) :
    (gen s ((g ^ m : ↥(Gal F)) : G)).val 0 0 = (gen s (g : G)).val 0 0 ^ m := by
  rw [← chr_val hs, ← chr_val hs, map_pow, Units.val_pow_eq_pow_val]

lemma not_mem_roots {a : ℕ} {M M' : Matrix (Fin a) (Fin a) (Ql p)} (e : M * M' = 1) {Ms : Multiset (Ql p)}
    (h : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Ms) : 0 ∉ Ms := fun h0 => by
  have d : M.det ≠ 0 := fun d => by
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, d, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [Matrix.det_eq_prod_roots_charpoly, h, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, roots_multiset_prod_X_sub_C] at d
  exact d (Multiset.prod_eq_zero h0)

theorem frobA {E₀ : Fld} {N : ℕ} {S : Finset (Pl F)} {a b : Pl F → Multiset ℂ}
    {z : Pl F → ℂ} {s : Rep 1 (Ol p)} (hs : IsRep (Gal F) s)
    (hz : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P s (X - C (z w)))
    {R : ℕ → Rep (2 * N) (Ol p)}
    (hR : ∀ i ≤ 2 * N + 1, UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (fun w => a w + (b w).map (· * z w ^ i)) (R i))
    {a' b' : ℕ} {A : ↥(Gal F) →* Matrix (Fin a') (Fin a') (Ql p)} {B : ↥(Gal F) →* Matrix (Fin b') (Fin b') (Ql p)}
    (hA : ∀ i ≤ 2 * N + 1, ∀ g : ↥(Gal F),
      (gen (R i) (g : G)).val.trace = (A g).trace + (gen s (g : G)).val 0 0 ^ i * (B g).trace)
    (hP : MultisetEqOfPowerSumsEq) {w : Pl F} (v : UnitarySimilitudeShimura.Over F w) (hw : w ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ w) (ha : 0 ∉ a w)
    (hzw : ∀ e : ℕ, 0 < e → z w ^ e ≠ 1) {φ : G} (hφ : IsFrob F v.P φ) :
    (A ⟨φ⁻¹, inv_mem hφ.1⟩).charpoly.map ι.toRingHom =
      AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((a w).map ((SymplecticTransfer.qv w : ℂ) ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) * ·)) := by
  set g0 : ↥(Gal F) := ⟨φ⁻¹, inv_mem hφ.1⟩ with hg0
  set c : ℂ := (SymplecticTransfer.qv w : ℂ) ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) with hc
  have h0 : 0 ≤ 2 * N + 1 := Nat.zero_le _
  have h1 : 1 ≤ 2 * N + 1 := by omega
  have t : ∀ j ≤ 2 * N + 1, ∀ m : ℕ, ι ((gen (R j) ((g0 ^ m : ↥(Gal F)) : G)).val.trace) =
      (((a w).map (c * ·)).map (· ^ m)).sum + (z w ^ j) ^ m * (((b w).map (c * ·)).map (· ^ m)).sum :=
    fun j hj m => by
      rw [gen_pow (hR j hj).1, ← sum_sh]
      exact tr_frob ι ((hR j hj).2.2 w v hw hsp) hφ m
  have hv : ∀ m : ℕ, ι ((gen s ((g0 ^ m : ↥(Gal F)) : G)).val 0 0) = z w ^ m := fun m => by
    rw [character_entry_pow hs, map_pow, UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι (hz w v hw hsp) hφ]
  have key : ∀ m : ℕ, 1 ≤ m → ι ((A g0 ^ m).trace) = (((a w).map (c * ·)).map (· ^ m)).sum := fun m hm => by
    have e0 := congrArg ι (hA 0 h0 (g0 ^ m))
    have e1 := congrArg ι (hA 1 h1 (g0 ^ m))
    rw [t 0 h0 m] at e0
    rw [t 1 h1 m] at e1
    simp only [map_add, map_mul, map_pow, hv, pow_zero, one_pow, one_mul, pow_one] at e0 e1
    have hz1 : z w ^ m - 1 ≠ 0 := sub_ne_zero.2 (hzw m (by omega))
    have : ι (B g0 ^ m).trace = (((b w).map (c * ·)).map (· ^ m)).sum := by
      have e2 : (z w ^ m - 1) * (ι (B g0 ^ m).trace - (((b w).map (c * ·)).map (· ^ m)).sum) = 0 := by
        linear_combination e0 - e1
      rcases mul_eq_zero.1 e2 with h | h
      · exact absurd h hz1
      · exact sub_eq_zero.1 h
    linear_combination -e0 - this
  obtain ⟨Ms, hM⟩ := ex_pol (A g0)
  have trm : ∀ m : ℕ, ι ((A g0 ^ m).trace) = ((Ms.map ι).map (· ^ m)).sum := fun m => by
    rw [tr_pol (AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ hM m)]
    simp [map_multiset_sum, Multiset.map_map, Function.comp_def]
  have m0 : 0 ∉ Ms.map ι := fun h => by
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h
    rw [(map_eq_zero_iff ι ι.injective)] at e
    subst e
    exact not_mem_roots (M' := A g0⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) hM hx
  have c0 : c ≠ 0 := fun h => UnitaryTraceFormula.HeckePolynomialLimits.cast_residueCard_ne_zero w ((Complex.cpow_eq_zero_iff _ _).1 h).1
  have m1 : 0 ∉ (a w).map (c * ·) := fun h => by
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h
    rcases mul_eq_zero.1 e with h' | h'
    · exact c0 h'
    · exact ha (h' ▸ hx)
  have eq := hP ℂ (Ms.map ι) ((a w).map (c * ·)) m0 m1 fun m hm _ => by rw [← trm m, key m hm]
  rw [hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map, ← eq]
  rfl

end WeightedShifting.FrobeniusCharpolyRoots
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
noncomputable section
namespace WeightedShifting.TwistedSummandConstruction
open FrobeniusTracePolynomial
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

def rq {N : ℕ} (A : ↥(Gal F) →* Matrix (Fin N) (Fin N) (Ql p)) : Rep N (Ql p) := fun g =>
  if h : g ∈ Gal F then A.toHomUnits ⟨g, h⟩ else 1

lemma extendedRep_val_of_mem_gal {N : ℕ} (A : ↥(Gal F) →* Matrix (Fin N) (Fin N) (Ql p)) {g : G} (h : g ∈ Gal F) :
    (rq A g).val = A ⟨g, h⟩ := by
  simp [rq, h]

lemma cexp (q : ℂ) (hq : q ≠ 0) (N : ℕ) (x : ℂ) :
    q ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) * x = q ^ (((N : ℂ) - 1) / 2) * (x * q ^ ((N : ℂ) / 2)) := by
  rw [mul_comm x, ← mul_assoc, ← Complex.cpow_add _ _ hq]
  congr 2
  push_cast
  ring

theorem build {E₀ : Fld} {N M : ℕ} {S : Set (Pl F)} {lam : Pl F → Multiset ℂ}
    {A : ↥(Gal F) →* Matrix (Fin N) (Fin N) (Ql p)} (sA : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A) {R0 : Rep M (Ol p)}
    (hR0 : IsRep (Gal F) R0)
    (hu : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → Unram F v.P R0)
    {I : Matrix (Fin M) (Fin N) (Ql p)} {P : Matrix (Fin N) (Fin M) (Ql p)} (hPI : P * I = 1)
    (hI : ∀ g : ↥(Gal F), (gen R0 (g : G)).val * I = I * A g)
    (hF : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → ∀ (φ : G) (hφ : IsFrob F v.P φ),
      (A ⟨φ⁻¹, inv_mem hφ.1⟩).charpoly.map ι.toRingHom =
        AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((lam w).map ((SymplecticTransfer.qv w : ℂ) ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) * ·))) :
    ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ S (fun w => (lam w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2))) r := by
  have hA : ∀ g : ↥(Gal F), A g = P * (gen R0 (g : G)).val * I := fun g => by
    rw [Matrix.mul_assoc, hI, ← Matrix.mul_assoc, hPI, Matrix.one_mul]
  have hom : IsHom (Gal F) (rq A) := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, extendedRep_val_of_mem_gal A hx, extendedRep_val_of_mem_gal A hy, extendedRep_val_of_mem_gal A (mul_mem hx hy), ← map_mul]
    rfl)
  have cont : ContinuousOn (fun g => (rq A g).val) (Gal F) :=
    ((((continuous_const (y := P)).matrix_mul continuous_id).matrix_mul (continuous_const (y := I))).comp_continuousOn hR0.2 :
      ContinuousOn (fun g => P * (gen R0 g).val * I) (Gal F)).congr fun g hg => by
      change (rq A g).val = P * (gen R0 g).val * I
      rw [extendedRep_val_of_mem_gal A hg, hA ⟨g, hg⟩]
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (rq A) := fun V hV =>
    (sA V fun g v hv => by
        have := hV g g.2 v hv
        rwa [extendedRep_val_of_mem_gal A g.2] at this).imp fun W h =>
      ⟨fun g hg v hv => by rw [extendedRep_val_of_mem_gal A hg]; exact h.1 ⟨g, hg⟩ v hv, h.2⟩
  obtain ⟨ρ, hρ, hiso⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.lat (k := F) (R := rq A) ⟨hom, cont⟩
  refine ⟨ρ, hρ, UnitarySimilitudeShimura.IdempotentLifting₂.semisimple_of_iso hiso ss, fun w v hw hsp => ?_⟩
  obtain ⟨X, hX⟩ := hiso
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have u0 := hu w v hw hsp g hg
    have e1 : rq A g = 1 := Units.ext (by
      rw [extendedRep_val_of_mem_gal A hg.2, hA ⟨g, hg.2⟩]
      simp [gen, u0, hPI])
    have e := hX g hg.2
    rw [e1, mul_one, mul_inv_cancel] at e
    exact UnitarySimilitudeShimura.FromSplitPrimes.gen_inj (by rw [← gen, e, map_one])
  · rw [hX φ⁻¹ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj, extendedRep_val_of_mem_gal A (inv_mem hφ.1), hF w v hw hsp φ hφ, UnitaryTraceFormula.HeckePolynomialLimits.HP_map]
    change AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _
    congr 1
    simp only [Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun x _ => cexp _ (UnitaryTraceFormula.HeckePolynomialLimits.cast_residueCard_ne_zero w) N x

end WeightedShifting.TwistedSummandConstruction
end
end
section
open groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CocycleClassDescent
open ArithmeticGroupCohomology (IsCoc IsCob)
variable {T Γ Γ' : Type} [CommRing T] [Group Γ] [Group Γ'] {M' : Rep T Γ'} {M : Rep T Γ} {q n : ℕ}
  (C : ((Fin q → Γ') → M'.V) →ₗ[T] ((Fin n → Γ) → M.V))

theorem i_inj {k G : Type} [CommRing k] [Group G] (A : Rep k G) (m : ℕ) : Function.Injective (iCocycles A m) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

def mapCocycle (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (z : cocycles M' q) : cocycles M n :=
  cocyclesMk (C (iCocycles M' q z)) (hc _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z))

theorem i_mapCocycle (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (z : cocycles M' q) :
    iCocycles M n (mapCocycle C hc z) = C (iCocycles M' q z) :=
  iCocycles_mk _ (hc _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z))

def cocyclesToCohomologyMap (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) : cocycles M' q →ₗ[T] groupCohomology M n where
  toFun z := (π M n).hom (mapCocycle C hc z)
  map_add' z w := by
    have e : mapCocycle C hc (z + w) = mapCocycle C hc z + mapCocycle C hc w := i_inj M n (by
      rw [map_add, i_mapCocycle, i_mapCocycle, i_mapCocycle, map_add, map_add])
    rw [e, map_add]
  map_smul' t z := by
    have e : mapCocycle C hc (t • z) = t • mapCocycle C hc z := i_inj M n (by
      rw [map_smul, i_mapCocycle, i_mapCocycle, map_smul, map_smul])
    rw [e, map_smul]
    rfl

theorem exists_desc (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (hb : ∀ z, IsCob M' q z → IsCob M n (C z)) :
    ∃ α : groupCohomology M' q →ₗ[T] groupCohomology M n,
      (∀ z : cocycles M' q, ∃ z' : cocycles M n, iCocycles M n z' = C (iCocycles M' q z) ∧
        α ((π M' q).hom z) = (π M n).hom z') ∧
      ((∀ z, IsCoc M' q z → IsCob M n (C z) → IsCob M' q z) → Function.Injective α) := by
  let P : cocycles M' q →ₗ[T] groupCohomology M' q := (π M' q).hom
  have hP : Function.Surjective P := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj M' q
  have hk : LinearMap.ker P ≤ LinearMap.ker (cocyclesToCohomologyMap C hc) := fun z hz => by
    have h1 : (π M' q).hom z = 0 := hz
    show (π M n).hom (mapCocycle C hc z) = 0
    refine (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M n _).2 ?_
    rw [i_mapCocycle]
    exact hb _ ((ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M' q z).1 h1)
  let e := LinearMap.quotKerEquivOfSurjective P hP
  let α : groupCohomology M' q →ₗ[T] groupCohomology M n :=
    (LinearMap.ker P).liftQ (cocyclesToCohomologyMap C hc) hk ∘ₗ e.symm.toLinearMap
  have hα : ∀ z, α (P z) = (π M n).hom (mapCocycle C hc z) := fun z => by
    show (LinearMap.ker P).liftQ (cocyclesToCohomologyMap C hc) hk (e.symm (P z)) = _
    have : e.symm (P z) = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this, Submodule.liftQ_apply]; rfl
  refine ⟨α, fun z => ⟨mapCocycle C hc z, i_mapCocycle C hc z, hα z⟩, fun H => ?_⟩
  refine (injective_iff_map_eq_zero α).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := hP x
  rw [hα, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, i_mapCocycle] at hx
  exact (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M' q z).2 (H _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z) hx)

end CocycleClassDescent
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace EigenvectorPolynomialAction
variable {T Γ : Type} [CommRing T] [Group Γ]

theorem piSurj (M : Rep T Γ) (n : ℕ) : Function.Surjective (π M n) :=
  ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj M n

theorem iInj (M : Rep T Γ) (n : ℕ) : Function.Injective (iCocycles M n) :=
  ArithmeticGroupCohomology.PolynomialOperatorMap₂.i_inj M n

theorem semiEx (M : Rep T Γ) (φ : Γ →* Γ) (u : M.V →ₗ[T] M.V) (hu : ∀ γ v, u (M.ρ (φ γ) v) = M.ρ γ (u v)) (n : ℕ) :
    ∃ β : groupCohomology M n →ₗ[T] groupCohomology M n,
      ArithmeticGroupCohomology.Induces φ M M u.toAddMonoidHom n β.toAddMonoidHom := by
  obtain ⟨β, h1, h2, -⟩ := ArithmeticGroupCohomology.semiMap T T Γ Γ φ M M u.toAddMonoidHom n (fun γ x => hu γ x)
  exact ⟨{ β with map_smul' := fun t x => h2 t t (fun y => u.map_smul t y) x }, h1⟩

def op (M : Rep T Γ) (φ : Γ →* Γ) (u : M.V →ₗ[T] M.V) (hu : ∀ γ v, u (M.ρ (φ γ) v) = M.ρ γ (u v)) (n : ℕ) :
    groupCohomology M n →ₗ[T] groupCohomology M n :=
  Classical.choose (semiEx M φ u hu n)

theorem opInd (M : Rep T Γ) (φ : Γ →* Γ) (u : M.V →ₗ[T] M.V) (hu : ∀ γ v, u (M.ρ (φ γ) v) = M.ρ γ (u v)) (n : ℕ) :
    ArithmeticGroupCohomology.Induces φ M M u.toAddMonoidHom n (op M φ u hu n).toAddMonoidHom :=
  Classical.choose_spec (semiEx M φ u hu n)

theorem mapInd {A B : Rep T Γ} (f : A ⟶ B) (n : ℕ) :
    ArithmeticGroupCohomology.Induces (MonoidHom.id Γ) A B f.hom.toLinearMap.toAddMonoidHom n
      (map (MonoidHom.id Γ) f n).hom.toAddMonoidHom := by
  intro z
  refine ⟨cocyclesMap (MonoidHom.id Γ) f n z, fun γ => ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id Γ) f) n) z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    exact congrFun h γ
  · simpa using π_map_apply (MonoidHom.id Γ) f n z
theorem induced_operators_naturality {A B : Rep T Γ} (f : A ⟶ B) (φ : Γ →* Γ) (uA : A.V →ₗ[T] A.V) (uB : B.V →ₗ[T] B.V)
    (hf : ∀ v, f.hom (uA v) = uB (f.hom v)) (n : ℕ)
    (βA : groupCohomology A n →+ groupCohomology A n) (βB : groupCohomology B n →+ groupCohomology B n)
    (iA : ArithmeticGroupCohomology.Induces φ A A uA.toAddMonoidHom n βA) (iB : ArithmeticGroupCohomology.Induces φ B B uB.toAddMonoidHom n βB)
    (x : groupCohomology A n) : map (MonoidHom.id Γ) f n (βA x) = βB (map (MonoidHom.id Γ) f n x) := by
  obtain ⟨z, rfl⟩ := piSurj A n x
  obtain ⟨zA, hA1, hA2⟩ := iA z
  obtain ⟨zAB, hAB1, hAB2⟩ := mapInd f n zA
  obtain ⟨zf, hf1, hf2⟩ := mapInd f n z
  obtain ⟨w, hw1, hw2⟩ := iB zf
  have e1 : map (MonoidHom.id Γ) f n (π A n zA) = π B n zAB := hAB2
  have e2 : map (MonoidHom.id Γ) f n (π A n z) = π B n zf := hf2
  rw [hA2, e1, e2, hw2]
  congr 1
  apply iInj B n
  funext γ
  rw [hAB1, hw1, hA1, hf1]
  simp only [MonoidHom.id_apply]
  exact hf _

theorem powEig {M : Type} [AddCommGroup M] [Module T M] (β : M →ₗ[T] M) (a : T) (x : M)
    (hx : β x = a • x) (k : ℕ) : (β ^ k) x = a ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hx, smul_smul, pow_succ]

theorem aevalEig {M : Type} [AddCommGroup M] [Module T M] (β : M →ₗ[T] M) (a : T) (x : M)
    (hx : β x = a • x) (P : Polynomial T) : Polynomial.aeval β P x = P.eval a • x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, powEig β a x hx k, Polynomial.eval_monomial,
      Module.algebraMap_end_apply, smul_smul]
end EigenvectorPolynomialAction
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SubrepresentationProjection
variable {T Γ Q : Type} [CommRing T] [Group Γ] [Group Q]

abbrev stableSubmoduleRep₃ (V : Rep T Γ) (S : Submodule T V.V) (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) : Rep T Γ :=
  Rep.of (Subrepresentation.toRepresentation (⟨S, fun γ v hv => hS γ v hv⟩ : Subrepresentation V.ρ))

theorem stableSubmoduleRep_rho_val (V : Rep T Γ) (S : Submodule T V.V) (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (γ : Γ)
    (x : S) : @Subtype.val V.V (· ∈ S) ((stableSubmoduleRep₃ V S hS).ρ γ x) = V.ρ γ x := rfl

def incl (V : Rep T Γ) {S S' : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S)
    (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S') (h : S ≤ S') : stableSubmoduleRep₃ V S hS ⟶ stableSubmoduleRep₃ V S' hS' :=
  Rep.ofHom ⟨Submodule.inclusion h, fun γ => by ext v; rfl⟩

def inclTop (V : Rep T Γ) {S : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) : stableSubmoduleRep₃ V S hS ⟶ V :=
  Rep.ofHom (ρ := (stableSubmoduleRep₃ V S hS).ρ) (σ := V.ρ) ⟨S.subtype, fun γ => by ext v; rfl⟩

theorem wd (π : Γ →* Q) (V : Rep T Γ) {S S' : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S)
    (hN : ∀ γ ∈ π.ker, ∀ v ∈ S', V.ρ γ v - v ∈ S) {γ γ' : Γ} (h : π γ = π γ') (v : V.V) (hv : v ∈ S') :
    V.ρ γ v - V.ρ γ' v ∈ S := by
  have hk : γ⁻¹ * γ' ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have e : V.ρ γ' v = V.ρ γ (V.ρ (γ⁻¹ * γ') v) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  rw [e, ← map_sub]
  apply hS
  rw [← neg_sub]
  exact S.neg_mem (hN _ hk v hv)
section quo
abbrev low (V : Rep T Γ) (S S' : Submodule T V.V) : Submodule T S' := S.comap S'.subtype

theorem mkEq (π : Γ →* Q) (V : Rep T Γ) {S S' : Submodule T V.V}
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S')
    (hN : ∀ γ ∈ π.ker, ∀ v ∈ S', V.ρ γ v - v ∈ S) {γ γ' : Γ} (h : π γ = π γ') (x : S') :
    (Submodule.Quotient.mk ((V.ρ γ).restrict (hS' γ) x) : S' ⧸ low V S S') =
      Submodule.Quotient.mk ((V.ρ γ').restrict (hS' γ') x) := by
  rw [Submodule.Quotient.eq]
  exact wd π V hS hN h x x.2

theorem lowLe (V : Rep T Γ) {S S' : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S)
    (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S') (γ : Γ) :
    low V S S' ≤ (low V S S').comap ((V.ρ γ).restrict (hS' γ)) := fun v hv => hS γ v hv

def qρ (π : Γ →* Q) (hπ : Function.Surjective π) (V : Rep T Γ) {S S' : Submodule T V.V}
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S')
    (hN : ∀ γ ∈ π.ker, ∀ v ∈ S', V.ρ γ v - v ∈ S) : Representation T Q (S' ⧸ low V S S') where
  toFun q := (low V S S').mapQ (low V S S') ((V.ρ (Function.surjInv hπ q)).restrict (hS' _))
    (lowLe V hS hS' _)
  map_one' := by
    apply LinearMap.ext; intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.mapQ_apply, mkEq π V hS hS' hN (γ' := 1) (by rw [Function.surjInv_eq hπ, map_one]) x]
      congr 1
      apply Subtype.ext
      simp
  map_mul' q r := by
    apply LinearMap.ext; intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [Module.End.mul_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
        mkEq π V hS hS' hN (γ' := Function.surjInv hπ q * Function.surjInv hπ r)
          (by rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ]) x]
      congr 1
      apply Subtype.ext
      simp

theorem qρ_pi (π : Γ →* Q) (hπ : Function.Surjective π) (V : Rep T Γ) {S S' : Submodule T V.V}
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S')
    (hN : ∀ γ ∈ π.ker, ∀ v ∈ S', V.ρ γ v - v ∈ S) (γ : Γ) (x : S') : qρ π hπ V hS hS' hN (π γ) (Submodule.Quotient.mk x) =
    Submodule.Quotient.mk ((V.ρ γ).restrict (hS' γ) x) :=
  mkEq π V hS hS' hN (Function.surjInv_eq hπ (π γ)) x

abbrev pc (π : Γ →* Q) (hπ : Function.Surjective π) (V : Rep T Γ) {S S' : Submodule T V.V}
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S')
    (hN : ∀ γ ∈ π.ker, ∀ v ∈ S', V.ρ γ v - v ∈ S) : Rep T Q := Rep.of (qρ π hπ V hS hS' hN)

def proj (π : Γ →* Q) (hπ : Function.Surjective π) (V : Rep T Γ) {S S' : Submodule T V.V}
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S')
    (hN : ∀ γ ∈ π.ker, ∀ v ∈ S', V.ρ γ v - v ∈ S) : stableSubmoduleRep₃ V S' hS' ⟶ Rep.res π (pc π hπ V hS hS' hN) :=
  Rep.ofHom (ρ := (stableSubmoduleRep₃ V S' hS').ρ) (σ := (qρ π hπ V hS hS' hN).comp π)
    ⟨(low V S S').mkQ, fun γ => by
      apply LinearMap.ext; intro x
      exact (qρ_pi π hπ V hS hS' hN γ x).symm⟩
end quo
end SubrepresentationProjection
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SubrepresentationShortExact
open SubrepresentationProjection
variable {T Γ Q : Type} [CommRing T] [Group Γ] [Group Q]

theorem mapInjOfBij {A B : Rep.{0} T Γ} (f : A ⟶ B) (hb : Function.Bijective f.hom) (n : ℕ) :
    Function.Injective (map (MonoidHom.id Γ) f n) := by
  let e := LinearEquiv.ofBijective f.hom.toLinearMap hb
  have he : ∀ v, f.hom (e.symm v) = v := fun v => e.apply_symm_apply v
  obtain ⟨g, hg⟩ := Rep.hom_surjective (A := B) (B := A) ⟨e.symm.toLinearMap, fun γ => by
      apply LinearMap.ext; intro v
      apply hb.1
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      rw [he, Rep.hom_comm_apply, he]⟩
  have hfg : f ≫ g = 𝟙 A := by
    ext v
    change g.hom (f.hom v) = v
    rw [hg]
    exact e.symm_apply_apply v
  intro x y hxy
  have h := congrArg (map (MonoidHom.id Γ) g n) hxy
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← map_id_comp, hfg, map_id] at h
  exact h

theorem inclProj0 (π : Γ →* Q) (hπ : Function.Surjective π) (V : Rep.{0} T Γ) {S S' : Submodule T V.V}
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S')
    (hN : ∀ γ ∈ π.ker, ∀ v ∈ S', V.ρ γ v - v ∈ S) (h : S ≤ S') :
    incl V hS hS' h ≫ proj π hπ V hS hS' hN = 0 := by
  ext v
  exact (Submodule.Quotient.mk_eq_zero _).2 v.2

def scP (π : Γ →* Q) (hπ : Function.Surjective π) (V : Rep.{0} T Γ) {S S' : Submodule T V.V}
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S')
    (hN : ∀ γ ∈ π.ker, ∀ v ∈ S', V.ρ γ v - v ∈ S) (h : S ≤ S') : ShortComplex (Rep.{0} T Γ) :=
  ShortComplex.mk _ _ (inclProj0 π hπ V hS hS' hN h)

theorem subquotient_shortExact (π : Γ →* Q) (hπ : Function.Surjective π) (V : Rep.{0} T Γ) {S S' : Submodule T V.V}
    (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (hS' : ∀ γ, ∀ v ∈ S', V.ρ γ v ∈ S')
    (hN : ∀ γ ∈ π.ker, ∀ v ∈ S', V.ρ γ v - v ∈ S) (h : S ≤ S') : (scP π hπ V hS hS' hN h).ShortExact :=
  LocallySymmetricDeRham.KernelRepresentationShift.shortExact_of _ (Submodule.inclusion_injective h) (Submodule.mkQ_surjective _)
    (fun (v : S') hv => ⟨(⟨v.1, (Submodule.Quotient.mk_eq_zero (low V S S') (x := v)).1 hv⟩ : S), rfl⟩)

theorem inclTop0 {V W : Rep.{0} T Γ} (κ : V ⟶ W) {S : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S)
    (hK : S = LinearMap.ker κ.hom.toLinearMap) : inclTop V hS ≫ κ = 0 := by
  have hK' : ∀ w ∈ S, κ.hom w = 0 := fun w hw => by rw [hK] at hw; exact hw
  ext v
  exact hK' _ v.2

def scT {V W : Rep.{0} T Γ} (κ : V ⟶ W) {S : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S)
    (hK : S = LinearMap.ker κ.hom.toLinearMap) : ShortComplex (Rep.{0} T Γ) :=
  ShortComplex.mk _ _ (inclTop0 κ hS hK)

theorem kernel_shortExact_of_surjective {V W : Rep.{0} T Γ} (κ : V ⟶ W) {S : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S)
    (hK : S = LinearMap.ker κ.hom.toLinearMap) (hs : Function.Surjective κ.hom) :
    (scT κ hS hK).ShortExact :=
  LocallySymmetricDeRham.KernelRepresentationShift.shortExact_of _ Subtype.val_injective hs
    (fun v hv => ⟨(⟨v, by rw [hK]; exact hv⟩ : S), rfl⟩)

theorem cohBot (V : Rep.{0} T Γ) {S : Submodule T V.V} (hS : ∀ γ, ∀ v ∈ S, V.ρ γ v ∈ S) (h0 : S = ⊥)
    (n : ℕ) (x : groupCohomology (stableSubmoduleRep₃ V S hS) n) : x = 0 := by
  subst h0
  have hv : ∀ w : (⊥ : Submodule T V.V), (w : V.V) = 0 := fun w => (Submodule.mem_bot T).1 w.2
  obtain ⟨z, rfl⟩ := EigenvectorPolynomialAction.piSurj _ n x
  have hz : z = 0 := EigenvectorPolynomialAction.iInj _ n (by
    rw [map_zero]
    funext γ
    exact Subtype.ext ((hv _).trans (hv _).symm))
  rw [hz, map_zero]
end SubrepresentationShortExact
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.UnipotentSummandConstruction
open FrobeniusTracePolynomial TwistedSummandConstruction
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

lemma nil_sum {a M : ℕ} {R0 : Matrix (Fin M) (Fin M) (Ql p)} {A : Matrix (Fin a) (Fin a) (Ql p)}
    {I : Matrix (Fin M) (Fin a) (Ql p)} {P : Matrix (Fin a) (Fin M) (Ql p)} (hPI : P * I = 1)
    (hI : R0 * I = I * A) (h : IsNilpotent (R0 - 1)) : IsNilpotent (A - 1) := by
  obtain ⟨k, hk⟩ := h
  have e1 : (R0 - 1) * I = I * (A - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hI, Matrix.one_mul, Matrix.mul_one]
  have e : ∀ j : ℕ, (R0 - 1) ^ j * I = I * (A - 1) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  refine ⟨k, ?_⟩
  have := congrArg (P * ·) (e k)
  simp only [hk, Matrix.zero_mul, Matrix.mul_zero, ← Matrix.mul_assoc, hPI, Matrix.one_mul] at this
  exact this.symm

theorem buildI {E₀ : Fld} {N M : ℕ} {S : Set (Pl F)} {lam : Pl F → Multiset ℂ} {v : Pl F} {Gv : Multiset ℂ}
    {A : ↥(Gal F) →* Matrix (Fin N) (Fin N) (Ql p)} (sA : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A) {R0 : Rep M (Ol p)}
    (hR0 : IsRep (Gal F) R0)
    (hu : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → Unram F v.P R0)
    {I : Matrix (Fin M) (Fin N) (Ql p)} {P : Matrix (Fin N) (Fin M) (Ql p)} (hPI : P * I = 1)
    (hI : ∀ g : ↥(Gal F), (AutomorphyLiftingStatement.gen R0 (g : G)).val * I = I * A g)
    (hF : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → ∀ (φ : G) (hφ : IsFrob F v.P φ),
      (A ⟨φ⁻¹, inv_mem hφ.1⟩).charpoly.map ι.toRingHom =
        AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((lam w).map ((SymplecticTransfer.qv w : ℂ) ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) * ·)))
    (hFv : ∀ (o : UnitarySimilitudeShimura.Over F v) (φ : G) (hφ : IsFrob F o.P φ),
      (A ⟨φ⁻¹, inv_mem hφ.1⟩).charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Gv)
    (hnv : ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen R0 s).val - 1)) :
    ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ S (fun w => (lam w).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2))) r ∧
      (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Gv) ∧
      ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen r s).val - 1) := by
  have hA : ∀ g : ↥(Gal F), A g = P * (AutomorphyLiftingStatement.gen R0 (g : G)).val * I := fun g => by
    rw [Matrix.mul_assoc, hI, ← Matrix.mul_assoc, hPI, Matrix.one_mul]
  have hom : IsHom (Gal F) (rq A) := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, extendedRep_val_of_mem_gal A hx, extendedRep_val_of_mem_gal A hy, extendedRep_val_of_mem_gal A (mul_mem hx hy), ← map_mul]
    rfl)
  have cont : ContinuousOn (fun g => (rq A g).val) (Gal F) :=
    ((((continuous_const (y := P)).matrix_mul continuous_id).matrix_mul (continuous_const (y := I))).comp_continuousOn hR0.2 :
      ContinuousOn (fun g => P * (AutomorphyLiftingStatement.gen R0 g).val * I) (Gal F)).congr fun g hg => by
      change (rq A g).val = P * (AutomorphyLiftingStatement.gen R0 g).val * I
      rw [extendedRep_val_of_mem_gal A hg, hA ⟨g, hg⟩]
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (rq A) := fun V hV =>
    (sA V fun g v hv => by
        have := hV g g.2 v hv
        rwa [extendedRep_val_of_mem_gal A g.2] at this).imp fun W h =>
      ⟨fun g hg v hv => by rw [extendedRep_val_of_mem_gal A hg]; exact h.1 ⟨g, hg⟩ v hv, h.2⟩
  obtain ⟨ρ, hρ, hiso⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.lat (k := F) (R := rq A) ⟨hom, cont⟩
  obtain ⟨X, hX⟩ := hiso
  refine ⟨ρ, ⟨hρ, UnitarySimilitudeShimura.IdempotentLifting₂.semisimple_of_iso ⟨X, hX⟩ ss, fun w v hw hsp => ?_⟩, fun o φ hφ => ?_, fun o s hs => ?_⟩
  · refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
    · have u0 := hu w v hw hsp g hg
      have e1 : rq A g = 1 := Units.ext (by
        rw [extendedRep_val_of_mem_gal A hg.2, hA ⟨g, hg.2⟩]
        simp [AutomorphyLiftingStatement.gen, u0, hPI])
      have e := hX g hg.2
      rw [e1, mul_one, mul_inv_cancel] at e
      exact UnitarySimilitudeShimura.FromSplitPrimes.gen_inj (by rw [← AutomorphyLiftingStatement.gen, e, map_one])
    · rw [hX φ⁻¹ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
        Matrix.charpoly_units_conj, extendedRep_val_of_mem_gal A (inv_mem hφ.1), hF w v hw hsp φ hφ, UnitaryTraceFormula.HeckePolynomialLimits.HP_map]
      change AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _
      congr 1
      simp only [Multiset.map_map, Function.comp_def]
      exact Multiset.map_congr rfl fun x _ => cexp _ (UnitaryTraceFormula.HeckePolynomialLimits.cast_residueCard_ne_zero w) N x
  · rw [hX φ⁻¹ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj, extendedRep_val_of_mem_gal A (inv_mem hφ.1), hFv o φ hφ]
  · have nA : IsNilpotent ((rq A s).val - 1) := by
      rw [extendedRep_val_of_mem_gal A hs.2]
      exact nil_sum hPI (hI ⟨s, hs.2⟩) (hnv o s hs)
    obtain ⟨k, hk⟩ := nA
    refine ⟨k, ?_⟩
    have e2 : (AutomorphyLiftingStatement.gen ρ s).val - 1 = (X : Matrix (Fin N) (Fin N) (Ql p)) * ((rq A s).val - 1) *
        ((X⁻¹ : GL (Fin N) (Ql p)) : Matrix (Fin N) (Fin N) (Ql p)) := by
      rw [hX s hs.2, Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
    rw [e2, Units.conj_pow, hk, Matrix.mul_zero, Matrix.zero_mul]

end WeightedShifting.UnipotentSummandConstruction
end
end
