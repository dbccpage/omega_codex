import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.OpenSubgroupCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.DigitArgumentSuperIncreasingSlopes
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AllPlaces
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section alg
variable {F : Type} [Field F] {n : ℕ}

theorem charpoly_flag (R : Matrix (Fin n) (Fin n) F) (Y : GL (Fin n) F) (a : Fin (n + 1) → F) (ha : ∀ i, a i ≠ 0)
    (hT : (Y⁻¹.val * R * Y.val).BlockTriangular id)
    (hd : ∀ j : Fin n, a j.castSucc * (Y⁻¹.val * R * Y.val) j j = a j.succ) :
    R.charpoly = ∏ j : Fin n, (X - C (a j.succ / a j.castSucc)) := by
  have h1 : (Y⁻¹.val * R * Y.val).charpoly = R.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [← h1, Matrix.charpoly_of_isUpperTriangular _ hT]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hd j, mul_div_cancel_left₀ _ (ha _)]

end alg

section ev
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

def refinementFrobeniusEigenvalue (w : Pl k) {N : ℕ} (α : Fin N → ℂ) (l : Fin N) : Ql p :=
  ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α l)
def initialEigenvalueProduct (w : Pl k) {N : ℕ} (α : Fin N → ℂ) (i : Fin (N + 1)) : Ql p :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin N => (l : ℕ) < i), refinementFrobeniusEigenvalue ι w α l

theorem residueCard_cast_ne_zero₂ (w : Pl k) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
  simp only [SymplecticTransfer.qv, ne_eq, Complex.ofReal_eq_zero, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff]
  exact w.ne_bot

theorem refinementFrobeniusEigenvalue_ne_zero (w : Pl k) {N : ℕ} {α : Fin N → ℂ} (h : ∀ l, α l ≠ 0) (l : Fin N) : refinementFrobeniusEigenvalue ι w α l ≠ 0 := by
  simp only [refinementFrobeniusEigenvalue, ne_eq, map_eq_zero_iff _ ι.symm.injective, mul_eq_zero, not_or]
  exact ⟨fun h' => residueCard_cast_ne_zero₂ w ((Complex.cpow_eq_zero_iff _ _).1 h').1, h l⟩

theorem aF_ne_zero₂ (w : Pl k) {N : ℕ} {α : Fin N → ℂ} (h : ∀ l, α l ≠ 0) (i : Fin (N + 1)) : initialEigenvalueProduct ι w α i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => refinementFrobeniusEigenvalue_ne_zero ι w h l

theorem aF_succ_eq_mul_bet (w : Pl k) {N : ℕ} (α : Fin N → ℂ) (j : Fin N) :
    initialEigenvalueProduct ι w α j.succ = initialEigenvalueProduct ι w α j.castSucc * refinementFrobeniusEigenvalue ι w α j := by
  have : Finset.univ.filter (fun l : Fin N => (l : ℕ) < (j.succ : Fin (N + 1))) =
      insert j (Finset.univ.filter (fun l : Fin N => (l : ℕ) < (j.castSucc : Fin (N + 1)))) := by
    ext l; simp only [Fin.val_succ, Fin.val_castSucc, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff]; omega
  rw [initialEigenvalueProduct, this, Finset.prod_insert (by simp), mul_comm]; rfl

theorem charpoly_map_eq_heckePolynomial (w : Pl k) {N : ℕ} (α : Fin N → ℂ) (hα : ∀ l, α l ≠ 0) (R : Matrix (Fin N) (Fin N) (Ql p))
    (Y : GL (Fin N) (Ql p)) (hT : (Y⁻¹.val * R * Y.val).BlockTriangular id)
    (hd : ∀ j : Fin N, initialEigenvalueProduct ι w α j.castSucc * (Y⁻¹.val * R * Y.val) j j = initialEigenvalueProduct ι w α j.succ) :
    R.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N w (Finset.univ.val.map α) := by
  rw [charpoly_flag R Y _ (aF_ne_zero₂ ι w hα) hT hd, Polynomial.map_prod, UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]
  rw [← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [aF_succ_eq_mul_bet, mul_div_cancel_left₀ _ (aF_ne_zero₂ ι w hα _)]
  simp [refinementFrobeniusEigenvalue]

end ev

def FrobeniusFlagAtIwahoriPlace : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (S T : Finset (Pl k)) Y lam α
  (r : Rep (n + 1) (Ol p)) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), 0 < n → NonPolarizableAndCovers.IsGoodField k p ι (n + 1) →
  n + 1 ≤ PerfectRingCohomology.deg p k v.P → NonPolarizableAndCovers.IwahoriPlaceSets p S T → w ∈ T → NonPolarizableAndCovers.PointWithGaloisRep ι D S T Y lam α r →
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j v.P → ∀ f, UnitarySimilitudeShimura.qw w = p ^ f →
    IsSemistableWithWeilDeligneFlag (PadicHodge.localGaloisComap j k v.P) f (PadicHodge.localPullbackRep j r) (initialEigenvalueProduct ι w (α w))
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section lim
variable {p : ℕ} [Fact p.Prime]

def HasApproximatingFlagData (H : Subgroup (Γ p)) (f : ℕ) {n : ℕ} (ρ : LRep p n) (a : Fin (n + 1) → Qp p) : Prop :=
  ∃ (b : ℕ) (ρs : ℕ → LRep p n) (A : ℕ → Matrix (Fin n) (Fin n) (Qp p)) (α : ℕ → Fin n → Qp p)
    (M : ℕ → Γ p → Multiset ℤ) (ψ : ℕ → Fin (n + 1) → Γ p → (Qp p)ˣ) (κ : ℕ → Fin (n + 1) → Qp p)
    (k : ℕ → Fin (n + 1) → Γ p → ℤ),
  (∀ m, Crys H (ρs m) ∧ IsIntegralRepOn H (ρs m)) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ g ∈ H, ∀ s t, ‖(ρs m g).val s t - (ρ g).val s t‖ ≤ ε) ∧
  (∀ m γ, HasHT H (ρs m) γ (M m γ)) ∧ (∀ m, EichlerShimuraIwahori.HasFrobeniusMatrix H (ρs m) f (A m)) ∧
  (∀ m, (A m).charpoly = ∏ l, (X - C (α m l))) ∧ (∀ m, Function.Injective (α m)) ∧
  (∀ m i, Crys H (ch1 (ψ m i)) ∧ ∀ γ, HasHT H (ch1 (ψ m i)) γ {k m i γ}) ∧
  (∀ m i, EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 (ψ m i)) f (Matrix.scalar _ (κ m i))) ∧ (∀ m i, κ m i ≠ 0) ∧
  (∀ m (i : Fin (n + 1)) γ, k m i γ ≤ lowSum (M m γ) i + b) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ i, ∀ g ∈ H, ‖((ψ m i g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ε) ∧
  (∀ i : Fin (n + 1), Tendsto (fun m => (∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i), α m l) / κ m i)
    atTop (𝓝 (a i)))

theorem hasWeilDeligneFlag_of_approximatingFlagData (hL : SemistableCompatibility.T.CrystallineFrobeniusFlagLimit p) {H : Subgroup (Γ p)} {f n : ℕ} {ρ : LRep p n} {a : Fin (n + 1) → Qp p}
    (hH : IsOpen (H : Set (Γ p))) (hf : 0 < f) (hE : SemistableCompatibility.ExD H f) (hD : DeR H ρ) (hI : IsIntegralRepOn H ρ) (ha : ∀ i, a i ≠ 0)
    (h : HasApproximatingFlagData H f ρ a) : IsSemistableWithWeilDeligneFlag H f ρ a := by
  obtain ⟨b, ρs, A, α, M, ψ, κ, k, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact hL n f b H ρ ρs A α M ψ κ k a hH hf hE hD hI h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ha h12

end lim

def Seq : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (S T : Finset (Pl k)) Y lam α
  (r : Rep (n + 1) (Ol p)) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), 0 < n → NonPolarizableAndCovers.IsGoodField k p ι (n + 1) →
  n + 1 ≤ PerfectRingCohomology.deg p k v.P → NonPolarizableAndCovers.IwahoriPlaceSets p S T → w ∈ T → NonPolarizableAndCovers.PointWithGaloisRep ι D S T Y lam α r →
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j v.P → ∀ f, UnitarySimilitudeShimura.qw w = p ^ f →
    HasApproximatingFlagData (PadicHodge.localGaloisComap j k v.P) f (PadicHodge.localPullbackRep j r) (initialEigenvalueProduct ι w (α w))

theorem frobeniusFlagAtIwahoriPlace_of_seq (hG : NonPolarizableAndCovers.PointsDeRhamInBox) (hR : EichlerShimuraIwahori.RDw) (hL : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.CrystallineFrobeniusFlagLimit p) (hS : Seq) :
    FrobeniusFlagAtIwahoriPlace := by
  intro k _ _ p _ ι n l D S T Y lam α r w v hn hK hdeg hP hw hpt j hj f hf
  have hwp := (hP.iw w hw).1
  have hbox : NonPolarizableAndCovers.IsDeRhamInWeightBox ι l.a v.P r :=
    hG k p ι n l D S T Y lam α r w v hn hK.bs hP hw (hK.oth w hwp) (hK.two w hwp) hpt
  have hpP : (p : Zb) ∈ v.P := by
    have h : (p : 𝓞 k) ∈ w.asIdeal := hwp
    rw [v.ov, Ideal.mem_comap, map_natCast] at h
    exact h
  have hRD := ((hR p k w v hpP).2 j hj f hf).1
  have hα : ∀ i, α w i ≠ 0 := by
    obtain ⟨ρ, -, h⟩ := hpt.pt.iw w hw
    exact h.1
  have hDe : DeR (localGaloisComap j k v.P) (localPullbackRep j r) := (hbox.choose_spec.1.2 j hj).1
  refine hasWeilDeligneFlag_of_approximatingFlagData (hL p) hDe.1.1 hRD.1 (NonPolarizableAndCovers.FiniteFieldPolynomialRoots.exD v hj hf hRD) hDe
    (fun _ _ _ _ => mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _)) (aF_ne_zero₂ ι w hα) (hS k p ι n l D S T Y lam α r w v hn hK hdeg hP hw hpt j hj f hf)

end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section pts
variable {p : ℕ} [Fact p.Prime]

def ex {n : ℕ} (i : Fin (n + 2)) (j : Fin n) : ℕ := (i : ℕ) - (j + 1)

def HasApproximatingCrystallinePoints (H : Subgroup (Γ p)) (f : ℕ) {n : ℕ} (ρ : LRep p (n + 1)) (a : Fin (n + 2) → Qp p) : Prop :=
  ∃ (u : Fin n → Qp p) (γ : Fin n → Γ p), (∀ j, u j ≠ 0 ∧ ∀ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K → K.fixingSubgroup = H →
    ‖u j‖ ^ Module.finrank ℚ_[p] K = ‖(p : Qp p)‖ ^ f) ∧
  ∀ d : ℕ, 0 < d → ∃ (b : ℕ) (s : ℕ → Fin n → ℕ) (ρs : ℕ → LRep p (n + 1)) (A : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) (Qp p))
    (β : ℕ → Fin (n + 1) → Qp p) (M : ℕ → Γ p → Multiset ℤ),
  (∀ m j, d * p ^ m ∣ s m j) ∧
  (∀ m, Crys H (ρs m) ∧ IsIntegralRepOn H (ρs m)) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ g ∈ H, ∀ s t, ‖(ρs m g).val s t - (ρ g).val s t‖ ≤ ε) ∧
  (∀ m γ', HasHT H (ρs m) γ' (M m γ')) ∧ (∀ m, EichlerShimuraIwahori.HasFrobeniusMatrix H (ρs m) f (A m)) ∧
  (∀ m, (A m).charpoly = ∏ l, (X - C (β m l))) ∧ (∀ m, Function.Injective (β m)) ∧
  (∀ m (i : Fin (n + 2)) γ', (∑ j, if SameOn H γ' (γ j) then ((ex i j * s m j : ℕ) : ℤ) else 0) ≤ lowSum (M m γ') i + b) ∧
  ∀ i : Fin (n + 2), Tendsto (fun m => (∏ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < i), β m l) /
    ∏ j, u j ^ (ex i j * s m j)) atTop (𝓝 (a i))

def TwS (p : ℕ) [Fact p.Prime] : Prop := ∀ (H : Subgroup (Γ p)) (f : ℕ) (γ₀ : Γ p) (u : Qp p), IsOpen (H : Set (Γ p)) →
  SemistableCompatibility.ExD H f → 0 < f → u ≠ 0 → (∀ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K → K.fixingSubgroup = H →
    ‖u‖ ^ Module.finrank ℚ_[p] K = ‖(p : Qp p)‖ ^ f) →
  ∃ (M d : ℕ) (θ : Γ p → (Qp p)ˣ) (κ : Qp p) (c : ℝ), 0 < M ∧ 0 < d ∧ 0 ≤ c ∧ c < 1 ∧ Crys H (ch1 θ) ∧
    (∀ γ, HasHT H (ch1 θ) γ {if SameOn H γ γ₀ then (M : ℤ) else 0}) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 θ) f (Matrix.scalar _ κ) ∧ κ ≠ 0 ∧
    ∀ m t : ℕ, d * p ^ m ∣ t → (∀ g ∈ H, ‖((θ g ^ t : (Qp p)ˣ) : Qp p) - 1‖ ≤ c ^ m) ∧ ‖(u ^ M / κ) ^ t - 1‖ ≤ c ^ m

end pts
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped Matrix Classical Topology Kronecker
open Filter
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section ch
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)}

def IsCrystallineCharacterOfWeight (H : Subgroup (Γ p)) (χ : Γ p → (Qp p)ˣ) (wt : Γ p → ℤ) : Prop :=
  Crys H (ch1 χ) ∧ ∀ γ, HasHT H (ch1 χ) γ {wt γ}

theorem ch1_one : ch1 (fun _ : Γ p => (1 : (Qp p)ˣ)) = 1 := by
  funext g
  apply Units.ext
  ext i j
  simp [dgL, Subsingleton.elim i j]

theorem isCrystallineCharacterOfWeight_one (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hH : IsOpen (H : Set (Γ p))) : IsCrystallineCharacterOfWeight H 1 0 := by
  show Crys H (ch1 fun _ => 1) ∧ ∀ γ, HasHT H (ch1 fun _ => 1) γ {0}
  rw [ch1_one]
  exact ⟨(hLL.triv 1 H hH).1, fun γ => by simpa using (hLL.triv 1 H hH).2 γ⟩

theorem isCrystallineCharacterOfWeight_mul (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) {χ₁ χ₂ : Γ p → (Qp p)ˣ} {w₁ w₂ : Γ p → ℤ} (h₁ : IsCrystallineCharacterOfWeight H χ₁ w₁) (h₂ : IsCrystallineCharacterOfWeight H χ₂ w₂) :
    IsCrystallineCharacterOfWeight H (χ₁ * χ₂) (w₁ + w₂) := by
  have key := hLL.tens 1 1 H (ch1 χ₁) (ch1 χ₂) (ch1 (χ₁ * χ₂)) (fun g _ => by
    ext i j
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    simp [dgL, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq])
  have t₁ := hLL.hodgeTateOfDeRham _ _ _ (hLL.cris_dR _ _ _ h₁.1)
  have t₂ := hLL.hodgeTateOfDeRham _ _ _ (hLL.cris_dR _ _ _ h₂.1)
  refine ⟨key.1 h₁.1 h₂.1, fun γ => ?_⟩
  simpa using (key.2.2 t₁ t₂).2 γ {w₁ γ} {w₂ γ} (h₁.2 γ) (h₂.2 γ)

theorem isCrystallineCharacterOfWeight_pow (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hH : IsOpen (H : Set (Γ p))) {χ : Γ p → (Qp p)ˣ} {w : Γ p → ℤ} (h : IsCrystallineCharacterOfWeight H χ w) :
    ∀ e : ℕ, IsCrystallineCharacterOfWeight H (χ ^ e) ((e : ℤ) • w)
  | 0 => by simpa using isCrystallineCharacterOfWeight_one hLL hH
  | e + 1 => by
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact isCrystallineCharacterOfWeight_mul hLL (isCrystallineCharacterOfWeight_pow hLL hH h e) h

theorem isCrystallineCharacterOfWeight_prod (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hH : IsOpen (H : Set (Γ p))) {ι : Type} (s : Finset ι) (χ : ι → Γ p → (Qp p)ˣ)
    (w : ι → Γ p → ℤ) (h : ∀ i ∈ s, IsCrystallineCharacterOfWeight H (χ i) (w i)) : IsCrystallineCharacterOfWeight H (∏ i ∈ s, χ i) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isCrystallineCharacterOfWeight_one hLL hH
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isCrystallineCharacterOfWeight_mul hLL (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem frobenius_matrix_trivial_character (f : ℕ) : EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 1) f (Matrix.scalar _ 1) := by
  show EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 fun _ => 1) f (Matrix.scalar _ 1)
  rw [ch1_one]
  refine ⟨1, fun g _ => ?_, ?_⟩
  · simp [act, Matrix.map_one _ (map_zero _) (map_one _)]
  · have h0 : ((coeffTensorMap (Qp p) (φB (p := p)) : EichlerShimuraIwahori.BQ p → EichlerShimuraIwahori.BQ p)^[f]) 0 = 0 := Function.iterate_fixed (map_zero _) f
    have h1 : ((coeffTensorMap (Qp p) (φB (p := p)) : EichlerShimuraIwahori.BQ p → EichlerShimuraIwahori.BQ p)^[f]) 1 = 1 := Function.iterate_fixed (map_one _) f
    simp [Matrix.map_one _ h0 h1, Matrix.map_one _ (map_zero (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))) (map_one _)]

theorem frobeniusMatrix_char_mul (hL : EichlerShimuraIwahori.Laws p) {f : ℕ} {χ₁ χ₂ : Γ p → (Qp p)ˣ} {c₁ c₂ : Qp p}
    (h₁ : EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 χ₁) f (Matrix.scalar _ c₁)) (h₂ : EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 χ₂) f (Matrix.scalar _ c₂)) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 (χ₁ * χ₂)) f (Matrix.scalar _ (c₁ * c₂)) := by
  have key := hL.tw 1 H (ch1 χ₁) (ch1 (χ₁ * χ₂)) (ch1 χ₂) f _ c₂ (fun g _ => by
    ext i j
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    simp [dgL, mul_comm]) h₁ h₂
  have e : c₂ • Matrix.scalar (Fin 1) c₁ = Matrix.scalar (Fin 1) (c₁ * c₂) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
  rwa [e] at key

theorem frobeniusMatrix_char_pow (hL : EichlerShimuraIwahori.Laws p) {f : ℕ} {χ : Γ p → (Qp p)ˣ} {c : Qp p} (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 χ) f (Matrix.scalar _ c)) :
    ∀ e : ℕ, EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 (χ ^ e)) f (Matrix.scalar _ (c ^ e))
  | 0 => by simpa using frobenius_matrix_trivial_character (H := H) f
  | e + 1 => by
    rw [pow_succ, pow_succ]
    exact frobeniusMatrix_char_mul hL (frobeniusMatrix_char_pow hL h e) h

theorem frobeniusMatrix_char_prod (hL : EichlerShimuraIwahori.Laws p) {f : ℕ} {ι : Type} (s : Finset ι) (χ : ι → Γ p → (Qp p)ˣ) (c : ι → Qp p)
    (h : ∀ i ∈ s, EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 (χ i)) f (Matrix.scalar _ (c i))) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 (∏ i ∈ s, χ i)) f (Matrix.scalar _ (∏ i ∈ s, c i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using frobenius_matrix_trivial_character (H := H) f
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact frobeniusMatrix_char_mul hL (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end ch
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped Matrix Classical Topology
open Filter Polynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section comb
variable {p : ℕ} [Fact p.Prime]

theorem mul_near {x y : Qp p} {δ : ℝ} (hδ : δ ≤ 1) (hx : ‖x - 1‖ ≤ δ) (hy : ‖y - 1‖ ≤ δ) : ‖x * y - 1‖ ≤ δ := by
  have h1 : ‖x‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (x - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (hx.trans hδ) le_rfl)
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hx)
  rw [norm_mul]
  calc ‖x‖ * ‖y - 1‖ ≤ 1 * ‖y - 1‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ δ := by rw [one_mul]; exact hy

theorem prod_near {ι : Type} (s : Finset ι) (x : ι → Qp p) {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (h : ∀ i ∈ s, ‖x i - 1‖ ≤ δ) : ‖∏ i ∈ s, x i - 1‖ ≤ δ := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_near hδ (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem tendsto_one_of {x : ℕ → Qp p} {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (h : ∀ m, ‖x m - 1‖ ≤ c ^ m) :
    Tendsto x atTop (𝓝 1) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1))

theorem limD_of (hL : EichlerShimuraIwahori.Laws p) (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hT : TwS p) {H : Subgroup (Γ p)} {f n : ℕ} {ρ : LRep p (n + 1)}
    {a : Fin (n + 2) → Qp p} (hH : IsOpen (H : Set (Γ p))) (hE : SemistableCompatibility.ExD H f) (hf : 0 < f) (hP : HasApproximatingCrystallinePoints H f ρ a) :
    HasApproximatingFlagData H f ρ a := by
  obtain ⟨u, γ, hu, hP⟩ := hP
  choose M d θ κ c hM hd hc0 hc1 hCr hHT hFm hκ hrate using fun j => hT H f (γ j) (u j) hH hE hf (hu j).1 (hu j).2
  obtain ⟨b, s, ρs, A, β, Mm, hdiv, h1, h2, h3, h4, h5, h6, hb, hlim⟩ :=
    hP (∏ j, M j * d j) (Finset.prod_pos fun j _ => Nat.mul_pos (hM j) (hd j))
  have hdv : ∀ m j, M j * (d j * p ^ m) ∣ s m j := fun m j => by
    rw [← mul_assoc]
    exact dvd_trans (Nat.mul_dvd_mul_right (Finset.dvd_prod_of_mem (fun j => M j * d j) (Finset.mem_univ j)) _) (hdiv m j)
  have hMt : ∀ m j, s m j = M j * (s m j / M j) := fun m j =>
    (Nat.mul_div_cancel' (dvd_trans (Dvd.intro _ rfl) (hdv m j))).symm
  have hdt : ∀ m j, d j * p ^ m ∣ s m j / M j := fun m j => by
    have h := hdv m j
    rw [hMt m j] at h
    exact Nat.dvd_of_mul_dvd_mul_left (hM j) h
  refine ⟨b, ρs, A, β, Mm, fun m i => ∏ j, θ j ^ (ex i j * (s m j / M j)),
    fun m i => ∏ j, κ j ^ (ex i j * (s m j / M j)),
    fun m i γ' => ∑ j, if SameOn H γ' (γ j) then ((ex i j * s m j : ℕ) : ℤ) else 0,
    h1, h2, h3, h4, h5, h6, fun m i => ?_, fun m i => ?_, fun m i => ?_, hb, ?_, fun i => ?_⟩
  · have hc := isCrystallineCharacterOfWeight_prod hLL hH Finset.univ (fun j => θ j ^ (ex i j * (s m j / M j)))
      (fun j => ((ex i j * (s m j / M j) : ℕ) : ℤ) • fun γ' => if SameOn H γ' (γ j) then (M j : ℤ) else 0)
      (fun j _ => isCrystallineCharacterOfWeight_pow hLL hH ⟨hCr j, hHT j⟩ _)
    refine ⟨hc.1, fun γ' => ?_⟩
    convert hc.2 γ' using 2
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · have hs := hMt m j
      set t := s m j / M j
      rw [hs]
      push_cast; ring
    · simp
  · exact frobeniusMatrix_char_prod hL Finset.univ _ _ fun j _ => frobeniusMatrix_char_pow hL (hFm j) _
  · exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hκ j)
  · intro ε hε
    have ev : ∀ᶠ m in atTop, ∀ j, c j ^ m ≤ min ε 1 := Filter.eventually_all.2 fun j =>
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hc0 j) (hc1 j)).eventually (ge_mem_nhds (lt_min hε one_pos))
    refine ev.mono fun m hm i g hg => ?_
    have e : (((∏ j, θ j ^ (ex i j * (s m j / M j))) g : (Qp p)ˣ) : Qp p) =
        ∏ j, ((θ j g ^ (ex i j * (s m j / M j)) : (Qp p)ˣ) : Qp p) := by
      rw [Finset.prod_apply, Units.coe_prod]; rfl
    rw [e]
    refine (prod_near _ _ (le_min hε.le zero_le_one) (min_le_right _ _) fun j _ => ?_).trans (min_le_left _ _)
    exact ((hrate j m _ (dvd_mul_of_dvd_right (hdt m j) _)).1 g hg).trans (hm j)
  · have key : ∀ m, (∏ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < i), β m l) /
        ∏ j, κ j ^ (ex i j * (s m j / M j)) =
        ((∏ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < i), β m l) / ∏ j, u j ^ (ex i j * s m j)) *
        ∏ j, (u j ^ M j / κ j) ^ (ex i j * (s m j / M j)) := fun m => by
      have eu : ∏ j, u j ^ (ex i j * s m j) = ∏ j, (u j ^ M j) ^ (ex i j * (s m j / M j)) :=
        Finset.prod_congr rfl fun j _ => by
          rw [← pow_mul]; congr 1; conv_lhs => rw [hMt m j]
          ring
      have hU : ∏ j, (u j ^ M j) ^ (ex i j * (s m j / M j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (pow_ne_zero _ (hu j).1)
      have hK : ∏ j, κ j ^ (ex i j * (s m j / M j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hκ j)
      simp only [div_pow, Finset.prod_div_distrib]
      rw [eu]
      field_simp
    have t1 : Tendsto (fun m => ∏ j, (u j ^ M j / κ j) ^ (ex i j * (s m j / M j))) atTop (𝓝 1) := by
      rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin n)))]
      exact tendsto_finsetProd _ fun j _ => tendsto_one_of (hc0 j) (hc1 j) fun m =>
        (hrate j m _ (dvd_mul_of_dvd_right (hdt m j) _)).2
    simp only [key]
    simpa using (hlim i).mul t1

end comb
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag

def CrystallinePointsAtIwahoriPlace : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (S T : Finset (Pl k)) Y lam α
  (r : Rep (n + 1) (Ol p)) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), 0 < n → NonPolarizableAndCovers.IsGoodField k p ι (n + 1) →
  n + 1 ≤ PerfectRingCohomology.deg p k v.P → NonPolarizableAndCovers.IwahoriPlaceSets p S T → w ∈ T → NonPolarizableAndCovers.PointWithGaloisRep ι D S T Y lam α r →
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j v.P → ∀ f, UnitarySimilitudeShimura.qw w = p ^ f →
    HasApproximatingCrystallinePoints (PadicHodge.localGaloisComap j k v.P) f (PadicHodge.localPullbackRep j r) (initialEigenvalueProduct ι w (α w))

theorem seq_of (hG : NonPolarizableAndCovers.PointsDeRhamInBox) (hR : EichlerShimuraIwahori.RDw) (hL : ∀ (p : ℕ) [Fact p.Prime], EichlerShimuraIwahori.Laws p)
    (hT : ∀ (p : ℕ) [Fact p.Prime], TwS p) (hP : CrystallinePointsAtIwahoriPlace) : Seq := by
  intro k _ _ p _ ι n l D S T Y lam α r w v hn hK hdeg hP' hw hpt j hj f hf
  have hwp := (hP'.iw w hw).1
  have hbox : NonPolarizableAndCovers.IsDeRhamInWeightBox ι l.a v.P r :=
    hG k p ι n l D S T Y lam α r w v hn hK.bs hP' hw (hK.oth w hwp) (hK.two w hwp) hpt
  have hpP : (p : Zb) ∈ v.P := by
    have h : (p : 𝓞 k) ∈ w.asIdeal := hwp
    rw [v.ov, Ideal.mem_comap, map_natCast] at h
    exact h
  have hRD := ((hR p k w v hpP).2 j hj f hf).1
  have hDe : DeR (localGaloisComap j k v.P) (localPullbackRep j r) := (hbox.choose_spec.1.2 j hj).1
  exact limD_of (hL p) (PadicHodge.local_admissibility_laws p) (hT p) hDe.1.1 (NonPolarizableAndCovers.FiniteFieldPolynomialRoots.exD v hj hf hRD) hRD.1
    (hP k p ι n l D S T Y lam α r w v hn hK hdeg hP' hw hpt j hj f hf)

end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical Topology
open NumberField Filter
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section res
variable {p : ℕ} [Fact p.Prime]

theorem exists_residueDegree_of_isOpen (hR : EichlerShimuraIwahori.RDw) {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) : ∃ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides U f := by
  set k' := PhiModuleTheory.X.FixedPlaceConductor.kOf U
  have : FiniteDimensional ℚ k' := PhiModuleTheory.X.FixedPlaceConductor.kOf_fd U
  have : NumberField k' := ⟨⟩
  set J := PhiModuleTheory.X.FixedPlaceConductor.jp p
  have : J.P.IsMaximal := J.max
  have hne : J.P.comap (algebraMap (𝓞 k') Zb) ≠ ⊥ := by
    intro h
    have : (p : 𝓞 k') ∈ J.P.comap (algebraMap (𝓞 k') Zb) := by
      rw [Ideal.mem_comap, map_natCast]; exact J.mem
    rw [h, Ideal.mem_bot] at this
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this
  let w' : IsDedekindDomain.HeightOneSpectrum (𝓞 k') := ⟨J.P.comap (algebraMap (𝓞 k') Zb), Ideal.IsPrime.comap _, hne⟩
  let v : UnitarySimilitudeShimura.Over k' w' := ⟨J.P, J.max, rfl⟩
  obtain ⟨⟨f, hf⟩, h2⟩ := hR p k' w' v J.mem
  refine ⟨f, ?_⟩
  have := (h2 J.j J.ind f hf).1
  rwa [PhiModuleTheory.X.FixedPlaceConductor.kOf_spec hU] at this

theorem res_unit (hR : EichlerShimuraIwahori.RDw) {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) :
    ∃ N : ℕ, 0 < N ∧ ∀ y : Qp p, (∀ g ∈ U, g y = y) → ‖y‖ = 1 → ‖y ^ N - 1‖ < 1 := by
  obtain ⟨f, hf0, hf⟩ := exists_residueDegree_of_isOpen hR hU
  have hq : 1 < p ^ f := Nat.one_lt_pow hf0.ne' (Fact.out : p.Prime).one_lt
  refine ⟨p ^ f - 1, by omega, fun y hy h1 => ?_⟩
  have h := hf y hy h1.le
  have e : y ^ p ^ f - y = y * (y ^ (p ^ f - 1) - 1) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hq.le]
  rwa [e, norm_mul, h1, one_mul] at h

theorem norm_p_lt : ‖(p : Qp p)‖ < 1 := DefiniteUnitaryGroup.norm_prime_lt_one₇

theorem norm_nat_le (t : ℕ) : ‖(t : Qp p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ t

theorem pow_p_near {z : Qp p} {c₀ : ℝ} (hc : c₀ ≤ 1) (hz : ‖z - 1‖ ≤ c₀) :
    ‖z ^ p - 1‖ ≤ max ‖(p : Qp p)‖ c₀ * ‖z - 1‖ := by
  set w := z - 1 with hw
  have hz' : z = w + 1 := by rw [hw]; ring
  have hw1 : ‖w‖ ≤ 1 := hz.trans hc
  have pp := (Fact.out : p.Prime)
  have e : z ^ p - 1 = ∑ k ∈ Finset.range p, w ^ (k + 1) * (p.choose (k + 1) : Qp p) := by
    rw [hz', add_pow, Finset.sum_range_succ']
    simp
  rw [e]
  refine NonPolarizableAndCovers.FiniteFieldPolynomialRoots.sum_le _ _ (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _)) fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [norm_mul, norm_pow]
  by_cases hkp : k + 1 = p
  · rw [hkp, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    have h2 : ‖w‖ ^ p = ‖w‖ ^ (p - 1) * ‖w‖ := by
      rw [← pow_succ, Nat.sub_add_cancel pp.one_lt.le]
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine le_max_of_le_right ((pow_le_of_le_one (norm_nonneg _) hw1 (by have := pp.two_le; omega)).trans hz)
  · have hd : p ∣ p.choose (k + 1) := pp.dvd_choose_self (by omega) (by omega)
    obtain ⟨t, ht⟩ := hd
    rw [ht, Nat.cast_mul, norm_mul, mul_comm]
    refine mul_le_mul ?_ (pow_le_of_le_one (norm_nonneg _) hw1 (by omega)) (pow_nonneg (norm_nonneg _) _)
      (le_max_of_le_left (norm_nonneg _))
    calc ‖(p : Qp p)‖ * ‖(t : Qp p)‖ ≤ ‖(p : Qp p)‖ * 1 := mul_le_mul_of_nonneg_left (norm_nat_le t) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact le_max_left _ _

theorem norm_pow_prime_pow_sub_one_le₃ {z : Qp p} {c₀ : ℝ} (hc : c₀ ≤ 1) (hz : ‖z - 1‖ ≤ c₀) :
    ∀ m : ℕ, ‖z ^ p ^ m - 1‖ ≤ max ‖(p : Qp p)‖ c₀ ^ m * ‖z - 1‖
  | 0 => by simp
  | m + 1 => by
    have ih := norm_pow_prime_pow_sub_one_le₃ hc hz m
    have hcm : max ‖(p : Qp p)‖ c₀ ^ m ≤ 1 :=
      pow_le_one₀ (le_max_of_le_left (norm_nonneg _)) (max_le norm_p_lt.le hc)
    have h1 : ‖z ^ p ^ m - 1‖ ≤ c₀ := ih.trans ((mul_le_of_le_one_left (norm_nonneg _) hcm).trans hz)
    rw [pow_succ, pow_mul]
    refine (pow_p_near hc h1).trans ?_
    rw [pow_succ, mul_comm _ (max _ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (le_max_of_le_left (norm_nonneg _))

theorem rate {y : Qp p} {N : ℕ} {c₀ : ℝ} (hc : c₀ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖y ^ N - 1‖ ≤ c₀) (m t : ℕ)
    (ht : N * p ^ m ∣ t) : ‖y ^ t - 1‖ ≤ max ‖(p : Qp p)‖ c₀ ^ m := by
  obtain ⟨t', rfl⟩ := ht
  have hz : ‖(y ^ N) ^ p ^ m‖ ≤ 1 := by rw [norm_pow, norm_pow]; exact pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hy)
  rw [pow_mul, pow_mul]
  have := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.pow_sub_le hz (by rw [norm_one]) t'
  rw [one_pow] at this
  refine this.trans ((norm_pow_prime_pow_sub_one_le₃ hc h m).trans ?_)
  exact mul_le_of_le_one_right (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _) (h.trans hc)

end res
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical Topology
open NumberField Filter
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section tw
variable {p : ℕ} [Fact p.Prime]

theorem sameOn_iff {H : Subgroup (Γ p)} {K : PadicCoeffField p} (hK : K.fixingSubgroup = H) (γ γ₀ : Γ p) :
    SameOn H γ γ₀ ↔ γ.toAlgHom.comp K.val = γ₀.toAlgHom.comp K.val := by
  have : IsGalois ℚ_[p] (Qp p) := IsAlgClosure.isGalois _ _
  constructor
  · intro h
    refine AlgHom.ext fun x => h x fun g hg => ?_
    rw [← hK] at hg
    exact (IntermediateField.mem_fixingSubgroup_iff K g).1 hg x x.2
  · intro h a ha
    have hmem : a ∈ IntermediateField.fixedField K.fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      exact ha g (hK ▸ hg)
    rw [InfiniteGalois.fixedField_fixingSubgroup K] at hmem
    exact congrArg (fun φ : K →ₐ[ℚ_[p]] Qp p => φ ⟨a, hmem⟩) h

theorem norm_kappa (hS : EichlerShimuraIwahori.Slope1 p) {H : Subgroup (Γ p)} {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K]
    (hK : K.fixingSubgroup = H) {f M : ℕ} {θ : Γ p → (Qp p)ˣ} {κ : Qp p} {γ₀ : Γ p} (hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (hCr : Crys H (ch1 θ)) (hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 θ) f (Matrix.scalar _ κ))
    (hHT : ∀ γ, HasHT H (ch1 θ) γ {if SameOn H γ γ₀ then (M : ℤ) else 0}) :
    ‖κ‖ ^ Module.finrank ℚ_[p] K = ‖(p : Qp p)‖ ^ (f * M) := by
  subst hK
  have h := hS K (ch1 θ) f κ (fun σ => if σ = γ₀.toAlgHom.comp K.val then (M : ℤ) else 0) hRD hCr hFm
    (fun γ => by
      have e : (SameOn K.fixingSubgroup γ γ₀) ↔ γ.toAlgHom.comp K.val = γ₀.toAlgHom.comp K.val := sameOn_iff rfl γ γ₀
      have := hHT γ
      simp only [e] at this
      exact this)
  rw [h]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Nat.cast_mul, zpow_natCast]

theorem twS_of (hR : EichlerShimuraIwahori.RDw) (hΘ : SemistableCompatibility.T.Theta p) (hS : EichlerShimuraIwahori.Slope1 p) (hL : EichlerShimuraIwahori.Laws p) : TwS p := by
  intro H f γ₀ u hH hE hf hu0 hu
  have : IsGalois ℚ_[p] (Qp p) := IsAlgClosure.isGalois _ _
  obtain ⟨d₀, hd₀, hΘ'⟩ := hΘ H f γ₀ hH hE hf
  obtain ⟨θ, κ, E, hEf, hCr, hInt, hHT, hFm⟩ := hΘ' d₀ dvd_rfl
  have hκ : κ ≠ 0 := by
    intro h0
    have := hL.unit 1 H (ch1 θ) f _ hFm
    rw [h0, map_zero] at this
    exact not_isUnit_zero this
  obtain ⟨K, hKf, hK⟩ := (PadicHodge.trans p).fixed H hH
  have hnk := norm_kappa hS hK hE.1 hCr hFm hHT
  have hnu := hu K hKf hK
  set x := u ^ d₀ / κ with hx
  have hd : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
  have hx1 : ‖x‖ = 1 := by
    have e : ‖x‖ ^ Module.finrank ℚ_[p] K = 1 := by
      rw [hx, norm_div, div_pow, norm_pow, ← pow_mul, mul_comm d₀, pow_mul, hnu, hnk, ← pow_mul]
      exact div_self (pow_ne_zero _ (norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 e
  have : FiniteDimensional ℚ_[p] E := hEf
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  set U := E.fixingSubgroup ⊓ (IntermediateField.adjoin ℚ_[p] {x}).fixingSubgroup
  have hUo : IsOpen (U : Set (Γ p)) := by
    rw [Subgroup.coe_inf]
    exact E.fixingSubgroup_isOpen.inter (IntermediateField.adjoin ℚ_[p] {x}).fixingSubgroup_isOpen
  obtain ⟨N, hN, hres⟩ := res_unit hR hUo
  have hθ1 : ∀ g ∈ H, ‖(θ g : Qp p)‖ = 1 := fun g hg => by
    have h1 := (hInt g hg).1.2
    have h2 := (hInt g hg).2.2
    have e : ‖(θ g : Qp p)‖ * ‖((θ g)⁻¹ : (Qp p)ˣ).val‖ = 1 := by rw [← norm_mul, Units.mul_inv, norm_one]
    refine le_antisymm h1 ?_
    calc (1 : ℝ) = ‖(θ g : Qp p)‖ * ‖((θ g)⁻¹ : (Qp p)ˣ).val‖ := e.symm
      _ ≤ ‖(θ g : Qp p)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := mul_one _
  have hθfix : ∀ g ∈ H, ∀ g' ∈ U, g' (θ g : Qp p) = θ g := fun g hg g' hg' =>
    (IntermediateField.mem_fixingSubgroup_iff E g').1 (Subgroup.mem_inf.1 hg').1 _ (hInt g hg).1.1
  have hxfix : ∀ g' ∈ U, g' x = x := fun g' hg' =>
    (IntermediateField.mem_fixingSubgroup_iff _ g').1 (Subgroup.mem_inf.1 hg').2 _
      (IntermediateField.mem_adjoin_simple_self ℚ_[p] x)
  have hent : ContinuousOn (fun g => (θ g : Qp p)) H := by
    have hc := hCr.1.2.2
    have e : (fun g => (θ g : Qp p)) = fun g => (ch1 θ g).val 0 0 := by
      funext g; simp [dgL]
    rw [e]
    exact ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn hc
  have hcont : ContinuousOn (fun g => ‖(θ g : Qp p) ^ N - 1‖) H :=
    ((hent.pow N).sub continuousOn_const).norm
  have hHc : IsCompact (H : Set (Γ p)) := (Subgroup.isClosed_of_isOpen H hH).isCompact
  obtain ⟨g₀, hg₀, hmax⟩ := hHc.exists_isMaxOn ⟨1, H.one_mem⟩ hcont
  set c₀ := max ‖(θ g₀ : Qp p) ^ N - 1‖ ‖x ^ N - 1‖
  have hc₀ : c₀ < 1 := max_lt (hres _ (hθfix g₀ hg₀) (hθ1 g₀ hg₀)) (hres x hxfix hx1)
  refine ⟨d₀, N, θ, κ, max ‖(p : Qp p)‖ c₀, hd₀, hN, le_max_of_le_left (norm_nonneg _), max_lt norm_p_lt hc₀, hCr,
    hHT, hFm, hκ, fun m t ht => ⟨fun g hg => ?_, ?_⟩⟩
  · rw [Units.val_pow_eq_pow_val]
    exact rate hc₀.le (hθ1 g hg).le ((isMaxOn_iff.1 hmax g hg).trans (le_max_left _ _)) m t ht
  · exact rate hc₀.le hx1.le (le_max_right _ _) m t ht

end tw
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section nm
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem norm_bet_eq (w : Pl k) {c : ℝ} (c0 : c ≠ 0) (hc : ∀ τ, NonPolarizableAndCovers.OvT ι τ w → ‖NonPolarizableAndCovers.uniformiserImage ι τ w‖ = c) {N : ℕ}
    (a : (k →+* ℂ) → Fin N → ℤ) (α : Fin N → ℂ) (l : Fin N) :
    ‖refinementFrobeniusEigenvalue ι w α l‖ = ‖ι.symm (SymplecticTransfer.qv w : ℂ)‖ ^ (l : ℕ) * ‖NonPolarizableAndCovers.normalisedRefinement ι a w α l‖ *
      c ^ (∑ τ with NonPolarizableAndCovers.OvT ι τ w, a τ l.rev) := by
  rw [NonPolarizableAndCovers.SlopeNormRatio.norm_normalisedRefinement ι w c c0 hc, mul_div_assoc', div_mul_cancel₀ _ (zpow_ne_zero _ c0)]
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := residueCard_cast_ne_zero₂ w
  have e : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) = (SymplecticTransfer.qv w : ℂ) ^ (l : ℕ) * (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N l := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq, AutomorphicRepresentationsGL.rhoB]
    ring_nf
  rw [refinementFrobeniusEigenvalue, e, mul_assoc, map_mul, norm_mul, map_pow, norm_pow]

theorem sum_movedWeight_over_place {n : ℕ} (a : (k →+* ℂ) → Fin (n + 1) → ℤ) {w : Pl k} {τ : Fin n → (k →+* ℂ)}
    (hi : Function.Injective τ) (hw : ∀ t, NonPolarizableAndCovers.OvT ι (τ t) w) (hc : ∀ t τ', NonPolarizableAndCovers.OvT ι τ' w → τ' ≠ conjugate (τ t))
    (s : Fin n → ℕ) (l : Fin (n + 1)) :
    ∑ τ' with NonPolarizableAndCovers.OvT ι τ' w, mvS a τ s τ' l.rev =
      ∑ τ' with NonPolarizableAndCovers.OvT ι τ' w, a τ' l.rev + ∑ t ∈ Finset.univ.filter (fun t : Fin n => (t : ℕ) < l), (s t : ℤ) := by
  simp only [mvS, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  have e : ∑ τ' with NonPolarizableAndCovers.OvT ι τ' w, mvT τ t τ' l.rev = if (t : ℕ) < l then 1 else 0 := by
    rw [Finset.sum_eq_single_of_mem (τ t) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw t⟩)]
    · have hne : τ t ≠ conjugate (τ t) := hc t (τ t) (hw t)
      rw [weightStep_self hne]
      simp only [Fin.val_rev]
      split_ifs <;> omega
    · intro τ' hτ' hne
      exact weightStep_eq_zero_of_ne hne (hc t τ' (Finset.mem_filter.1 hτ').2) _
  rw [e]
  split_ifs <;> simp

end nm

theorem gap_of (N : ℕ) (B : ℕ → ℝ) (lam Bb : ℝ) (hlam : 0 < lam) (hB : ∀ l, l < N → |B l| ≤ Bb) (g : ℕ)
    (hg : (2 * N + 2) * Bb < lam * g) (hgN : N ≤ g) (σ : ℕ → ℝ) (hσ0 : ∀ l, 0 ≤ σ l) (h0 : σ 0 = 0)
    (hσ : ∀ l, l + 1 < N → g * (1 + σ l) ≤ σ (l + 1) - σ l) :
    ∀ l, l + 1 < N → (N : ℝ) * ((B l + lam * σ l) - (B 0 + lam * σ 0)) < (B (l + 1) + lam * σ (l + 1)) - (B l + lam * σ l) := by
  intro l hl
  have b1 := abs_le.1 (hB l (by omega))
  have b2 := abs_le.1 (hB 0 (by omega))
  have b3 := abs_le.1 (hB (l + 1) hl)
  have s1 := hσ l hl
  have s0 := hσ0 l
  have hN : (N : ℝ) ≤ g := by exact_mod_cast hgN
  rw [h0, mul_zero, add_zero]
  have e1 : (N : ℝ) * (B l + lam * σ l - B 0) = N * B l - N * B 0 + N * lam * σ l := by ring
  have e2 : (N : ℝ) * lam * σ l ≤ g * lam * σ l := by
    have := mul_le_mul_of_nonneg_right hN (mul_nonneg hlam.le s0)
    linarith [this, show (N : ℝ) * (lam * σ l) = N * lam * σ l by ring, show (g : ℝ) * (lam * σ l) = g * lam * σ l by ring]
  have e3 : lam * (g * (1 + σ l)) ≤ lam * (σ (l + 1) - σ l) := mul_le_mul_of_nonneg_left s1 hlam.le
  have hNB : (N : ℝ) * B l - N * B 0 ≤ 2 * N * Bb := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  nlinarith
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section sp
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ}

theorem uniformizer_embedding_ne_zero (w : Pl k) : ∀ τ, NonPolarizableAndCovers.OvT ι τ w → NonPolarizableAndCovers.uniformiserImage ι τ w ≠ 0 := by
  obtain ⟨c, c0, -, hc⟩ := NonPolarizableAndCovers.SphericityFromGaps.cEx ι w
  intro τ hτ h
  have := hc τ hτ
  rw [h, norm_zero] at this
  exact c0.ne this

theorem gap_le_sum_movedWeight_sub {a : (k →+* ℂ) → Fin (n + 1) → ℤ} (ha : ∀ τ, Antitone (a τ)) {w : Pl k} {τ : Fin n → (k →+* ℂ)}
    (hi : Function.Injective τ) (hw : ∀ t, NonPolarizableAndCovers.OvT ι (τ t) w) (hc : ∀ t τ', NonPolarizableAndCovers.OvT ι τ' w → τ' ≠ conjugate (τ t))
    (s : Fin n → ℕ) (g : ℕ) (hs : ∀ t, g ≤ s t) (i i' : Fin (n + 1)) (h : i < i') :
    (g : ℤ) ≤ ∑ τ' with NonPolarizableAndCovers.OvT ι τ' w, (mvS a τ s τ' i - mvS a τ s τ' i') := by
  rw [Finset.sum_sub_distrib]
  have e1 := sum_movedWeight_over_place ι a hi hw hc s i.rev
  have e2 := sum_movedWeight_over_place ι a hi hw hc s i'.rev
  rw [Fin.rev_rev] at e1 e2
  rw [e1, e2]
  have h1 : ∑ τ' with NonPolarizableAndCovers.OvT ι τ' w, a τ' i' ≤ ∑ τ' with NonPolarizableAndCovers.OvT ι τ' w, a τ' i :=
    Finset.sum_le_sum fun τ' _ => ha τ' h.le
  have hii : (i' : ℕ) ≥ 1 := by have := Fin.lt_def.1 h; omega
  set t0 : Fin n := ⟨n - i', by omega⟩
  have hsub : Finset.univ.filter (fun t : Fin n => (t : ℕ) < i'.rev) ⊆
      Finset.univ.filter (fun t : Fin n => (t : ℕ) < i.rev) := fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at ht ⊢
    have := Fin.lt_def.1 h; omega
  have ht0 : t0 ∈ Finset.univ.filter (fun t : Fin n => (t : ℕ) < i.rev) \
      Finset.univ.filter (fun t : Fin n => (t : ℕ) < i'.rev) := by
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev, t0, not_lt]
    have := Fin.lt_def.1 h; omega
  have e3 := Finset.sum_sdiff (f := fun t : Fin n => (s t : ℤ)) hsub
  have h4 : (s t0 : ℤ) ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n => (t : ℕ) < i.rev) \
      Finset.univ.filter (fun t : Fin n => (t : ℕ) < i'.rev), (s t : ℤ) :=
    Finset.single_le_sum (f := fun t : Fin n => (s t : ℤ)) (fun _ _ => Nat.cast_nonneg _) ht0
  have h5 : (g : ℤ) ≤ s t0 := by exact_mod_cast hs t0
  linarith

theorem sph_pt (hS : NonPolarizableAndCovers.LargeGapsForceSphericity) (hI : NonPolarizableAndCovers.IwahoriRefinements) {l : AlgebraicWeight₂ (A0 k n)} {D : DefiniteUnitaryForms₂ l} {S T : Finset (Pl k)}
    {Y : Submodule ℂ D.M.Y} {lam : Pl k → Multiset ℂ} {α : Pl k → Fin (n + 1) → ℂ} {r : Rep (n + 1) (Ol p)} {w : Pl k}
    (hP : NonPolarizableAndCovers.IwahoriPlaceSets p S T) (hw : w ∈ T) (hpt : NonPolarizableAndCovers.PointWithGaloisRep ι D S T Y lam α r) {τ : Fin n → (k →+* ℂ)}
    (hi : Function.Injective τ) (hτw : ∀ t, NonPolarizableAndCovers.OvT ι (τ t) w) (hc : ∀ t τ', NonPolarizableAndCovers.OvT ι τ' w → τ' ≠ conjugate (τ t)) :
    ∃ g₁ : ℕ, ∀ s : Fin n → ℕ, (∀ t, g₁ ≤ s t) → ∀ (l' : AlgebraicWeight₂ (A0 k n)) (D' : DefiniteUnitaryForms₂ l') (Y' : Submodule ℂ D'.M.Y)
      (lam' : Pl k → Multiset ℂ) (α' : Pl k → Fin (n + 1) → ℂ) (r' : Rep (n + 1) (Ol p)), l'.a = mvS l.a τ s →
      NonPolarizableAndCovers.PointWithGaloisRep ι D' S T Y' lam' α' r' → (∀ i, ‖NonPolarizableAndCovers.normalisedRefinement ι l'.a w (α' w) i‖ = ‖NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) i‖) →
      ∃ ρ, IsSplitLocalComponent D'.q D'.M Y' w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = Finset.univ.val.map (α' w) := by
  have hwp := (hP.iw w hw).1
  obtain ⟨ρ0, -, hρ0⟩ := hpt.pt.iw w hw
  have hν : ∀ i, 0 < ‖NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) i‖ := fun i =>
    norm_pos_iff.2 (NonPolarizableAndCovers.EigenvalueInterpolation.normFactor_ne _ _ _ _ (hρ0.1 i) (uniformizer_embedding_ne_zero w))
  obtain ⟨g, hg⟩ := hS k p ι (n + 1) w hwp _ hν
  refine ⟨g, fun s hs l' D' Y' lam' α' r' hl' hpt' hnrf => ?_⟩
  obtain ⟨ρ, hρL, hρI⟩ := hpt'.pt.iw w hw
  have hun := hg l'.a (α' w) l'.anti (by rw [hl']; exact fun i i' h => gap_le_sum_movedWeight_sub l.anti hi hτw hc s g hs i i' h) hnrf
  have hloc := hI k w (n + 1) ρ (Nat.succ_pos n) hρL.1
  have hsph := (hloc.2.2 (α' w) hρI).1 hun
  exact ⟨ρ, hρL, hsph, (hloc.2.2 (α' w) hρI).2.1 hsph⟩

end sp
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section sl
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ}

def sig (s : Fin n → ℕ) (l : ℕ) : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin n => (t : ℕ) < l), (s t : ℝ)

theorem sig_nonneg (s : Fin n → ℕ) (l : ℕ) : 0 ≤ sig s l := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem sig_zero (s : Fin n → ℕ) : sig s 0 = 0 := by simp [sig]

theorem sig_succ (s : Fin n → ℕ) (l : ℕ) (hl : l < n) : sig s (l + 1) = sig s l + s ⟨l, hl⟩ := by
  have : Finset.univ.filter (fun t : Fin n => (t : ℕ) < l + 1) =
      insert ⟨l, hl⟩ (Finset.univ.filter (fun t : Fin n => (t : ℕ) < l)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [sig, this, Finset.sum_insert (by simp), add_comm]; rfl

theorem log_norm_base_point_eq (w : Pl k) {c : ℝ} (c0 : 0 < c) (hc : ∀ τ, NonPolarizableAndCovers.OvT ι τ w → ‖NonPolarizableAndCovers.uniformiserImage ι τ w‖ = c)
    (hq : 0 < ‖ι.symm (SymplecticTransfer.qv w : ℂ)‖) {a a' : (k →+* ℂ) → Fin (n + 1) → ℤ} {α α' : Fin (n + 1) → ℂ}
    {τ : Fin n → (k →+* ℂ)} (hi : Function.Injective τ) (hw : ∀ t, NonPolarizableAndCovers.OvT ι (τ t) w)
    (hcj : ∀ t τ', NonPolarizableAndCovers.OvT ι τ' w → τ' ≠ conjugate (τ t)) (s : Fin n → ℕ) (ha : a' = mvS a τ s)
    (hν : ∀ i, 0 < ‖NonPolarizableAndCovers.normalisedRefinement ι a w α i‖) (hn : ∀ i, ‖NonPolarizableAndCovers.normalisedRefinement ι a' w α' i‖ = ‖NonPolarizableAndCovers.normalisedRefinement ι a w α i‖) (l : Fin (n + 1)) :
    NegLogNormSequence (refinementFrobeniusEigenvalue ι w α') l = (-(l : ℝ) * Real.log ‖ι.symm (SymplecticTransfer.qv w : ℂ)‖ - Real.log ‖NonPolarizableAndCovers.normalisedRefinement ι a w α l‖ -
      (∑ τ' with NonPolarizableAndCovers.OvT ι τ' w, a τ' l.rev : ℤ) * Real.log c) + (-Real.log c) * sig s l := by
  rw [Lf_eq_neg_log_norm, norm_bet_eq ι w c0.ne' hc a' α' l, hn, ha, sum_movedWeight_over_place ι a hi hw hcj s l]
  rw [Real.log_mul (mul_pos (pow_pos hq _) (hν l)).ne' (zpow_ne_zero _ c0.ne'),
    Real.log_mul (pow_pos hq _).ne' (hν l).ne',
    Real.log_pow, Real.log_zpow]
  simp only [sig]
  push_cast
  ring

theorem aux_point_of_norm_refinement_eq (hCP : EichlerShimuraIwahori.CharpolyOfKillingProduct₂ p) (hL : EichlerShimuraIwahori.Laws p) (hM : NonPolarizableAndCovers.SphericalPointProperty) {l : AlgebraicWeight₂ (A0 k n)} {D : DefiniteUnitaryForms₂ l} {S T : Finset (Pl k)}
    {Y : Submodule ℂ D.M.Y} {lam : Pl k → Multiset ℂ} {α : Pl k → Fin (n + 1) → ℂ} {r : Rep (n + 1) (Ol p)} {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) (hK : NonPolarizableAndCovers.IsGoodField k p ι (n + 1)) (hP : NonPolarizableAndCovers.IwahoriPlaceSets p S T) (hw : w ∈ T) (hpt : NonPolarizableAndCovers.PointWithGaloisRep ι D S T Y lam α r)
    {τ : Fin n → (k →+* ℂ)} (hi : Function.Injective τ) (hτw : ∀ t, NonPolarizableAndCovers.OvT ι (τ t) w)
    (hcj : ∀ t τ', NonPolarizableAndCovers.OvT ι τ' w → τ' ≠ conjugate (τ t)) {j : Qb →+* Ql p} (hj : PadicHodge.Ind j v.P) {f : ℕ}
    (hf : UnitarySimilitudeShimura.qw w = p ^ f) (hH : IsOpen (PadicHodge.localGaloisComap j k v.P : Set (Γ p))) (hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides (PadicHodge.localGaloisComap j k v.P) f) :
    ∃ g₂ : ℕ, ∀ s : Fin n → ℕ, (∀ t : Fin n, (g₂ : ℝ) * (1 + sig s t) ≤ s t) →
      ∀ (l' : AlgebraicWeight₂ (A0 k n)) (D' : DefiniteUnitaryForms₂ l') (Y' : Submodule ℂ D'.M.Y) (lam' : Pl k → Multiset ℂ)
        (α' : Pl k → Fin (n + 1) → ℂ) (r' : Rep (n + 1) (Ol p)), l'.a = mvS l.a τ s →
      NonPolarizableAndCovers.PointWithGaloisRep ι D' S T Y' lam' α' r' → (∀ i, ‖NonPolarizableAndCovers.normalisedRefinement ι l'.a w (α' w) i‖ = ‖NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) i‖) →
      ∀ ρ, IsSplitLocalComponent D'.q D'.M Y' w ρ → ρ.Sph → AutomorphicTensorProduct.sat ρ = Finset.univ.val.map (α' w) →
      ∃ A, EichlerShimuraIwahori.HasFrobeniusMatrix (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r') f A ∧ A.charpoly = ∏ i, (X - C (refinementFrobeniusEigenvalue ι w (α' w) i)) ∧
        Function.Injective (refinementFrobeniusEigenvalue ι w (α' w)) := by
  have hwp := (hP.iw w hw).1
  obtain ⟨c, c0, c1, hc⟩ := NonPolarizableAndCovers.SphericityFromGaps.cEx ι w
  have hq : 0 < ‖ι.symm (SymplecticTransfer.qv w : ℂ)‖ := by
    rw [NonPolarizableAndCovers.SlopeNormRatio.q_eq]
    exact norm_pos_iff.2 (Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))
  obtain ⟨ρ0, -, hρ0⟩ := hpt.pt.iw w hw
  have hν : ∀ i, 0 < ‖NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) i‖ := fun i =>
    norm_pos_iff.2 (NonPolarizableAndCovers.EigenvalueInterpolation.normFactor_ne _ _ _ _ (hρ0.1 i) (uniformizer_embedding_ne_zero w))
  set B : ℕ → ℝ := fun i => if h : i < n + 1 then
    (-(i : ℝ) * Real.log ‖ι.symm (SymplecticTransfer.qv w : ℂ)‖ - Real.log ‖NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) ⟨i, h⟩‖ -
      (∑ τ' with NonPolarizableAndCovers.OvT ι τ' w, l.a τ' (⟨i, h⟩ : Fin (n + 1)).rev : ℤ) * Real.log c) else 0 with hBdef
  set lam0 := -Real.log c
  have hlam : 0 < lam0 := neg_pos.2 (Real.log_neg c0 c1)
  set Bb := ∑ i ∈ Finset.range (n + 1), |B i|
  have hB : ∀ i, i < n + 1 → |B i| ≤ Bb := fun i hi =>
    Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hi)
  set g := (n + 1) + ⌈(2 * ((n + 1 : ℕ) : ℝ) + 2) * Bb / lam0⌉₊ + 1
  have hg : (2 * ((n + 1 : ℕ) : ℝ) + 2) * Bb < lam0 * g := by
    have h1 := Nat.le_ceil ((2 * ((n + 1 : ℕ) : ℝ) + 2) * Bb / lam0)
    have h2 : (2 * ((n + 1 : ℕ) : ℝ) + 2) * Bb = lam0 * ((2 * ((n + 1 : ℕ) : ℝ) + 2) * Bb / lam0) := by
      field_simp
    rw [h2]
    refine mul_lt_mul_of_pos_left ?_ hlam
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show _ < (((n + 1) + ⌈(2 * ((n + 1 : ℕ) : ℝ) + 2) * Bb / lam0⌉₊ + 1 : ℕ) : ℝ)
    push_cast at h1 ⊢
    linarith
  refine ⟨g, fun s hs l' D' Y' lam' α' r' hl' hpt' hnrf ρ hρL hsph hsat => ?_⟩
  obtain ⟨-, hES, -, ⟨A, hA⟩, hdet⟩ := hM k p ι n l' D' S T Y' lam' α' r' hK hP hpt' w v ρ hwp hρL hsph
  have hFm := hA j hj f hf
  set β := refinementFrobeniusEigenvalue ι w (α' w)
  have hLf : ∀ i (hi' : i < n + 1), NegLogNormSequence β i = B i + lam0 * sig s i := fun i hi' => by
    have := log_norm_base_point_eq w c0 hc hq hi hτw hcj s hl' hν hnrf ⟨i, hi'⟩
    rw [this, hBdef]
    simp only [dif_pos hi', lam0]
  have hgap : ∀ i, i + 1 < n + 1 → ((n + 1 : ℕ) : ℝ) * (NegLogNormSequence β i - NegLogNormSequence β 0) < NegLogNormSequence β (i + 1) - NegLogNormSequence β i := by
    intro i hi
    have := gap_of (n + 1) B lam0 Bb hlam hB g hg (by simp only [g]; omega) (sig s) (sig_nonneg s) (sig_zero s)
      (fun i hi => by
        rw [sig_succ s i (by omega), add_sub_cancel_left]
        exact_mod_cast hs ⟨i, by omega⟩) i hi
    rw [hLf i (by omega), hLf 0 (by omega), hLf (i + 1) hi]
    exact this
  obtain ⟨ρ1, -, hρ1⟩ := hpt'.pt.iw w hw
  obtain ⟨hinj, huniq⟩ := multiset_eq_of_prod_eq β (refinementFrobeniusEigenvalue_ne_zero ι w hρ1.1) hgap
  set sm := Finset.univ.val.map β with hsm
  have hQ : (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ)).map ι.symm.toRingHom = (sm.map fun x => X - C x).prod := by
    rw [hsat, UnitaryTraceFormula.NormalizedHeckePolynomial, Polynomial.map_multiset_prod, Multiset.map_map, hsm, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp [β, refinementFrobeniusEigenvalue]
  have haeval : Polynomial.aeval A (sm.map fun x => X - C x).prod = 0 := by
    rw [← hQ]
    exact (hL.iff (n + 1) _ _ f A _ hH hRD hFm).1 (hES j hj f hf)
  have hdet' : A.det = sm.prod := by
    have e := congrArg ι.symm (hdet A hA)
    rw [RingEquiv.symm_apply_apply, map_multiset_prod, hsat, Multiset.map_map, Multiset.map_map] at e
    rw [e, hsm]
    rfl
  have hcard : sm.card = n + 1 := by simp [hsm]
  have hch := hCP (n + 1) A sm hcard haeval hdet' (fun t h1 h2 h3 => huniq t h1 h2 h3)
  refine ⟨A, hFm, ?_, hinj⟩
  rw [hch, hsm, Multiset.map_map]
  rfl

end sl
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section em
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ}

theorem emb_data {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hsp : cP w ≠ w) (hdeg : n + 1 ≤ PerfectRingCohomology.deg p k v.P) {j : Qb →+* Ql p}
    (hj : PadicHodge.Ind j v.P) :
    ∃ (τ : Fin n → (k →+* ℂ)) (γ : Fin n → Γ p), Function.Injective τ ∧ (∀ t, NonPolarizableAndCovers.OvT ι (τ t) w) ∧
      (∀ t τ', NonPolarizableAndCovers.OvT ι τ' w → τ' ≠ conjugate (τ t)) ∧ (∀ t, NonPolarizableAndCovers.emb ι k ((γ t : Qp p →+* Qp p).comp j) = τ t) := by
  have hfin : (PerfectRingCohomology.Emb p k v.P).Finite := by
    by_contra h
    have := Set.Infinite.ncard (Set.not_finite.1 h)
    unfold PerfectRingCohomology.deg at hdeg
    omega
  have hc : n ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; unfold PerfectRingCohomology.deg at hdeg; omega
  obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq hc
  let e := F.equivFin
  have hmem : ∀ t : Fin n, ((e.symm (Fin.cast hFc.symm t)) : k →+* Ql p) ∈ PerfectRingCohomology.Emb p k v.P := fun t =>
    (Set.Finite.mem_toFinset hfin).1 (hF (e.symm (Fin.cast hFc.symm t)).2)
  choose js hjs hjv using hmem
  have hγ : ∀ t, ∃ γ : Γ p, ∀ x, js t x = γ (j x) := fun t => (PadicHodge.trans p).conj v.P j (js t) hj (hjs t)
  choose γ hγ using hγ
  set σ : Fin n → (k →+* Ql p) := fun t => (e.symm (Fin.cast hFc.symm t) : k →+* Ql p)
  have he : ∀ t, NonPolarizableAndCovers.emb ι k ((γ t : Qp p →+* Qp p).comp j) = ι.toRingHom.comp (σ t) := fun t => by
    ext x
    simp only [NonPolarizableAndCovers.emb, RingHom.comp_apply]
    rw [show (γ t : Qp p →+* Qp p) (j (algebraMap k Qb x)) = js t (algebraMap k Qb x) from (hγ t _).symm]
    exact congrArg ι.toRingHom (hjv t x)
  have hov : ∀ t, NonPolarizableAndCovers.OvT ι (NonPolarizableAndCovers.emb ι k ((γ t : Qp p →+* Qp p).comp j)) w := fun t =>
    NonPolarizableAndCovers.WeightGapFrobenius.ovT_of_induces v (j := (γ t : Qp p →+* Qp p).comp j) (NonPolarizableAndCovers.GenericFibreOfIntegralRep.ind_conj (γ t) hj)
  have hov' : ∀ t, NonPolarizableAndCovers.OvT ι (ι.toRingHom.comp (σ t)) w := fun t => by
    have := hov t; rwa [he t] at this
  refine ⟨fun t => ι.toRingHom.comp (σ t), γ, fun a b hab => ?_, hov',
    fun t τ' h' h => NonPolarizableAndCovers.WeightGapFrobenius.conj_ne hsp (hov' t) h' h, fun t => he t⟩
  have h1 : σ a = σ b := by
    ext x
    have := congrArg (fun φ : k →+* ℂ => φ x) hab
    simpa using this
  have h2 := e.symm.injective (Subtype.ext h1)
  exact Fin.cast_injective _ h2

end em
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical TensorProduct Matrix
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag
section fc
variable {p : ℕ} [Fact p.Prime]
open EichlerShimuraIwahori.PeriodMatrixDeterminant EichlerShimuraIwahori.FrobeniusOnPeriodVectors

theorem frobeniusMatrix_of_conj_rep {n f : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} {A : Matrix (Fin n) (Fin n) (Qp p)}
    {X : GL (Fin n) (Qp p)} (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) (e : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ' f A := by
  obtain ⟨W, w1, w2⟩ := h
  rw [matrix_map_frobenius_iterate] at w2
  have o1 : (cM X.val * W.val) * (W⁻¹.val * cM X⁻¹.val) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
      ← cM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, cM_one]
  refine ⟨⟨_, _, o1, mul_eq_one_comm.1 o1⟩, fun g hg => ?_, ?_⟩
  · have h0 : cM (ρ g).val * W.val.map (CoefficientLinearGaloisAction g) = W.val := w1 g hg
    change cM (ρ' g).val * (cM X.val * W.val).map (CoefficientLinearGaloisAction g) = cM X.val * W.val
    have hx : cM X⁻¹.val * cM X.val = 1 := by
      rw [← cM_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, cM_one]
    rw [e g hg, mm, mc]
    simp only [Units.val_mul, cM_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cM X⁻¹.val), hx, Matrix.one_mul, h0]
  · rw [matrix_map_frobenius_iterate]
    change (cM X.val * W.val).map (CoefficientLinearFrobenius p ^ f : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) = (cM X.val * W.val) * cM A
    rw [mm, mc, w2, Matrix.mul_assoc]

end fc
section bq
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem frobeniusEigenvalue_eq_normalisedRefinement_mul (w : Pl k) (hu : ∀ τ, NonPolarizableAndCovers.OvT ι τ w → NonPolarizableAndCovers.uniformiserImage ι τ w ≠ 0) {N : ℕ} (a : (k →+* ℂ) → Fin N → ℤ)
    (α : Fin N → ℂ) (l : Fin N) :
    refinementFrobeniusEigenvalue ι w α l = ι.symm (SymplecticTransfer.qv w : ℂ) ^ (l : ℕ) * NonPolarizableAndCovers.normalisedRefinement ι a w α l *
      ∏ τ with NonPolarizableAndCovers.OvT ι τ w, NonPolarizableAndCovers.uniformiserImage ι τ w ^ a τ l.rev := by
  have hP : ∏ τ with NonPolarizableAndCovers.OvT ι τ w, NonPolarizableAndCovers.uniformiserImage ι τ w ^ a τ l.rev ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ hτ => zpow_ne_zero _ (hu τ (Finset.mem_filter.1 hτ).2)
  rw [mul_assoc, NonPolarizableAndCovers.normalisedRefinement, div_mul_cancel₀ _ hP]
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := residueCard_cast_ne_zero₂ w
  have e : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) = (SymplecticTransfer.qv w : ℂ) ^ (l : ℕ) * (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N l := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq, AutomorphicRepresentationsGL.rhoB]
    ring_nf
  rw [refinementFrobeniusEigenvalue, e, mul_assoc, map_mul, map_pow]

theorem prod_mv (w : Pl k) (hu : ∀ τ, NonPolarizableAndCovers.OvT ι τ w → NonPolarizableAndCovers.uniformiserImage ι τ w ≠ 0) {n : ℕ} (a : (k →+* ℂ) → Fin (n + 1) → ℤ)
    {τs : Fin n → (k →+* ℂ)} (hi : Function.Injective τs) (hw : ∀ t, NonPolarizableAndCovers.OvT ι (τs t) w)
    (hcj : ∀ t τ', NonPolarizableAndCovers.OvT ι τ' w → τ' ≠ conjugate (τs t)) (s : Fin n → ℕ) (l : Fin (n + 1)) :
    ∏ τ with NonPolarizableAndCovers.OvT ι τ w, NonPolarizableAndCovers.uniformiserImage ι τ w ^ mvS a τs s τ l.rev =
      (∏ τ with NonPolarizableAndCovers.OvT ι τ w, NonPolarizableAndCovers.uniformiserImage ι τ w ^ a τ l.rev) *
        ∏ t ∈ Finset.univ.filter (fun t : Fin n => (t : ℕ) < l), NonPolarizableAndCovers.uniformiserImage ι (τs t) w ^ s t := by
  have e1 : ∀ τ ∈ Finset.univ.filter (fun τ => NonPolarizableAndCovers.OvT ι τ w), NonPolarizableAndCovers.uniformiserImage ι τ w ^ mvS a τs s τ l.rev =
      NonPolarizableAndCovers.uniformiserImage ι τ w ^ a τ l.rev * ∏ t : Fin n, NonPolarizableAndCovers.uniformiserImage ι τ w ^ (if τ = τs t ∧ (t : ℕ) < l then s t else 0) := by
    intro τ hτ
    have hτ' := (Finset.mem_filter.1 hτ).2
    rw [movedWeight_of_ne_conjugate s (fun t => hcj t τ hτ') l.rev, zpow_add₀ (hu τ hτ'), Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← zpow_natCast]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    have : ((l.rev : ℕ) < n - t) ↔ ((t : ℕ) < l) := by simp only [Fin.val_rev]; omega
    simp only [this]
  rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm, Finset.prod_filter]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Finset.prod_eq_single_of_mem (τs t) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw t⟩)]
  · by_cases h : (t : ℕ) < l
    · simp [h]
    · simp [h]
  · intro τ _ hne
    simp [hne]

theorem card_ex {n : ℕ} (i : Fin (n + 2)) (t : Fin n) :
    (Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < i ∧ (t : ℕ) < l)).card = ex i t := by
  rw [← Finset.card_map Fin.valEmbedding]
  have e : (Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < i ∧ (t : ℕ) < l)).map Fin.valEmbedding =
      Finset.Ioo (t : ℕ) i := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ioo]
    constructor
    · rintro ⟨l, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, by have := i.2; omega⟩, ⟨h2, h1⟩, rfl⟩
  rw [e, Nat.card_Ioo, ex]; omega

theorem U_prod {n : ℕ} (x : Fin n → Ql p) (s : Fin n → ℕ) (i : Fin (n + 2)) :
    ∏ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < i),
      ∏ t ∈ Finset.univ.filter (fun t : Fin n => (t : ℕ) < l), x t ^ s t = ∏ t, x t ^ (ex i t * s t) := by
  rw [Finset.prod_congr rfl fun (l : Fin (n + 1)) _ =>
    Finset.prod_filter (s := Finset.univ) (fun t : Fin n => (t : ℕ) < (l : ℕ)) (fun t => x t ^ s t)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← Finset.prod_filter, Finset.filter_filter, Finset.prod_const, card_ex, ← pow_mul, mul_comm]

theorem flag_prod (w : Pl k) (hu : ∀ τ, NonPolarizableAndCovers.OvT ι τ w → NonPolarizableAndCovers.uniformiserImage ι τ w ≠ 0) {n : ℕ} (a : (k →+* ℂ) → Fin (n + 1) → ℤ)
    {τs : Fin n → (k →+* ℂ)} (hi : Function.Injective τs) (hw : ∀ t, NonPolarizableAndCovers.OvT ι (τs t) w)
    (hcj : ∀ t τ', NonPolarizableAndCovers.OvT ι τ' w → τ' ≠ conjugate (τs t)) (s : Fin n → ℕ) (α α' : Fin (n + 1) → ℂ)
    (hν : ∀ l, NonPolarizableAndCovers.normalisedRefinement ι a w α l ≠ 0) (i : Fin (n + 2)) :
    (∏ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < i), refinementFrobeniusEigenvalue ι w α' l) /
      ∏ t, NonPolarizableAndCovers.uniformiserImage ι (τs t) w ^ (ex i t * s t) =
    (∏ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < i), refinementFrobeniusEigenvalue ι w α l) *
      ∏ l ∈ Finset.univ.filter (fun l : Fin (n + 1) => (l : ℕ) < i),
        (NonPolarizableAndCovers.normalisedRefinement ι (mvS a τs s) w α' l / NonPolarizableAndCovers.normalisedRefinement ι a w α l) := by
  have key : ∀ l : Fin (n + 1), refinementFrobeniusEigenvalue ι w α' l = refinementFrobeniusEigenvalue ι w α l * (NonPolarizableAndCovers.normalisedRefinement ι (mvS a τs s) w α' l / NonPolarizableAndCovers.normalisedRefinement ι a w α l) *
      ∏ t ∈ Finset.univ.filter (fun t : Fin n => (t : ℕ) < l), NonPolarizableAndCovers.uniformiserImage ι (τs t) w ^ s t := fun l => by
    rw [frobeniusEigenvalue_eq_normalisedRefinement_mul ι w hu (mvS a τs s) α' l, frobeniusEigenvalue_eq_normalisedRefinement_mul ι w hu a α l, prod_mv ι w hu a hi hw hcj s l]
    field_simp [hν l]
  have hU : ∏ t, NonPolarizableAndCovers.uniformiserImage ι (τs t) w ^ (ex i t * s t) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (hu _ (hw t))
  rw [Finset.prod_congr rfl fun l _ => key l, Finset.prod_mul_distrib, Finset.prod_mul_distrib, U_prod, mul_div_assoc,
    div_self hU, mul_one]

end bq

end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag

def HtPt : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (S T : Finset (Pl k)) Y lam α
  (r : Rep (n + 1) (Ol p)) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (τ : Fin n → (k →+* ℂ)) (j : Qb →+* Ql p) (γ : Fin n → Γ p),
  NonPolarizableAndCovers.IsGoodField k p ι (n + 1) → NonPolarizableAndCovers.IwahoriPlaceSets p S T → w ∈ T → NonPolarizableAndCovers.PointWithGaloisRep ι D S T Y lam α r → Function.Injective τ →
  (∀ t, NonPolarizableAndCovers.OvT ι (τ t) w) → PadicHodge.Ind j v.P → (∀ t, NonPolarizableAndCovers.emb ι k ((γ t : Qp p →+* Qp p).comp j) = τ t) →
  ∃ b₀ : ℕ, ∀ (s : Fin n → ℕ) (l' : AlgebraicWeight₂ (A0 k n)) (D' : DefiniteUnitaryForms₂ l') (Y' : Submodule ℂ D'.M.Y) (lam' : Pl k → Multiset ℂ)
    (α' : Pl k → Fin (n + 1) → ℂ) (r' : Rep (n + 1) (Ol p)), l'.a = mvS l.a τ s → NonPolarizableAndCovers.PointWithGaloisRep ι D' S T Y' lam' α' r' →
    ∀ ρ, IsSplitLocalComponent D'.q D'.M Y' w ρ → ρ.Sph → ∀ γ' : Γ p, ∃ M, HasHT (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r') γ' M ∧
      ∀ i : Fin (n + 2), (∑ t, if SameOn (PadicHodge.localGaloisComap j k v.P) γ' (γ t) then ((ex i t * s t : ℕ) : ℤ) else 0) ≤
        lowSum M i + b₀

def HodgeTateStatement : Prop := NonPolarizableAndCovers.SphericalPointProperty → NonPolarizableAndCovers.Glue → HtPt

end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag

def DegEq : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl k)
  (v : UnitarySimilitudeShimura.Over k w) (j : Qb →+* Ql p) (K : PadicCoeffField p), PadicHodge.Ind j v.P → FiniteDimensional ℚ_[p] K →
  K.fixingSubgroup = PadicHodge.localGaloisComap j k v.P → Module.finrank ℚ_[p] K = (Finset.univ.filter fun τ : k →+* ℂ => NonPolarizableAndCovers.OvT ι τ w).card

section pl
variable {p : ℕ} [Fact p.Prime]

theorem int_near {a b : Qp p} {ε : ℝ} (hε : ε ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ ≤ ε) : ‖a‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel] at this
  exact this.trans (max_le (h.trans hε) hb)

end pl
end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.LocalGlobalCompatOfFlag

theorem crystallinePointsAtIwahoriPlace_of (hG : NonPolarizableAndCovers.GaloisWeightInterpolation) (hM : NonPolarizableAndCovers.SphericalPointProperty) (hS : NonPolarizableAndCovers.LargeGapsForceSphericity) (hI : NonPolarizableAndCovers.IwahoriRefinements) (hR : EichlerShimuraIwahori.RDw)
    (hA : ∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.T.ConjugatesConvergeOfTraces p ∧ EichlerShimuraIwahori.CharpolyOfKillingProduct₂ p ∧ EichlerShimuraIwahori.Laws p) (hHt : HtPt) (hDeg : DegEq) : CrystallinePointsAtIwahoriPlace := by
  intro k _ _ p _ ι n l D S T Y lam α r w v hn hK hdeg hP hw hpt j hj f hf
  obtain ⟨hPL, hCP, hL⟩ := hA p
  have hLL := PadicHodge.local_admissibility_laws p
  have hwp := (hP.iw w hw).1
  have hsp : cP w ≠ w := (hP.ov w hwp).1
  have hpP : (p : Zb) ∈ v.P := NonPolarizableAndCovers.WeightGapFrobenius.p_mem v hwp
  have hRD := ((hR p k w v hpP).2 j hj f hf).1
  have hH : IsOpen (localGaloisComap j k v.P : Set (Γ p)) := NonPolarizableAndCovers.GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj
  obtain ⟨τ, γ, hi, hτw, hcj, hγτ⟩ := emb_data (ι := ι) v hsp hdeg hj
  have hτc : ∀ t, τ t ≠ conjugate (τ t) := fun t => hcj t (τ t) (hτw t)
  have hu0 := uniformizer_embedding_ne_zero (ι := ι) w
  refine ⟨fun t => NonPolarizableAndCovers.uniformiserImage ι (τ t) w, γ, fun t => ⟨hu0 _ (hτw t), fun K hKf hK => ?_⟩, fun d hd => ?_⟩
  · rw [hDeg k p ι w v j K hj hKf hK]
    exact NonPolarizableAndCovers.UniformiserPowerNorm.unif_pow ι hf (hτw t)
  obtain ⟨g₁, hg₁⟩ := sph_pt hS hI hP hw hpt hi hτw hcj
  obtain ⟨g₂, hg₂⟩ := aux_point_of_norm_refinement_eq hCP hL hM v hK hP hw hpt hi hτw hcj hj hf hH hRD
  obtain ⟨b₀, hb₀⟩ := hHt k p ι n l D S T Y lam α r w v τ j γ hK hP hw hpt hi hτw hj hγτ
  have hpts := fun m : ℕ => iter hG hK.bs hP hw hpt hτw hτc (D0 := d * p ^ m)
    (Nat.mul_pos hd (pow_pos (Fact.out : p.Prime).pos _)) (g₁ + g₂)
    (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  choose s hs l' D' Y' lam' α' r' hl' hpt' htr hnrf using hpts
  have hs1 : ∀ m t, g₁ ≤ s m t := fun m t =>
    le_trans (Nat.le_add_right g₁ g₂) (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_le_iff.1 (Nat.le_add_right 1 _))) (hs m t).2)
  have hs2 : ∀ m (t : Fin n), (g₂ : ℝ) * (1 + sig (s m) t) ≤ s m t := fun m t => by
    have e : Finset.univ.filter (fun i : Fin n => i < t) = Finset.univ.filter (fun i : Fin n => (i : ℕ) < (t : ℕ)) := by
      exact Finset.filter_congr fun i _ => Fin.lt_def
    have h := (hs m t).2
    rw [e] at h
    have h' : ((g₁ + g₂ : ℕ) : ℝ) * (1 + sig (s m) t) ≤ s m t := by
      simp only [sig]; exact_mod_cast h
    have h0 : 0 ≤ 1 + sig (s m) t := by linarith [sig_nonneg (s m) t]
    push_cast at h'
    nlinarith
  have hsph := fun m => hg₁ (s m) (hs1 m) (l' m) (D' m) (Y' m) (lam' m) (α' m) (r' m) (hl' m) (hpt' m)
    (fun i => (hnrf m w hw i).2)
  choose ρw hρL hρS hρsat using hsph
  have hcp := fun m => hg₂ (s m) (hs2 m) (l' m) (D' m) (Y' m) (lam' m) (α' m) (r' m) (hl' m) (hpt' m)
    (fun i => (hnrf m w hw i).2) (ρw m) (hρL m) (hρS m) (hρsat m)
  choose A hAF hAch hAinj using hcp
  have hht := fun m => hb₀ (s m) (l' m) (D' m) (Y' m) (lam' m) (α' m) (r' m) (hl' m) (hpt' m) (ρw m) (hρL m) (hρS m)
  choose Mm hMm hMb using hht
  have hcr : ∀ m, Crys (localGaloisComap j k v.P) (localPullbackRep j (r' m)) := fun m =>
    (hM k p ι n (l' m) (D' m) S T (Y' m) (lam' m) (α' m) (r' m) hK hP (hpt' m) w v (ρw m) hwp (hρL m) (hρS m)).1.1.2 j hj
  have hmul : ∀ (q : Rep (n + 1) (Ol p)), IsRep (Gal k) q → ∀ a ∈ Gal k, ∀ b ∈ Gal k, AutomorphyLiftingStatement.gen q (a * b) = AutomorphyLiftingStatement.gen q a * AutomorphyLiftingStatement.gen q b :=
    fun q hq a ha b hb => by simp only [AutomorphyLiftingStatement.gen]; rw [hq.1 a ha b hb, map_mul]
  have hint : ∀ (q : Rep (n + 1) (Ol p)), ∀ g ∈ Gal k, ∀ i i', ‖(AutomorphyLiftingStatement.gen q g).val i i'‖ ≤ 1 :=
    fun q g _ i i' => mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _)
  obtain ⟨X, ε', hε', hX⟩ := hPL _ (Gal k) (n + 1) (AutomorphyLiftingStatement.gen r) (fun m => AutomorphyLiftingStatement.gen (r' m)) (fun m => 1 / ((m : ℝ) + 1))
    (hmul r hpt.att.1) (fun m => hmul (r' m) (hpt' m).att.1) (hint r) (fun m => hint (r' m)) hpt.att.2.1
    tendsto_one_div_add_atTop_nhds_zero_nat (fun m g hg => htr m g hg)
  have hres : ∀ g ∈ localGaloisComap j k v.P, res j g ∈ Gal k := fun g hg => NonPolarizableAndCovers.GenericFibreOfIntegralRep.mem_gal hg
  set ρs : ℕ → LRep p (n + 1) := fun m => if ε' m ≤ 1 then (fun g => X m * localPullbackRep j (r' m) g * (X m)⁻¹)
    else localPullbackRep j (r' m) with hρsdef
  have hρs : ∀ m, ∃ Z : GL (Fin (n + 1)) (Qp p), ∀ g, ρs m g = Z * localPullbackRep j (r' m) g * Z⁻¹ := fun m => by
    by_cases h : ε' m ≤ 1
    · exact ⟨X m, fun g => by simp only [hρsdef, if_pos h]⟩
    · exact ⟨1, fun g => by simp only [hρsdef, if_neg h, one_mul, inv_one, mul_one]⟩
  have htm : ∀ m, Crys (localGaloisComap j k v.P) (ρs m) ∧
      (∀ γ' M, HasHT (localGaloisComap j k v.P) (localPullbackRep j (r' m)) γ' M → HasHT (localGaloisComap j k v.P) (ρs m) γ' M) ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix (localGaloisComap j k v.P) (ρs m) f (A m) := fun m => by
    obtain ⟨Z, hZ⟩ := hρs m
    have hr := PadicHodge.local_properties_restrict_iso hLL hH le_rfl (fun g _ => hZ g)
    have hHTL : IsHodgeTateLocal (localGaloisComap j k v.P) (localPullbackRep j (r' m)) := hLL.hodgeTateOfDeRham _ _ _ (hLL.cris_dR _ _ _ (hcr m))
    exact ⟨hr.1 (hcr m), fun γ' M h => ((hr.2.2.2.1 hHTL).2 γ' M).1 h, frobeniusMatrix_of_conj_rep (hAF m) (fun g _ => hZ g)⟩
  have hint' : ∀ m, IsIntegralRepOn (localGaloisComap j k v.P) (ρs m) := fun m => by
    by_cases h : ε' m ≤ 1
    · intro g hg i i'
      simp only [hρsdef, if_pos h]
      have := hX m (res j g) (hres g hg) i i'
      rw [Matrix.sub_apply] at this
      exact int_near (b := (AutomorphyLiftingStatement.gen r (res j g)).val i i') h (mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _)) ((this.trans le_rfl))
    · simp only [hρsdef, if_neg h]
      exact fun _ _ _ _ => mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _)
  obtain ⟨ρ0, -, hρ0⟩ := hpt.pt.iw w hw
  have hν : ∀ i, NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) i ≠ 0 := fun i => NonPolarizableAndCovers.EigenvalueInterpolation.normFactor_ne _ _ _ _ (hρ0.1 i) hu0
  refine ⟨b₀, s, ρs, A, fun m => refinementFrobeniusEigenvalue ι w (α' m w), Mm, fun m t => (hs m t).1, fun m => ⟨(htm m).1, hint' m⟩,
    ?_, fun m γ' => (htm m).2.1 γ' _ (hMm m γ'), fun m => (htm m).2.2, hAch, hAinj, fun m i γ' => hMb m γ' i, fun i => ?_⟩
  · intro ε hε
    have ev : ∀ᶠ m in atTop, ε' m ≤ min ε 1 := hε'.eventually (ge_mem_nhds (lt_min hε one_pos))
    refine ev.mono fun m hm g hg s' t' => ?_
    have h1 : ε' m ≤ 1 := hm.trans (min_le_right _ _)
    simp only [hρsdef, if_pos h1]
    have := hX m (res j g) (hres g hg) s' t'
    rw [Matrix.sub_apply] at this
    exact this.trans (hm.trans (min_le_left _ _))
  · have e := fun m => flag_prod ι w hu0 l.a hi hτw hcj (s m) (α w) (α' m w) hν i
    simp only [e]
    have hlim : ∀ l0 : Fin (n + 1), Tendsto (fun m => NonPolarizableAndCovers.normalisedRefinement ι (mvS l.a τ (s m)) w (α' m w) l0 / NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) l0)
        atTop (𝓝 1) := fun l0 => by
      rw [← div_self (hν l0)]
      refine Tendsto.div_const ?_ _
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat)
      have := (hnrf m w hw l0).1
      rwa [hl' m] at this
    have t1 : Tendsto (fun m => ∏ l0 ∈ Finset.univ.filter (fun l0 : Fin (n + 1) => (l0 : ℕ) < i),
        NonPolarizableAndCovers.normalisedRefinement ι (mvS l.a τ (s m)) w (α' m w) l0 / NonPolarizableAndCovers.normalisedRefinement ι l.a w (α w) l0) atTop (𝓝 1) := by
      have := tendsto_finsetProd (Finset.univ.filter (fun l0 : Fin (n + 1) => (l0 : ℕ) < i)) fun l0 _ => hlim l0
      rwa [Finset.prod_const_one] at this
    simpa [initialEigenvalueProduct] using (tendsto_const_nhds (x := initialEigenvalueProduct ι w (α w) i)).mul t1

end SemistableCompatibility.LocalGlobalCompatOfFlag
end
end
section

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula PadicHodge
open ComplexEmbedding (conjugate)
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.HodgeTatePoint

theorem htPt : SemistableCompatibility.LocalGlobalCompatOfFlag.HodgeTateStatement := by
  intro hM hG k _ _ p _ ι n l D S T Y lam α r w v τ j γ hGd hPl hwT hPt hτ hov hj hγ
  set C : ℕ := ∑ τ', ∑ y, (l.a τ' y).natAbs with hCdef
  have hC : ∀ τ' x, -(C : ℤ) ≤ l.a τ' x ∧ l.a τ' x ≤ C := fun τ' x => SemistableCompatibility.SmallestWeightSum.abs_bd n l.a τ' x
  refine ⟨3 * (n + 1) * (C + n), ?_⟩
  intro s l' D' Y' lam' α' r' hl' hPt' ρ hLoc hSph γ'
  have hwov : w ∈ ovP k p := (hPl.iw w hwT).1
  have hcw : cP w ≠ w := (hPl.ov w hwov).1
  obtain ⟨hBox, -, hSum, -, -⟩ := hM k p ι n l' D' S T Y' lam' α' r' hGd hPl hPt' w v ρ hwov hLoc hSph
  obtain ⟨-, M0, hdR, hbox⟩ := hBox
  set j' : Qb →+* Ql p := (γ' : Qp p →+* Qp p).comp j with hj'def
  have hj' : PadicHodge.Ind j' v.P := fun x => by rw [hj x]; simp [j', norm_gal]
  have e : ∀ x, γ' (j x) = j' x := fun x => rfl
  refine ⟨M0 j', (hasHodgeTateWeights_pullback_conj_iff hj hj' e r' (M0 j')).2 (hdR.2 j' hj').2, ?_⟩
  obtain ⟨wt, hwt, hMj⟩ := ((hG p (n + 1) k v.P r' v.max (NonPolarizableAndCovers.WeightGapFrobenius.p_mem v hwov) hPt'.att.1).1 M0).1 hdR j' hj'
  have hs := hSum j' wt hj' hwt
  have hovj : NonPolarizableAndCovers.OvT ι (NonPolarizableAndCovers.emb ι k j') w := NonPolarizableAndCovers.WeightGapFrobenius.ovT_of_induces v hj'
  have hnc : ∀ t, NonPolarizableAndCovers.emb ι k j' ≠ conjugate (τ t) := fun t => NonPolarizableAndCovers.WeightGapFrobenius.conj_ne hcw (hov t) hovj
  have hmem : ∀ x, wt x ∈ M0 j' := fun x => by rw [hMj]; exact Multiset.mem_map.2 ⟨x, Finset.mem_univ x, rfl⟩
  have hlo : ∀ x, l.a (NonPolarizableAndCovers.emb ι k j') (Fin.last n) ≤ wt x := fun x => by
    have h1 : l'.a (NonPolarizableAndCovers.emb ι k j') (Fin.last n) ≤ wt x := (hbox j' hj' (wt x) (hmem x)).1
    rw [hl', SemistableCompatibility.LocalGlobalCompatOfFlag.movedWeight_of_ne_conjugate s hnc] at h1
    have h2 : (0 : ℤ) ≤ ∑ t, if NonPolarizableAndCovers.emb ι k j' = τ t ∧ ((Fin.last n : Fin (n + 1)) : ℕ) < n - t then (s t : ℤ) else 0 :=
      Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
    linarith
  have hlow : ∀ i : ℕ, i ≤ n + 1 → 0 ≤ SemistableCompatibility.lowSum (M0 j') i + ((3 * (n + 1) * (C + n) : ℕ) : ℤ) := fun i hi => by
    rw [hMj]; exact SemistableCompatibility.SmallestWeightSum.core0 n C wt _ (hC _ _).1 hlo i hi
  intro i
  have hi : (i : ℕ) ≤ n + 1 := Nat.lt_succ_iff.1 i.isLt
  by_cases hex : ∃ t, SameOn (localGaloisComap j k v.P) γ' (γ t)
  · obtain ⟨t₀, h₀⟩ := hex
    have hτ₀ : ∀ t, SameOn (localGaloisComap j k v.P) γ' (γ t) → NonPolarizableAndCovers.emb ι k j' = τ t := fun t ht => by
      rw [← hγ t]
      ext y
      simp only [NonPolarizableAndCovers.emb, RingHom.comp_apply, j']
      congr 1
      exact ht _ fun g hg => NonPolarizableAndCovers.FiniteFieldPolynomialRoots.fix_k v hj hg y
    have huniq : ∀ t, SameOn (localGaloisComap j k v.P) γ' (γ t) → t = t₀ := fun t ht => hτ ((hτ₀ t ht).symm.trans (hτ₀ t₀ h₀))
    rw [Finset.sum_eq_single t₀ (fun t _ hne => if_neg fun ht => hne (huniq t ht))
      (fun h => absurd (Finset.mem_univ _) h), if_pos h₀]
    simp only [SemistableCompatibility.LocalGlobalCompatOfFlag.ex]
    by_cases hti : (t₀ : ℕ) + 1 ≤ (i : ℕ)
    · have hat : l'.a (NonPolarizableAndCovers.emb ι k j') = fun x => l.a (τ t₀) x + if (x : ℕ) < n - t₀ then (s t₀ : ℤ) else 0 := by
        funext x; rw [hl', hτ₀ t₀ h₀, SemistableCompatibility.LocalGlobalCompatOfFlag.movedWeight_apply_self hτ s (fun t => hτ₀ t₀ h₀ ▸ hnc t) x]
      have hhi : ∀ x, wt x ≤ l.a (τ t₀) 0 + s t₀ + n := fun x => by
        have h1 : wt x ≤ l'.a (NonPolarizableAndCovers.emb ι k j') 0 + n := (hbox j' hj' (wt x) (hmem x)).2
        rw [hat] at h1
        dsimp only at h1
        rw [if_pos (show ((0 : Fin (n + 1)) : ℕ) < n - t₀ by rw [Fin.val_zero]; omega)] at h1
        exact h1
      rw [hat] at hs
      rw [hMj]
      exact SemistableCompatibility.SmallestWeightSum.core1 n C (l.a (τ t₀)) (hC _) (s t₀) t₀ t₀.isLt wt hs hhi i hi hti
    · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul, Nat.cast_zero]
      exact hlow i hi
  · rw [Finset.sum_eq_zero fun t _ => if_neg fun ht => hex ⟨t, ht⟩]
    exact hlow i hi

end SemistableCompatibility.HodgeTatePoint
end
end
section

open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
noncomputable section
namespace SemistableCompatibility.FrobeniusDegree

theorem degEq : LocalGlobalCompatOfFlag.DegEq := by
  intro k _ _ p _ ι w v j K hj fd hK
  have hop := ((PadicHodge.trans p).op v.P j k hj inferInstance).2.1
  have key : ∀ γ γ' : Γ p, NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j k γ = NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j k γ' ↔ γ⁻¹ * γ' ∈ localGaloisComap j k v.P := by
    intro γ γ'
    constructor
    · intro e
      rw [hop, Subgroup.mem_comap]
      refine (mem_fixingSubgroup_iff _).2 fun y hy => j.injective ?_
      have h1 := ι.injective ((NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_apply ι j γ ⟨y, hy⟩).symm.trans
        ((RingHom.congr_fun e ⟨y, hy⟩).trans (NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_apply ι j γ' ⟨y, hy⟩)))
      change j (res j (γ⁻¹ * γ') y) = j y
      rw [res_spec, AlgEquiv.mul_apply]
      change γ (j y) = γ' (j y) at h1
      rw [← h1]
      exact γ.symm_apply_apply _
    · intro h
      refine NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_res ι j γ γ' fun y => ?_
      have h1 := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.fix_k v hj h y
      rw [AlgEquiv.mul_apply] at h1
      exact (congrArg γ h1).symm.trans (γ.apply_symm_apply _)
  have : IsGalois ℚ_[p] (Qp p) := IsAlgClosure.isGalois _ _
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, hK, Subgroup.index, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  let F : Γ p ⧸ localGaloisComap j k v.P → (Finset.univ.filter fun τ : k →+* ℂ => NonPolarizableAndCovers.OvT ι τ w) :=
    Quotient.lift (fun γ => ⟨NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j k γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, NonPolarizableAndCovers.SurjectiveEmbeddingMap.embedding_liesOver ι j v hj γ⟩⟩)
      fun a b h => Subtype.ext ((key a b).2 (QuotientGroup.leftRel_apply.1 h))
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound (QuotientGroup.leftRel_apply.2 ((key a b).1 (congrArg Subtype.val h)))
  · rintro ⟨τ, hτ⟩
    obtain ⟨γ, hγ⟩ := NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_surj ι j v hj (Finset.mem_filter.1 hτ).2
    exact ⟨Quotient.mk _ γ, Subtype.ext hγ⟩

end SemistableCompatibility.FrobeniusDegree
end
end
