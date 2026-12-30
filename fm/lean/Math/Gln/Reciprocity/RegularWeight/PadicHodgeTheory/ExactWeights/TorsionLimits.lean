import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.ModuleForm
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.AdmissibleSublattice
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section
open scoped NumberField Matrix Classical Topology
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
section loc
open PadicHodge BreuilKisin
variable (p : ℕ) [Fact p.Prime]
structure SenLatticeClass (H : Subgroup (Γ p)) (C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop) : Prop where
  sen : ∃ (η : PadicComplexIntegers₃ p) (h : ℕ), η ≠ 0 ∧ ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]), C N ρ →
    ∃ (Θ : Matrix (Fin N) (Fin N) (PadicComplexIntegers₃ p)) (M : GL (Fin N) ℂ_[p]) (lam : Fin N → ℕ), (∀ l, lam l ≤ h) ∧
      (∀ g ∈ H, (ρ g).val.map (LimitsOfData.zC (p := p)) * M.val.map (σC g) * Matrix.diagonal (fun l => G.eC g ^ lam l) = M.val) ∧
      Θ.map (LimitsOfData.complexIntegersInclusion (p := p)) * M.val = M.val * Matrix.diagonal fun l => LimitsOfData.complexIntegersInclusion η * ((h : ℂ_[p]) - lam l)
  sub : ∀ (J : Type) [Fintype J] (n : J → ℕ) (σ : ∀ j, Γ p → GL (Fin (n j)) ℤ_[p]) (N : ℕ) (τ : Γ p → GL (Fin N) ℤ_[p])
    (R : ∀ j, Matrix (Fin (n j)) (Fin N) ℤ_[p]), (∀ j, BreuilKisin.Hom H (σ j) ∧ C _ (σ j)) → BreuilKisin.Hom H τ → N = ∑ j, n j →
    (∀ j, ∀ g ∈ H, R j * (τ g).val = (σ j g).val * R j) → (∀ x : Fin N → ℤ_[p], (∀ j, R j *ᵥ x = 0) → x = 0) → C N τ
def InC (H : Subgroup (Γ p)) (C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop) {N : ℕ} (ρ : LRep p N) : Prop :=
  IsRepL H ρ ∧ IsIntegralRepOn H ρ ∧ ∀ (E : PadicCoeffField p) (d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (ρ' : Γ p → GL (Fin N) (OE E))
    (τ : Γ p → GL (Fin (N * d)) ℤ_[p]), (∀ g ∈ H, toL ρ' g = ρ g) →
    (∀ g ∈ H, ∀ i a j b, (τ g).val (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = e.repr ((ρ' g).val i j * e b) a) → C _ τ
def DistL : Prop := ∀ (N : ℕ) (Δ : Type) [Group Δ] (H : Subgroup (Γ p)) (i : H →* Δ) (C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop)
  (R : Δ →* GL (Fin N) (Qp p)) (ρ : LRep p N) (γ : Γ p) (M : Multiset ℤ) (d : Qp p), IsOpen (H : Set (Γ p)) → SenLatticeClass p H C →
  (∀ g : H, ρ g = R (i g)) → (∀ g a b, ‖(R g).val a b‖ ≤ 1) → (∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g a b, (R g).val a b ∈ E) →
  Submodule.span (Qp p) (Set.range fun g => (R g).val) = ⊤ → InC p H C ρ → IsHodgeTateLocal H ρ → HasHT H ρ γ M → d ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (S : ∀ j, Δ →* GL (Fin (n j)) (Qp p)) (σ : ∀ j, LRep p (n j)),
    (∀ j, (∀ g : H, σ j g = S j (i g)) ∧ (∀ g a b, ‖(S j g).val a b‖ ≤ 1) ∧
      (∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g a b, (S j g).val a b ∈ E) ∧
      InC p H C (σ j) ∧ IsHodgeTateLocal H (σ j) ∧ ∃ M', HasHT H (σ j) γ M' ∧ M'.Nodup) ∧
    ∀ c : Δ →₀ Qp p, (∀ g, ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g a => a • (S j g).val) = 0) →
      ∀ a b, ‖(d • c.sum fun g a => a • (R g).val) a b‖ ≤ ‖(p : Qp p)‖ ^ m) → M.Nodup
def SenCrystallineLattices : Prop := ∀ (H : Subgroup (Γ p)) (h : ℕ), IsOpen (H : Set (Γ p)) → SenLatticeClass p H (fun N ρ => IsCrystallineWithBasis H ρ h) ∧
  ∀ (N : ℕ) (ρ : LRep p N), IsIntegralRepOn H ρ → PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc 0 h) → InC p H (fun N ρ => IsCrystallineWithBasis H ρ h) ρ
def SenSt : Prop := ∀ (H : Subgroup (Γ p)) (h : ℕ), IsOpen (H : Set (Γ p)) → SenLatticeClass p H (fun N ρ => SemistableCompatibility.IsSemistableBoundedWeights H ρ h) ∧
  ∀ (N : ℕ) (ρ : LRep p N), IsIntegralRepOn H ρ → SemistableCompatibility.SWt H ρ (Set.Icc 0 h) → InC p H (fun N ρ => SemistableCompatibility.IsSemistableBoundedWeights H ρ h) ρ
end loc
section glob
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
def RegAt (s : Prop) {p N : ℕ} [Fact p.Prime] (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)) : Prop :=
  (s → PadicHodge.D.cris N p k P r) ∧ PadicHodge.sst N p k P r ∧ ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, PadicHodge.D.dR N p k P r M ∧
    ∀ j, LocalLiftingRing.Induces j P → (M j).Nodup ∧ ∀ x ∈ M j, lo ≤ x ∧ x ≤ hi
def BlkAt (s : Prop) {p N : ℕ} [Fact p.Prime] (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (ρ : Rep N (Ol p)) : Prop :=
  IsRep (Gal k) ρ ∧ ∃ (I : Type) (_ : Fintype I) (n : I → ℕ) (σ : ∀ i, Rep (n i) (Ol p)),
    (∀ i, IsRep (Gal k) (σ i) ∧ RegAt s lo hi k P (σ i)) ∧ ∀ g ∈ Gal k, (ρ g).val.trace = ∑ i, (σ i g).val.trace
def IsTraceLimit {p N : ℕ} [Fact p.Prime] (k : Fld) (r : Rep N (Ol p)) (Q : Rep N (Ol p) → Prop) : Prop :=
  ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol p)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, Q (ρ j)) ∧ ∀ R : MvPolynomial D (Ol p),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) R = 0) →
      (p : Ol p) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) R
def ConstituentsOfSemisimpleLimit (s : Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (N d : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol p))
  (ρ : Rep d (Ol p)) (X : Matrix (Fin d) (Fin N) (Ql p)) (Y : Matrix (Fin N) (Fin d) (Ql p)),
  lo ≤ hi → P.IsMaximal → (p : Zb) ∈ P → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) → IsTraceLimit k r (BlkAt s lo hi k P) →
  IsRep (Gal k) ρ → Irr (Gal k) (gen ρ) → X * Y = 1 → (∀ g ∈ Gal k, X * (gen r g).val = (gen ρ g).val * X) → RegAt s lo hi k P ρ
def SenSemistableImplication : Prop := ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.PeriodInvariants₂ p → SemistableCompatibility.T.PeriodFormalOperations p → SemistableCompatibility.T.SemistableIntegralPeriods p → SemistableCompatibility.T.SemistableUniformBound p → SemistableCompatibility.CrystallineLimits.SubLat p → SemistableCompatibility.CrystallineLimits.AdmissibleLatticeFiniteSum p → SenSt p
def TorsionLimitImplication : Prop := FramedDeformation.CrystallineBox.AlgBox → SemistableCompatibility.CrystallineLimits.AlgBox → FramedDeformation.CrystallineBox.TQs → (∀ (p : ℕ) [Fact p.Prime], DistL p ∧ SenSt p) → ∀ s, ConstituentsOfSemisimpleLimit s
def CrystallineTorsionLimitImplication : Prop := FramedDeformation.CrystallineBox.AlgBox → FramedDeformation.CrystallineBox.TQs → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p ∧ DistL p ∧ SenCrystallineLattices p) → ConstituentsOfSemisimpleLimit True
end glob
end NonPolarizableAndCovers
end
end
section
noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.IdempotentCornerCommutation
variable {p : ℕ} [Fact p.Prime]

theorem cancel {m k : Type} [Fintype m] [DecidableEq m] {R : Type} [CommRing R] {A : Matrix m m R}
    (h : IsUnit A) {Y Z : Matrix m k R} (e : A * Y = A * Z) : Y = Z := by
  obtain ⟨u, rfl⟩ := h
  have := congrArg (u⁻¹.val * ·) e
  simpa only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] using this

theorem comm2 {n n' : ℕ} {U : Subgroup (Γ p)} (ho : IsOpen (U : Set (Γ p)))
    (r : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]) (r' : Γ p → Matrix (Fin n') (Fin n') ℂ_[p])
    (M : GL (Fin n) ℂ_[p]) (M' : GL (Fin n') ℂ_[p]) (a : Fin n → ℤ) (a' : Fin n' → ℤ) (f : ℤ → ℂ_[p])
    (Θ : Matrix (Fin n) (Fin n) ℂ_[p]) (Θ' : Matrix (Fin n') (Fin n') ℂ_[p]) (T : Matrix (Fin n') (Fin n) ℂ_[p])
    (h1 : ∀ g ∈ U, r g * M.val.map (σC g) * diagonal (fun l => eC g ^ a l) = M.val)
    (h1' : ∀ g ∈ U, r' g * M'.val.map (σC g) * diagonal (fun l => eC g ^ a' l) = M'.val)
    (h2 : Θ * M.val = M.val * diagonal fun l => f (a l))
    (h2' : Θ' * M'.val = M'.val * diagonal fun l => f (a' l))
    (h3 : ∀ g ∈ U, T.map (σC g) = T) (h4 : ∀ g ∈ U, r' g * T = T * r g) : Θ' * T = T * Θ := by
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin n') (Fin n) ℂ_[p], M'.val * X = T * M.val := ⟨M'⁻¹.val * (T * M.val), by simp⟩
  have key : ∀ k l, a' k ≠ a l → X k l = 0 := fun k l hkl =>
    (tate U ho _).2 (a' k - a l) (sub_ne_zero.2 hkl) fun g hg => by
      have e1 := congrArg (·.map (σC g)) hX
      simp only [Matrix.map_mul, h3 g hg] at e1
      have hu : IsUnit (r' g * M'.val.map (σC g)) :=
        isUnit_of_mul_isUnit_left (x := r' g * M'.val.map (σC g))
          (y := diagonal fun l => eC g ^ a' l) (by rw [h1' g hg]; exact M'.isUnit)
      have e2 : X.map (σC g) * diagonal (fun l => eC g ^ a l) = diagonal (fun l => eC g ^ a' l) * X := by
        refine cancel hu ?_
        calc r' g * M'.val.map (σC g) * (X.map (σC g) * diagonal (fun l => eC g ^ a l))
            = r' g * (M'.val.map (σC g) * X.map (σC g)) * diagonal (fun l => eC g ^ a l) := by
              simp only [Matrix.mul_assoc]
          _ = T * (r g * M.val.map (σC g) * diagonal (fun l => eC g ^ a l)) := by
              rw [e1, ← Matrix.mul_assoc, h4 g hg]; simp only [Matrix.mul_assoc]
          _ = r' g * M'.val.map (σC g) * (diagonal (fun l => eC g ^ a' l) * X) := by
              rw [h1 g hg, ← Matrix.mul_assoc, h1' g hg, hX]
      have := congrFun (congrFun e2 k) l
      rw [mul_diagonal, diagonal_mul] at this
      rw [coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g))]
      exact this
  have e3 : (diagonal fun l => f (a' l)) * X = X * diagonal fun l => f (a l) := by
    ext k l
    rw [mul_diagonal, diagonal_mul]
    by_cases h : a' k = a l
    · rw [h, mul_comm]
    · simp [key k l h]
  have e4 : Θ' * T * M.val = T * Θ * M.val := by
    rw [Matrix.mul_assoc, ← hX, ← Matrix.mul_assoc, h2', Matrix.mul_assoc, e3, ← Matrix.mul_assoc, hX,
      Matrix.mul_assoc, Matrix.mul_assoc, h2]
  have e5 := congrArg (· * M⁻¹.val) e4
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using e5

theorem uniq {n : ℕ} {U U' : Subgroup (Γ p)} (ho : IsOpen (U : Set (Γ p))) (ho' : IsOpen (U' : Set (Γ p)))
    (r : Γ p → Matrix (Fin n) (Fin n) ℂ_[p]) (M M' : GL (Fin n) ℂ_[p]) (a a' : Fin n → ℤ) (f : ℤ → ℂ_[p])
    (Θ Θ' : Matrix (Fin n) (Fin n) ℂ_[p])
    (h1 : ∀ g ∈ U, r g * M.val.map (σC g) * diagonal (fun l => eC g ^ a l) = M.val)
    (h1' : ∀ g ∈ U', r g * M'.val.map (σC g) * diagonal (fun l => eC g ^ a' l) = M'.val)
    (h2 : Θ * M.val = M.val * diagonal fun l => f (a l))
    (h2' : Θ' * M'.val = M'.val * diagonal fun l => f (a' l)) : Θ' = Θ := by
  have := comm2 (U := U ⊓ U') (by rw [Subgroup.coe_inf]; exact ho.inter ho') r r M M' a a' f Θ Θ' 1 (fun g hg => h1 g hg.1) (fun g hg => h1' g hg.2) h2 h2'
    (fun g _ => Matrix.map_one _ (map_zero _) (map_one _)) (fun g _ => by simp)
  simpa using this
end NonPolarizableAndCovers.IdempotentCornerCommutation
end

noncomputable section
open scoped Matrix Classical
open PadicHodge Matrix
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.IdempotentCornerCommutation

theorem ginv {K : Type} [NormedField K] {ι κ : Type} [Fintype ι] [Fintype κ] (T : Matrix κ ι K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ι → K) (ε : ℝ), 0 ≤ ε → (∀ i, ‖(T *ᵥ z) i‖ ≤ ε) →
      ∃ w : ι → K, T *ᵥ w = T *ᵥ z ∧ ∀ g, ‖w g‖ ≤ C * ε := by
  let f := Matrix.toLin' T
  obtain ⟨g0, hg0⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict f)
  obtain ⟨G, hG⟩ := LinearMap.exists_extend g0
  let Gm := LinearMap.toMatrix' G
  refine ⟨∑ a, ∑ b, ‖Gm a b‖, by positivity, fun z ε e0 hz => ⟨Gm *ᵥ (T *ᵥ z), ?_, fun a => ?_⟩⟩
  · have e1 : Gm *ᵥ (T *ᵥ z) = g0 ⟨T *ᵥ z, ⟨z, rfl⟩⟩ := by
      rw [show Gm *ᵥ (T *ᵥ z) = G (T *ᵥ z) from Matrix.toLin'_toMatrix' G ▸ rfl]
      exact LinearMap.congr_fun hG ⟨T *ᵥ z, ⟨z, rfl⟩⟩
    rw [e1]
    have := congrArg Subtype.val (LinearMap.congr_fun hg0 ⟨T *ᵥ z, ⟨z, rfl⟩⟩)
    exact this
  · calc ‖(Gm *ᵥ (T *ᵥ z)) a‖ ≤ ∑ b, ‖Gm a b‖ * ‖(T *ᵥ z) b‖ := by
          simp only [Matrix.mulVec, dotProduct]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (norm_mul _ _).le)
      _ ≤ ∑ b, ‖Gm a b‖ * ε := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hz b) (norm_nonneg _)
      _ = (∑ b, ‖Gm a b‖) * ε := by rw [Finset.sum_mul]
      _ ≤ (∑ a, ∑ b, ‖Gm a b‖) * ε := by
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a => ∑ b, ‖Gm a b‖)
            (fun _ _ => by positivity) (Finset.mem_univ a)) e0

theorem entSum {α m k R : Type} [Semiring R] (z : α →₀ R) (M : α → Matrix m k R) (i : m) (j : k) :
    (z.sum fun g a => a • M g) i j = ∑ g ∈ z.support, z g * M g i j := by
  simp [Finsupp.sum, Matrix.sum_apply]

theorem norm_sum_le_of_ultrametric₃ {α : Type} {K : Type} [NormedField K] [IsUltrametricDist K] (s : Finset α) (f : α → K) {C : ℝ}
    (h0 : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 h

theorem norm_sub_le_max_of_ultrametric₅ {K : Type} [NormedField K] [IsUltrametricDist K] (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

variable {p : ℕ} [Fact p.Prime]

theorem normIota (x : Qp p) : ‖algebraMap (Qp p) ℂ_[p] x‖ = ‖x‖ := PadicComplex.norm_extends p x

theorem transfer {Δ J : Type} [Fintype J] {n : J → ℕ} {N : ℕ}
    (S : ∀ j, Δ → Matrix (Fin (n j)) (Fin (n j)) (Qp p)) (R : Δ → Matrix (Fin N) (Fin N) (Qp p)) (d : Qp p)
    (B : ℝ) (hB : 0 < B) (hS : ∀ j g a b, ‖S j g a b‖ ≤ 1) (hR : ∀ g a b, ‖R g a b‖ ≤ 1)
    (hyp : ∀ c : Δ →₀ Qp p, (∀ g, ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g a => a • S j g) = 0) →
      ∀ a b, ‖(d • c.sum fun g a => a • R g) a b‖ ≤ B)
    (z : Δ →₀ ℂ_[p]) (hz : ∀ g, ‖z g‖ ≤ 1)
    (hzS : ∀ j, (z.sum fun g a => a • (S j g).map (algebraMap (Qp p) ℂ_[p])) = 0) (a b : Fin N) :
    ‖(algebraMap (Qp p) ℂ_[p] d • z.sum fun g a => a • (R g).map (algebraMap (Qp p) ℂ_[p])) a b‖ ≤ B := by
  classical
  set ι := algebraMap (Qp p) ℂ_[p] with hι
  set F := z.support
  let T : Matrix (Σ j, Fin (n j) × Fin (n j)) F (Qp p) := fun r g => S r.1 g r.2.1 r.2.2
  obtain ⟨C, C0, hC⟩ := ginv T
  set K := (‖d‖ + 1) * (C + 1) with hK
  have K1 : 1 ≤ K := by nlinarith [norm_nonneg d]
  set δ := min 1 B / K with hδ
  have δ0 : 0 < δ := div_pos (lt_min one_pos hB) (by linarith)
  have δK : δ * K = min 1 B := div_mul_cancel₀ _ (by linarith)
  have mB : min 1 B ≤ B := min_le_right _ _
  have m1 : min 1 B ≤ 1 := min_le_left _ _
  have nd := norm_nonneg d
  have δ1 : δ ≤ 1 := by nlinarith
  have Cδ : C * δ ≤ 1 := by nlinarith
  have dδ : ‖d‖ * δ ≤ B := by nlinarith
  have dCδ : ‖d‖ * (C * δ) ≤ B := by nlinarith
  have dense := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := Qp p))
  choose z' hz' using fun g : F => dense (z g) δ δ0
  have e1 : ∀ g : F, ‖z g - ι (z' g)‖ ≤ δ := fun g => by
    rw [← dist_eq_norm]; exact (hz' g).le
  have e1' : ∀ g : F, ‖z' g‖ ≤ 1 := fun g => by
    rw [← normIota, show ι (z' g) = z g - (z g - ι (z' g)) by ring]
    exact (norm_sub_le_max_of_ultrametric₅ _ _).trans (max_le (hz g) ((e1 g).trans δ1))
  have e2 : ∀ r, ‖(T *ᵥ z') r‖ ≤ δ := fun r => by
    rw [← normIota]
    have h0 := congrFun (congrFun (hzS r.1) r.2.1) r.2.2
    rw [entSum] at h0
    simp only [Matrix.map_apply, Matrix.zero_apply] at h0
    have : ι ((T *ᵥ z') r) = ∑ g : F, ι (T r g) * (ι (z' g) - z g) := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_coe_sort] at h0
      rw [show ∑ g : F, ι (T r g) * z g = 0 by rw [← h0]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _,
        sub_zero]
    rw [this]
    refine norm_sum_le_of_ultrametric₃ _ _ δ0.le fun g _ => ?_
    rw [norm_mul, normIota, norm_sub_rev]
    exact (mul_le_mul (hS _ _ _ _) (e1 g) (norm_nonneg _) zero_le_one).trans (by simp)
  obtain ⟨w, hw1, hw2⟩ := hC z' δ δ0.le e2
  set z'' := z' - w
  have t0 : T *ᵥ z'' = 0 := by rw [Matrix.mulVec_sub, hw1, sub_self]
  have n'' : ∀ g, ‖z'' g‖ ≤ 1 := fun g =>
    (norm_sub_le_max_of_ultrametric₅ _ _).trans (max_le (e1' g) ((hw2 g).trans Cδ))
  let c : Δ →₀ Qp p := Finsupp.onFinset F (fun g => if h : g ∈ F then z'' ⟨g, h⟩ else 0) (fun g hg => by
    by_contra h; simp [h] at hg)
  have cs : ∀ {m : Type} (M : Δ → Matrix m m (Qp p)), (c.sum fun g a => a • M g) = ∑ g : F, z'' g • M g :=
    fun M => by
      dsimp only [c]
      rw [Finsupp.onFinset_sum (g := fun g (a : Qp p) => a • M g) _ (fun _ => zero_smul _ _),
        ← Finset.sum_coe_sort F]
      exact Finset.sum_congr rfl fun g _ => by simp
  have hc := hyp c (fun g => by
      change ‖(if h : g ∈ F then z'' ⟨g, h⟩ else 0)‖ ≤ 1
      split_ifs
      · exact n'' _
      · simp) (fun j => by
      rw [cs]; ext a b
      have := congrFun t0 ⟨j, a, b⟩
      simpa [Matrix.sum_apply, Matrix.mulVec, dotProduct, T, mul_comm] using this) a b
  rw [cs] at hc
  have eq : (ι d • z.sum fun g a => a • (R g).map ι) a b =
      ι ((d • ∑ g : F, z'' g • R g) a b) + ι d * ∑ g : F, (z g - ι (z'' g)) * ι (R g a b) := by
    have l1 : (ι d • z.sum fun g a => a • (R g).map ι) a b = ι d * ∑ g : F, z g * ι (R g a b) := by
      rw [Matrix.smul_apply, entSum, ← Finset.sum_coe_sort]; simp [Matrix.map_apply]; exact Or.inl rfl
    have l2 : ι ((d • ∑ g : F, z'' g • R g) a b) = ι d * ∑ g : F, ι (z'' g) * ι (R g a b) := by
      simp [Matrix.sum_apply, map_sum]
    rw [l1, l2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [normIota]) ?_)
  rw [norm_mul, normIota]
  have hmax : 0 ≤ max δ (C * δ) := le_max_of_le_left δ0.le
  have : ‖∑ g : F, (z g - ι (z'' g)) * ι (R g a b)‖ ≤ max δ (C * δ) := norm_sum_le_of_ultrametric₃ _ _ hmax fun g _ => by
    rw [norm_mul, normIota]
    have h1 : ‖z g - ι (z'' g)‖ ≤ max δ (C * δ) := by
      rw [show z g - ι (z'' g) = (z g - ι (z' g)) + ι (w g) by simp only [z'', Pi.sub_apply, map_sub]; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (e1 g) (by rw [normIota]; exact hw2 g))
    exact (mul_le_mul h1 (hR _ _ _) (norm_nonneg _) hmax).trans (by simp)
  calc ‖d‖ * _ ≤ ‖d‖ * max δ (C * δ) := mul_le_mul_of_nonneg_left this nd
    _ ≤ B := by
      rcases le_total δ (C * δ) with h | h
      · rw [max_eq_right h]; exact dCδ
      · rw [max_eq_left h]; exact dδ
end NonPolarizableAndCovers.IdempotentCornerCommutation
end

noncomputable section
open scoped Matrix Classical
open Matrix
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.IdempotentCornerCommutation
variable {K : Type} [Field K] {n : ℕ}

theorem conj_list (θ P Q : Matrix (Fin n) (Fin n) K) (h1 : P * Q = 1) (v : Fin n → K)
    (hθ : θ = P * diagonal v * Q) (L : List K) :
    (L.map fun c => θ - c • (1 : Matrix (Fin n) (Fin n) K)).prod =
      P * diagonal (fun l => (L.map fun c => v l - c).prod) * Q := by
  induction L with
  | nil => simp [h1]
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, ih, hθ]
    have e : P * diagonal v * Q - c • (1 : Matrix (Fin n) (Fin n) K) = P * diagonal (fun l => v l - c) * Q := by
      rw [← h1, ← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      rw [show (diagonal fun _ => c : Matrix (Fin n) (Fin n) K) = c • (1 : Matrix (Fin n) (Fin n) K) by
        ext i j; by_cases h : i = j <;> simp [h, one_apply]]
      simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, show Q * P = 1 from mul_eq_one_comm.1 h1, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    simp

theorem diagZDiag (u : Fin n → K) (hu : ∀ l l', u l ≠ 0 → u l' ≠ 0 → l = l') (Z : Matrix (Fin n) (Fin n) K) :
    diagonal u * Z * diagonal u = (∑ l, u l * Z l l) • diagonal u := by
  ext a b
  simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  rcases eq_or_ne (u a) 0 with ha | ha
  · simp [ha]
  · by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, Finset.sum_eq_single a (fun l _ hl => by
        have : u l = 0 := by by_contra h; exact hl (hu l a h ha)
        simp [this]) (by simp)]
    · have hb : u b = 0 := by by_contra hb; exact hab (hu a b ha hb)
      simp [hb, hab]

theorem one_comm (P Q : Matrix (Fin n) (Fin n) K) (h1 : P * Q = 1) (u : Fin n → K)
    (hu : ∀ l l', u l ≠ 0 → u l' ≠ 0 → l = l') (X Y : Matrix (Fin n) (Fin n) K) :
    P * diagonal u * Q * X * (P * diagonal u * Q) * (P * diagonal u * Q * Y * (P * diagonal u * Q)) =
      P * diagonal u * Q * Y * (P * diagonal u * Q) * (P * diagonal u * Q * X * (P * diagonal u * Q)) := by
  have k : ∀ X : Matrix (Fin n) (Fin n) K, P * diagonal u * Q * X * (P * diagonal u * Q) =
      (∑ l, u l * (Q * X * P) l l) • (P * diagonal u * Q) := fun X => by
    rw [show P * diagonal u * Q * X * (P * diagonal u * Q) = P * (diagonal u * (Q * X * P) * diagonal u) * Q by
      simp only [Matrix.mul_assoc], diagZDiag u hu]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [k X, k Y, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (∑ l, _ * (Q * X * P) l l)]

theorem conj_diagonal_corner_comm (P Q : Matrix (Fin n) (Fin n) K) (h1 : P * Q = 1) (u : Fin n → K) (l1 l2 : Fin n)
    (h12 : l1 ≠ l2) (u1 : u l1 ≠ 0) (u2 : u l2 ≠ 0) : ¬ ∀ X Y : Matrix (Fin n) (Fin n) K,
      P * diagonal u * Q * X * (P * diagonal u * Q) * (P * diagonal u * Q * Y * (P * diagonal u * Q)) =
        P * diagonal u * Q * Y * (P * diagonal u * Q) * (P * diagonal u * Q * X * (P * diagonal u * Q)) := by
  intro H
  have hQP : Q * P = 1 := mul_eq_one_comm.1 h1
  have qp : ∀ Z : Matrix (Fin n) (Fin n) K, Q * (P * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have := congrArg (fun M => (Q * M * P) l1 l1) (H (P * Matrix.single l1 l2 1 * Q) (P * Matrix.single l2 l1 1 * Q))
  simp only [Matrix.mul_assoc, qp, hQP, Matrix.mul_one] at this
  simp [Matrix.mul_apply, diagonal, Matrix.single_apply, h12, h12.symm, u1, u2] at this

end NonPolarizableAndCovers.IdempotentCornerCommutation
end

noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.IdempotentCornerCommutation
variable {p : ℕ} [Fact p.Prime]

theorem senX {E : PadicCoeffField p} {d n : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) {H : Subgroup (Γ p)}
    (ho : IsOpen (H : Set (Γ p))) (X : Γ p → GL (Fin n) (OE E)) (τ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (hτ : ∀ g ∈ H, (τ g).val = rM e (X g).val) (η : PadicComplexIntegers₃ p) (h : ℕ)
    (Θ : Matrix (Fin (n * d)) (Fin (n * d)) (PadicComplexIntegers₃ p)) (M : GL (Fin (n * d)) ℂ_[p]) (lam : Fin (n * d) → ℕ)
    (s1 : ∀ g ∈ H, (τ g).val.map (zC (p := p)) * M.val.map (σC g) * diagonal (fun l => eC g ^ lam l) = M.val)
    (s2 : Θ.map (complexIntegersInclusion (p := p)) * M.val = M.val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - lam l))
    (φ : OE E →+* ℂ_[p]) (hφ : ∀ a, φ (algebraMap _ _ a) = zC a)
    (hfix : ∀ a : OE E, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, σC g (φ a) = φ a) :
    ∃ (U : Subgroup (Γ p)) (P : GL (Fin n) ℂ_[p]) (ν : Fin n → ℕ), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      (∀ l, ∃ k, ν l = lam k) ∧
      (∀ g ∈ U, (X g).val.map φ * P.val.map (σC g) * diagonal (fun l => eC g ^ ν l) = P.val) ∧
      (psi e φ n * Θ.map complexIntegersInclusion * (uM e n).map zC) * P.val = P.val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - ν l) := by
  have zσ : ∀ g {a b : Type} (Y : Matrix a b ℤ_[p]), (Y.map (zC (p := p))).map (σC g) = Y.map zC := fun g _ _ Y => by
    ext; exact galois_padicComplex_fix_padicInt g _
  have s1' : ∀ g ∈ H, (rM e (X g).val).map (zC (p := p)) * M.val.map (σC g) *
      diagonal (fun l => eC g ^ lam l) = M.val := fun g hg => by rw [← hτ g hg]; exact s1 g hg
  have c1 := psi_comm e φ zC hφ (Θ.map complexIntegersInclusion) fun a => comm ho _ M lam
    (fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - l)) _ _ s1' s2 (fun g => zσ g _) fun g _ => by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← restrictScalarsMatrix_mul₂, ← restrictScalarsMatrix_mul₂]; simp
  obtain ⟨s, m, hm⟩ := sub_basis (psi e φ n * M.val) (M⁻¹.val * (uM e n).map zC) (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M.val, Units.mul_inv, Matrix.one_mul, psi_u e φ zC hφ])
  have sub : ∀ (Y : Matrix (Fin n) (Fin n) ℂ_[p]) (Z Z' : Matrix (Fin n) (Fin (n * d)) ℂ_[p]) (f f' : _ → ℂ_[p]),
      Y * Z * diagonal f = Z' * diagonal f' → Y * Z.submatrix id s * diagonal (fun l => f (s l)) =
        Z'.submatrix id s * diagonal fun l => f' (s l) := fun Y Z Z' f f' h => by
    ext i j
    have := congrFun (congrFun h i) (s j)
    simp only [mul_diagonal] at this ⊢
    exact this
  obtain ⟨U, u1, u2⟩ := open_fin (P := fun (z : Fin n × Fin (n * d)) g =>
    σC g (φ (bb n e z.2 z.1)) = φ (bb n e z.2 z.1)) fun z => hfix _
  refine ⟨H ⊓ U, m, fun l => lam (s l), ho.inter u1, inf_le_left, fun l => ⟨s l, rfl⟩, fun g hg => ?_, ?_⟩
  · have e1 : (psi e φ n).map (σC g) = psi e φ n := by
      ext i j
      exact u2 g hg.2 (i, j)
    have := sub ((X g).val.map φ) ((psi e φ n * M.val).map (σC g)) (psi e φ n * M.val) (fun l => eC g ^ lam l)
      (fun _ => 1) (by
        rw [Matrix.map_mul, e1, ← Matrix.mul_assoc, ← psi_r e φ zC hφ, diagonal_one, Matrix.mul_one,
          Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (diagonal _), s1' g hg.1])
    rw [diagonal_one, Matrix.mul_one, ← hm] at this
    rw [hm, ← submatrix_map, ← hm]
    simpa using this
  · have := sub (psi e φ n * Θ.map complexIntegersInclusion * (uM e n).map zC) (psi e φ n * M.val) (psi e φ n * M.val) (fun _ => 1)
      (fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - lam l)) (by
        rw [diagonal_one, Matrix.mul_one, ← Matrix.mul_assoc, c1, Matrix.mul_assoc, s2, Matrix.mul_assoc])
    rw [diagonal_one, Matrix.mul_one, ← hm] at this
    exact this
end NonPolarizableAndCovers.IdempotentCornerCommutation
end
end
section
noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.SenOperatorLattice
variable {p : ℕ} [Fact p.Prime]

def ClassSenCondition (H : Subgroup (Γ p)) (C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop) (η : PadicComplexIntegers₃ p) (h : ℕ) : Prop :=
  ∀ (N : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]), C N ρ →
    ∃ (Θ : Matrix (Fin N) (Fin N) (PadicComplexIntegers₃ p)) (M : GL (Fin N) ℂ_[p]) (lam : Fin N → ℕ), (∀ l, lam l ≤ h) ∧
      (∀ g ∈ H, (ρ g).val.map (zC (p := p)) * M.val.map (σC g) * Matrix.diagonal (fun l => eC g ^ lam l) = M.val) ∧
      Θ.map (complexIntegersInclusion (p := p)) * M.val = M.val * Matrix.diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - lam l)

theorem sen_of {H : Subgroup (Γ p)} {C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop} (hC : NonPolarizableAndCovers.SenLatticeClass p H C) :
    ∃ (η : PadicComplexIntegers₃ p) (h : ℕ), η ≠ 0 ∧ ClassSenCondition H C η h := hC.sen

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)

theorem productBasis_repr {n : ℕ} (x : Fin n → A) (i : Fin n) (k : Fin d) :
    (bb n e).repr x (finProdFinEquiv (i, k)) = e.repr (x i) k := by
  first
    | exact congrArg (fun p : Fin n × Fin d => e.repr (x p.1) p.2)
        (finProdFinEquiv.symm_apply_apply (i, k))
    | (simp only [bb, Module.Basis.repr_reindex_apply, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply]; first | done | rfl | (simp; done) | (simp; rfl))
    | (simp [bb]; rfl)

theorem restrictScalarsMatrix_one₃ {n : ℕ} : rM e (1 : Matrix (Fin n) (Fin n) A) = 1 := by
  simp only [rM, Matrix.toLin'_one]; exact LinearMap.toMatrix_id _

theorem restrictScalarsMatrix_apply₄ {n : ℕ} (a : Matrix (Fin n) (Fin n) A) (i j : Fin n) (k l : Fin d) :
    rM e a (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = e.repr (a i j * e l) k := by
  rw [rM, LinearMap.toMatrix_apply, productBasis_repr, bb_finProdFinEquiv_eq_single]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem unitCoordMatrix_apply {n : ℕ} (i j : Fin n) (k : Fin d) :
    uM e n (finProdFinEquiv (i, k)) j = e.repr ((Pi.single j (1 : A) : Fin n → A) i) k := by
  rw [uM, LinearMap.toMatrix_apply, productBasis_repr]
  congr 2
  by_cases h : i = j <;> simp [h, Pi.single_apply]

section lat
variable {I : Type} [Fintype I] (n : I → ℕ) {Δ : Type} [Group Δ] (X : ∀ k, Δ →* GL (Fin (n k)) A)

abbrev Cols : Type := Σ k : I, Fin (n k)
abbrev Coords : Type := Σ c : Cols n, Fin (n c.1 * d)

def vecOf (g : Δ) (a : Fin d) : Coords (d := d) n → ℤ_[p] :=
  fun x => rM e (X x.1.1 g).val x.2 (finProdFinEquiv (x.1.2, a))
def oneVec : Coords (d := d) n → ℤ_[p] := fun x => uM e (n x.1.1) x.2 x.1.2
def leftMul (g : Δ) : Matrix (Coords (d := d) n) (Coords (d := d) n) ℤ_[p] := blockDiagonal' fun c => rM e (X c.1 g).val
def imageSpan : Submodule ℤ_[p] (Coords (d := d) n → ℤ_[p]) :=
  Submodule.span ℤ_[p] (Set.range fun q : Δ × Fin d => vecOf e n X q.1 q.2)

theorem leftMul_mul (g g' : Δ) : leftMul e n X (g * g') = leftMul e n X g * leftMul e n X g' := by
  simp only [leftMul, blockDiagonal'_mul, map_mul, Units.val_mul, restrictScalarsMatrix_mul₂]

theorem leftMul_one : leftMul e n X 1 = 1 := by
  simp only [leftMul, map_one, Units.val_one, restrictScalarsMatrix_one₃]
  exact blockDiagonal'_one

theorem vecOf_eq (x : Δ) (a : Fin d) (y : Coords (d := d) n) :
    vecOf e n X x a y = leftMul e n X x y ⟨y.1, finProdFinEquiv (y.1.2, a)⟩ := by
  obtain ⟨c, r⟩ := y
  simp [vecOf, leftMul, blockDiagonal'_apply_eq]

theorem leftMul_vecOf (g x : Δ) (a : Fin d) : leftMul e n X g *ᵥ vecOf e n X x a = vecOf e n X (g * x) a := by
  funext y
  rw [vecOf_eq, leftMul_mul, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [vecOf_eq]
  obtain ⟨c, r⟩ := y
  obtain ⟨c', r'⟩ := z
  by_cases hz : c = c'
  · subst hz; rfl
  · rw [leftMul, blockDiagonal'_apply_ne _ _ _ hz]; simp

theorem oneVec_eq : oneVec e n = ∑ a, e.repr 1 a • vecOf e n X 1 a := by
  funext y
  obtain ⟨⟨k, b⟩, r⟩ := y
  obtain ⟨⟨i, k'⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [oneVec, unitCoordMatrix_apply, Finset.sum_apply, Pi.smul_apply, vecOf, map_one, Units.val_one, restrictScalarsMatrix_one₃, smul_eq_mul]
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h : i = b
  · simp [h]
  · simp [h]

theorem oneVec_mem : oneVec e n ∈ imageSpan e n X := by
  rw [oneVec_eq e n X]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, a), rfl⟩)

theorem spanA_stable (g : Δ) {x : Coords (d := d) n → ℤ_[p]} (hx : x ∈ imageSpan e n X) : leftMul e n X g *ᵥ x ∈ imageSpan e n X := by
  have : imageSpan e n X ≤ (imageSpan e n X).comap (Matrix.toLin' (leftMul e n X g)) := Submodule.span_le.2 (by
    rintro _ ⟨⟨x, a⟩, rfl⟩
    change leftMul e n X g *ᵥ vecOf e n X x a ∈ imageSpan e n X
    rw [leftMul_vecOf]
    exact Submodule.subset_span ⟨(g * x, a), rfl⟩)
  exact this hx

end lat
end NonPolarizableAndCovers.SenOperatorLattice
end

noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.SenOperatorLattice
open NonPolarizableAndCovers.SenOperatorLattice
variable {p : ℕ} [Fact p.Prime]

section smithA
variable {ι : Type} [Fintype ι] [DecidableEq ι] (spanA : Submodule ℤ_[p] (ι → ℤ_[p]))

def smithA : Σ o : ℕ, Module.Basis.SmithNormalForm spanA ι o := Submodule.smithNormalForm (Pi.basisFun ℤ_[p] ι) spanA

theorem a_ne (i : Fin (smithA spanA).1) : (smithA spanA).2.a i ≠ 0 := by
  intro h
  have := (smithA spanA).2.snf i
  rw [h, zero_smul] at this
  exact (smithA spanA).2.bN.ne_zero i (Subtype.ext this)

def smithExponent (i : Fin (smithA spanA).1) : ℕ := ((smithA spanA).2.a i).valuation
def maxSmithExponent : ℕ := Finset.univ.sup (smithExponent spanA)

theorem smithExponent_le (i) : smithExponent spanA i ≤ maxSmithExponent spanA := Finset.le_sup (Finset.mem_univ i)

theorem a_eq (i) : (smithA spanA).2.a i = (PadicInt.unitCoeff (a_ne spanA i) : ℤ_[p]) * (p : ℤ_[p]) ^ smithExponent spanA i :=
  PadicInt.unitCoeff_spec _

def adaptedBasisExponent (M : ℕ) (x : ι) : ℕ := if h : ∃ i, (smithA spanA).2.f i = x then smithExponent spanA h.choose else M

theorem adaptedBasisExponent_f (M : ℕ) (i) : adaptedBasisExponent spanA M ((smithA spanA).2.f i) = smithExponent spanA i := by
  have h : ∃ j, (smithA spanA).2.f j = (smithA spanA).2.f i := ⟨i, rfl⟩
  rw [adaptedBasisExponent, dif_pos h, (smithA spanA).2.f.injective h.choose_spec]

def adaptB (M : ℕ) (x : ι) : ι → ℤ_[p] := (p : ℤ_[p]) ^ adaptedBasisExponent spanA M x • (smithA spanA).2.bM x

theorem adaptedBasis_linearIndependent (M : ℕ) : LinearIndependent ℤ_[p] (adaptB spanA M) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc x
  have := Fintype.linearIndependent_iff.1 (smithA spanA).2.bM.linearIndependent (fun y => c y * (p : ℤ_[p]) ^ adaptedBasisExponent spanA M y)
    (by rw [← hc]; simp [adaptB, mul_smul])
  exact (mul_eq_zero.1 (this x)).resolve_right (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

def thickenedLattice (M : ℕ) : Submodule ℤ_[p] (ι → ℤ_[p]) := Submodule.span ℤ_[p] (Set.range (adaptB spanA M))

theorem adaptB_mem (M : ℕ) (x : ι) : adaptB spanA M x ∈ thickenedLattice spanA M := Submodule.subset_span ⟨x, rfl⟩

theorem spanA_le_latM (M : ℕ) : spanA ≤ thickenedLattice spanA M := by
  intro x hx
  rw [← Subtype.coe_mk x hx, ← (smithA spanA).2.bN.sum_repr ⟨x, hx⟩]
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [(smithA spanA).2.snf i, a_eq, mul_smul, ← adaptedBasisExponent_f spanA M i]
  exact Submodule.smul_mem _ _ (adaptB_mem spanA M _)

theorem pow_smul_mem_thickenedLattice (M : ℕ) (hM : maxSmithExponent spanA ≤ M) (x : ι → ℤ_[p]) : (p : ℤ_[p]) ^ M • x ∈ thickenedLattice spanA M := by
  rw [← (smithA spanA).2.bM.sum_repr x, Finset.smul_sum]
  refine Submodule.sum_mem _ fun y _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ?_
  by_cases h : ∃ i, (smithA spanA).2.f i = y
  · obtain ⟨i, rfl⟩ := h
    have := smithExponent_le spanA i
    have e : (p : ℤ_[p]) ^ M • (smithA spanA).2.bM ((smithA spanA).2.f i) =
        (p : ℤ_[p]) ^ (M - smithExponent spanA i) • adaptB spanA M ((smithA spanA).2.f i) := by
      rw [adaptB, adaptedBasisExponent_f, smul_smul, ← pow_add]; congr 2; omega
    rw [e]
    exact Submodule.smul_mem _ _ (adaptB_mem spanA M _)
  · have : adaptB spanA M y = (p : ℤ_[p]) ^ M • (smithA spanA).2.bM y := by rw [adaptB, adaptedBasisExponent, dif_neg h]
    rw [← this]; exact adaptB_mem spanA M y

theorem adaptedBasis_mem (M : ℕ) (i) : adaptB spanA M ((smithA spanA).2.f i) ∈ spanA := by
  have key : ∀ (u : ℤ_[p]ˣ) (a : ℤ_[p]) (v : ι → ℤ_[p]), a = u * (p : ℤ_[p]) ^ smithExponent spanA i →
      u⁻¹ • (a • v) = (p : ℤ_[p]) ^ smithExponent spanA i • v := fun u a v h => by
    rw [h, mul_smul, ← Units.smul_def, smul_smul, inv_mul_cancel, one_smul]
  have e : adaptB spanA M ((smithA spanA).2.f i) = ((PadicInt.unitCoeff (a_ne spanA i))⁻¹ : ℤ_[p]ˣ) •
      ((smithA spanA).2.bN i : ι → ℤ_[p]) := by
    rw [(smithA spanA).2.snf i, key _ _ _ (a_eq spanA i), adaptB, adaptedBasisExponent_f]
  rw [e]; exact Submodule.smul_of_tower_mem _ _ (Submodule.coe_mem _)

theorem thickenedLattice_mulVec_mem (T : Matrix ι ι ℤ_[p]) (hT : ∀ x ∈ spanA, T *ᵥ x ∈ spanA) (M : ℕ) (hM : maxSmithExponent spanA ≤ M) :
    ∀ x ∈ thickenedLattice spanA M, T *ᵥ x ∈ thickenedLattice spanA M := by
  have : thickenedLattice spanA M ≤ (thickenedLattice spanA M).comap (Matrix.toLin' T) := Submodule.span_le.2 (by
    rintro _ ⟨y, rfl⟩
    change T *ᵥ adaptB spanA M y ∈ thickenedLattice spanA M
    by_cases h : ∃ i, (smithA spanA).2.f i = y
    · obtain ⟨i, rfl⟩ := h
      exact spanA_le_latM spanA M (hT _ (adaptedBasis_mem spanA M i))
    · rw [adaptB, adaptedBasisExponent, dif_neg h, Matrix.mulVec_smul]
      exact pow_smul_mem_thickenedLattice spanA M hM _)
  exact fun x hx => this hx

def latBasis (M : ℕ) : Module.Basis ι ℤ_[p] (thickenedLattice spanA M) := Module.Basis.span (adaptedBasis_linearIndependent spanA M)

theorem latBasis_apply (M : ℕ) (x : ι) : (latBasis spanA M x : ι → ℤ_[p]) = adaptB spanA M x := by
  unfold latBasis thickenedLattice
  rw [Module.Basis.span_apply]

def latMap (T : Matrix ι ι ℤ_[p]) (hT : ∀ x ∈ spanA, T *ᵥ x ∈ spanA) (M : ℕ) (hM : maxSmithExponent spanA ≤ M) :
    thickenedLattice spanA M →ₗ[ℤ_[p]] thickenedLattice spanA M where
  toFun x := ⟨T *ᵥ x, thickenedLattice_mulVec_mem spanA T hT M hM x x.2⟩
  map_add' x y := by ext1; simp [Matrix.mulVec_add]
  map_smul' c x := by ext1; simp [Matrix.mulVec_smul]

def latMat (T : Matrix ι ι ℤ_[p]) (hT : ∀ x ∈ spanA, T *ᵥ x ∈ spanA) (M : ℕ) (hM : maxSmithExponent spanA ≤ M) : Matrix ι ι ℤ_[p] :=
  LinearMap.toMatrix (latBasis spanA M) (latBasis spanA M) (latMap spanA T hT M hM)

theorem latMat_spec (T : Matrix ι ι ℤ_[p]) (hT : ∀ x ∈ spanA, T *ᵥ x ∈ spanA) (M : ℕ) (hM : maxSmithExponent spanA ≤ M) (x : ι) :
    T *ᵥ adaptB spanA M x = ∑ y, latMat spanA T hT M hM y x • adaptB spanA M y := by
  have e1 : T *ᵥ adaptB spanA M x = (latMap spanA T hT M hM (latBasis spanA M x) : ι → ℤ_[p]) := by
    simp [latMap, latBasis_apply]
  rw [e1]
  conv_lhs => rw [← (latBasis spanA M).sum_repr (latMap spanA T hT M hM (latBasis spanA M x))]
  simp only [Submodule.coe_sum, Submodule.coe_smul, latBasis_apply, latMat, LinearMap.toMatrix_apply]

theorem latMat_mul (T T' : Matrix ι ι ℤ_[p]) (hT : ∀ x ∈ spanA, T *ᵥ x ∈ spanA) (hT' : ∀ x ∈ spanA, T' *ᵥ x ∈ spanA)
    (hTT' : ∀ x ∈ spanA, (T * T') *ᵥ x ∈ spanA) (M : ℕ) (hM : maxSmithExponent spanA ≤ M) :
    latMat spanA (T * T') hTT' M hM = latMat spanA T hT M hM * latMat spanA T' hT' M hM := by
  rw [latMat, latMat, latMat, ← LinearMap.toMatrix_comp]
  congr 1
  ext x
  simp [latMap, Matrix.mulVec_mulVec]

theorem latMat_one (h1 : ∀ x ∈ spanA, (1 : Matrix ι ι ℤ_[p]) *ᵥ x ∈ spanA) (M : ℕ) (hM : maxSmithExponent spanA ≤ M) :
    latMat spanA 1 h1 M hM = 1 := by
  rw [latMat]
  have : latMap spanA 1 h1 M hM = LinearMap.id := by ext x; simp [latMap]
  rw [this, LinearMap.toMatrix_id]

end smithA
end NonPolarizableAndCovers.SenOperatorLattice
end
end
section
noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.ScalarRestrictionRep
open NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.SenOperatorLattice
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d : ℕ}
  (e : Module.Basis (Fin d) ℤ_[p] A)

def restrictScalarsMatrixHom (n : ℕ) : Matrix (Fin n) (Fin n) A →* Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p] where
  toFun := rM e
  map_one' := restrictScalarsMatrix_one₃ e
  map_mul' := restrictScalarsMatrix_mul₂ e

variable {I : Type} [Fintype I] (n : I → ℕ) {Δ : Type} [Group Δ] (X : ∀ k, Δ →* GL (Fin (n k)) A)
  (H : Subgroup (Γ p)) (i : H →* Δ)

def resRep (k : I) (g : Γ p) : GL (Fin (n k * d)) ℤ_[p] :=
  if hg : g ∈ H then Units.map (restrictScalarsMatrixHom e (n k)) (X k (i ⟨g, hg⟩)) else 1

theorem resRep_val (k : I) (g : Γ p) (hg : g ∈ H) : (resRep e n X H i k g).val = rM e (X k (i ⟨g, hg⟩)).val := by
  rw [resRep, dif_pos hg]; rfl

theorem resRep_hom (k : I) : BreuilKisin.Hom H (resRep e n X H i k) := fun a ha b hb => by
  ext1
  rw [Units.val_mul, resRep_val e n X H i k a ha, resRep_val e n X H i k b hb, resRep_val e n X H i k _ (H.mul_mem ha hb),
    ← restrictScalarsMatrix_mul₂, ← Units.val_mul, ← map_mul, ← map_mul]
  rfl

theorem block_mulVec (x : Δ) (w : Coords (d := d) n → ℤ_[p]) (c : Cols n) (r : Fin (n c.1 * d)) :
    (leftMul e n X x *ᵥ w) ⟨c, r⟩ = (rM e (X c.1 x).val *ᵥ fun r' => w ⟨c, r'⟩) r := by
  simp only [Matrix.mulVec, dotProduct, leftMul]
  rw [Fintype.sum_sigma, Finset.sum_eq_single c (fun c' _ hc => Finset.sum_eq_zero fun r' _ => by
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hc), zero_mul]) (by simp)]
  simp [blockDiagonal'_apply_eq]

theorem latMat_congr {ι : Type} [Fintype ι] [DecidableEq ι] (S : Submodule ℤ_[p] (ι → ℤ_[p])) {T T' : Matrix ι ι ℤ_[p]} (h : T = T')
    (hT : ∀ x ∈ S, T *ᵥ x ∈ S) (hT' : ∀ x ∈ S, T' *ᵥ x ∈ S) (M : ℕ) (hM : maxSmithExponent S ≤ M) :
    latMat S T hT M hM = latMat S T' hT' M hM := by subst h; rfl

theorem latMatH_one (M : ℕ) (hM : maxSmithExponent (imageSpan e n X) ≤ M) :
    latMat (imageSpan e n X) (leftMul e n X 1) (fun y hy => spanA_stable e n X 1 hy) M hM = 1 := by
  have h1' : ∀ x ∈ imageSpan e n X, (1 : Matrix (Coords (d := d) n) (Coords (d := d) n) ℤ_[p]) *ᵥ x ∈ imageSpan e n X :=
    fun y hy => by rw [Matrix.one_mulVec]; exact hy
  exact (latMat_congr (imageSpan e n X) (leftMul_one e n X) (fun y hy => spanA_stable e n X 1 hy) h1' M hM).trans
    (latMat_one (imageSpan e n X) h1' M hM)

theorem latMatH_mul (M : ℕ) (hM : maxSmithExponent (imageSpan e n X) ≤ M) (x y : Δ) :
    latMat (imageSpan e n X) (leftMul e n X (x * y)) (fun z hz => spanA_stable e n X (x * y) hz) M hM =
      latMat (imageSpan e n X) (leftMul e n X x) (fun z hz => spanA_stable e n X x hz) M hM *
        latMat (imageSpan e n X) (leftMul e n X y) (fun z hz => spanA_stable e n X y hz) M hM := by
  have h2 : ∀ z ∈ imageSpan e n X, (leftMul e n X x * leftMul e n X y) *ᵥ z ∈ imageSpan e n X := fun z hz => by
    rw [← Matrix.mulVec_mulVec]; exact spanA_stable e n X x (spanA_stable e n X y hz)
  exact (latMat_congr (imageSpan e n X) (leftMul_mul e n X x y) (fun z hz => spanA_stable e n X (x * y) hz) h2 M hM).trans
    (latMat_mul (imageSpan e n X) _ _ (fun z hz => spanA_stable e n X x hz) (fun z hz => spanA_stable e n X y hz) h2 M hM)

def latMatH (M : ℕ) (hM : maxSmithExponent (imageSpan e n X) ≤ M) : Δ →* Matrix (Coords (d := d) n) (Coords (d := d) n) ℤ_[p] where
  toFun x := latMat (imageSpan e n X) (leftMul e n X x) (fun y hy => spanA_stable e n X x hy) M hM
  map_one' := latMatH_one e n X M hM
  map_mul' x y := latMatH_mul e n X M hM x y

def totRank : ℕ := ∑ c : Cols n, n c.1 * d
def coordEquiv : Coords (d := d) n ≃ Fin (totRank (d := d) n) := Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp [totRank])

def latRep (M : ℕ) (hM : maxSmithExponent (imageSpan e n X) ≤ M) (g : Γ p) : GL (Fin (totRank (d := d) n)) ℤ_[p] :=
  if hg : g ∈ H then Units.map (Matrix.reindexAlgEquiv ℤ_[p] ℤ_[p] (coordEquiv n)).toMonoidHom
    ((latMatH e n X M hM).toHomUnits (i ⟨g, hg⟩)) else 1

theorem latRep_val (M : ℕ) (hM : maxSmithExponent (imageSpan e n X) ≤ M) (g : Γ p) (hg : g ∈ H) :
    (latRep e n X H i M hM g).val = Matrix.reindex (coordEquiv n) (coordEquiv n) (latMatH e n X M hM (i ⟨g, hg⟩)) := by
  rw [latRep, dif_pos hg]; rfl

theorem latRep_hom (M : ℕ) (hM : maxSmithExponent (imageSpan e n X) ≤ M) : BreuilKisin.Hom H (latRep e n X H i M hM) := fun a ha b hb => by
  ext1
  rw [Units.val_mul, latRep_val e n X H i M hM a ha, latRep_val e n X H i M hM b hb,
    latRep_val e n X H i M hM _ (H.mul_mem ha hb)]
  have e1 : i ⟨a * b, H.mul_mem ha hb⟩ = i ⟨a, ha⟩ * i ⟨b, hb⟩ := map_mul i ⟨a, ha⟩ ⟨b, hb⟩
  rw [e1, map_mul]
  simp only [← Matrix.coe_reindexAlgEquiv ℤ_[p] ℤ_[p], map_mul]

def colProj (M : ℕ) (c : Cols n) : Matrix (Fin (n c.1 * d)) (Fin (totRank (d := d) n)) ℤ_[p] :=
  fun r l => adaptB (imageSpan e n X) M ((coordEquiv n).symm l) ⟨c, r⟩

theorem colProj_int (M : ℕ) (hM : maxSmithExponent (imageSpan e n X) ≤ M) (c : Cols n) (g : Γ p) (hg : g ∈ H) :
    colProj e n X M c * (latRep e n X H i M hM g).val = (resRep e n X H i c.1 g).val * colProj e n X M c := by
  ext r l
  rw [latRep_val e n X H i M hM g hg, resRep_val e n X H i c.1 g hg, Matrix.mul_apply, Matrix.mul_apply]
  have h1 := congrFun (latMat_spec (imageSpan e n X) (leftMul e n X (i ⟨g, hg⟩)) (fun y hy => spanA_stable e n X _ hy) M hM
    ((coordEquiv n).symm l)) ⟨c, r⟩
  rw [block_mulVec] at h1
  simp only [Matrix.mulVec, dotProduct] at h1
  simp only [colProj, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [h1, Finset.sum_apply]
  rw [← (coordEquiv n).symm.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [latMatH, mul_comm]

theorem colProj_inj (M : ℕ) (x : Fin (totRank (d := d) n) → ℤ_[p]) (hx : ∀ c, colProj e n X M c *ᵥ x = 0) : x = 0 := by
  have li := (adaptedBasis_linearIndependent (imageSpan e n X) M).comp (coordEquiv n).symm (coordEquiv n).symm.injective
  have := Fintype.linearIndependent_iff.1 li x (by
    funext ⟨c, r⟩
    have := congrFun (hx c) r
    simpa [colProj, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using this)
  exact funext this

theorem latInC {C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop} (hC : NonPolarizableAndCovers.SenLatticeClass p H C)
    (hX : ∀ k (τ : Γ p → GL (Fin (n k * d)) ℤ_[p]), (∀ g (hg : g ∈ H), (τ g).val = rM e (X k (i ⟨g, hg⟩)).val) →
      C _ τ) (M : ℕ) (hM : maxSmithExponent (imageSpan e n X) ≤ M) : C (totRank (d := d) n) (latRep e n X H i M hM) :=
  hC.sub (Cols n) (fun c => n c.1 * d) (fun c => resRep e n X H i c.1) (totRank (d := d) n) (latRep e n X H i M hM)
    (colProj e n X M) (fun c => ⟨resRep_hom e n X H i c.1, hX c.1 _ fun g hg => resRep_val e n X H i c.1 g hg⟩)
    (latRep_hom e n X H i M hM) rfl (fun c g hg => colProj_int e n X H i M hM c g hg) (colProj_inj e n X M)

end NonPolarizableAndCovers.ScalarRestrictionRep
end

noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.ScalarRestrictionRep
open NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.ScalarRestrictionRep
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d : ℕ}
  (e : Module.Basis (Fin d) ℤ_[p] A)
variable {I : Type} [Fintype I] (n : I → ℕ) {Δ : Type} [Group Δ] (X : ∀ k, Δ →* GL (Fin (n k)) A)
  (H : Subgroup (Γ p)) (i : H →* Δ)

theorem v1_spec (M : ℕ) (c : Cols n) (r : Fin (n c.1 * d)) :
    (colProj e n X M c *ᵥ fun l => (latBasis (imageSpan e n X) M).repr ⟨oneVec e n, spanA_le_latM _ M (oneVec_mem e n X)⟩ ((coordEquiv n).symm l)) r =
      oneVec e n ⟨c, r⟩ := by
  have := congrArg (fun v : thickenedLattice (imageSpan e n X) M => (v : Coords (d := d) n → ℤ_[p]) ⟨c, r⟩)
    ((latBasis (imageSpan e n X) M).sum_repr ⟨oneVec e n, spanA_le_latM _ M (oneVec_mem e n X)⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, latBasis_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at this
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, colProj]
  rw [← (coordEquiv n).symm.sum_comp]
  simp [mul_comm]

def senVec (Θ : ∀ k, Matrix (Fin (n k * d)) (Fin (n k * d)) (PadicComplexIntegers₃ p)) : Coords (d := d) n → ℂ_[p] :=
  fun x => ((Θ x.1.1).map complexIntegersInclusion *ᵥ fun r' => zC (uM e (n x.1.1) r' x.1.2)) x.2

theorem perM {C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop} (ho : IsOpen (H : Set (Γ p))) (hC : NonPolarizableAndCovers.SenLatticeClass p H C)
    (hX : ∀ k (τ : Γ p → GL (Fin (n k * d)) ℤ_[p]), (∀ g (hg : g ∈ H), (τ g).val = rM e (X k (i ⟨g, hg⟩)).val) →
      C _ τ) (η : PadicComplexIntegers₃ p) (h : ℕ) (hs : ClassSenCondition H C η h)
    (Θk : ∀ k, Matrix (Fin (n k * d)) (Fin (n k * d)) (PadicComplexIntegers₃ p)) (Mk : ∀ k, GL (Fin (n k * d)) ℂ_[p])
    (lamk : ∀ k, Fin (n k * d) → ℕ)
    (sk1 : ∀ k, ∀ g ∈ H, (resRep e n X H i k g).val.map (zC (p := p)) * (Mk k).val.map (σC g) *
      diagonal (fun l => eC g ^ lamk k l) = (Mk k).val)
    (sk2 : ∀ k, (Θk k).map (complexIntegersInclusion (p := p)) * (Mk k).val = (Mk k).val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - lamk k l))
    (M : ℕ) (hM : maxSmithExponent (imageSpan e n X) ≤ M) :
    ∃ wO : Coords (d := d) n → PadicComplexIntegers₃ p, ∀ x, senVec e n Θk x = ∑ y, complexIntegersInclusion (wO y) * zC (adaptB (imageSpan e n X) M y x) := by
  obtain ⟨ΘM, MM, lamM, -, s1, s2⟩ := hs _ _ (latInC e n X H i hC hX M hM)
  have cm : ∀ c : Cols n, (Θk c.1).map complexIntegersInclusion * (colProj e n X M c).map zC = (colProj e n X M c).map zC * ΘM.map complexIntegersInclusion := fun c =>
    NonPolarizableAndCovers.IdempotentCornerCommutation.comm2 ho (fun g => (latRep e n X H i M hM g).val.map zC) (fun g => (resRep e n X H i c.1 g).val.map zC)
      MM (Mk c.1) (fun l => (lamM l : ℤ)) (fun l => (lamk c.1 l : ℤ)) (fun z => complexIntegersInclusion η * ((h : ℂ_[p]) - z))
      (ΘM.map complexIntegersInclusion) ((Θk c.1).map complexIntegersInclusion) ((colProj e n X M c).map zC)
      (fun g hg => by simpa only [zpow_natCast] using s1 g hg)
      (fun g hg => by simpa only [zpow_natCast] using sk1 c.1 g hg)
      (by simpa only [Int.cast_natCast] using s2) (by simpa only [Int.cast_natCast] using sk2 c.1)
      (fun g _ => by ext; exact galois_padicComplex_fix_padicInt g _)
      (fun g hg => by rw [← Matrix.map_mul, ← Matrix.map_mul, colProj_int e n X H i M hM c g hg])
  set v1 : Fin (totRank (d := d) n) → ℤ_[p] :=
    fun l => (latBasis (imageSpan e n X) M).repr ⟨oneVec e n, spanA_le_latM _ M (oneVec_mem e n X)⟩ ((coordEquiv n).symm l)
  refine ⟨fun y => (ΘM *ᵥ fun l => algebraMap ℤ_[p] (PadicComplexIntegers₃ p) (v1 l)) (coordEquiv n y), fun x => ?_⟩
  obtain ⟨c, r⟩ := x
  have e1 : (fun r' => zC (uM e (n c.1) r' c.2)) = (colProj e n X M c).map zC *ᵥ (fun l => zC (v1 l)) := by
    funext r'
    show zC (oneVec e n ⟨c, r'⟩) = _
    rw [← v1_spec e n X M c r']
    exact RingHom.map_mulVec zC _ _ r'
  have e2 : ΘM.map complexIntegersInclusion *ᵥ (fun l => zC (v1 l)) = fun l => complexIntegersInclusion ((ΘM *ᵥ fun l => algebraMap ℤ_[p] (PadicComplexIntegers₃ p) (v1 l)) l) := by
    funext l
    rw [RingHom.map_mulVec]
    congr 1
    funext l'
    exact (coe_algebraMap_padicComplexIntegers _).symm
  simp only [senVec]
  rw [e1, Matrix.mulVec_mulVec, cm, ← Matrix.mulVec_mulVec, e2]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, colProj]
  rw [← (coordEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [mul_comm]

end NonPolarizableAndCovers.ScalarRestrictionRep
end

noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.ScalarRestrictionRep
open NonPolarizableAndCovers.SenOperatorLattice
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (spanA : Submodule ℤ_[p] (ι → ℤ_[p]))

theorem eq_of_sum_smithBasis_eq (a b : ι → ℂ_[p])
    (h : ∀ x, ∑ y, a y * zC ((smithA spanA).2.bM y x) = ∑ y, b y * zC ((smithA spanA).2.bM y x)) : a = b := by
  set P := (Pi.basisFun ℤ_[p] ι).toMatrix (smithA spanA).2.bM
  set Q := (smithA spanA).2.bM.toMatrix (Pi.basisFun ℤ_[p] ι)
  have hPQ : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hP : ∀ x y, P x y = (smithA spanA).2.bM y x := fun x y => by
    simp [P, Module.Basis.toMatrix_apply]
  have e1 : P.map zC *ᵥ a = P.map zC *ᵥ b := by
    funext x
    simpa [Matrix.mulVec, dotProduct, hP, mul_comm] using h x
  have e2 : Q.map (zC (p := p)) * P.map zC = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have := congrArg (Q.map (zC (p := p)) *ᵥ ·) e1
  simpa only [Matrix.mulVec_mulVec, e2, Matrix.one_mulVec] using this

theorem small_zero (t : ℂ_[p]) (K : ℕ) (h : ∀ M, K ≤ M → ‖t‖ ≤ ‖(p : ℂ_[p])‖ ^ M) : t = 0 := by
  by_contra h0
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := by
    have e : (((p : ℚ_[p]) : ℂ_[p])) = (p : ℂ_[p]) := by simp
    rw [← e, PadicComplex.norm_extends']
    exact Padic.norm_p_lt_one
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) hp1
  have := h (K + m) (by omega)
  have h2 : ‖(p : ℂ_[p])‖ ^ (K + m) ≤ ‖(p : ℂ_[p])‖ ^ m :=
    pow_le_pow_of_le_one (norm_nonneg _) hp1.le (by omega)
  linarith

theorem norm_integerCp_le_one (w : PadicComplexIntegers₃ p) : ‖complexIntegersInclusion w‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 w.2

theorem inter (θ : ι → ℂ_[p])
    (hθ : ∀ M, maxSmithExponent spanA ≤ M → ∃ wO : ι → PadicComplexIntegers₃ p, ∀ x, θ x = ∑ y, complexIntegersInclusion (wO y) * zC (adaptB spanA M y x)) :
    ∃ z : Fin (smithA spanA).1 → PadicComplexIntegers₃ p, ∀ x, θ x = ∑ j, complexIntegersInclusion (z j) * zC (((smithA spanA).2.bN j : ι → ℤ_[p]) x) := by
  set K := maxSmithExponent spanA
  set f := (smithA spanA).2.f
  obtain ⟨wK, hK⟩ := hθ K le_rfl
  have wexp : ∀ M y x, zC (p := p) (adaptB spanA M y x) = zC ((p : ℤ_[p]) ^ adaptedBasisExponent spanA M y) * zC ((smithA spanA).2.bM y x) :=
    fun M y x => by simp [adaptB, map_mul]
  have coef : ∀ M, K ≤ M → ∃ wO : ι → PadicComplexIntegers₃ p, ∀ y, complexIntegersInclusion (wO y) * zC ((p : ℤ_[p]) ^ adaptedBasisExponent spanA M y) =
      complexIntegersInclusion (wK y) * zC ((p : ℤ_[p]) ^ adaptedBasisExponent spanA K y) := fun M hM => by
    obtain ⟨wO, hw⟩ := hθ M hM
    refine ⟨wO, fun y => congrFun (eq_of_sum_smithBasis_eq spanA (fun y => complexIntegersInclusion (wO y) * zC ((p : ℤ_[p]) ^ SenOperatorLattice.adaptedBasisExponent spanA M y))
      (fun y => complexIntegersInclusion (wK y) * zC ((p : ℤ_[p]) ^ SenOperatorLattice.adaptedBasisExponent spanA K y)) fun x => ?_) y⟩
    have h1 := hw x
    have h2 := hK x
    simp only [wexp, ← mul_assoc] at h1 h2
    rw [← h1, ← h2]
  have pn : ∀ M : ℕ, ‖zC (p := p) ((p : ℤ_[p]) ^ M)‖ = ‖(p : ℂ_[p])‖ ^ M := fun M => by
    rw [map_pow, map_natCast, norm_pow]
  have off : ∀ y, (¬ ∃ j, f j = y) → complexIntegersInclusion (wK y) * zC ((p : ℤ_[p]) ^ adaptedBasisExponent spanA K y) = 0 := fun y hy =>
    small_zero _ K fun M hM => by
      obtain ⟨wO, hw⟩ := coef M hM
      rw [← hw y, norm_mul, pn, SenOperatorLattice.adaptedBasisExponent, dif_neg hy]
      exact (mul_le_of_le_one_left (by positivity) (norm_integerCp_le_one _))
  refine ⟨fun j => wK (f j) * algebraMap ℤ_[p] (PadicComplexIntegers₃ p) ((PadicInt.unitCoeff (a_ne spanA j))⁻¹ : ℤ_[p]ˣ), fun x => ?_⟩
  rw [hK x]
  simp only [wexp, ← mul_assoc]
  symm
  refine Fintype.sum_of_injective f f.injective _ _ (fun y hy => by
    rw [off y (fun ⟨j, hj⟩ => hy ⟨j, hj⟩), zero_mul]) fun j => ?_
  obtain ⟨u, hu0⟩ : ∃ u : ℤ_[p]ˣ, PadicInt.unitCoeff (a_ne spanA j) = u := ⟨_, rfl⟩
  have ha := a_eq spanA j
  rw [hu0] at ha ⊢
  rw [(smithA spanA).2.snf j, Pi.smul_apply, smul_eq_mul, ha, adaptedBasisExponent_f, map_mul,
    show complexIntegersInclusion (algebraMap ℤ_[p] (PadicComplexIntegers₃ p) ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) = zC ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) from coe_algebraMap_padicComplexIntegers _]
  have hu : zC (p := p) ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * zC (u : ℤ_[p]) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  simp only [map_mul]
  linear_combination (complexIntegersInclusion (wK (f j)) * zC ((p : ℤ_[p]) ^ smithExponent spanA j) * zC ((smithA spanA).2.bM (f j) x)) * hu

end NonPolarizableAndCovers.ScalarRestrictionRep
end
end
section
noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.CornerCommutatorSpan
open NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.ScalarRestrictionRep NonPolarizableAndCovers.ScalarRestrictionRep NonPolarizableAndCovers.ScalarRestrictionRep
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d : ℕ}
  (e : Module.Basis (Fin d) ℤ_[p] A)

theorem psi_col (φ : A →+* ℂ_[p]) (hφ : ∀ a, φ (algebraMap _ _ a) = zC a) {n : ℕ} (Y : Matrix (Fin n) (Fin n) A)
    (i b : Fin n) (a : Fin d) :
    (psi e φ n * (rM e Y).map zC) i (finProdFinEquiv (b, a)) = Y.map φ i b * φ (e a) := by
  rw [psi_r e φ zC hφ, Matrix.mul_apply, Finset.sum_eq_single b (fun l _ hl => by
    simp [psi, bb_finProdFinEquiv_eq_single, Pi.single_apply, hl]) (by simp)]
  simp [psi, bb_finProdFinEquiv_eq_single]

variable {I : Type} [Fintype I] (n : I → ℕ) {Δ : Type} [Group Δ] (X : ∀ k, Δ →* GL (Fin (n k)) A)
  (H : Subgroup (Γ p)) (i : H →* Δ)

theorem core {C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop} (ho : IsOpen (H : Set (Γ p))) (hC : NonPolarizableAndCovers.SenLatticeClass p H C)
    (hX : ∀ k (τ : Γ p → GL (Fin (n k * d)) ℤ_[p]), (∀ g (hg : g ∈ H), (τ g).val = rM e (X k (i ⟨g, hg⟩)).val) →
      C _ τ) (η : PadicComplexIntegers₃ p) (h : ℕ) (hs : ClassSenCondition H C η h) (embO : A →+* PadicComplexIntegers₃ p)
    (hφ : ∀ a, complexIntegersInclusion (embO (algebraMap ℤ_[p] A a)) = zC a)
    (Θk : ∀ k, Matrix (Fin (n k * d)) (Fin (n k * d)) (PadicComplexIntegers₃ p)) (Mk : ∀ k, GL (Fin (n k * d)) ℂ_[p])
    (lamk : ∀ k, Fin (n k * d) → ℕ)
    (sk1 : ∀ k, ∀ g ∈ H, (resRep e n X H i k g).val.map (zC (p := p)) * (Mk k).val.map (σC g) *
      diagonal (fun l => eC g ^ lamk k l) = (Mk k).val)
    (sk2 : ∀ k, (Θk k).map (complexIntegersInclusion (p := p)) * (Mk k).val = (Mk k).val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - lamk k l)) :
    ∃ c : Δ →₀ PadicComplexIntegers₃ p, ∀ k, (c.sum fun g a => complexIntegersInclusion a • (X k g).val.map (complexIntegersInclusion.comp embO)) =
      psi e (complexIntegersInclusion.comp embO) (n k) * (Θk k).map complexIntegersInclusion * (uM e (n k)).map zC := by
  obtain ⟨z, hz⟩ := inter (imageSpan e n X) (senVec e n Θk)
    (fun M hM => perM e n X H i ho hC hX η h hs Θk Mk lamk sk1 sk2 M hM)
  have hβ : ∀ j, ∃ β : (Δ × Fin d) →₀ ℤ_[p], (β.sum fun q b => b • vecOf e n X q.1 q.2) =
      ((smithA (imageSpan e n X)).2.bN j : Coords (d := d) n → ℤ_[p]) := fun j =>
    Finsupp.mem_span_range_iff_exists_finsupp.1 ((smithA (imageSpan e n X)).2.bN j).2
  choose β hβ using hβ
  set φ : A →+* ℂ_[p] := complexIntegersInclusion.comp embO with hφd
  have hφ' : ∀ a, φ (algebraMap _ _ a) = zC a := hφ
  let c : Δ →₀ PadicComplexIntegers₃ p := ∑ j, ∑ q ∈ (β j).support,
    Finsupp.single q.1 (z j * algebraMap ℤ_[p] (PadicComplexIntegers₃ p) (β j q) * embO (e q.2))
  refine ⟨c, fun k => ?_⟩
  have L1 : (c.sum fun g a => complexIntegersInclusion a • (X k g).val.map φ) = ∑ j, ∑ q ∈ (β j).support,
      (complexIntegersInclusion (z j) * zC (β j q) * φ (e q.2)) • (X k q.1).val.map φ := by
    simp only [c]
    rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; simp [add_smul])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; simp [add_smul])]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
    simp only [map_mul, φ, RingHom.comp_apply]
    rw [show complexIntegersInclusion (algebraMap ℤ_[p] (PadicComplexIntegers₃ p) (β j q)) = zC (β j q) from coe_algebraMap_padicComplexIntegers _]
  rw [L1]
  ext i' b
  have R1 : (psi e φ (n k) * (Θk k).map complexIntegersInclusion * (uM e (n k)).map zC) i' b =
      ∑ r, psi e φ (n k) i' r * senVec e n Θk ⟨⟨k, b⟩, r⟩ := by
    simp only [senVec, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have R2 : ∀ x, senVec e n Θk x = ∑ j, ∑ q ∈ (β j).support, complexIntegersInclusion (z j) * zC (β j q) * zC (vecOf e n X q.1 q.2 x) :=
    fun x => by
      rw [hz x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hβ j]
      simp [Finsupp.sum, Finset.sum_apply, Finset.mul_sum, mul_assoc]
  have R3 : ∀ g a, ∑ r, psi e φ (n k) i' r * zC (vecOf e n X g a ⟨⟨k, b⟩, r⟩) = (X k g).val.map φ i' b * φ (e a) :=
    fun g a => by
      rw [← psi_col e φ hφ']
      simp [Matrix.mul_apply, vecOf]
  rw [R1]
  simp only [R2, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_assoc, mul_comm (φ _), ← R3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

end NonPolarizableAndCovers.CornerCommutatorSpan
end

noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.CornerCommutatorSpan
open NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.ScalarRestrictionRep NonPolarizableAndCovers.CornerCommutatorSpan
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E))
variable {I : Type} [Fintype I] (n : I → ℕ) {Δ : Type} [Group Δ] (X : ∀ k, Δ →* GL (Fin (n k)) (OE E))
  (H : Subgroup (Γ p)) (i : H →* Δ)

theorem theta {C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop} (ho : IsOpen (H : Set (Γ p))) (hC : NonPolarizableAndCovers.SenLatticeClass p H C)
    (hX : ∀ k (τ : Γ p → GL (Fin (n k * d)) ℤ_[p]), (∀ g (hg : g ∈ H), (τ g).val = rM e (X k (i ⟨g, hg⟩)).val) →
      C _ τ) (η : PadicComplexIntegers₃ p) (h : ℕ) (hs : ClassSenCondition H C η h) (embO : OE E →+* PadicComplexIntegers₃ p)
    (hφ : ∀ a, complexIntegersInclusion (embO (algebraMap ℤ_[p] (OE E) a)) = zC a)
    (hfix : ∀ a : OE E, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, σC g (complexIntegersInclusion (embO a)) = complexIntegersInclusion (embO a)) :
    ∃ c : Δ →₀ PadicComplexIntegers₃ p, ∀ k, ∃ (U : Subgroup (Γ p)) (P : GL (Fin (n k)) ℂ_[p]) (ν : Fin (n k) → ℕ),
      IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧ (∀ l, ν l ≤ h) ∧
      (∀ g (hg : g ∈ H), g ∈ U → (X k (i ⟨g, hg⟩)).val.map (complexIntegersInclusion.comp embO) * P.val.map (σC g) *
        diagonal (fun l => eC g ^ ν l) = P.val) ∧
      (c.sum fun g a => complexIntegersInclusion a • (X k g).val.map (complexIntegersInclusion.comp embO)) * P.val =
        P.val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - ν l) := by
  have hk : ∀ k, C _ (resRep e n X H i k) := fun k => hX k _ fun g hg => resRep_val e n X H i k g hg
  choose Θk Mk lamk lle sk1 sk2 using fun k => hs _ _ (hk k)
  obtain ⟨c, hc⟩ := core e n X H i ho hC hX η h hs embO hφ Θk Mk lamk sk1 sk2
  refine ⟨c, fun k => ?_⟩
  obtain ⟨U, P, ν, hU, hUH, hν, h1, h2⟩ := NonPolarizableAndCovers.IdempotentCornerCommutation.senX e ho
    (fun g => if hg : g ∈ H then X k (i ⟨g, hg⟩) else 1) (resRep e n X H i k)
    (fun g hg => by rw [resRep_val e n X H i k g hg, dif_pos hg]) η h (Θk k) (Mk k) (lamk k) (sk1 k) (sk2 k)
    (complexIntegersInclusion.comp embO) hφ hfix
  refine ⟨U, P, ν, hU, hUH, fun l => ?_, fun g hg hgU => ?_, by rw [hc k]; exact h2⟩
  · obtain ⟨k', hk'⟩ := hν l
    rw [hk']; exact lle k k'
  · have := h1 g hgU
    rwa [dif_pos hg] at this

end NonPolarizableAndCovers.CornerCommutatorSpan
end

noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.CornerCommutatorSpan
variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ] {n : ℕ}

def actAlg (Y : Δ →* Matrix (Fin n) (Fin n) ℂ_[p]) : MonoidAlgebra (PadicComplexIntegers₃ p) Δ →ₐ[PadicComplexIntegers₃ p] Matrix (Fin n) (Fin n) ℂ_[p] :=
  MonoidAlgebra.lift (PadicComplexIntegers₃ p) (Matrix (Fin n) (Fin n) ℂ_[p]) Δ Y

theorem actAlg_apply (Y : Δ →* Matrix (Fin n) (Fin n) ℂ_[p]) (c : MonoidAlgebra (PadicComplexIntegers₃ p) Δ) :
    actAlg Y c = c.coeff.sum fun g a => complexIntegersInclusion a • Y g := by
  rw [actAlg, MonoidAlgebra.lift_apply]
  rfl

theorem alg_mat (s : PadicComplexIntegers₃ p) : algebraMap (PadicComplexIntegers₃ p) (Matrix (Fin n) (Fin n) ℂ_[p]) s = complexIntegersInclusion s • (1 : Matrix (Fin n) (Fin n) ℂ_[p]) := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

theorem actAlg_of (Y : Δ →* Matrix (Fin n) (Fin n) ℂ_[p]) (g : Δ) : actAlg Y (MonoidAlgebra.of (PadicComplexIntegers₃ p) Δ g) = Y g := by
  rw [actAlg, MonoidAlgebra.lift_of]

def lagrangeProd (θ : MonoidAlgebra (PadicComplexIntegers₃ p) Δ) (L : List (PadicComplexIntegers₃ p)) : MonoidAlgebra (PadicComplexIntegers₃ p) Δ :=
  (L.map fun s => θ - algebraMap (PadicComplexIntegers₃ p) (MonoidAlgebra (PadicComplexIntegers₃ p) Δ) s).prod

theorem actAlg_lagrangeProd (Y : Δ →* Matrix (Fin n) (Fin n) ℂ_[p]) (θ : MonoidAlgebra (PadicComplexIntegers₃ p) Δ) (L : List (PadicComplexIntegers₃ p)) :
    actAlg Y (lagrangeProd θ L) = ((L.map complexIntegersInclusion).map fun c => actAlg Y θ - c • (1 : Matrix (Fin n) (Fin n) ℂ_[p])).prod := by
  rw [lagrangeProd, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, map_sub, AlgHom.commutes, alg_mat]

def cornerComm {R : Type} [Ring R] (E x y : R) : R := E * x * E * (E * y * E) - E * y * E * (E * x * E)

theorem actAlg_corner (Y : Δ →* Matrix (Fin n) (Fin n) ℂ_[p]) (E x y : MonoidAlgebra (PadicComplexIntegers₃ p) Δ) :
    actAlg Y (cornerComm E x y) = cornerComm (actAlg Y E) (actAlg Y x) (actAlg Y y) := by
  simp [cornerComm, map_mul, map_sub]

theorem conj_e (Y : Δ →* Matrix (Fin n) (Fin n) ℂ_[p]) (θ : MonoidAlgebra (PadicComplexIntegers₃ p) Δ) (L : List (PadicComplexIntegers₃ p))
    (P : GL (Fin n) ℂ_[p]) (v : Fin n → ℂ_[p]) (hθ : actAlg Y θ * P.val = P.val * diagonal v) :
    actAlg Y (lagrangeProd θ L) = P.val * diagonal (fun l => ((L.map complexIntegersInclusion).map fun c => v l - c).prod) * P⁻¹.val := by
  rw [actAlg_lagrangeProd]
  refine NonPolarizableAndCovers.IdempotentCornerCommutation.conj_list _ _ _ (by simp) v ?_ _
  have := congrArg (· * P⁻¹.val) hθ
  simpa [Matrix.mul_assoc] using this

theorem blockComm (Y : Δ →* Matrix (Fin n) (Fin n) ℂ_[p]) (θ : MonoidAlgebra (PadicComplexIntegers₃ p) Δ) (L : List (PadicComplexIntegers₃ p))
    (P : GL (Fin n) ℂ_[p]) (v : Fin n → ℂ_[p]) (hθ : actAlg Y θ * P.val = P.val * diagonal v)
    (hu : ∀ l l', ((L.map complexIntegersInclusion).map fun c => v l - c).prod ≠ 0 → ((L.map complexIntegersInclusion).map fun c => v l' - c).prod ≠ 0 → l = l')
    (x y : MonoidAlgebra (PadicComplexIntegers₃ p) Δ) : actAlg Y (cornerComm (lagrangeProd θ L) x y) = 0 := by
  rw [actAlg_corner, conj_e Y θ L P v hθ, cornerComm, NonPolarizableAndCovers.IdempotentCornerCommutation.one_comm _ _ (by simp) _ hu, sub_self]

theorem u_ne (η : PadicComplexIntegers₃ p) (hη : η ≠ 0) (h t m : ℕ) (hm : m ≤ h) :
    ((((List.range (h + 1)).erase t).map (fun s : ℕ => η * ((h : PadicComplexIntegers₃ p) - s))).map complexIntegersInclusion |>.map
      fun c => complexIntegersInclusion η * ((h : ℂ_[p]) - m) - c).prod ≠ 0 ↔ m = t := by
  have hη' : complexIntegersInclusion η ≠ 0 := fun h0 => hη (Subtype.ext h0)
  have e : ((((List.range (h + 1)).erase t).map (fun s : ℕ => η * ((h : PadicComplexIntegers₃ p) - s))).map complexIntegersInclusion |>.map
      fun c => complexIntegersInclusion η * ((h : ℂ_[p]) - m) - c) =
      ((List.range (h + 1)).erase t).map (fun s : ℕ => complexIntegersInclusion η * ((s : ℂ_[p]) - m)) := by
    simp only [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, map_mul, map_sub, map_natCast]
    ring
  rw [e, Ne, List.prod_eq_zero_iff, List.mem_map]
  constructor
  · intro H
    by_contra hmt
    exact H ⟨m, (List.mem_erase_of_ne hmt).2 (List.mem_range.2 (by omega)), by ring⟩
  · rintro rfl ⟨s, hs, h0⟩
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hη' h1
    · have : s = m := by exact_mod_cast sub_eq_zero.1 h1
      subst this
      exact List.nodup_range.not_mem_erase hs

end NonPolarizableAndCovers.CornerCommutatorSpan
end

noncomputable section
open scoped Matrix Classical
open PadicHodge Matrix
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.CornerCommutatorSpan
open NonPolarizableAndCovers.CornerCommutatorSpan
variable {p : ℕ} [Fact p.Prime] {Δ : Type} {N : ℕ}

def cornerBil (E : Matrix (Fin N) (Fin N) ℂ_[p]) :
    Matrix (Fin N) (Fin N) ℂ_[p] →ₗ[ℂ_[p]] Matrix (Fin N) (Fin N) ℂ_[p] →ₗ[ℂ_[p]] Matrix (Fin N) (Fin N) ℂ_[p] :=
  LinearMap.mk₂ ℂ_[p] (cornerComm E) (fun x x' y => by simp only [cornerComm]; noncomm_ring)
    (fun c x y => by simp only [cornerComm, Matrix.mul_smul, Matrix.smul_mul, smul_sub])
    (fun x y y' => by simp only [cornerComm]; noncomm_ring)
    (fun c x y => by simp only [cornerComm, Matrix.mul_smul, Matrix.smul_mul, smul_sub])

theorem span_top (R : Δ → Matrix (Fin N) (Fin N) (Qp p))
    (hR : Submodule.span (Qp p) (Set.range R) = ⊤) (φ : Qp p →+* ℂ_[p]) :
    Submodule.span ℂ_[p] (Set.range fun g => (R g).map φ) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hR ▸ Submodule.mem_top :
    (Matrix.single a b (1 : Qp p)) ∈ Submodule.span (Qp p) (Set.range R))
  have e : Matrix.single a b (X a b) = X a b • (Matrix.single a b (1 : Qp p)).map φ := by
    ext i j; simp [Matrix.single_apply]
  rw [e]
  refine Submodule.smul_mem _ _ ?_
  rw [← hc, Finsupp.sum, ← RingHom.mapMatrix_apply, map_sum]
  refine Submodule.sum_mem _ fun g _ => ?_
  have : φ.mapMatrix (c g • R g) = φ (c g) • (R g).map φ := by ext; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

theorem cornerComm_eq_zero_of_span (R : Δ → Matrix (Fin N) (Fin N) (Qp p))
    (hR : Submodule.span (Qp p) (Set.range R) = ⊤) (φ : Qp p →+* ℂ_[p]) (E : Matrix (Fin N) (Fin N) ℂ_[p])
    (h : ∀ g1 g2, cornerComm E ((R g1).map φ) ((R g2).map φ) = 0) (X Y : Matrix (Fin N) (Fin N) ℂ_[p]) : cornerComm E X Y = 0 := by
  have hs := span_top R hR φ
  have h1 : ∀ g1, cornerBil E ((R g1).map φ) = 0 := fun g1 =>
    LinearMap.ext_on_range hs fun g2 => by simpa [cornerBil] using h g1 g2
  have h2 : cornerBil E = 0 := LinearMap.ext_on_range hs fun g1 => by rw [h1 g1]; rfl
  have := congrArg (fun B => B X Y) h2
  simpa [cornerBil] using this

end NonPolarizableAndCovers.CornerCommutatorSpan
end
end
section
noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.IntegralCoefficientStep
variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ] {n : ℕ}

def toIntegerMatrix (E : PadicCoeffField p) (A : Matrix (Fin n) (Fin n) (Qp p)) (hE : ∀ a b, A a b ∈ E) (hN : ∀ a b, ‖A a b‖ ≤ 1) :
    Matrix (Fin n) (Fin n) (OE E) := Matrix.of fun a b => ⟨A a b, hE a b, hN a b⟩

theorem map_val_toOE (E : PadicCoeffField p) (A : Matrix (Fin n) (Fin n) (Qp p)) (hE : ∀ a b, A a b ∈ E)
    (hN : ∀ a b, ‖A a b‖ ≤ 1) :
    (toIntegerMatrix E A hE hN).map (OE E).val = A := by ext; rfl

theorem map_inj (E : PadicCoeffField p) {A B : Matrix (Fin n) (Fin n) (OE E)} (h : A.map (OE E).val = B.map (OE E).val) :
    A = B := Matrix.map_injective Subtype.val_injective h

theorem map_val_mul (E : PadicCoeffField p) (A B : Matrix (Fin n) (Fin n) (OE E)) :
    (A * B).map (OE E).val = A.map (OE E).val * B.map (OE E).val := by
  ext i j; simp [Matrix.mul_apply]

def liftE (E : PadicCoeffField p) (S : Δ →* GL (Fin n) (Qp p)) (hE : ∀ g a b, (S g).val a b ∈ E)
    (hN : ∀ g a b, ‖(S g).val a b‖ ≤ 1) : Δ →* GL (Fin n) (OE E) where
  toFun g := ⟨toIntegerMatrix E (S g).val (hE g) (hN g), toIntegerMatrix E (S g⁻¹).val (hE g⁻¹) (hN g⁻¹),
    map_inj E (by
      rw [map_val_mul, map_val_toOE, map_val_toOE, ← Units.val_mul, ← map_mul, mul_inv_cancel,
        map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]),
    map_inj E (by
      rw [map_val_mul, map_val_toOE, map_val_toOE, ← Units.val_mul, ← map_mul, inv_mul_cancel,
        map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)])⟩
  map_one' := Units.ext (map_inj E (by
    simp only [map_val_toOE, map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]))
  map_mul' g g' := Units.ext (map_inj E (by
    simp only [Units.val_mul, map_val_mul, map_val_toOE, map_mul]))

theorem liftE_map (E : PadicCoeffField p) (S : Δ →* GL (Fin n) (Qp p)) (hE : ∀ g a b, (S g).val a b ∈ E)
    (hN : ∀ g a b, ‖(S g).val a b‖ ≤ 1) (g : Δ) :
    (liftE E S hE hN g).val.map (OE E).val = (S g).val := map_val_toOE _ _ (hE g) (hN g)

def twistedIntegerEmbedding (E : PadicCoeffField p) (γ : Γ p) : OE E →+* PadicComplexIntegers₃ p where
  toFun a := ⟨W.cI γ a, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by
    rw [W.cI, RingHom.comp_apply]
    change ‖((((γ⁻¹ : Γ p) (a : Qp p)) : Qp p) : ℂ_[p])‖ ≤ 1
    rw [PadicComplex.norm_extends, norm_gal]
    exact a.2.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem twistedIntegerEmbedding_val (E : PadicCoeffField p) (γ : Γ p) (a : OE E) : complexIntegersInclusion (twistedIntegerEmbedding E γ a) = W.cI γ a := rfl

theorem twistedIntegerEmbedding_algebraMap (E : PadicCoeffField p) (γ : Γ p) (a : ℤ_[p]) : complexIntegersInclusion (twistedIntegerEmbedding E γ (algebraMap ℤ_[p] (OE E) a)) = zC a := by
  rw [twistedIntegerEmbedding_val, W.cI, RingHom.comp_apply]
  change ((((γ⁻¹ : Γ p) (algebraMap ℤ_[p] (Qp p) a)) : Qp p) : ℂ_[p]) = _
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), AlgEquiv.commutes]
  rw [← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  rfl

theorem exists_open_fixing_twistedIntegerEmbedding (E : PadicCoeffField p) (γ : Γ p) (a : OE E) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, σC g (complexIntegersInclusion (twistedIntegerEmbedding E γ a)) = complexIntegersInclusion (twistedIntegerEmbedding E γ a) := by
  obtain ⟨U, hU, h⟩ := open_stab ((γ⁻¹ : Γ p) (a : Qp p))
  exact ⟨U, hU, fun g hg => (σC_coe g _).trans (congrArg _ (h g hg))⟩

end NonPolarizableAndCovers.IntegralCoefficientStep
end

noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.IntegralCoefficientStep
open NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.IntegralCoefficientStep
variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ]

theorem class_restrictScalars_of_inClass {C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop} {H : Subgroup (Γ p)} (i : H →* Δ) {E : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E] {d n : ℕ} (e : Module.Basis (Fin d) ℤ_[p] (OE E)) (σ : LRep p n)
    (X : Δ →* GL (Fin n) (OE E)) (hσ : ∀ g (hg : g ∈ H), (σ g).val = (X (i ⟨g, hg⟩)).val.map (OE E).val)
    (hIn : InC p H C σ) (τ : Γ p → GL (Fin (n * d)) ℤ_[p])
    (hτ : ∀ g (hg : g ∈ H), (τ g).val = rM e (X (i ⟨g, hg⟩)).val) : C _ τ := by
  refine hIn.2.2 E d e (fun g => if hg : g ∈ H then X (i ⟨g, hg⟩) else 1) τ (fun g hg => ?_) (fun g hg a b c f => ?_)
  · ext1
    rw [hσ g hg]
    simp [toL, dif_pos hg]
  · rw [hτ g hg, restrictScalarsMatrix_apply₄, dif_pos hg]

def MemberSenData (H : Subgroup (Γ p)) (γ : Γ p) (η : PadicComplexIntegers₃ p) (h : ℕ) {n : ℕ} (σ : LRep p n)
    (T : Δ →* GL (Fin n) (Qp p)) (c : Δ →₀ PadicComplexIntegers₃ p) : Prop :=
  ∃ (U : Subgroup (Γ p)) (P : GL (Fin n) ℂ_[p]) (ν : Fin n → ℕ), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧ (∀ l, ν l ≤ h) ∧
    (∀ g ∈ U, (σ g).val.map (W.cI γ) * P.val.map (σC g) * diagonal (fun l => eC g ^ ν l) = P.val) ∧
    (c.sum fun g a => complexIntegersInclusion a • (T g).val.map (W.cI γ)) * P.val = P.val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - ν l)

theorem thetaFam {C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop} {H : Subgroup (Γ p)} (i : H →* Δ)
    (ho : IsOpen (H : Set (Γ p))) (hC : NonPolarizableAndCovers.SenLatticeClass p H C) (η : PadicComplexIntegers₃ p) (h : ℕ) (hs : ClassSenCondition H C η h) (γ : Γ p)
    {I : Type} [Fintype I] (n : I → ℕ) (T : ∀ k, Δ →* GL (Fin (n k)) (Qp p)) (σ : ∀ k, LRep p (n k))
    (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (hE : ∀ k g a b, (T k g).val a b ∈ E)
    (hN : ∀ k g a b, ‖(T k g).val a b‖ ≤ 1) (hσ : ∀ k (g : H), σ k g = T k (i g)) (hIn : ∀ k, InC p H C (σ k)) :
    ∃ c : Δ →₀ PadicComplexIntegers₃ p, ∀ k, MemberSenData H γ η h (σ k) (T k) c := by
  let e := Module.finBasis ℤ_[p] (OE E)
  let X : ∀ k, Δ →* GL (Fin (n k)) (OE E) := fun k => liftE E (T k) (hE k) (hN k)
  have hXm : ∀ k g, (X k g).val.map (OE E).val = (T k g).val := fun k g => liftE_map E (T k) (hE k) (hN k) g
  have hXc : ∀ k g, (X k g).val.map (complexIntegersInclusion.comp (twistedIntegerEmbedding E γ)) = (T k g).val.map (W.cI γ) := fun k g => by
    rw [← hXm k g, Matrix.map_map]; rfl
  obtain ⟨c, hc⟩ := NonPolarizableAndCovers.CornerCommutatorSpan.theta e n X H i ho hC
    (fun k τ hτ => class_restrictScalars_of_inClass i e (σ k) (X k) (fun g hg => by rw [hXm, hσ k ⟨g, hg⟩]) (hIn k) τ hτ)
    η h hs (twistedIntegerEmbedding E γ) (twistedIntegerEmbedding_algebraMap E γ) (exists_open_fixing_twistedIntegerEmbedding E γ)
  refine ⟨c, fun k => ?_⟩
  obtain ⟨U, P, ν, hU, hUH, hν, h1, h2⟩ := hc k
  refine ⟨U, P, ν, hU, hUH, hν, fun g hg => ?_, ?_⟩
  · have := h1 g (hUH hg) hg
    rwa [hXc, ← hσ k ⟨g, hUH hg⟩] at this
  · simpa only [hXc] using h2

end NonPolarizableAndCovers.IntegralCoefficientStep
end

noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.IntegralCoefficientStep
open NonPolarizableAndCovers.CornerCommutatorSpan
variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ]

def twistRep (γ : Γ p) {n : ℕ} (T : Δ →* GL (Fin n) (Qp p)) : Δ →* Matrix (Fin n) (Fin n) ℂ_[p] :=
  (RingHom.mapMatrix (W.cI γ)).toMonoidHom.comp ((Units.coeHom _).comp T)

theorem twistRep_apply (γ : Γ p) {n : ℕ} (T : Δ →* GL (Fin n) (Qp p)) (g : Δ) :
    twistRep γ T g = (T g).val.map (W.cI γ) := rfl

theorem twistedEmbedding_eq_algebraMap_inv (γ : Γ p) (x : Qp p) : W.cI γ x = algebraMap (Qp p) ℂ_[p] ((γ⁻¹ : Γ p) x) := rfl

theorem actAlg_twist (γ : Γ p) {n : ℕ} (T : Δ →* GL (Fin n) (Qp p)) (z : MonoidAlgebra (PadicComplexIntegers₃ p) Δ) :
    actAlg (twistRep γ T) z = (z.coeff.mapRange complexIntegersInclusion (map_zero _)).sum
      fun g a => a • ((T g).val.map (γ⁻¹ : Γ p)).map (algebraMap (Qp p) ℂ_[p]) := by
  rw [actAlg_apply, Finsupp.sum_mapRange_index (by simp)]
  rfl

theorem gsum (γ : Γ p) (c : Δ →₀ Qp p) {m : ℕ} (T : Δ → Matrix (Fin m) (Fin m) (Qp p)) :
    ((c.mapRange γ (map_zero _)).sum fun g a => a • T g) = (c.sum fun g a => a • (T g).map (γ⁻¹ : Γ p)).map γ := by
  rw [Finsupp.sum_mapRange_index (by simp)]
  ext i j
  simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  exact (AlgEquiv.apply_symm_apply γ _).symm

theorem smallOnR {J : Type} [Fintype J] {n : J → ℕ} {N : ℕ} (S : ∀ j, Δ →* GL (Fin (n j)) (Qp p))
    (R : Δ →* GL (Fin N) (Qp p)) (d : Qp p) (B : ℝ) (hB : 0 < B)
    (hS : ∀ j g a b, ‖(S j g).val a b‖ ≤ 1) (hR : ∀ g a b, ‖(R g).val a b‖ ≤ 1)
    (hrel : ∀ c : Δ →₀ Qp p, (∀ g, ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g a => a • (S j g).val) = 0) →
      ∀ a b, ‖(d • c.sum fun g a => a • (R g).val) a b‖ ≤ B)
    (γ : Γ p) (z : MonoidAlgebra (PadicComplexIntegers₃ p) Δ) (hz : ∀ j, actAlg (twistRep γ (S j)) z = 0) (a b : Fin N) :
    ‖(algebraMap (Qp p) ℂ_[p] ((γ⁻¹ : Γ p) d) • actAlg (twistRep γ R) z) a b‖ ≤ B := by
  rw [actAlg_twist]
  refine NonPolarizableAndCovers.IdempotentCornerCommutation.transfer (fun j g => (S j g).val.map (γ⁻¹ : Γ p)) (fun g => (R g).val.map (γ⁻¹ : Γ p))
    ((γ⁻¹ : Γ p) d) B hB (fun j g a b => by simp [norm_gal, hS]) (fun g a b => by simp [norm_gal, hR])
    (fun c hc hcS a b => ?_) _ (fun g => by simpa [Finsupp.mapRange_apply] using NonPolarizableAndCovers.ScalarRestrictionRep.norm_integerCp_le_one (z.coeff g))
    (fun j => by rw [← actAlg_twist]; exact hz j) a b
  have h1 := hrel (c.mapRange γ (map_zero _)) (fun g => by simp [norm_gal, hc g]) (fun j => by
    rw [gsum, hcS j, Matrix.map_zero _ (map_zero _)]) a b
  rw [gsum] at h1
  have e : (d • ((c.sum fun g a => a • ((R g).val.map (γ⁻¹ : Γ p))).map γ)) a b =
      γ (((γ⁻¹ : Γ p) d • c.sum fun g a => a • (R g).val.map (γ⁻¹ : Γ p)) a b) := by
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    congr 1
    exact (AlgEquiv.apply_symm_apply γ _).symm
  rw [e, norm_gal] at h1
  exact h1

end NonPolarizableAndCovers.IntegralCoefficientStep
end

noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.IntegralCoefficientStep
open NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.CornerCommutatorSpan NonPolarizableAndCovers.IntegralCoefficientStep NonPolarizableAndCovers.IntegralCoefficientStep
variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ]

def otherEig (η : PadicComplexIntegers₃ p) (h t : ℕ) : List (PadicComplexIntegers₃ p) := ((List.range (h + 1)).erase t).map fun s : ℕ => η * ((h : PadicComplexIntegers₃ p) - s)

theorem inj_of {H : Subgroup (Γ p)} {γ : Γ p} {n : ℕ} {σ : LRep p n} (hσ : IsHodgeTateLocal H σ) {M' : Multiset ℤ}
    (hM' : HasHT H σ γ M') (hnd : M'.Nodup) {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p)))
    {P : GL (Fin n) ℂ_[p]} {ν : Fin n → ℕ}
    (hb : ∀ g ∈ U, (σ g).val.map (W.cI γ) * P.val.map (σC g) * diagonal (fun l => eC g ^ ν l) = P.val) :
    Function.Injective ν := by
  have hB : W.HasWeightEigenbasis₂ σ γ (fun l => (ν l : ℤ)) := ⟨U, P, hU, fun g hg => by simpa only [zpow_natCast] using hb g hg⟩
  have := W.hasHodgeTateWeights_unique hM' (hB.has hσ.1)
  rw [this] at hnd
  intro l l' hl
  have := (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 hnd l (Finset.mem_univ l) l' (Finset.mem_univ l')
    (by simp [hl])
  exact this

theorem torsion_limit_step {C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop} {H : Subgroup (Γ p)} (i : H →* Δ)
    (ho : IsOpen (H : Set (Γ p))) (hC : NonPolarizableAndCovers.SenLatticeClass p H C) (η : PadicComplexIntegers₃ p) (hη : η ≠ 0) (h : ℕ) (hs : ClassSenCondition H C η h)
    (γ : Γ p) {N : ℕ} (R : Δ →* GL (Fin N) (Qp p)) (ρ : LRep p N) (hρR : ∀ g : H, ρ g = R (i g))
    (hRn : ∀ g a b, ‖(R g).val a b‖ ≤ 1) (ER : PadicCoeffField p) [FiniteDimensional ℚ_[p] ER] (hER : ∀ g a b, (R g).val a b ∈ ER)
    (hIn : InC p H C ρ) (d : Qp p) (θs : Matrix (Fin N) (Fin N) ℂ_[p]) (U0 : Subgroup (Γ p)) (P0 : GL (Fin N) ℂ_[p])
    (ν0 : Fin N → ℕ) (hU0 : IsOpen (U0 : Set (Γ p)))
    (hb0 : ∀ g ∈ U0, (ρ g).val.map (W.cI γ) * P0.val.map (σC g) * diagonal (fun l => eC g ^ ν0 l) = P0.val)
    (hθ0 : θs * P0.val = P0.val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - ν0 l)) (t m : ℕ)
    (hm : ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (S : ∀ j, Δ →* GL (Fin (n j)) (Qp p)) (σ : ∀ j, LRep p (n j)),
      (∀ j, (∀ g : H, σ j g = S j (i g)) ∧ (∀ g a b, ‖(S j g).val a b‖ ≤ 1) ∧
        (∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g a b, (S j g).val a b ∈ E) ∧
        InC p H C (σ j) ∧ IsHodgeTateLocal H (σ j) ∧ ∃ M', HasHT H (σ j) γ M' ∧ M'.Nodup) ∧
      ∀ c : Δ →₀ Qp p, (∀ g, ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g a => a • (S j g).val) = 0) →
        ∀ a b, ‖(d • c.sum fun g a => a • (R g).val) a b‖ ≤ ‖(p : Qp p)‖ ^ m)
    (g1 g2 : Δ) (a b : Fin N) :
    ‖(algebraMap (Qp p) ℂ_[p] ((γ⁻¹ : Γ p) d) • cornerComm (((otherEig η h t).map complexIntegersInclusion).map fun c => θs - c • 1).prod
      ((R g1).val.map (W.cI γ)) ((R g2).val.map (W.cI γ))) a b‖ ≤ ‖(p : Qp p)‖ ^ m := by
  obtain ⟨J, _, n, S, σ, hprop, hrel⟩ := hm
  choose hσS hSn hSE hσIn hσHT hM' using hprop
  choose Ej hEjfd hEj using hSE
  haveI := hEjfd
  let E : PadicCoeffField p := ER ⊔ ⨆ j, Ej j
  haveI : FiniteDimensional ℚ_[p] E := inferInstance
  let n' : Option J → ℕ := fun k => Option.elim k N n
  let T : ∀ k, Δ →* GL (Fin (n' k)) (Qp p) := fun k => match k with
    | none => R
    | some j => S j
  let σ' : ∀ k, LRep p (n' k) := fun k => match k with
    | none => ρ
    | some j => σ j
  obtain ⟨c, hc⟩ := thetaFam i ho hC η h hs γ n' T σ' E
    (fun k g a b => match k with
      | none => (le_sup_left : ER ≤ E) (hER g a b)
      | some j => ((le_iSup Ej j).trans (le_sup_right : (⨆ j, Ej j) ≤ E)) (hEj j g a b))
    (fun k g a b => match k with
      | none => hRn g a b
      | some j => hSn j g a b)
    (fun k g => match k with
      | none => hρR g
      | some j => hσS j g)
    (fun k => match k with
      | none => hIn
      | some j => hσIn j)
  obtain ⟨UR, PR, νR, hUR, -, -, hbR, hθR⟩ := hc none
  have eqθ : (c.sum fun g a => complexIntegersInclusion a • (R g).val.map (W.cI γ)) = θs :=
    NonPolarizableAndCovers.IdempotentCornerCommutation.uniq hU0 hUR (fun g => (ρ g).val.map (W.cI γ)) P0 PR (fun l => (ν0 l : ℤ)) (fun l => (νR l : ℤ))
      (fun z => complexIntegersInclusion η * ((h : ℂ_[p]) - z)) θs _
      (fun g hg => by simpa only [zpow_natCast] using hb0 g hg)
      (fun g hg => by have := hbR g hg; simp only [zpow_natCast]; exact this)
      (by simpa only [Int.cast_natCast] using hθ0) (by have := hθR; simp only [Int.cast_natCast]; exact this)
  let θa : MonoidAlgebra (PadicComplexIntegers₃ p) Δ := MonoidAlgebra.ofCoeff c
  have Φθ : ∀ {n₀ : ℕ} (T₀ : Δ →* GL (Fin n₀) (Qp p)),
      actAlg (twistRep γ T₀) θa = c.sum fun g a => complexIntegersInclusion a • (T₀ g).val.map (W.cI γ) := fun T₀ => by
    rw [actAlg_apply]; rfl
  set z := cornerComm (lagrangeProd θa (otherEig η h t)) (MonoidAlgebra.of (PadicComplexIntegers₃ p) Δ g1) (MonoidAlgebra.of (PadicComplexIntegers₃ p) Δ g2)
  have blocks : ∀ j, actAlg (twistRep γ (S j)) z = 0 := fun j => by
    obtain ⟨Uj, Pj, νj, hUj, hUjH, hνj, hbj, hθj⟩ := hc (some j)
    obtain ⟨M', hM1, hM2⟩ := hM' j
    have inj := inj_of (hσHT j) hM1 hM2 hUj hbj
    refine blockComm (twistRep γ (S j)) θa (otherEig η h t) Pj _ (by rw [Φθ]; exact hθj) (fun l l' hl hl' => ?_) _ _
    rw [otherEig, u_ne η hη h t _ (hνj l)] at hl
    rw [otherEig, u_ne η hη h t _ (hνj l')] at hl'
    exact inj (hl.trans hl'.symm)
  have hR := smallOnR S R d _ (pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) m) hSn hRn hrel γ z blocks a b
  rw [actAlg_corner, actAlg_of, actAlg_of, actAlg_lagrangeProd, Φθ, eqθ] at hR
  exact hR

end NonPolarizableAndCovers.IntegralCoefficientStep
end
end
section
open scoped Matrix Classical
open PadicHodge BreuilKisin
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
variable (p : ℕ) [Fact p.Prime]
def LimitWeightsInSet : Prop := ∀ (N : ℕ) (H : Subgroup (Γ p)) (C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop)
  (ρ : LRep p N) (γ : Γ p) (M : Multiset ℤ) (W : Finset ℤ) (d : Qp p), IsOpen (H : Set (Γ p)) → SenLatticeClass p H C →
  InC p H C ρ → IsHodgeTateLocal H ρ → HasHT H ρ γ M → d ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)),
    (∀ j, InC p H C (σ j) ∧ IsHodgeTateLocal H (σ j) ∧ ∃ M', HasHT H (σ j) γ M' ∧ ∀ x ∈ M', x ∈ W) ∧
    ∀ c : Γ p →₀ Qp p, (∀ g ∈ c.support, g ∈ H ∧ ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g a => a • (σ j g).val) = 0) →
      ∀ a b, ‖(d • c.sum fun g a => a • (ρ g).val) a b‖ ≤ ‖(p : Qp p)‖ ^ m) → ∀ x ∈ M, x ∈ W
end NonPolarizableAndCovers
end
end
