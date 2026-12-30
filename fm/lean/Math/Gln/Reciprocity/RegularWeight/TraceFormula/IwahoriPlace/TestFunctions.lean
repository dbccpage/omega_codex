import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Functoriality.SmallRank.PadicGroups.CharacterTraces.IwahoriTestFunctions
section
open NumberField Matrix MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriTestFunctions
section lin
open Module LinearMap
variable {Λ : Type} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
theorem dual_eig (θ : Λ → End ℂ V) (h : ∀ a b, Commute (θ a) (θ b)) (χ : Λ → ℂ) (l : V →ₗ[ℂ] ℂ) (l0 : l ≠ 0)
    (hl : ∀ a y, l (θ a y) = χ a * l y) : ∃ y : V, y ≠ 0 ∧ ∀ a, θ a y = χ a • y := by
  let θ' : Λ → End ℂ (Dual ℂ V) := fun a => (θ a).dualMap
  have c' : ∀ a b, Commute (θ' a) (θ' b) := fun a b => by
    show (θ a).dualMap * (θ b).dualMap = (θ b).dualMap * (θ a).dualMap
    ext φ y
    simp only [Module.End.mul_apply, LinearMap.dualMap_apply]
    rw [← Module.End.mul_apply, ← (h a b).eq, Module.End.mul_apply]
  obtain ⟨M, -, -, m3, m4⟩ := NonPolarizableAndCovers.CommutingJointCharacters.exists_jointCharacter_multiset _ (Dual ℂ V) θ' c' rfl
  have hχ : χ ∈ M := m4 χ l l0 fun a => by
    ext y
    simp only [θ', LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul, hl]
  obtain ⟨L, L0, hL⟩ := m3 χ hχ
  refine ⟨(Module.evalEquiv ℂ V).symm L, fun e => L0 ?_, fun a => ?_⟩
  · have : L = Module.evalEquiv ℂ V 0 := by rw [← e, LinearEquiv.apply_symm_apply]
    rw [this, map_zero]
  · set y := (Module.evalEquiv ℂ V).symm L with hy
    have ev : ∀ φ : Dual ℂ V, φ y = L φ := fun φ => by
      have : L = Module.evalEquiv ℂ V y := by rw [hy, LinearEquiv.apply_symm_apply]
      rw [this]; rfl
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    rw [map_sub, map_smul, ev, smul_eq_mul, ← hL a φ, ← ev]
    simp [θ']
end lin
section fn
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
def AveragedIwahoriIndicator (w : Pl E) (N : ℕ) (t : Fin N → ℤ) : GLv (Fin N) w → ℂ :=
  ((UnitaryTraceFormula.IndicatorTracePositivity.iwahoriVolume w N : ℂ))⁻¹ • UnitaryTraceFormula.IndicatorTracePositivity.avg (UnitaryTraceFormula.IndicatorTracePositivity.IwahoriSubgroup₅ w N) (doubleCosetIndicator₄ (UnitaryTraceFormula.IndicatorTracePositivity.IwahoriSubgroup₅ w N) (SymplecticTransfer.tμ N w t))
theorem cj_Ft (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (t : Fin N → ℤ) : UnitaryTraceFormula.IsCompactConjugationInvariant (AveragedIwahoriIndicator w N t) := by
  have l := UnitaryTraceFormula.IndicatorTracePositivity.conjInvariant_avg hO (SimpleTraceFormula.Iw.I_open (v := w) (n := N)) (SimpleTraceFormula.Iw.locallyConstantCompactSupport_iwahoriDoubleCoset (SymplecticTransfer.tμ N w t)) (UnitaryTraceFormula.IndicatorTracePositivity.dcf_iwahori_conj_invariant _)
  refine ⟨?_, fun κ hκ x => ?_⟩
  · have := SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin l.1 SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero ((UnitaryTraceFormula.IndicatorTracePositivity.iwahoriVolume w N : ℂ))⁻¹
    rw [add_zero] at this
    exact this
  · simp only [AveragedIwahoriIndicator, Pi.smul_apply, l.2 κ hκ x]
theorem biInv_Km_Ft (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (t : Fin N → ℤ) : BiInv (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1) (AveragedIwahoriIndicator w N t) := by
  obtain ⟨-, -, -, d⟩ := UnitaryTraceFormula.IndicatorTracePositivity.principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N 1
  have b : BiInv (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1) (doubleCosetIndicator₄ (UnitaryTraceFormula.IndicatorTracePositivity.IwahoriSubgroup₅ w N) (SymplecticTransfer.tμ N w t)) := fun j hj x =>
    UnitaryTraceFormula.IndicatorTracePositivity.biInv_doubleCosetIndicator _ _ j (UnitaryTraceFormula.IndicatorTracePositivity.Km_one_le_iwahori hO hj) x
  have := UnitaryTraceFormula.IndicatorTracePositivity.avg_bi (J := UnitaryTraceFormula.IndicatorTracePositivity.IwahoriSubgroup₅ w N) d b
  exact fun j hj x => by simp only [AveragedIwahoriIndicator, Pi.smul_apply, (this j hj x).1, (this j hj x).2, and_self]
theorem eq_of_uev_eq {α β : Fin N → ℂ} (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, β i ≠ 0)
    (h : ∀ a : Fin N → ℤ, Antitone a → NonPolarizableAndCovers.refinementEigenvalue w α a = NonPolarizableAndCovers.refinementEigenvalue w β a) : α = β := by
  have P0 : ∀ a : Fin N → ℤ, (qv w : ℂ) ^ (∑ i, rhoB N i * a i) ≠ 0 := fun a => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w))]; exact Complex.exp_ne_zero _
  have nz : ∀ γ ∈ ({α} : Multiset (Fin N → ℂ)) + {β}, ∀ i, γ i ≠ 0 := fun γ hγ => by
    rcases Multiset.mem_add.1 hγ with e | e <;> rw [Multiset.mem_singleton.1 e]
    · exact h0
    · exact h1
  exact Multiset.singleton_inj.1 (multiset_eq_of_character_sums_eq nz fun a ha => by
    have := h a ha.antitone
    simp only [NonPolarizableAndCovers.refinementEigenvalue] at this
    simpa using mul_left_cancel₀ (P0 a) this)
end fn
end EichlerShimuraIwahori.IwahoriTestFunctions
end
end
section
open NumberField Matrix MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriTestFunctionTrace
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}
theorem tr_F (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) {V : Rp (GLv (Fin N) w)} (ad : SymplecticTransfer.Admis V.π) : ∃ M : Multiset (Fin N → ℂ),
    (∀ β ∈ M, NonPolarizableAndCovers.HasIwahoriEigenvector V β) ∧ (∀ α, NonPolarizableAndCovers.HasIwahoriEigenvector V α → α ∈ M) ∧
    ∀ t, Antitone t → UnitaryTraceFormula.trK V (IwahoriTestFunctions.AveragedIwahoriIndicator w N t) = (M.map fun β => NonPolarizableAndCovers.refinementEigenvalue w β t).sum := by
  have hs := ad.1
  have fd : FiniteDimensional ℂ (fx V.π (AutomorphicRepresentationsGL.Iw w N)) := fd_adm ad I_open
  obtain ⟨M', -, m2, m3, m4⟩ := NonPolarizableAndCovers.CommutingJointCharacters.exists_jointCharacter_multiset _ (fx V.π (AutomorphicRepresentationsGL.Iw w N))
    (fun a : {a : Fin N → ℤ // Antitone a} => IwahoriHeckeOperator₃ hs a.1) (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs) rfl
  have ex : ∀ χ, ∃ β : Fin N → ℂ, χ ∈ M' → NonPolarizableAndCovers.HasIwahoriEigenvector V β ∧ ∀ a : {a : Fin N → ℤ // Antitone a},
      (qv w : ℂ) ^ SS' 0 (mu N) (mu N) a.1 * χ a = NonPolarizableAndCovers.refinementEigenvalue w β a.1 := fun χ => by
    by_cases h : χ ∈ M'
    · obtain ⟨l, l0, hl⟩ := m3 χ h
      obtain ⟨y, y0, hy⟩ := IwahoriTestFunctions.dual_eig _ (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs) χ l l0 hl
      obtain ⟨β, hβ, he⟩ := NonPolarizableAndCovers.IwahoriCharacterEigenvector.ev_of_char (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (UnitaryTraceFormula.Kw w N : Set (GLv (Fin N) w)))
        SimpleTraceFormula.operatorDatum hs y y0 χ hy
      exact ⟨β, fun _ => ⟨hβ, he⟩⟩
    · exact ⟨0, fun e => absurd e h⟩
  choose β hβ using ex
  refine ⟨M'.map β, fun γ hγ => ?_, fun α hα => ?_, fun t ht => ?_⟩
  · obtain ⟨χ, h, rfl⟩ := Multiset.mem_map.1 hγ
    exact (hβ χ h).1
  · obtain ⟨α0, y, y0, ym, hy⟩ := hα
    let y' : fx V.π (AutomorphicRepresentationsGL.Iw w N) := ⟨y, fun k hk => ym ⟨k, hk⟩⟩
    have c0 : ∀ a, (qv w : ℂ) ^ SS' 0 (mu N) (mu N) a ≠ 0 := fun a => zpow_ne_zero _ q0
    have hχ : ∀ a : {a : Fin N → ℤ // Antitone a}, IwahoriHeckeOperator₃ hs a.1 y' =
        (((qv w : ℂ) ^ SS' 0 (mu N) (mu N) a.1)⁻¹ * NonPolarizableAndCovers.refinementEigenvalue w α a.1) • y' := fun a => Subtype.ext (by
      have := NonPolarizableAndCovers.IwahoriCharacterEigenvector.hecke_eq_smul_iwahoriOperator (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (UnitaryTraceFormula.Kw w N : Set (GLv (Fin N) w))) SimpleTraceFormula.operatorDatum hs a.2 y'
      rw [hy a.1 a.2] at this
      rw [Submodule.coe_smul, mul_smul, show y'.1 = y from rfl, this, inv_smul_smul₀ (c0 _)])
    have mem := m4 _ y' (fun e => y0 (congrArg Subtype.val e)) hχ
    have e1 := (hβ _ mem).2
    have : α = β _ := IwahoriTestFunctions.eq_of_uev_eq α0 (hβ _ mem).1.1 fun a ha => by
      have := e1 ⟨a, ha⟩
      rw [mul_inv_cancel_left₀ (c0 _)] at this
      exact this
    rw [this]; exact Multiset.mem_map_of_mem _ mem
  · have v0 : (UnitaryTraceFormula.IndicatorTracePositivity.iwahoriVolume w N : ℂ) ≠ 0 := SimpleTraceFormula.SmoothConvolutionOperator.vol_ne SimpleTraceFormula.Iw.I_open SimpleTraceFormula.Iw.I_cpt
    have l := SimpleTraceFormula.Iw.locallyConstantCompactSupport_iwahoriDoubleCoset (v := w) (n := N) (SymplecticTransfer.tμ N w t)
    have e1 := SimpleTraceFormula.Iw.trace_doubleCoset_eq_trace_iwahoriHeckeOperator (SymplecticTransfer.normalizedHaar (GLv (Fin N) w) (UnitaryTraceFormula.Kw w N : Set (GLv (Fin N) w))) SimpleTraceFormula.operatorDatum hs ht
    have e3 : SymplecticTransfer.tμ N w t = LocalHarmonicAnalysis.Jac.tG w t := Units.ext rfl
    rw [IwahoriTestFunctions.AveragedIwahoriIndicator, UnitaryTraceFormula.IndicatorTracePositivity.characterTrace_smul ad (UnitaryTraceFormula.IndicatorTracePositivity.lcc_avg_of_isOpen hO SimpleTraceFormula.Iw.I_open l), UnitaryTraceFormula.IndicatorTracePositivity.characterTrace_avg hO SimpleTraceFormula.Iw.I_open l ad,
      UnitaryTraceFormula.trK, e3, e1]
    have e5 : LinearMap.trace ℂ _ (IwahoriHeckeOperator₃ hs t) = (M'.map (· ⟨t, ht⟩)).sum := m2 ⟨t, ht⟩
    have e6 : (M'.map β).map (fun β => NonPolarizableAndCovers.refinementEigenvalue w β t) = M'.map fun χ => (qv w : ℂ) ^ SS' 0 (mu N) (mu N) t * χ ⟨t, ht⟩ := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun χ h => ((hβ χ h).2 ⟨t, ht⟩).symm
    rw [e5, e6, Multiset.sum_map_mul_left]
    field_simp
end EichlerShimuraIwahori.IwahoriTestFunctionTrace
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SimpleTraceFormula.Iw LocalHarmonicAnalysis.Jac UnitaryTraceFormula.UltrametricIntegralMatrices
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.BlockParabolicElements
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
theorem blockTriangular_castAdd_castAdd₂ (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n) (i j) :
    (gB x y n).val (Fin.castAdd b i) (Fin.castAdd b j) = x.val i j := by rw [val_blockTriangularGL₂]; exact blockTriangular_castAdd_castAdd₄ _ _ _ _ _
theorem e_lr (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n) (i j) :
    (gB x y n).val (Fin.castAdd b i) (Fin.natAdd a j) = n i j := by rw [val_blockTriangularGL₂]; exact blockTriangular_castAdd_natAdd₂ _ _ _ _ _
theorem blockTriangular_natAdd_castAdd (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n) (i j) :
    (gB x y n).val (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by rw [val_blockTriangularGL₂]; exact blockTriangular_natAdd_castAdd₃ _ _ _ _ _
theorem blockTriangular_natAdd_natAdd₂ (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n) (i j) :
    (gB x y n).val (Fin.natAdd a i) (Fin.natAdd a j) = y.val i j := by rw [val_blockTriangularGL₂]; exact blockTriangular_natAdd_natAdd₄ _ _ _ _ _
theorem one_castAdd_castAdd (i j : Fin a) : (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)) (Fin.castAdd b i) (Fin.castAdd b j) =
    (1 : Matrix (Fin a) (Fin a) (Fv E w)) i j := by
  simp only [Matrix.one_apply, Fin.castAdd_inj]
theorem one_apply_natAdd_natAdd (i j : Fin b) : (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)) (Fin.natAdd a i) (Fin.natAdd a j) =
    (1 : Matrix (Fin b) (Fin b) (Fv E w)) i j := by
  simp only [Matrix.one_apply, Fin.natAdd_inj]
theorem one_apply_natAdd_castAdd₂ (i : Fin b) (j : Fin a) : (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)) (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  rw [Matrix.one_apply, if_neg]
  intro e; have := congrArg Fin.val e; simp at this; omega
theorem cc_le {i j : Fin a} : Fin.castAdd b i ≤ Fin.castAdd b j ↔ i ≤ j := by
  rw [Fin.le_def, Fin.le_def]; simp only [Fin.val_castAdd]
theorem nn_le {i j : Fin b} : Fin.natAdd a i ≤ Fin.natAdd a j ↔ i ≤ j := by
  rw [Fin.le_def, Fin.le_def]; simp only [Fin.val_natAdd]; omega
theorem cc_lt {i j : Fin a} : Fin.castAdd b i < Fin.castAdd b j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def]; simp only [Fin.val_castAdd]
theorem nn_lt {i j : Fin b} : Fin.natAdd a i < Fin.natAdd a j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def]; simp only [Fin.val_natAdd]; omega
theorem castAdd_lt_natAdd₂ (i : Fin a) (j : Fin b) : Fin.castAdd b i < Fin.natAdd a j := by
  rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
theorem gBN {x : GLv (Fin a) w} {y : GLv (Fin b) w} {n} : gB x y n ∈ SimpleTraceFormula.Iw.NN w (a + b) ↔ x ∈ SimpleTraceFormula.Iw.NN w a ∧ y ∈ SimpleTraceFormula.Iw.NN w b := by
  simp only [mem_N]
  refine ⟨fun h => ⟨fun i j l => ?_, fun i j l => ?_⟩, fun ⟨h1, h2⟩ i j l => ?_⟩
  · rw [← blockTriangular_castAdd_castAdd₂ x y n, h _ _ (cc_le.2 l), one_castAdd_castAdd]
  · rw [← blockTriangular_natAdd_natAdd₂ x y n, h _ _ (nn_le.2 l), one_apply_natAdd_natAdd]
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => rw [blockTriangular_castAdd_castAdd₂, h1 i j (cc_le.1 l), one_castAdd_castAdd]
      | right j => exact absurd l (not_le.2 (castAdd_lt_natAdd₂ i j))
    | right i =>
      induction j using Fin.addCases with
      | left j => rw [blockTriangular_natAdd_castAdd, one_apply_natAdd_castAdd₂]
      | right j => rw [blockTriangular_natAdd_natAdd₂, h2 i j (nn_le.1 l), one_apply_natAdd_natAdd]
theorem integral_blockMatrix_iff {x : Matrix (Fin a) (Fin a) (Fv E w)} {y : Matrix (Fin b) (Fin b) (Fv E w)} {n} :
    IsIntegralMatrix₃ w (bm x y n) ↔ IsIntegralMatrix₃ w x ∧ IsIntegralMatrix₃ w y ∧ IsIntegralMatrix₃ w n := by
  refine ⟨fun h => ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩, fun ⟨h1, h2, h3⟩ i j => ?_⟩
  · have := h (Fin.castAdd b i) (Fin.castAdd b j); rwa [blockTriangular_castAdd_castAdd₄] at this
  · have := h (Fin.natAdd a i) (Fin.natAdd a j); rwa [blockTriangular_natAdd_natAdd₄] at this
  · have := h (Fin.castAdd b i) (Fin.natAdd a j); rwa [blockTriangular_castAdd_natAdd₂] at this
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => rw [blockTriangular_castAdd_castAdd₄]; exact h1 i j
      | right j => rw [blockTriangular_castAdd_natAdd₂]; exact h3 i j
    | right i =>
      induction j using Fin.addCases with
      | left j => rw [blockTriangular_natAdd_castAdd₃]; simp
      | right j => rw [blockTriangular_natAdd_natAdd₄]; exact h2 i j
theorem gBK {x : GLv (Fin a) w} {y : GLv (Fin b) w} {n} :
    gB x y n ∈ IntegralGLSubgroup w (Fin (a + b)) ↔ x ∈ IntegralGLSubgroup w (Fin a) ∧ y ∈ IntegralGLSubgroup w (Fin b) ∧ IsIntegralMatrix₃ w n := by
  simp only [mem_integralGLSubgroup, blockTriangularGL_inv₂, val_blockTriangularGL₂, integral_blockMatrix_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, -⟩
    exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
    exact ⟨⟨h1, h2, h3⟩, h4, h5, ((h4.mul h3).mul h5).neg⟩
theorem gBI {x : GLv (Fin a) w} {y : GLv (Fin b) w} {n} (h : gB x y n ∈ AutomorphicRepresentationsGL.Iw w (a + b)) :
    x ∈ AutomorphicRepresentationsGL.Iw w a ∧ y ∈ AutomorphicRepresentationsGL.Iw w b := by
  obtain ⟨k, l⟩ := mem_I.1 h
  obtain ⟨k1, k2, -⟩ := gBK.1 k
  refine ⟨mem_I.2 ⟨k1, fun i j e => ?_⟩, mem_I.2 ⟨k2, fun i j e => ?_⟩⟩
  · have := l (Fin.castAdd b i) (Fin.castAdd b j) (cc_lt.2 e); rwa [blockTriangular_castAdd_castAdd₂] at this
  · have := l (Fin.natAdd a i) (Fin.natAdd a j) (nn_lt.2 e); rwa [blockTriangular_natAdd_natAdd₂] at this
def ta (t : Fin (a + b) → ℤ) : Fin a → ℤ := fun i => t (Fin.castAdd b i)
def tb (t : Fin (a + b) → ℤ) : Fin b → ℤ := fun j => t (Fin.natAdd a j)
theorem tG_eq_gB (t : Fin (a + b) → ℤ) : tG w t = gB (tG w (ta t)) (tG w (tb t)) 0 := by
  refine Units.ext ?_
  ext i j
  rw [val_blockTriangularGL₂]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => rw [blockTriangular_castAdd_castAdd₄]; simp [tG, ta, Matrix.diagonal_apply, Fin.castAdd_inj]
    | right j =>
      rw [blockTriangular_castAdd_natAdd₂]; simp only [tG, Matrix.diagonal_apply, Matrix.zero_apply]
      rw [if_neg (castAdd_lt_natAdd₂ i j).ne]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [blockTriangular_natAdd_castAdd₃]; simp only [tG, Matrix.diagonal_apply]
      rw [if_neg (castAdd_lt_natAdd₂ j i).ne']
    | right j => rw [blockTriangular_natAdd_natAdd₄]; simp [tG, tb, Matrix.diagonal_apply, Fin.natAdd_inj]
theorem antitone_blocks_of_antitone {t : Fin (a + b) → ℤ} (h : Antitone t) : Antitone (ta t) ∧ Antitone (tb t) :=
  ⟨fun _ _ e => h (cc_le.2 e), fun _ _ e => h (nn_le.2 e)⟩
theorem gBH {t : Fin (a + b) → ℤ} {x : GLv (Fin a) w} {y : GLv (Fin b) w} {n} :
    gB x y n ∈ TorusConjugateIntegralSubgroup w t ↔ x ∈ TorusConjugateIntegralSubgroup w (ta t) ∧ y ∈ TorusConjugateIntegralSubgroup w (tb t) ∧ IsIntegralMatrix₃ w (((tG w (ta t))⁻¹).val * n * (tG w (tb t)).val) := by
  rw [mem_H, mem_H, mem_H, tG_eq_gB, blockTriangularGL_inv₂, blockTriangularGL_mul₂, blockTriangularGL_mul₂, gBK]
  simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add]
def NP (w : Pl E) (a b : ℕ) : Subgroup (GLv (Fin (a + b)) w) where
  carrier := {g | ∃ p, g = gB 1 1 p}
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨q + p, by rw [blockTriangularGL_mul₂]; simp⟩
  one_mem' := ⟨0, blockTriangularGL_one₂.symm⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨-p, by rw [blockTriangularGL_inv₂]; simp⟩
end EichlerShimuraIwahori.BlockParabolicElements
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SimpleTraceFormula.Iw LocalHarmonicAnalysis.Jac UnitaryTraceFormula.UltrametricIntegralMatrices EichlerShimuraIwahori.BlockParabolicElements
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.BlockParabolicCosetCount
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
theorem blockParabolic_injective {x x' : GLv (Fin a) w} {y y' : GLv (Fin b) w} {n n'} (e : gB x y n = gB x' y' n') :
    x = x' ∧ y = y' ∧ n = n' := by
  refine ⟨Units.ext (Matrix.ext fun i j => ?_), Units.ext (Matrix.ext fun i j => ?_), Matrix.ext fun i j => ?_⟩
  · rw [← blockTriangular_castAdd_castAdd₂ x y n, ← blockTriangular_castAdd_castAdd₂ x' y' n', e]
  · rw [← blockTriangular_natAdd_natAdd₂ x y n, ← blockTriangular_natAdd_natAdd₂ x' y' n', e]
  · rw [← e_lr x y n i j, ← e_lr x' y' n' i j, e]
def blA (u : GLv (Fin (a + b)) w) (h : u ∈ SimpleTraceFormula.Iw.NN w (a + b)) : GLv (Fin a) w :=
  ⟨u.val.submatrix (Fin.castAdd b) (Fin.castAdd b), (u⁻¹).val.submatrix (Fin.castAdd b) (Fin.castAdd b), by
    refine Matrix.ext fun i j => ?_
    have e := congrFun (congrFun (Units.mul_inv u) (Fin.castAdd b i)) (Fin.castAdd b j)
    rw [Matrix.mul_apply, Fin.sum_univ_add, one_castAdd_castAdd] at e
    have hz : ∑ k : Fin b, u.val (Fin.castAdd b i) (Fin.natAdd a k) * (u⁻¹).val (Fin.natAdd a k) (Fin.castAdd b j) = 0 := Finset.sum_eq_zero fun k _ => by
      rw [(mem_N.1 (inv_mem h)) _ _ (castAdd_lt_natAdd₂ j k).le, one_apply_natAdd_castAdd₂, mul_zero]
    rw [hz, add_zero] at e
    rw [Matrix.mul_apply]
    exact e, by
    refine Matrix.ext fun i j => ?_
    have e := congrFun (congrFun (Units.inv_mul u) (Fin.castAdd b i)) (Fin.castAdd b j)
    rw [Matrix.mul_apply, Fin.sum_univ_add, one_castAdd_castAdd] at e
    have hz : ∑ k : Fin b, (u⁻¹).val (Fin.castAdd b i) (Fin.natAdd a k) * u.val (Fin.natAdd a k) (Fin.castAdd b j) = 0 := Finset.sum_eq_zero fun k _ => by
      rw [(mem_N.1 h) _ _ (castAdd_lt_natAdd₂ j k).le, one_apply_natAdd_castAdd₂, mul_zero]
    rw [hz, add_zero] at e
    rw [Matrix.mul_apply]
    exact e⟩
def lowerRightBlock (u : GLv (Fin (a + b)) w) (h : u ∈ SimpleTraceFormula.Iw.NN w (a + b)) : GLv (Fin b) w :=
  ⟨u.val.submatrix (Fin.natAdd a) (Fin.natAdd a), (u⁻¹).val.submatrix (Fin.natAdd a) (Fin.natAdd a), by
    refine Matrix.ext fun i j => ?_
    have e := congrFun (congrFun (Units.mul_inv u) (Fin.natAdd a i)) (Fin.natAdd a j)
    rw [Matrix.mul_apply, Fin.sum_univ_add, one_apply_natAdd_natAdd] at e
    have hz : ∑ k : Fin a, u.val (Fin.natAdd a i) (Fin.castAdd b k) * (u⁻¹).val (Fin.castAdd b k) (Fin.natAdd a j) = 0 := Finset.sum_eq_zero fun k _ => by
      rw [(mem_N.1 h) _ _ (castAdd_lt_natAdd₂ k i).le, one_apply_natAdd_castAdd₂, zero_mul]
    rw [hz, zero_add] at e
    rw [Matrix.mul_apply]
    exact e, by
    refine Matrix.ext fun i j => ?_
    have e := congrFun (congrFun (Units.inv_mul u) (Fin.natAdd a i)) (Fin.natAdd a j)
    rw [Matrix.mul_apply, Fin.sum_univ_add, one_apply_natAdd_natAdd] at e
    have hz : ∑ k : Fin a, (u⁻¹).val (Fin.natAdd a i) (Fin.castAdd b k) * u.val (Fin.castAdd b k) (Fin.natAdd a j) = 0 := Finset.sum_eq_zero fun k _ => by
      rw [(mem_N.1 (inv_mem h)) _ _ (castAdd_lt_natAdd₂ k i).le, one_apply_natAdd_castAdd₂, zero_mul]
    rw [hz, zero_add] at e
    rw [Matrix.mul_apply]
    exact e⟩
theorem split_N {u : GLv (Fin (a + b)) w} (h : u ∈ SimpleTraceFormula.Iw.NN w (a + b)) :
    u = gB (blA u h) (lowerRightBlock u h) (u.val.submatrix (Fin.castAdd b) (Fin.natAdd a)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [val_blockTriangularGL₂]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => rw [blockTriangular_castAdd_castAdd₄]; rfl
    | right j => rw [blockTriangular_castAdd_natAdd₂]; rfl
  | right i =>
    induction j using Fin.addCases with
    | left j => rw [blockTriangular_natAdd_castAdd₃, (mem_N.1 h) _ _ (castAdd_lt_natAdd₂ j i).le, one_apply_natAdd_castAdd₂]
    | right j => rw [blockTriangular_natAdd_natAdd₄]; rfl
def IsUnipotentRadicalCosetReps (t : Fin (a + b) → ℤ) (R : Finset (GLv (Fin (a + b)) w)) : Prop :=
  (∀ r ∈ R, r ∈ NP w a b ⊓ IntegralGLSubgroup w (Fin (a + b))) ∧ ∀ u ∈ NP w a b ⊓ IntegralGLSubgroup w (Fin (a + b)), ∃! r, r ∈ R ∧ r⁻¹ * u ∈ TorusConjugateIntegralSubgroup w t
theorem exists_unipotentRadicalCosetReps (t : Fin (a + b) → ℤ) : ∃ R, IsUnipotentRadicalCosetReps (w := w) t R := by
  have := Subgroup.quotient_finite_of_isOpen ((TorusConjugateIntegralSubgroup w t).subgroupOf (IntegralGLSubgroup w (Fin (a + b))))
    (H_open.preimage continuous_subtype_val)
  have hK : (TorusConjugateIntegralSubgroup w t).relIndex (IntegralGLSubgroup w (Fin (a + b))) ≠ 0 :=
    (Subgroup.finiteIndex_of_finite_quotient (H := (TorusConjugateIntegralSubgroup w t).subgroupOf (IntegralGLSubgroup w (Fin (a + b))))).1
  exact AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas.reps (mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_right) hK)
def blockCosetRepProducts (Ra : Finset (GLv (Fin a) w)) (Rb : Finset (GLv (Fin b) w)) (RP : Finset (GLv (Fin (a + b)) w)) :
    Finset (GLv (Fin (a + b)) w) := (Ra ×ˢ Rb ×ˢ RP).image fun p => gB p.1 p.2.1 0 * p.2.2
theorem blk_of (A : GLv (Fin a) w) (D : GLv (Fin b) w) (p X Y n) :
    ∃ q, (gB A D 0 * gB 1 1 p)⁻¹ * gB X Y n = gB (A⁻¹ * X) (D⁻¹ * Y) q :=
  ⟨_, by rw [_root_.mul_inv_rev, blockTriangularGL_inv₂, blockTriangularGL_inv₂, blockTriangularGL_mul₂, blockTriangularGL_mul₂]; simp only [inv_one, one_mul]; rfl⟩
theorem mul_inv_mul_eq_inv_mul_mul_inv_mul {G : Type} [Group G] (m s x m' : G) : (m * s)⁻¹ * x = (s⁻¹ * (m⁻¹ * x * m'⁻¹)) * m' := by group
theorem inv_mul_mul_inv_eq_mul_inv_mul_mul_inv {G : Type} [Group G] (m s x m' : G) : s⁻¹ * (m⁻¹ * x * m'⁻¹) = ((m * s)⁻¹ * x) * m'⁻¹ := by group
theorem uP_eq (A : GLv (Fin a) w) (D : GLv (Fin b) w) (X Y n) :
    (gB A D 0)⁻¹ * gB X Y n * (gB (A⁻¹ * X) (D⁻¹ * Y) 0)⁻¹ = gB 1 1 ((A⁻¹).val * n * ((D⁻¹ * Y)⁻¹).val) := by
  rw [blockTriangularGL_inv₂, blockTriangularGL_inv₂, blockTriangularGL_mul₂, blockTriangularGL_mul₂]
  simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add, mul_inv_cancel]
theorem mem3 {Ra : Finset (GLv (Fin a) w)} {Rb : Finset (GLv (Fin b) w)} {RP : Finset (GLv (Fin (a + b)) w)} {p}
    (h : p ∈ Ra ×ˢ Rb ×ˢ RP) : p.1 ∈ Ra ∧ p.2.1 ∈ Rb ∧ p.2.2 ∈ RP :=
  ⟨(Finset.mem_product.1 h).1, (Finset.mem_product.1 (Finset.mem_product.1 h).2).1,
    (Finset.mem_product.1 (Finset.mem_product.1 h).2).2⟩
theorem reps_prod {t : Fin (a + b) → ℤ} {Ra : Finset (GLv (Fin a) w)} {Rb : Finset (GLv (Fin b) w)} {RP}
    (ha : Reps (ta t) Ra) (hb : Reps (tb t) Rb) (hP : IsUnipotentRadicalCosetReps t RP) : Reps t (blockCosetRepProducts Ra Rb RP) := by
  refine ⟨fun r hr => ?_, fun u hu => ?_⟩
  · obtain ⟨⟨A, D, s⟩, hp, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨h1, h2, h3⟩ := mem3 hp
    obtain ⟨⟨p, rfl⟩, s2⟩ := hP.1 s h3
    obtain ⟨a1, a2⟩ := ha.1 A h1
    obtain ⟨b1, b2⟩ := hb.1 D h2
    refine ⟨?_, mul_mem (gBK.2 ⟨a2, b2, fun _ _ => by simp⟩) s2⟩
    rw [blockTriangularGL_mul₂]
    exact gBN.2 ⟨by simpa using a1, by simpa using b1⟩
  obtain ⟨hN, hK⟩ := hu
  obtain ⟨X, Y, n, rfl⟩ : ∃ X Y n, u = gB X Y n := ⟨_, _, _, split_N hN⟩
  obtain ⟨XN, YN⟩ := gBN.1 hN
  obtain ⟨XK, YK, -⟩ := gBK.1 hK
  obtain ⟨A, ⟨A1, A2⟩, A3⟩ := ha.2 X ⟨XN, XK⟩
  obtain ⟨D, ⟨D1, D2⟩, D3⟩ := hb.2 Y ⟨YN, YK⟩
  have mK : gB A D 0 ∈ IntegralGLSubgroup w (Fin (a + b)) := gBK.2 ⟨(ha.1 A A1).2, (hb.1 D D1).2, fun _ _ => by simp⟩
  have m'H : gB (A⁻¹ * X) (D⁻¹ * Y) 0 ∈ TorusConjugateIntegralSubgroup w t := gBH.2 ⟨A2, D2, fun _ _ => by simp⟩
  have m'K : gB (A⁻¹ * X) (D⁻¹ * Y) 0 ∈ IntegralGLSubgroup w (Fin (a + b)) :=
    gBK.2 ⟨mul_mem (inv_mem (ha.1 A A1).2) XK, mul_mem (inv_mem (hb.1 D D1).2) YK, fun _ _ => by simp⟩
  have uPe := uP_eq A D X Y n
  have uPK : (gB A D 0)⁻¹ * gB X Y n * (gB (A⁻¹ * X) (D⁻¹ * Y) 0)⁻¹ ∈ IntegralGLSubgroup w (Fin (a + b)) :=
    (IntegralGLSubgroup w _).mul_mem ((IntegralGLSubgroup w _).mul_mem ((IntegralGLSubgroup w _).inv_mem mK) hK) ((IntegralGLSubgroup w _).inv_mem m'K)
  have uPN : (gB A D 0)⁻¹ * gB X Y n * (gB (A⁻¹ * X) (D⁻¹ * Y) 0)⁻¹ ∈ NP w a b := ⟨_, uPe⟩
  obtain ⟨s, ⟨s1, s2⟩, s3⟩ := hP.2 _ (Subgroup.mem_inf.2 ⟨uPN, uPK⟩)
  have hmem : gB A D 0 * s ∈ blockCosetRepProducts Ra Rb RP :=
    Finset.mem_image.2 ⟨(A, D, s), Finset.mem_product.2 ⟨A1, Finset.mem_product.2 ⟨D1, s1⟩⟩, rfl⟩
  refine ⟨gB A D 0 * s, ⟨hmem, ?_⟩, ?_⟩
  · rw [mul_inv_mul_eq_inv_mul_mul_inv_mul _ _ _ (gB (A⁻¹ * X) (D⁻¹ * Y) 0)]; exact mul_mem s2 m'H
  · rintro r' ⟨hr', h'⟩
    obtain ⟨⟨A', D', s'⟩, hp, rfl⟩ := Finset.mem_image.1 hr'
    obtain ⟨h1, h2, h3⟩ := mem3 hp
    obtain ⟨⟨p', rfl⟩, -⟩ := hP.1 _ h3
    obtain ⟨q, hq⟩ := blk_of A' D' p' X Y n
    simp only at h'
    rw [hq] at h'
    obtain ⟨e1, e2, -⟩ := gBH.1 h'
    obtain rfl : A = A' := (A3 A' ⟨h1, e1⟩).symm
    obtain rfl : D = D' := (D3 D' ⟨h2, e2⟩).symm
    have : (gB 1 1 p')⁻¹ * ((gB A D 0)⁻¹ * gB X Y n * (gB (A⁻¹ * X) (D⁻¹ * Y) 0)⁻¹) ∈ TorusConjugateIntegralSubgroup w t := by
      rw [inv_mul_mul_inv_eq_mul_inv_mul_mul_inv]
      exact mul_mem (hq ▸ h' : (gB A D 0 * gB 1 1 p')⁻¹ * gB X Y n ∈ TorusConjugateIntegralSubgroup w t) (inv_mem m'H)
    rw [s3 _ ⟨h3, this⟩]
theorem prod_inj {Ra : Finset (GLv (Fin a) w)} {Rb : Finset (GLv (Fin b) w)} {RP} {t : Fin (a + b) → ℤ}
    (hP : IsUnipotentRadicalCosetReps t RP) : Set.InjOn (fun p : GLv (Fin a) w × GLv (Fin b) w × GLv (Fin (a + b)) w => gB p.1 p.2.1 0 * p.2.2)
      ((Ra ×ˢ Rb ×ˢ RP : Finset (GLv (Fin a) w × GLv (Fin b) w × GLv (Fin (a + b)) w)) :
        Set (GLv (Fin a) w × GLv (Fin b) w × GLv (Fin (a + b)) w)) := by
  rintro ⟨A, D, s⟩ hp ⟨A', D', s'⟩ hp' e
  obtain ⟨-, -, h3⟩ := mem3 hp
  obtain ⟨-, -, h3'⟩ := mem3 hp'
  obtain ⟨⟨p, rfl⟩, -⟩ := hP.1 _ h3
  obtain ⟨⟨p', rfl⟩, -⟩ := hP.1 _ h3'
  simp only at e
  have e' := e
  rw [blockTriangularGL_mul₂, blockTriangularGL_mul₂] at e'
  obtain ⟨e1, e2, -⟩ := blockParabolic_injective e'
  simp only [mul_one] at e1 e2
  subst e1 e2
  rw [mul_left_cancel e]
theorem card_prod {Ra : Finset (GLv (Fin a) w)} {Rb : Finset (GLv (Fin b) w)} {RP} {t : Fin (a + b) → ℤ}
    (hP : IsUnipotentRadicalCosetReps t RP) : (blockCosetRepProducts Ra Rb RP).card = Ra.card * Rb.card * RP.card := by
  rw [blockCosetRepProducts, Finset.card_image_of_injOn (prod_inj hP), Finset.card_product, Finset.card_product, mul_assoc]
end EichlerShimuraIwahori.BlockParabolicCosetCount
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SimpleTraceFormula.Iw UnitaryTraceFormula.UltrametricIntegralMatrices UnitaryTraceFormula.IndicatorTracePositivity EichlerShimuraIwahori.BlockParabolicElements
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.InducedIwahoriVector
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
variable (ρ : Rp (GLv (Fin a) w)) (ρ' : Rp (GLv (Fin b) w)) (μ : AutomorphicRepresentationsGL.Hecke E)
def IwahoriPairFixedVectors : Submodule ℂ (ρ.Y ⊗[ℂ] ρ'.Y) where
  carrier := {y | ∀ j ∈ AutomorphicRepresentationsGL.Iw w a, ∀ j' ∈ AutomorphicRepresentationsGL.Iw w b, TensorProduct.map (ρ.π j) (ρ'.π j') y = y}
  zero_mem' := fun j _ j' _ => by simp
  add_mem' := fun h h' j hj j' hj' => by rw [map_add, h j hj j' hj', h' j hj j' hj']
  smul_mem' := fun c _ h j hj j' hj' => by rw [map_smul, h j hj j' hj']
variable {ρ ρ' μ}
def WpI (a b : ℕ) (g : GLv (Fin (a + b)) w) : Prop :=
  ∃ x y, ∃ n : Matrix (Fin a) (Fin b) (Fv E w), ∃ j ∈ AutomorphicRepresentationsGL.Iw w (a + b), g = gB x y n * j
theorem parabolicIwahoriCell_mul_iwahori_iff {g j : GLv (Fin (a + b)) w} (hj : j ∈ AutomorphicRepresentationsGL.Iw w (a + b)) : WpI a b (g * j) ↔ WpI a b g :=
  ⟨fun ⟨x, y, n, j', h, e⟩ => ⟨x, y, n, j' * j⁻¹, mul_mem h (inv_mem hj), by rw [← mul_assoc, ← e]; group⟩,
   fun ⟨x, y, n, j', h, e⟩ => ⟨x, y, n, j' * j, mul_mem h hj, by rw [e]; group⟩⟩
theorem parabolicIwahoriCell_block_mul_iff (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n : Matrix (Fin a) (Fin b) (Fv E w)) {g : GLv (Fin (a + b)) w} :
    WpI a b (gB x y n * g) ↔ WpI a b g := by
  have key : ∀ (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n : Matrix (Fin a) (Fin b) (Fv E w)) {g : GLv (Fin (a + b)) w},
      WpI a b g → WpI a b (gB x y n * g) := by
    rintro x y n g ⟨x', y', n', j, h, rfl⟩
    exact ⟨_, _, _, j, h, by rw [← mul_assoc, blockTriangularGL_mul₂]⟩
  refine ⟨fun h => ?_, key x y n⟩
  have := key x⁻¹ y⁻¹ (-((x⁻¹).val * n * (y⁻¹).val)) h
  rwa [← blockTriangularGL_inv₂, inv_mul_cancel_left] at this
variable (ρ ρ' μ) in
def exI (y : ρ.Y ⊗[ℂ] ρ'.Y) (g : GLv (Fin (a + b)) w) : ρ.Y ⊗[ℂ] ρ'.Y :=
  if h : WpI a b g then τ ρ ρ' μ h.choose h.choose_spec.choose y else 0
theorem levi_action_eq_of_block_mul_iwahori_eq (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} (hy : y₀ ∈ IwahoriPairFixedVectors ρ ρ')
    {x₁ x₂ : GLv (Fin a) w} {y₁ y₂ : GLv (Fin b) w} {n₁ n₂ : Matrix (Fin a) (Fin b) (Fv E w)} {j₁ j₂ : GLv (Fin (a + b)) w}
    (h₁ : j₁ ∈ AutomorphicRepresentationsGL.Iw w (a + b)) (h₂ : j₂ ∈ AutomorphicRepresentationsGL.Iw w (a + b)) (e : gB x₁ y₁ n₁ * j₁ = gB x₂ y₂ n₂ * j₂) :
    τ ρ ρ' μ x₁ y₁ y₀ = τ ρ ρ' μ x₂ y₂ y₀ := by
  have h : (gB x₂ y₂ n₂)⁻¹ * gB x₁ y₁ n₁ ∈ AutomorphicRepresentationsGL.Iw w (a + b) := by
    have : (gB x₂ y₂ n₂)⁻¹ * gB x₁ y₁ n₁ = j₂ * j₁⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e]; group
    rw [this]; exact mul_mem h₂ (inv_mem h₁)
  rw [blockTriangularGL_inv₂, blockTriangularGL_mul₂] at h
  obtain ⟨u, v⟩ := gBI h
  have e1 : τ ρ ρ' μ x₁ y₁ = τ ρ ρ' μ x₂ y₂ * τ ρ ρ' μ (x₂⁻¹ * x₁) (y₂⁻¹ * y₁) := by
    rw [← τ_mul, mul_inv_cancel_left, mul_inv_cancel_left]
  rw [e1, Module.End.mul_apply, τ_K hμ (I_le u) (I_le v), hy _ u _ v]
theorem iwahoriCellSection_block_mul_iwahori (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} (hy : y₀ ∈ IwahoriPairFixedVectors ρ ρ') (x y n)
    {j : GLv (Fin (a + b)) w} (hj : j ∈ AutomorphicRepresentationsGL.Iw w (a + b)) : exI ρ ρ' μ y₀ (gB x y n * j) = τ ρ ρ' μ x y y₀ := by
  have h : WpI a b (gB x y n * j) := ⟨x, y, n, j, hj, rfl⟩
  rw [exI, dif_pos h]
  obtain ⟨n', j', hj', e⟩ := h.choose_spec.choose_spec
  exact levi_action_eq_of_block_mul_iwahori_eq hμ hy hj' hj e.symm
theorem iwahoriCellSection_eq_zero_of_not_mem_cell {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} {g : GLv (Fin (a + b)) w} (h : ¬ WpI a b g) : exI ρ ρ' μ y₀ g = 0 := dif_neg h
theorem iwahoriCellSection_mul_iwahori (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} (hy : y₀ ∈ IwahoriPairFixedVectors ρ ρ')
    {j : GLv (Fin (a + b)) w} (hj : j ∈ AutomorphicRepresentationsGL.Iw w (a + b)) (g) : exI ρ ρ' μ y₀ (g * j) = exI ρ ρ' μ y₀ g := by
  by_cases h : WpI a b g
  · obtain ⟨x, y, n, j', h', rfl⟩ := h
    rw [mul_assoc, iwahoriCellSection_block_mul_iwahori hμ hy _ _ _ (mul_mem h' hj), iwahoriCellSection_block_mul_iwahori hμ hy _ _ _ h']
  · rw [iwahoriCellSection_eq_zero_of_not_mem_cell h, iwahoriCellSection_eq_zero_of_not_mem_cell fun e => h ((parabolicIwahoriCell_mul_iwahori_iff hj).1 e)]
theorem iwahoriCellSection_mem_induced (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} (hy : y₀ ∈ IwahoriPairFixedVectors ρ ρ') :
    exI ρ ρ' μ y₀ ∈ ParabolicInductionSpace ρ ρ' μ := by
  refine ⟨SymplecticTransfer.smooth_of_eventually_rightTranslate_eq (Filter.mem_of_superset (I_open.mem_nhds (one_mem _)) fun j hj =>
    funext fun g => iwahoriCellSection_mul_iwahori hμ hy hj g), fun x y n g => ?_⟩
  by_cases h : WpI a b g
  · obtain ⟨x', y', n', j, h', rfl⟩ := h
    rw [← mul_assoc, blockTriangularGL_mul₂, iwahoriCellSection_block_mul_iwahori hμ hy _ _ _ h', iwahoriCellSection_block_mul_iwahori hμ hy _ _ _ h', τ_mul]
    rfl
  · rw [iwahoriCellSection_eq_zero_of_not_mem_cell h, iwahoriCellSection_eq_zero_of_not_mem_cell fun e => h ((parabolicIwahoriCell_block_mul_iff x y n).1 e), map_zero]
theorem iwahoriCellSection_apply_one (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {y₀ : ρ.Y ⊗[ℂ] ρ'.Y} (hy : y₀ ∈ IwahoriPairFixedVectors ρ ρ') :
    exI ρ ρ' μ y₀ 1 = y₀ := by
  have := iwahoriCellSection_block_mul_iwahori hμ hy (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) 0 (one_mem (AutomorphicRepresentationsGL.Iw w (a + b)))
  rwa [mul_one, blockTriangularGL_one₂, τ_one] at this
end EichlerShimuraIwahori.InducedIwahoriVector
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SimpleTraceFormula.Iw LocalHarmonicAnalysis.Jac UnitaryTraceFormula.UltrametricIntegralMatrices UnitaryTraceFormula.IndicatorTracePositivity EichlerShimuraIwahori.BlockParabolicElements EichlerShimuraIwahori.BlockParabolicCosetCount
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.InducedIwahoriEigenvalues
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E}
theorem val_blk (φ : ParabolicInductionSpace ρ ρ' μ) (A : GLv (Fin a) w) (D : GLv (Fin b) w)
    (p : Matrix (Fin a) (Fin b) (Fv E w)) (t : Fin (a + b) → ℤ) :
    φ.1 (gB A D 0 * gB 1 1 p * tG w t) = UnitaryTraceFormula.IndicatorTracePositivity.τ ρ ρ' μ (A * tG w (ta t)) (D * tG w (tb t)) (φ.1 1) := by
  rw [tG_eq_gB, blockTriangularGL_mul₂, blockTriangularGL_mul₂, ← mul_one (gB _ _ _), φ.2.2]
  simp only [mul_one]
theorem iwahoriHecke_induced_apply_one {t : Fin (a + b) → ℤ} (ht : Antitone t) {Ra : Finset (GLv (Fin a) w)} {Rb : Finset (GLv (Fin b) w)}
    {RP : Finset (GLv (Fin (a + b)) w)}
    (ha : Reps (ta t) Ra) (hb : Reps (tb t) Rb) (hP : IsUnipotentRadicalCosetReps t RP) (φ : ParabolicInductionSpace ρ ρ' μ)
    (hφ : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (a + b), (ParabolicInductionRep ρ ρ' μ).π k φ = φ) :
    (UnitaryBaseChange.hk (ParabolicInductionRep ρ ρ' μ) (AutomorphicRepresentationsGL.Iw w (a + b)) (SymplecticTransfer.tμ (a + b) w t) φ).1 1 =
      (RP.card : ℂ) • ∑ A ∈ Ra, ∑ D ∈ Rb, UnitaryTraceFormula.IndicatorTracePositivity.τ ρ ρ' μ (A * tG w (ta t)) (D * tG w (tb t)) (φ.1 1) := by
  have hR := reps_prod ha hb hP
  have tm : SymplecticTransfer.tμ (a + b) w t = tG w t := Units.ext rfl
  rw [tm, UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_eq_sum_reps _ _ _ (UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite I_open I_cpt _) (NonPolarizableAndCovers.IwahoriCharacterEigenvector.reps_I ht hR) hφ,
    Finset.sum_image fun _ _ _ _ e => mul_right_cancel e]
  have e1 : ∀ x, (((ParabolicInductionRep ρ ρ' μ).π x φ : ParabolicInductionSpace ρ ρ' μ) : GLv (Fin (a + b)) w → ρ.Y ⊗[ℂ] ρ'.Y) 1 = φ.1 x := fun x => by
    rw [VR_action_apply, one_mul]
  rw [Submodule.coe_sum, Finset.sum_apply]
  simp only [e1]
  rw [blockCosetRepProducts, Finset.sum_image (prod_inj hP), Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => UnitaryTraceFormula.IndicatorTracePositivity.τ ρ ρ' μ (A * tG w (ta t)) (D * tG w (tb t)) (φ.1 1)) fun s hs => by
      obtain ⟨⟨p, rfl⟩, -⟩ := hP.1 s hs
      exact val_blk φ A D p t, Finset.sum_const, Nat.cast_smul_eq_nsmul]
theorem iwahoriHecke_eq_sum_cosetReps {n : ℕ} {V : Rp (GLv (Fin n) w)} {s : Fin n → ℤ} (hs : Antitone s) {R : Finset (GLv (Fin n) w)}
    (h : Reps s R) {y : V.Y} (hy : ∀ k ∈ AutomorphicRepresentationsGL.Iw w n, V.π k y = y) :
    UnitaryBaseChange.hk V (AutomorphicRepresentationsGL.Iw w n) (SymplecticTransfer.tμ n w s) y = ∑ A ∈ R, V.π (A * tG w s) y := by
  have tm : SymplecticTransfer.tμ n w s = tG w s := Units.ext rfl
  rw [tm, UnitaryTraceFormula.LocalRepresentationTraces.heckeOperator_eq_sum_reps _ _ _ (UnitaryBaseChange.InertHeckeOperators.doubleCoset_cosets_finite I_open I_cpt _) (NonPolarizableAndCovers.IwahoriCharacterEigenvector.reps_I hs h) hy,
    Finset.sum_image fun _ _ _ _ e => mul_right_cancel e]
theorem sum_tau (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {t : Fin (a + b) → ℤ} (ht : Antitone t)
    {Ra : Finset (GLv (Fin a) w)} {Rb : Finset (GLv (Fin b) w)} (ha : Reps (ta t) Ra) (hb : Reps (tb t) Rb)
    {y₁ : ρ.Y} {y₂ : ρ'.Y} (h₁ : ∀ k ∈ AutomorphicRepresentationsGL.Iw w a, ρ.π k y₁ = y₁) (h₂ : ∀ k ∈ AutomorphicRepresentationsGL.Iw w b, ρ'.π k y₂ = y₂) :
    ∑ A ∈ Ra, ∑ D ∈ Rb, UnitaryTraceFormula.IndicatorTracePositivity.τ ρ ρ' μ (A * tG w (ta t)) (D * tG w (tb t)) (y₁ ⊗ₜ y₂) =
      ch μ (tG w (ta t)) (tG w (tb t)) • (UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w a) (SymplecticTransfer.tμ a w (ta t)) y₁ ⊗ₜ
        UnitaryBaseChange.hk ρ' (AutomorphicRepresentationsGL.Iw w b) (SymplecticTransfer.tμ b w (tb t)) y₂) := by
  rw [iwahoriHecke_eq_sum_cosetReps (antitone_blocks_of_antitone ht).1 ha h₁, iwahoriHecke_eq_sum_cosetReps (antitone_blocks_of_antitone ht).2 hb h₂, TensorProduct.sum_tmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [TensorProduct.tmul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [UnitaryTraceFormula.IndicatorTracePositivity.τ, leviCharacter_mul₂, leviCharacter_eq_one_of_unramified μ hμ (ha.1 A hA).2 (hb.1 D hD).2, one_mul, LinearMap.smul_apply,
    TensorProduct.map_tmul]
theorem ev_eig (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {t : Fin (a + b) → ℤ} (ht : Antitone t)
    {Ra : Finset (GLv (Fin a) w)} {Rb : Finset (GLv (Fin b) w)} {RP : Finset (GLv (Fin (a + b)) w)}
    (ha : Reps (ta t) Ra) (hb : Reps (tb t) Rb) (hP : IsUnipotentRadicalCosetReps t RP) {α : Fin a → ℂ} {β : Fin b → ℂ}
    {y₁ : ρ.Y} {y₂ : ρ'.Y} (f₁ : ∀ k ∈ AutomorphicRepresentationsGL.Iw w a, ρ.π k y₁ = y₁) (f₂ : ∀ k ∈ AutomorphicRepresentationsGL.Iw w b, ρ'.π k y₂ = y₂)
    (e₁ : ∀ s, Antitone s → UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w a) (SymplecticTransfer.tμ a w s) y₁ = NonPolarizableAndCovers.refinementEigenvalue w α s • y₁)
    (e₂ : ∀ s, Antitone s → UnitaryBaseChange.hk ρ' (AutomorphicRepresentationsGL.Iw w b) (SymplecticTransfer.tμ b w s) y₂ = NonPolarizableAndCovers.refinementEigenvalue w β s • y₂)
    (φ : ParabolicInductionSpace ρ ρ' μ) (hφ : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (a + b), (ParabolicInductionRep ρ ρ' μ).π k φ = φ) (c : ℂ) (hc : φ.1 1 = c • (y₁ ⊗ₜ y₂)) :
    (UnitaryBaseChange.hk (ParabolicInductionRep ρ ρ' μ) (AutomorphicRepresentationsGL.Iw w (a + b)) (SymplecticTransfer.tμ (a + b) w t) φ).1 1 =
      ((RP.card : ℂ) * ch μ (tG w (ta t)) (tG w (tb t)) * NonPolarizableAndCovers.refinementEigenvalue w α (ta t) * NonPolarizableAndCovers.refinementEigenvalue w β (tb t)) • φ.1 1 := by
  rw [iwahoriHecke_induced_apply_one ht ha hb hP φ hφ, hc]
  simp only [map_smul, Finset.smul_sum.symm]
  rw [sum_tau hμ ht ha hb f₁ f₂, e₁ _ (antitone_blocks_of_antitone ht).1, e₂ _ (antitone_blocks_of_antitone ht).2, TensorProduct.smul_tmul_smul]
  simp only [smul_smul]
  ring_nf
end EichlerShimuraIwahori.InducedIwahoriEigenvalues
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SimpleTraceFormula.Iw LocalHarmonicAnalysis.Jac UnitaryTraceFormula.UltrametricIntegralMatrices UnitaryTraceFormula.IndicatorTracePositivity EichlerShimuraIwahori.BlockParabolicElements EichlerShimuraIwahori.BlockParabolicCosetCount EichlerShimuraIwahori.InducedIwahoriVector EichlerShimuraIwahori.InducedIwahoriEigenvalues
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.ParabolicInductionRefinement
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)} {μ : AutomorphicRepresentationsGL.Hecke E}
def cPt (w : Pl E) (t : Fin (a + b) → ℤ) : ℕ := (Classical.choose (exists_unipotentRadicalCosetReps (w := w) t)).card
def inducedIwahoriEigenvalue (w : Pl E) (μ : AutomorphicRepresentationsGL.Hecke E) (α : Fin a → ℂ) (β : Fin b → ℂ) (t : Fin (a + b) → ℤ) : ℂ :=
  (cPt w t : ℂ) * ch μ (tG w (ta t)) (tG w (tb t)) * NonPolarizableAndCovers.refinementEigenvalue w α (ta t) * NonPolarizableAndCovers.refinementEigenvalue w β (tb t)
theorem induced_exists_iwahoriEigenvector_eigenvalue (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) (g : ρ.Good) (g' : ρ'.Good)
    {α : Fin a → ℂ} {β : Fin b → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) (hβ : NonPolarizableAndCovers.HasIwahoriEigenvector ρ' β) :
    ∃ γ, NonPolarizableAndCovers.HasIwahoriEigenvector (ParabolicInductionRep ρ ρ' μ) γ ∧ ∀ t, Antitone t → NonPolarizableAndCovers.refinementEigenvalue w γ t = inducedIwahoriEigenvalue w μ α β t := by
  obtain ⟨-, y₁, y₁0, y₁m, e₁⟩ := hα
  obtain ⟨-, y₂, y₂0, y₂m, e₂⟩ := hβ
  have f₁ : ∀ k ∈ AutomorphicRepresentationsGL.Iw w a, ρ.π k y₁ = y₁ := fun k hk => y₁m ⟨k, hk⟩
  have f₂ : ∀ k ∈ AutomorphicRepresentationsGL.Iw w b, ρ'.π k y₂ = y₂ := fun k hk => y₂m ⟨k, hk⟩
  set y₀ : ρ.Y ⊗[ℂ] ρ'.Y := y₁ ⊗ₜ y₂ with hy₀
  have y00 : y₀ ≠ 0 := tmul_ne y₁0 y₂0
  have hyI : y₀ ∈ IwahoriPairFixedVectors ρ ρ' := fun j hj j' hj' => by rw [hy₀, TensorProduct.map_tmul, f₁ j hj, f₂ j' hj']
  have hs : Smooth (ParabolicInductionRep ρ ρ' μ).π := smooth_VR ρ ρ' μ
  have ad := admissible_VR hO hμ g g'
  have fd : FiniteDimensional ℂ (fx (ParabolicInductionRep ρ ρ' μ).π (AutomorphicRepresentationsGL.Iw w (a + b))) := fd_adm ad I_open
  let μH := SymplecticTransfer.normalizedHaar (GLv (Fin (a + b)) w) (UnitaryTraceFormula.Kw w (a + b) : Set (GLv (Fin (a + b)) w))
  let V := fx (ParabolicInductionRep ρ ρ' μ).π (AutomorphicRepresentationsGL.Iw w (a + b))
  let ev₁ : V →ₗ[ℂ] ρ.Y ⊗[ℂ] ρ'.Y :=
    { toFun := fun v => v.1.1 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Ws : Submodule ℂ V := (Submodule.span ℂ {y₀}).comap ev₁
  let χ : {a : Fin (a + b) → ℤ // Antitone a} → ℂ := fun s =>
    ((qv w : ℂ) ^ SS' 0 (mu (a + b)) (mu (a + b)) s.1)⁻¹ * inducedIwahoriEigenvalue w μ α β s.1
  have c0 : ∀ s, (qv w : ℂ) ^ SS' 0 (mu (a + b)) (mu (a + b)) s ≠ 0 := fun s => zpow_ne_zero _ q0
  have key : ∀ v ∈ Ws, ∀ s : {a : Fin (a + b) → ℤ // Antitone a}, ev₁ (IwahoriHeckeOperator₃ hs s.1 v) = χ s • ev₁ v := by
    intro v hv s
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hv
    have hfix : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (a + b), (ParabolicInductionRep ρ ρ' μ).π k v.1 = v.1 := fun k hk => v.2 k hk
    have E1 := ev_eig hμ s.2 (Classical.choose_spec (ex_reps (v := w) (ta s.1)))
      (Classical.choose_spec (ex_reps (v := w) (tb s.1))) (Classical.choose_spec (exists_unipotentRadicalCosetReps (w := w) s.1))
      f₁ f₂ (fun s' hs' => e₁ s' hs') (fun s' hs' => e₂ s' hs') v.1 hfix c hc.symm
    have E2 := NonPolarizableAndCovers.IwahoriCharacterEigenvector.hecke_eq_smul_iwahoriOperator μH SimpleTraceFormula.operatorDatum hs s.2 v
    rw [E2] at E1
    show ((IwahoriHeckeOperator₃ hs s.1 v).1 : GLv (Fin (a + b)) w → ρ.Y ⊗[ℂ] ρ'.Y) 1 = χ s • v.1.1 1
    have E3 : ((qv w : ℂ) ^ SS' 0 (mu (a + b)) (mu (a + b)) s.1) • ((IwahoriHeckeOperator₃ hs s.1 v).1 : GLv (Fin (a + b)) w → _) 1 =
        inducedIwahoriEigenvalue w μ α β s.1 • v.1.1 1 := E1
    rw [show χ s • v.1.1 1 = ((qv w : ℂ) ^ SS' 0 (mu (a + b)) (mu (a + b)) s.1)⁻¹ • (inducedIwahoriEigenvalue w μ α β s.1 • v.1.1 1) by
      rw [smul_smul], ← E3, inv_smul_smul₀ (c0 _)]
  have stab : ∀ s : {a : Fin (a + b) → ℤ // Antitone a}, ∀ v ∈ Ws, IwahoriHeckeOperator₃ hs s.1 v ∈ Ws := fun s v hv => by
    show ev₁ (IwahoriHeckeOperator₃ hs s.1 v) ∈ Submodule.span ℂ {y₀}
    rw [key v hv s]; exact Submodule.smul_mem _ _ hv
  let θ : {a : Fin (a + b) → ℤ // Antitone a} → Module.End ℂ Ws := fun s => (IwahoriHeckeOperator₃ hs s.1).restrict (stab s)
  have hθ : ∀ s s', Commute (θ s) (θ s') := fun s s' => by
    refine LinearMap.ext fun x => Subtype.ext ?_
    exact LinearMap.congr_fun (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs s s').eq x.1
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ (ρ.Y ⊗[ℂ] ρ'.Y), f y₀ ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact y00 ((Module.forall_dual_apply_eq_zero_iff ℂ y₀).1 hc)
  let ℓ : Ws →ₗ[ℂ] ℂ := ((f y₀)⁻¹ • f) ∘ₗ ev₁ ∘ₗ Ws.subtype
  have hℓ : ∀ s x, ℓ (θ s x) = χ s * ℓ x := fun s x => by
    show ((f y₀)⁻¹ • f) (ev₁ (IwahoriHeckeOperator₃ hs s.1 x.1)) = χ s * ((f y₀)⁻¹ • f) (ev₁ x.1)
    rw [key x.1 x.2 s, map_smul, smul_eq_mul]
  let φ₀ : ParabolicInductionSpace ρ ρ' μ := ⟨exI ρ ρ' μ y₀, iwahoriCellSection_mem_induced hμ hyI⟩
  have fφ : φ₀ ∈ V := fun k hk => Subtype.ext (funext fun x => by rw [VR_action_apply]; exact iwahoriCellSection_mul_iwahori hμ hyI hk x)
  have mW : (⟨φ₀, fφ⟩ : V) ∈ Ws := by
    show exI ρ ρ' μ y₀ 1 ∈ Submodule.span ℂ {y₀}
    rw [iwahoriCellSection_apply_one hμ hyI]; exact Submodule.mem_span_singleton_self y₀
  have ℓ0 : ℓ ≠ 0 := fun e => by
    have := LinearMap.congr_fun e ⟨⟨φ₀, fφ⟩, mW⟩
    change ((f y₀)⁻¹ • f) (exI ρ ρ' μ y₀ 1) = 0 at this
    rw [iwahoriCellSection_apply_one hμ hyI, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf] at this
    exact one_ne_zero this
  obtain ⟨ψ, ψ0, hψ⟩ := IwahoriTestFunctions.dual_eig θ hθ χ ℓ ℓ0 hℓ
  have hx : ∀ s : {a : Fin (a + b) → ℤ // Antitone a}, IwahoriHeckeOperator₃ hs s.1 ψ.1 = χ s • ψ.1 := fun s =>
    congrArg Subtype.val (hψ s)
  obtain ⟨γ, hγ, he⟩ := NonPolarizableAndCovers.IwahoriCharacterEigenvector.ev_of_char μH SimpleTraceFormula.operatorDatum hs ψ.1 (fun e => ψ0 (Subtype.ext e)) χ hx
  refine ⟨γ, hγ, fun t ht => ?_⟩
  rw [← he ⟨t, ht⟩]
  simp only [χ]
  rw [mul_inv_cancel_left₀ (c0 _)]
end EichlerShimuraIwahori.ParabolicInductionRefinement
end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB SimpleTraceFormula.Iw LocalHarmonicAnalysis.Jac UnitaryTraceFormula.UltrametricIntegralMatrices UnitaryTraceFormula.IndicatorTracePositivity EichlerShimuraIwahori.BlockParabolicElements EichlerShimuraIwahori.BlockParabolicCosetCount EichlerShimuraIwahori.ParabolicInductionRefinement
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.RefinementConcatenation
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
theorem zs {G ι : Type} [CommGroup G] (u : G) (f : ι → ℤ) (s : Finset ι) : ∏ i ∈ s, u ^ f i = u ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, _root_.zpow_add]
theorem det_torusElement_eq_uniformiser_pow {n : ℕ} (s : Fin n → ℤ) : Matrix.GeneralLinearGroup.det (tG w s) = unif w ^ (∑ i, s i) := by
  rw [← zs]
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_prod]
  simp only [tG, Matrix.det_diagonal]
theorem norm_det_torusElement {n : ℕ} (s : Fin n → ℤ) : ‖(tG w s).val.det‖ = (qv w) ^ (-(∑ i, s i)) := by
  have := congrArg Units.val (det_torusElement_eq_uniformiser_pow (w := w) s)
  rw [Matrix.GeneralLinearGroup.val_det_apply] at this
  rw [this, Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif, _root_.inv_zpow']
theorem zs₀ {ι : Type} {u : ℂ} (h : u ≠ 0) (f : ι → ℤ) (s : Finset ι) : ∏ i ∈ s, u ^ f i = u ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ h]
theorem rho_split (t : Fin (a + b) → ℤ) : (∑ k, AutomorphicRepresentationsGL.rhoB (a + b) k * (t k : ℂ)) +
    ((-(b : ℂ) * (∑ i, (ta t i : ℂ)) + a * ∑ j, (tb t j : ℂ)) / 2) =
      (∑ i, AutomorphicRepresentationsGL.rhoB a i * (ta t i : ℂ)) + ∑ j, AutomorphicRepresentationsGL.rhoB b j * (tb t j : ℂ) := by
  have h1 : ∀ i : Fin a, AutomorphicRepresentationsGL.rhoB (a + b) (Fin.castAdd b i) * (t (Fin.castAdd b i) : ℂ) =
      AutomorphicRepresentationsGL.rhoB a i * (ta t i : ℂ) + (b : ℂ) / 2 * (ta t i : ℂ) := fun i => by
    simp only [AutomorphicRepresentationsGL.rhoB, ta, Fin.val_castAdd]; push_cast; ring
  have h2 : ∀ j : Fin b, AutomorphicRepresentationsGL.rhoB (a + b) (Fin.natAdd a j) * (t (Fin.natAdd a j) : ℂ) =
      AutomorphicRepresentationsGL.rhoB b j * (tb t j : ℂ) - (a : ℂ) / 2 * (tb t j : ℂ) := fun j => by
    simp only [AutomorphicRepresentationsGL.rhoB, tb, Fin.val_natAdd]; push_cast; ring
  rw [Fin.sum_univ_add, Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun j _ => h2 j),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring
theorem card_reps {n : ℕ} {s : Fin n → ℤ} (hs : Antitone s) {R : Finset (GLv (Fin n) w)} (h : Reps s R) :
    (R.card : ℝ) = qv w ^ SS' 0 (mu n) (mu n) s := by
  have c := cnt hs h (mu n)
  rwa [Finset.filter_true_of_mem fun r hr => ⟨r, h.1 r hr, rad_le_par (h.1 r hr).1, by simp⟩] at c
theorem cPt_eq {t : Fin (a + b) → ℤ} (ht : Antitone t) : (cPt w t : ℂ) * (qv w : ℂ) ^ SS' 0 (mu a) (mu a) (ta t) *
    (qv w : ℂ) ^ SS' 0 (mu b) (mu b) (tb t) = (qv w : ℂ) ^ SS' 0 (mu (a + b)) (mu (a + b)) t := by
  obtain ⟨Ra, ha⟩ := ex_reps (v := w) (ta t)
  obtain ⟨Rb, hb⟩ := ex_reps (v := w) (tb t)
  have hP := Classical.choose_spec (exists_unipotentRadicalCosetReps (w := w) t)
  have e := card_reps ht (reps_prod ha hb hP)
  rw [card_prod hP, Nat.cast_mul, Nat.cast_mul, card_reps (antitone_blocks_of_antitone ht).1 ha, card_reps (antitone_blocks_of_antitone ht).2 hb] at e
  have e' := congrArg (fun x : ℝ => (x : ℂ)) e
  simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_natCast] at e'
  rw [← e', cPt]
  ring
theorem nrm_pow {n : ℕ} (s : Fin n → ℤ) (r : ℝ) :
    ((‖(tG w s).val.det‖ ^ r : ℝ) : ℂ) = (qv w : ℂ) ^ ((-(∑ i, (s i : ℂ))) * r) := by
  have q0' : (0 : ℝ) ≤ qv w := (residueCard_pos₃ w).le
  rw [norm_det_torusElement, ← Real.rpow_intCast, ← Real.rpow_mul q0', Complex.ofReal_cpow q0']
  push_cast; rfl
theorem character_tG_eq (μ : AutomorphicRepresentationsGL.Hecke E) (t : Fin (a + b) → ℤ) : ch μ (tG w (ta t)) (tG w (tb t)) =
    (μ.loc w (unif w) : ℂ) ^ (-((∑ i, ta t i) * b + (∑ j, tb t j) * a)) *
      (qv w : ℂ) ^ ((-(b : ℂ) * (∑ i, (ta t i : ℂ)) + a * ∑ j, (tb t j : ℂ)) / 2) := by
  have q0' : (qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ w)
  rw [UnitaryTraceFormula.IndicatorTracePositivity.ch, det_torusElement_eq_uniformiser_pow, det_torusElement_eq_uniformiser_pow, ← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, map_zpow,
    Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, ← _root_.zpow_neg, Complex.ofReal_mul, nrm_pow, nrm_pow,
    ← Complex.cpow_add _ _ q0']
  congr 2
  push_cast; ring
def cat (μ : AutomorphicRepresentationsGL.Hecke E) (w : Pl E) (α : Fin a → ℂ) (β : Fin b → ℂ) : Fin (a + b) → ℂ :=
  Fin.addCases (fun i => α i * (((μ.loc w (unif w) : ℂ)) ^ b)⁻¹) (fun j => β j * (((μ.loc w (unif w) : ℂ)) ^ a)⁻¹)
theorem prod_cat (μ : AutomorphicRepresentationsGL.Hecke E) (α : Fin a → ℂ) (β : Fin b → ℂ) (t : Fin (a + b) → ℤ) :
    ∏ k, cat μ w α β k ^ t k = (∏ i, α i ^ ta t i) * (∏ j, β j ^ tb t j) *
      (μ.loc w (unif w) : ℂ) ^ (-((∑ i, ta t i) * b + (∑ j, tb t j) * a)) := by
  have M0 : (μ.loc w (unif w) : ℂ) ≠ 0 := Units.ne_zero _
  rw [Fin.prod_univ_add]
  simp only [cat, Fin.addCases_left, Fin.addCases_right, mul_zpow, Finset.prod_mul_distrib]
  rw [zs₀ (inv_ne_zero (pow_ne_zero _ M0)), zs₀ (inv_ne_zero (pow_ne_zero _ M0)), _root_.inv_zpow', _root_.inv_zpow',
    ← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul]
  have e : -((∑ i, ta t i) * (b : ℤ) + (∑ j, tb t j) * a) = -((b : ℤ) * ∑ i, t (Fin.castAdd b i)) +
      -((a : ℤ) * ∑ j, t (Fin.natAdd a j)) := by simp only [ta, tb]; ring
  rw [e, zpow_add₀ M0]
  simp only [ta, tb]
  ring_nf
theorem lam_eq (μ : AutomorphicRepresentationsGL.Hecke E) {t : Fin (a + b) → ℤ} (ht : Antitone t) (α : Fin a → ℂ) (β : Fin b → ℂ) :
    inducedIwahoriEigenvalue w μ α β t = NonPolarizableAndCovers.refinementEigenvalue w (cat μ w α β) t := by
  have q0' : (qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ w)
  have hc := cPt_eq (w := w) ht
  rw [NonPolarizableAndCovers.CommutingJointCharacters.cpow_eq_cpow_rho_mul_cpow_rho (v := w) t, NonPolarizableAndCovers.CommutingJointCharacters.cpow_eq_cpow_rho_mul_cpow_rho (v := w) (ta t), NonPolarizableAndCovers.CommutingJointCharacters.cpow_eq_cpow_rho_mul_cpow_rho (v := w) (tb t)] at hc
  have eX : (qv w : ℂ) ^ (∑ k, AutomorphicRepresentationsGL.rhoB (a + b) k * (t k : ℂ)) *
      (qv w : ℂ) ^ ((-(b : ℂ) * (∑ i, (ta t i : ℂ)) + a * ∑ j, (tb t j : ℂ)) / 2) =
      (qv w : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB a i * (ta t i : ℂ)) * (qv w : ℂ) ^ (∑ j, AutomorphicRepresentationsGL.rhoB b j * (tb t j : ℂ)) := by
    rw [← Complex.cpow_add _ _ q0', ← Complex.cpow_add _ _ q0', rho_split]
  have PN0 : (qv w : ℂ) ^ (∑ k, AutomorphicRepresentationsGL.rhoB (a + b) k * (t k : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero q0']; exact Complex.exp_ne_zero _
  have key : (cPt w t : ℂ) * (qv w : ℂ) ^ ((-(b : ℂ) * (∑ i, (ta t i : ℂ)) + a * ∑ j, (tb t j : ℂ)) / 2) *
      (qv w : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB a i * (ta t i : ℂ)) * (qv w : ℂ) ^ (∑ j, AutomorphicRepresentationsGL.rhoB b j * (tb t j : ℂ)) =
      (qv w : ℂ) ^ (∑ k, AutomorphicRepresentationsGL.rhoB (a + b) k * (t k : ℂ)) := by
    refine mul_right_cancel₀ PN0 ?_
    linear_combination ((cPt w t : ℂ) * (qv w : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB a i * (ta t i : ℂ)) *
      (qv w : ℂ) ^ (∑ j, AutomorphicRepresentationsGL.rhoB b j * (tb t j : ℂ))) * eX + hc
  rw [inducedIwahoriEigenvalue, NonPolarizableAndCovers.refinementEigenvalue, NonPolarizableAndCovers.refinementEigenvalue, NonPolarizableAndCovers.refinementEigenvalue, character_tG_eq, prod_cat]
  linear_combination ((μ.loc w (unif w) : ℂ) ^ (-((∑ i, ta t i) * b + (∑ j, tb t j) * a)) *
    (∏ i, α i ^ ta t i) * (∏ j, β j ^ tb t j)) * key
theorem map_cat_eq_cmb (μ : AutomorphicRepresentationsGL.Hecke E) (α : Fin a → ℂ) (β : Fin b → ℂ) :
    Finset.univ.val.map (cat μ w α β) = UnitaryTraceFormula.twistedParameterSum μ a b w (Finset.univ.val.map α) (Finset.univ.val.map β) := by
  rw [Fin.univ_val_map, List.ofFn_add, ← Multiset.coe_add, UnitaryTraceFormula.twistedParameterSum, Fin.univ_val_map, Fin.univ_val_map,
    Multiset.map_coe, Multiset.map_coe, List.map_ofFn, List.map_ofFn]
  congr 2
  · congr 1; funext i
    show cat μ w α β (Fin.castAdd b i) = _
    simp only [cat, Function.comp_apply, Fin.addCases_left]
  · congr 1; funext j
    simp only [cat, Function.comp_apply, Fin.addCases_right]
variable {ρ : Rp (GLv (Fin a) w)} {ρ' : Rp (GLv (Fin b) w)}
theorem induced_hasIwahoriEigenvector_concat (hO : UnitaryTraceFormula.LocalOrbitalIntegralBasics) {μ : AutomorphicRepresentationsGL.Hecke E} (hμ : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) (g : ρ.Good)
    (g' : ρ'.Good) {α : Fin a → ℂ} {β : Fin b → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) (hβ : NonPolarizableAndCovers.HasIwahoriEigenvector ρ' β) :
    NonPolarizableAndCovers.HasIwahoriEigenvector (ParabolicInductionRep ρ ρ' μ) (cat μ w α β) := by
  obtain ⟨γ, hγ, he⟩ := induced_exists_iwahoriEigenvector_eigenvalue hO hμ g g' hα hβ
  have M0 : (μ.loc w (unif w) : ℂ) ≠ 0 := Units.ne_zero _
  have c0 : ∀ k, cat μ w α β k ≠ 0 := fun k => by
    induction k using Fin.addCases with
    | left i => simp only [cat, Fin.addCases_left]; exact mul_ne_zero (hα.1 i) (inv_ne_zero (pow_ne_zero _ M0))
    | right j => simp only [cat, Fin.addCases_right]; exact mul_ne_zero (hβ.1 j) (inv_ne_zero (pow_ne_zero _ M0))
  have : γ = cat μ w α β := IwahoriTestFunctions.eq_of_uev_eq hγ.1 c0 fun t ht => (he t ht).trans (lam_eq μ ht α β)
  exact this ▸ hγ
end EichlerShimuraIwahori.RefinementConcatenation
end
end
