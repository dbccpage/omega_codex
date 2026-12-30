import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.EulerPoincareFunction
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
section

open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.F.FiniteOrderDichotomy

def am (m : ℕ) {k : Type} [Field k] : (k →+* ℂ) → Fin 2 → ℤ := fun _ => ![(m : ℤ), -(m : ℤ)]

theorem am_anti (m : ℕ) {k : Type} [Field k] (τ : k →+* ℂ) : Antitone (am m τ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [am]

theorem oppositeWeight_conjugate_eq_neg_rev (m : ℕ) {k : Type} [Field k] [NumberField k] (τ : k →+* ℂ) (i : Fin 2) :
    am m (ComplexEmbedding.conjugate τ) i = -am m τ i.rev := by
  fin_cases i <;> simp [am, Fin.rev]

theorem ex_l {k : Fld} [NumberField k] [IsCMField k] (I : SpectralInputs) (m : ℕ) :
    ∃ l : AlgebraicWeight₂ (A0 k 1), ∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m := by
  obtain ⟨l, hl⟩ := NonPolarizableAndCovers.EigenvalueInterpolation.exists_weight_of_antitone_of_conjugate (k := k) (n := 1) I (am m) (am_anti m) (oppositeWeight_conjugate_eq_neg_rev m)
  exact ⟨l, fun τ => by rw [hl]; simp [am]⟩

theorem map_scal {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {ι : Type} [Fintype ι] [DecidableEq ι] (c : K) :
    ((c • 1 : Matrix ι ι K).map f) = f c • 1 := by
  ext i j
  by_cases h : i = j <;> simp [h]

end PhiModuleTheory.F.FiniteOrderDichotomy
end
end
section

open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.F
def IsCosetTransversal₂ {G : Type} [Group G] (K I : Subgroup G) (R : Finset G) : Prop :=
  (∀ r ∈ R, r ∈ K) ∧ ∀ k ∈ K, ∃! r, r ∈ R ∧ r⁻¹ * k ∈ I
def NewFormsExistInLargeWeight : Prop := ∀ (G Γ : Type) [Group G] [Group Γ] (r : Γ →* G) (K I : Subgroup G) (R T : Finset G) (ω : G)
  (ι : ℕ → Type) [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)] (ρ : ∀ m, Γ →* Matrix (ι m) (ι m) ℂ),
  I ≤ K → IsCosetTransversal₂ K I R → 3 ≤ R.card → (∀ k, k ∈ I ↔ ω⁻¹ * k * ω ∈ I) →
  (∀ g, ∃ γ, ∃ t ∈ T, ∃ k ∈ K, g = r γ * t * k) → (∀ g, {γ | g⁻¹ * r γ * g ∈ K}.Finite) →
  Tendsto (fun m => Fintype.card (ι m)) atTop atTop →
  (∀ γ, IsOfFinOrder γ → ((∀ m, ρ m γ = 1) ∧ r γ ∈ Subgroup.center G ∧ (r γ ∈ K → r γ ∈ I)) ∨
    ∃ c : ℝ, ∀ m, ‖(ρ m γ).trace‖ ≤ c) →
  ∃ m₀, ∀ m ≥ m₀, ∃ F : G → ι m → ℂ, F ≠ 0 ∧ (∀ γ g, F (r γ * g) = ρ m γ *ᵥ F g) ∧ (∀ u ∈ I, ∀ g, F (g * u) = F g) ∧
    (∀ g, ∑ x ∈ R, F (g * x) = 0) ∧ ∀ g, ∑ x ∈ R, F (g * x * ω) = 0
def GL2HighestWeightCharacters : Prop := (∀ (m d : ℕ) (a : Fin 2 → ℤ) (ξ : GL (Fin 2) ℂ →* WeilDeligneTheory.Mat d ℂ), a 0 = m → a 1 = -m → DefiniteUnitaryGroup.IsHighestWeightRep a ξ →
    m ≤ d ∧ ∀ (g : GL (Fin 2) ℂ) (c : ℂ), g.val = c • 1 → ξ g = 1) ∧
  ∀ g : GL (Fin 2) ℂ, IsOfFinOrder g → (∀ c : ℂ, g.val ≠ c • 1) → ∃ b : ℝ, 0 ≤ b ∧
    ∀ (m d : ℕ) (a : Fin 2 → ℤ) (ξ : GL (Fin 2) ℂ →* WeilDeligneTheory.Mat d ℂ), a 0 = m → a 1 = -m → DefiniteUnitaryGroup.IsHighestWeightRep a ξ → ‖(ξ g).trace‖ ≤ b
structure LocDat {E : Type} [Field E] [NumberField E] (w : Pl E) (R : Finset (GLv (Fin 2) w)) (ω : GLv (Fin 2) w) : Prop where
  le : AutomorphicRepresentationsGL.Iw w 2 ≤ Kw w 2
  op : IsOpen (AutomorphicRepresentationsGL.Iw w 2 : Set (GLv (Fin 2) w))
  isCosetTransversal₄ : IsCosetTransversal₂ (Kw w 2) (AutomorphicRepresentationsGL.Iw w 2) R
  three : 3 ≤ R.card
  nrm : ∀ k, k ∈ AutomorphicRepresentationsGL.Iw w 2 ↔ ω⁻¹ * k * ω ∈ AutomorphicRepresentationsGL.Iw w 2
  scal : ∀ k ∈ Kw w 2, ∀ c : Fv E w, k.val = c • 1 → k ∈ AutomorphicRepresentationsGL.Iw w 2
def IsIwahoriNewVector {E : Type} [Field E] [NumberField E] {w : Pl E} (R : Finset (GLv (Fin 2) w)) (ω : GLv (Fin 2) w)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] (π : GLv (Fin 2) w → Y →ₗ[ℂ] Y) (v : Y) : Prop :=
  v ≠ 0 ∧ (∀ k ∈ AutomorphicRepresentationsGL.Iw w 2, π k v = v) ∧ ∑ x ∈ R, π x v = 0 ∧ ∑ x ∈ R, π x (π ω v) = 0
def NewVectorSteinbergRefinement : Prop := ∀ (E : Fld) [NumberField E] (w : Pl E), ∃ R ω, LocDat w R ω ∧
  ∀ (ρ : Rp (GLv (Fin 2) w)) v, ρ.Good → IsIwahoriNewVector R ω (fun g => ρ.π g) v → ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector ρ α ∧ α 1 = (SymplecticTransfer.qv w : ℂ) * α 0
def GlobalNewVectorExists : Prop := AllK fun k _ _ => ∀ (w : Pl k) (hw : cP w ≠ w) R ω, IsLargeCMField k 2 → LocDat w R ω → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
  ∃ (l : AlgebraicWeight₂ (A0 k 1)) (D : DefiniteUnitaryForms₂ l) (y : D.M.Y), (∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m) ∧
    (∀ g ∈ U1 D.q, pG D.q w g ∈ AutomorphicRepresentationsGL.Iw w 2 → D.M.π g y = y) ∧ IsIwahoriNewVector R ω (fun g => D.M.π (jG D.q hw g)) y
def GlobalNewVectorConstituent : Prop := AllK fun k _ _ => ∀ (w : Pl k) (hw : cP w ≠ w) R ω (l : AlgebraicWeight₂ (A0 k 1)) (D : DefiniteUnitaryForms₂ l) (y : D.M.Y),
  (∀ g ∈ U1 D.q, pG D.q w g ∈ AutomorphicRepresentationsGL.Iw w 2 → D.M.π g y = y) → IsIwahoriNewVector R ω (fun g => D.M.π (jG D.q hw g)) y →
  ∃ (Y : Submodule ℂ D.M.Y) (lam : Pl k → Multiset ℂ), IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ D.Off Y {w, cP w} lam ∧
    ∃ ρ v, IsSplitLocalComponent D.q D.M Y w ρ ∧ IsIwahoriNewVector R ω (fun g => ρ.π g) v
theorem stPt_of (h1 : NewVectorSteinbergRefinement) (h2 : GlobalNewVectorExists) (h3 : GlobalNewVectorConstituent) : SemistableCompatibility.T.StPt := fun k _ _ w hB hw => by
  obtain ⟨R, ω, hd, hl⟩ := h1 k w
  obtain ⟨m₀, hm⟩ := h2 k w hw R ω hB hd
  refine ⟨m₀, fun m h => ?_⟩
  obtain ⟨l, D, y, a, b, c⟩ := hm m h
  obtain ⟨Y, lam, i1, i2, i3, ρ, v, i4, i5⟩ := h3 k w hw R ω l D y b c
  obtain ⟨α, e1, e2⟩ := hl ρ v i4.1 i5
  exact ⟨l, D, Y, lam, α, a, i1, i2, i3, ⟨ρ, i4, e1⟩, e2⟩
end PhiModuleTheory.F
end
end
section

open scoped Classical
open Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
noncomputable section
namespace PhiModuleTheory.F.IwahoriAtkinLehnerLocalData
variable {E : Type} [Field E] [NumberField E] {w : Pl E}

theorem iwahori_two_eq_iwahori : AutomorphicRepresentationsGL.Iw w 2 = HilbertGaloisRepresentation.IwahoriGL2 w := by
  unfold AutomorphicRepresentationsGL.Iw HilbertGaloisRepresentation.IwahoriGL2
  congr 1
  ext g
  simp [Fin.forall_fin_two]

theorem memIw {g : GLv (Fin 2) w} : g ∈ AutomorphicRepresentationsGL.Iw w 2 ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ∧ ‖g.val 1 0‖ < 1 := by
  rw [iwahori_two_eq_iwahori]; exact HilbertGaloisRepresentation.mem_iwahoriGL2

def atkinLehnerElement (w : Pl E) : GLv (Fin 2) w := HilbertGaloisRepresentation.mk2 0 1 (SymplecticTransfer.unif w).val 0 (by simp)
def atkinLehnerElementInv (w : Pl E) : GLv (Fin 2) w := HilbertGaloisRepresentation.mk2 0 ((SymplecticTransfer.unif w).val)⁻¹ 1 0 (by simp)
def upperUnipotentMatrix₂ (t : Fv E w) : GLv (Fin 2) w := HilbertGaloisRepresentation.mk2 1 t 0 1 (by simp)

theorem inv_atkinLehnerElement : (atkinLehnerElement w)⁻¹ = atkinLehnerElementInv w :=
  inv_eq_of_mul_eq_one_right (HilbertGaloisRepresentation.ext2 (by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement, atkinLehnerElementInv]) (by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement, atkinLehnerElementInv])
    (by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement, atkinLehnerElementInv]) (by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement, atkinLehnerElementInv]))

theorem torusElement_fundamentalWeight_zero : SymplecticTransfer.tμ 2 w (NonPolarizableAndCovers.fundamentalCoweight 2 0) = 1 :=
  HilbertGaloisRepresentation.ext2 (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight]) (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight]) (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight])
    (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight])

theorem torusCocharacter_two_eq_atkinLehner_sq : SymplecticTransfer.tμ 2 w (NonPolarizableAndCovers.fundamentalCoweight 2 2) = atkinLehnerElement w * atkinLehnerElement w :=
  HilbertGaloisRepresentation.ext2 (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight, HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement]) (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight, HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement])
    (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight, HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement]) (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight, HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement])

theorem torusCocharacter_one_eq_weyl_mul_atkinLehner : SymplecticTransfer.tμ 2 w (NonPolarizableAndCovers.fundamentalCoweight 2 1) = HilbertGaloisRepresentation.w0 w * atkinLehnerElement w :=
  HilbertGaloisRepresentation.ext2 (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight, HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement, HilbertGaloisRepresentation.w0]) (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight, HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement, HilbertGaloisRepresentation.w0])
    (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight, HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement, HilbertGaloisRepresentation.w0]) (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, NonPolarizableAndCovers.fundamentalCoweight, HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement, HilbertGaloisRepresentation.w0])

theorem atkinLehnerElement_sq_central (g : GLv (Fin 2) w) : atkinLehnerElement w * atkinLehnerElement w * g = g * (atkinLehnerElement w * atkinLehnerElement w) :=
  HilbertGaloisRepresentation.ext2 (by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement]; ring) (by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement]; ring) (by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement]; ring)
    (by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElement]; ring)


theorem det_conj (x k : GLv (Fin 2) w) : (x⁻¹ * k * x).val.det = k.val.det := by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm (det _) (det k.val), mul_assoc, ← det_mul,
    Units.inv_mul, det_one, mul_one]

theorem conj_mem {k : GLv (Fin 2) w} (hk : k ∈ AutomorphicRepresentationsGL.Iw w 2) : (atkinLehnerElement w)⁻¹ * k * atkinLehnerElement w ∈ AutomorphicRepresentationsGL.Iw w 2 := by
  obtain ⟨h1, hc⟩ := memIw.1 hk
  obtain ⟨⟨ha, hb, -, hd⟩, hdet⟩ := HilbertGaloisRepresentation.mem_K2.1 h1
  have hc' := (SymplecticTransfer.norm_lt_one_iff _).1 hc
  have q0 := SymplecticTransfer.residueCard_pos₃ w
  have qi := SymplecticTransfer.inv_residueCard_lt_one₂ w
  have nu := SymplecticTransfer.norm_unif w
  have u0 : (SymplecticTransfer.unif w).val ≠ 0 := Units.ne_zero _
  have e00 : (atkinLehnerElementInv w * k * atkinLehnerElement w).val 0 0 = k.val 1 1 := by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElementInv, atkinLehnerElement]; field_simp
  have e01 : (atkinLehnerElementInv w * k * atkinLehnerElement w).val 0 1 = ((SymplecticTransfer.unif w).val)⁻¹ * k.val 1 0 := by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElementInv, atkinLehnerElement]
  have e10 : (atkinLehnerElementInv w * k * atkinLehnerElement w).val 1 0 = k.val 0 1 * (SymplecticTransfer.unif w).val := by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElementInv, atkinLehnerElement]
  have e11 : (atkinLehnerElementInv w * k * atkinLehnerElement w).val 1 1 = k.val 0 0 := by simp [HilbertGaloisRepresentation.val_mul_fin_two_apply, atkinLehnerElementInv, atkinLehnerElement]
  have hdet' := det_conj (atkinLehnerElement w) k
  rw [inv_atkinLehnerElement] at hdet' ⊢
  refine memIw.2 ⟨HilbertGaloisRepresentation.mem_K2.2 ⟨⟨?_, ?_, ?_, ?_⟩, by rw [hdet', hdet]⟩, ?_⟩
  · rw [e00]; exact hd
  · rw [e01, norm_mul, norm_inv, nu, inv_inv]
    calc SymplecticTransfer.qv w * ‖k.val 1 0‖ ≤ SymplecticTransfer.qv w * (SymplecticTransfer.qv w)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ q0.ne'
  · rw [e10, norm_mul, nu]
    calc ‖k.val 0 1‖ * (SymplecticTransfer.qv w)⁻¹ ≤ 1 * (SymplecticTransfer.qv w)⁻¹ := by gcongr
      _ ≤ 1 := by rw [one_mul]; exact qi.le
  · rw [e11]; exact ha
  · rw [e10, norm_mul, nu]
    calc ‖k.val 0 1‖ * (SymplecticTransfer.qv w)⁻¹ ≤ 1 * (SymplecticTransfer.qv w)⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact qi

theorem mem_iwahori_iff_conj_atkinLehner_mem (k : GLv (Fin 2) w) : k ∈ AutomorphicRepresentationsGL.Iw w 2 ↔ (atkinLehnerElement w)⁻¹ * k * atkinLehnerElement w ∈ AutomorphicRepresentationsGL.Iw w 2 := by
  refine ⟨conj_mem, fun h => ?_⟩
  have hc := atkinLehnerElement_sq_central (w := w) k
  have e : (atkinLehnerElement w)⁻¹ * ((atkinLehnerElement w)⁻¹ * k * atkinLehnerElement w) * atkinLehnerElement w = k := by
    calc _ = (atkinLehnerElement w * atkinLehnerElement w)⁻¹ * (k * (atkinLehnerElement w * atkinLehnerElement w)) := by group
      _ = k := by rw [← hc]; group
  rw [← e]; exact conj_mem h

theorem longestWeylElement_notMem_iwahori : HilbertGaloisRepresentation.w0 w ∉ AutomorphicRepresentationsGL.Iw w 2 := fun h => by
  have := (memIw.1 h).2
  simp [HilbertGaloisRepresentation.w0] at this

theorem upperUnipotentMatrix_mem_iwahori {t : Fv E w} (ht : ‖t‖ ≤ 1) : upperUnipotentMatrix₂ t ∈ AutomorphicRepresentationsGL.Iw w 2 :=
  memIw.2 ⟨HilbertGaloisRepresentation.mem_K2.2 ⟨⟨by simp [upperUnipotentMatrix₂], by simpa [upperUnipotentMatrix₂] using ht, by simp [upperUnipotentMatrix₂], by simp [upperUnipotentMatrix₂]⟩,
    by simp [upperUnipotentMatrix₂, det_fin_two_of]⟩, by simp [upperUnipotentMatrix₂]⟩

theorem bruhat {k : GLv (Fin 2) w} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) (hn : k ∉ AutomorphicRepresentationsGL.Iw w 2) :
    ∃ u ∈ AutomorphicRepresentationsGL.Iw w 2, k⁻¹ * u * HilbertGaloisRepresentation.w0 w ∈ AutomorphicRepresentationsGL.Iw w 2 := by
  have hc : ¬ ‖k.val 1 0‖ < 1 := fun h => hn (memIw.2 ⟨hk, h⟩)
  have c1 : ‖k.val 1 0‖ = 1 := le_antisymm (HilbertGaloisRepresentation.ent hk 1 0) (not_lt.1 hc)
  have c0 : k.val 1 0 ≠ 0 := fun e => by simp [e] at c1
  have ht : ‖-(k.val 0 0 / k.val 1 0)‖ ≤ 1 := by rw [norm_neg, norm_div, c1, div_one]; exact HilbertGaloisRepresentation.ent hk 0 0
  have hu := upperUnipotentMatrix_mem_iwahori ht
  have hm : HilbertGaloisRepresentation.w0 w * (upperUnipotentMatrix₂ (-(k.val 0 0 / k.val 1 0)) * k) ∈ AutomorphicRepresentationsGL.Iw w 2 := by
    refine memIw.2 ⟨mul_mem HilbertGaloisRepresentation.w0_K (mul_mem (memIw.1 hu).1 hk), ?_⟩
    rw [HilbertGaloisRepresentation.weyl_mul_entry_one_zero, HilbertGaloisRepresentation.val_mul_fin_two_apply]
    simp only [upperUnipotentMatrix₂, HilbertGaloisRepresentation.mkFinTwo_val, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      one_mul]
    rw [neg_mul, div_mul_cancel₀ _ c0, add_neg_cancel, norm_zero]
    exact one_pos
  refine ⟨_, inv_mem hu, ?_⟩
  have e : k⁻¹ * (upperUnipotentMatrix₂ (-(k.val 0 0 / k.val 1 0)))⁻¹ * HilbertGaloisRepresentation.w0 w =
      (HilbertGaloisRepresentation.w0 w * (upperUnipotentMatrix₂ (-(k.val 0 0 / k.val 1 0)) * k))⁻¹ := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, HilbertGaloisRepresentation.w0_inv, mul_assoc]
  rw [e]; exact inv_mem hm

def IwahoriTransversal (w : Pl E) : Finset (GLv (Fin 2) w) := Finset.univ.image fun o : Option (HilbertGaloisRepresentation.ResidueRepresentatives₂ w) => (HilbertGaloisRepresentation.rp o).1

theorem cosetRepresentative_injective : Function.Injective fun o : Option (HilbertGaloisRepresentation.ResidueRepresentatives₂ w) => (HilbertGaloisRepresentation.rp o).1 := fun _ _ e =>
  HilbertGaloisRepresentation.bijective_rp.1 (congrArg (fun x : SymplecticTransfer.IntegralGLSubgroup w (Fin 2) => (x : HilbertGaloisRepresentation.IwahoriCosetSpace₂ w)) (Subtype.ext e))

theorem trv_iwahoriTransversal : IsCosetTransversal₂ (UnitaryTraceFormula.Kw w 2) (AutomorphicRepresentationsGL.Iw w 2) (IwahoriTransversal w) := by
  refine ⟨fun r hr => ?_, fun k hk => ?_⟩
  · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hr
    exact (HilbertGaloisRepresentation.rp o).2
  · obtain ⟨o, ho⟩ := HilbertGaloisRepresentation.bijective_rp.2 (((⟨k, hk⟩ : SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) : HilbertGaloisRepresentation.IwahoriCosetSpace₂ w)
    have ho' : ((HilbertGaloisRepresentation.rp o : SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : HilbertGaloisRepresentation.IwahoriCosetSpace₂ w) = ((⟨k, hk⟩ : SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : HilbertGaloisRepresentation.IwahoriCosetSpace₂ w) := ho
    refine ⟨(HilbertGaloisRepresentation.rp o).1, ⟨Finset.mem_image.2 ⟨o, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have h : (HilbertGaloisRepresentation.rp o).1⁻¹ * k ∈ HilbertGaloisRepresentation.IwahoriGL2 w := (HilbertGaloisRepresentation.iwahoriCoset_eq_iff (a := HilbertGaloisRepresentation.rp o) (b := ⟨k, hk⟩)).1 ho'
      rw [iwahori_two_eq_iwahori]; exact h
    · rintro r ⟨hr, hi⟩
      obtain ⟨o', -, rfl⟩ := Finset.mem_image.1 hr
      rw [iwahori_two_eq_iwahori] at hi
      have e : ((HilbertGaloisRepresentation.rp o' : SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : HilbertGaloisRepresentation.IwahoriCosetSpace₂ w) = ((HilbertGaloisRepresentation.rp o : SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : HilbertGaloisRepresentation.IwahoriCosetSpace₂ w) := by
        rw [ho']; exact (HilbertGaloisRepresentation.iwahoriCoset_eq_iff (a := HilbertGaloisRepresentation.rp o') (b := ⟨k, hk⟩)).2 hi
      have e2 : o' = o := HilbertGaloisRepresentation.bijective_rp.1 e
      rw [e2]

theorem three_le_card_iwahoriTransversal : 3 ≤ (IwahoriTransversal w).card := by
  rw [IwahoriTransversal, Finset.card_image_of_injective _ cosetRepresentative_injective, Finset.card_univ, Fintype.card_option, Fintype.card_coe]
  have h1 := HilbertGaloisRepresentation.residueRepresentatives_spec (v := w)
  have h2 := SymplecticTransfer.two_le_residueCard₃ w
  have : (2 : ℝ) ≤ (HilbertGaloisRepresentation.ResidueRepresentatives₂ w).card := h1.1 ▸ h2
  have : 2 ≤ (HilbertGaloisRepresentation.ResidueRepresentatives₂ w).card := by exact_mod_cast this
  omega

theorem locDat : PhiModuleTheory.F.LocDat w (IwahoriTransversal w) (atkinLehnerElement w) where
  le := fun _ h => (memIw.1 h).1
  op := by rw [iwahori_two_eq_iwahori]; exact HilbertGaloisRepresentation.isOpen_Iw₂
  isCosetTransversal₄ := trv_iwahoriTransversal
  three := three_le_card_iwahoriTransversal
  nrm := mem_iwahori_iff_conj_atkinLehner_mem
  scal := fun k hk c e => memIw.2 ⟨hk, by rw [e]; simp⟩

end PhiModuleTheory.F.IwahoriAtkinLehnerLocalData
end
end
section

open scoped Classical
open AutomorphicComparison (Rp)
noncomputable section
namespace PhiModuleTheory.F.IwahoriTraceSums
variable {G : Type} [Group G] (ρ : Rp G) {I : Subgroup G} {y : ρ.Y}

theorem pi_mul (a b : G) (z : ρ.Y) : ρ.π (a * b) z = ρ.π a (ρ.π b z) := by
  rw [map_mul]; rfl

theorem out_eq (hy : ∀ k ∈ I, ρ.π k y = y) {c : G ⧸ I} {g : G} (h : (g : G ⧸ I) = c) :
    ρ.π c.out y = ρ.π g y := by
  have hk : g⁻¹ * c.out ∈ I := QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', h])
  have e : c.out = g * (g⁻¹ * c.out) := by group
  rw [e, pi_mul, hy _ hk]

theorem hk_eq_of_central (hy : ∀ k ∈ I, ρ.π k y = y) {z : G} (hz : ∀ g, z * g = g * z) :
    UnitaryBaseChange.hk ρ I z y = ρ.π z y := by
  have e : UnitaryTraceComparison.dc I z = {((z : G) : G ⧸ I)} := by
    ext c
    simp only [UnitaryTraceComparison.dc, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine QuotientGroup.eq.2 ?_
      rw [← hz u]
      have e2 : (z * u)⁻¹ * z = u⁻¹ := by group
      rw [e2]; exact inv_mem hu
    · rintro rfl
      exact ⟨1, one_mem _, by rw [one_mul]⟩
  rw [UnitaryBaseChange.hk, e, finsum_mem_singleton]
  exact out_eq ρ hy rfl

theorem hecke_one_apply_of_fixed (hy : ∀ k ∈ I, ρ.π k y = y) : UnitaryBaseChange.hk ρ I 1 y = y := by
  rw [hk_eq_of_central ρ hy (fun g => by group), map_one]; rfl


section sw
variable {K : Subgroup G} {R : Finset G} {s ω : G}

theorem doubleCoset_eq_image_transversal (hIK : I ≤ K) (tr : PhiModuleTheory.F.IsCosetTransversal₂ K I R) (hn : ∀ k, k ∈ I ↔ ω⁻¹ * k * ω ∈ I) (hs : s ∉ I)
    (bruhat : ∀ k ∈ K, k ∉ I → ∃ u ∈ I, k⁻¹ * u * s ∈ I) (hsK : s ∈ K) :
    UnitaryTraceComparison.dc I (s * ω) = ((R.filter (· ∉ I)).image fun x => ((x * ω : G) : G ⧸ I) : Set (G ⧸ I)) := by
  ext c
  simp only [UnitaryTraceComparison.dc, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, ⟨hx, hxi⟩, -⟩ := tr.2 (u * s) (mul_mem (hIK hu) hsK)
    refine ⟨x, ⟨hx, fun h => hs ?_⟩, QuotientGroup.eq.2 ?_⟩
    · have e : s = u⁻¹ * (x * (x⁻¹ * (u * s))) := by group
      rw [e]; exact mul_mem (inv_mem hu) (mul_mem h hxi)
    · have e : (x * ω)⁻¹ * (u * (s * ω)) = ω⁻¹ * (x⁻¹ * (u * s)) * ω := by group
      rw [e]; exact (hn _).1 hxi
  · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
    obtain ⟨u, hu, h⟩ := bruhat x (tr.1 x hx) hxi
    refine ⟨u, hu, QuotientGroup.eq.2 ?_⟩
    have e : (x * ω)⁻¹ * (u * (s * ω)) = ω⁻¹ * (x⁻¹ * u * s) * ω := by group
    rw [e]; exact (hn _).1 h

theorem hk_mul_eq_sum_filter (hy : ∀ k ∈ I, ρ.π k y = y) (hIK : I ≤ K) (tr : PhiModuleTheory.F.IsCosetTransversal₂ K I R)
    (hn : ∀ k, k ∈ I ↔ ω⁻¹ * k * ω ∈ I) (hs : s ∉ I) (bruhat : ∀ k ∈ K, k ∉ I → ∃ u ∈ I, k⁻¹ * u * s ∈ I)
    (hsK : s ∈ K) : UnitaryBaseChange.hk ρ I (s * ω) y = ∑ x ∈ R.filter (· ∉ I), ρ.π x (ρ.π ω y) := by
  rw [UnitaryBaseChange.hk, doubleCoset_eq_image_transversal hIK tr hn hs bruhat hsK, finsum_mem_coe_finset, Finset.sum_image]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [out_eq ρ hy rfl, pi_mul]
  · intro x hx x' hx' e
    have hx1 := (Finset.mem_filter.1 hx).1
    have hx2 := (Finset.mem_filter.1 hx').1
    have h1 : x⁻¹ * x' ∈ I := by
      have h := QuotientGroup.eq.1 e
      have e2 : (x * ω)⁻¹ * (x' * ω) = ω⁻¹ * (x⁻¹ * x') * ω := by group
      rw [e2] at h; exact (hn _).2 h
    obtain ⟨r, -, hu⟩ := tr.2 x' (tr.1 x' hx2)
    have a1 := hu x ⟨hx1, h1⟩
    have a2 := hu x' ⟨hx2, by rw [inv_mul_cancel]; exact one_mem _⟩
    rw [a1, a2]

theorem sum_in (hy : ∀ k ∈ I, ρ.π k y = y) (tr : PhiModuleTheory.F.IsCosetTransversal₂ K I R) :
    ∑ x ∈ R.filter (· ∈ I), ρ.π x y = y := by
  obtain ⟨r, ⟨hr, hr1⟩, hu⟩ := tr.2 1 (one_mem _)
  have hrI : r ∈ I := by rw [mul_one] at hr1; simpa using inv_mem hr1
  have e : R.filter (· ∈ I) = {r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxi⟩
      exact hu x ⟨hx, by rw [mul_one]; exact inv_mem hxi⟩
    · rintro rfl
      exact ⟨hr, hrI⟩
  rw [e, Finset.sum_singleton]
  exact hy r hrI

theorem sum_out (hy : ∀ k ∈ I, ρ.π k y = y) (tr : PhiModuleTheory.F.IsCosetTransversal₂ K I R) :
    ∑ x ∈ R.filter (· ∉ I), ρ.π x y = ∑ x ∈ R, ρ.π x y - y := by
  rw [← Finset.sum_filter_add_sum_filter_not R (· ∈ I), sum_in ρ hy tr]
  abel
end sw

end PhiModuleTheory.F.IwahoriTraceSums
end
end
section

open scoped Classical
open AutomorphicComparison (Rp)
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace PhiModuleTheory.F.IwahoriHeckeEigenvector

theorem heckeEigenvalue_one_eq {E : Type} [Field E] [NumberField E] (w : Pl E) (α : Fin 2 → ℂ) :
    NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight 2 1) = (SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * α 0 := by
  simp [NonPolarizableAndCovers.refinementEigenvalue, NonPolarizableAndCovers.fundamentalCoweight, AutomorphicRepresentationsGL.rhoB]
  norm_num

theorem heckeEigenvalue_two_eq_mul {E : Type} [Field E] [NumberField E] (w : Pl E) (α : Fin 2 → ℂ) :
    NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight 2 2) = α 0 * α 1 := by
  simp [NonPolarizableAndCovers.refinementEigenvalue, NonPolarizableAndCovers.fundamentalCoweight, AutomorphicRepresentationsGL.rhoB, Fin.sum_univ_two, Fin.prod_univ_two]
  norm_num


theorem alpha_rel {E : Type} [Field E] [NumberField E] (w : Pl E) (α : Fin 2 → ℂ) (c : ℂ) (h0 : α 0 ≠ 0)
    (h1 : -c = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight 2 1)) (h2 : c ^ 2 = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight 2 2)) : α 1 = (SymplecticTransfer.qv w : ℂ) * α 0 := by
  rw [heckeEigenvalue_one_eq] at h1
  rw [heckeEigenvalue_two_eq_mul] at h2
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w)
  have hh : (SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * (SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) = SymplecticTransfer.qv w := by
    rw [← Complex.cpow_add _ _ hq]; norm_num
  have e : α 0 * α 1 = α 0 * ((SymplecticTransfer.qv w : ℂ) * α 0) := by
    rw [← h2, show c = -((SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * α 0) by linear_combination -h1]
    linear_combination α 0 ^ 2 * hh
  exact mul_left_cancel₀ h0 e

section eig
variable {G : Type} [Group G] (ρ : Rp G) (I : Subgroup G) (R : Finset G) (ω : G)

def IwahoriNewSubspace : Submodule ℂ ρ.Y where
  carrier := {y | (∀ k ∈ I, ρ.π k y = y) ∧ ∑ x ∈ R, ρ.π x y = 0 ∧ ∑ x ∈ R, ρ.π x (ρ.π ω y) = 0}
  add_mem' := fun {a b} ha hb => ⟨fun k hk => by rw [map_add, ha.1 k hk, hb.1 k hk],
    by simp only [map_add, Finset.sum_add_distrib, ha.2.1, hb.2.1, add_zero],
    by simp only [map_add, Finset.sum_add_distrib, ha.2.2, hb.2.2, add_zero]⟩
  zero_mem' := ⟨fun k _ => map_zero _, by simp, by simp⟩
  smul_mem' := fun c a ha => ⟨fun k hk => by rw [map_smul, ha.1 k hk],
    by simp only [map_smul, ← Finset.smul_sum, ha.2.1, smul_zero],
    by simp only [map_smul, ← Finset.smul_sum, ha.2.2, smul_zero]⟩

theorem pi_mul (a b : G) (z : ρ.Y) : ρ.π (a * b) z = ρ.π a (ρ.π b z) := by
  rw [map_mul]; rfl

theorem maps (hz : ∀ g, ω * ω * g = g * (ω * ω)) (hn : ∀ k, k ∈ I ↔ ω⁻¹ * k * ω ∈ I) :
    ∀ y ∈ IwahoriNewSubspace ρ I R ω, ρ.π ω y ∈ IwahoriNewSubspace ρ I R ω := by
  rintro y ⟨h1, h2, h3⟩
  refine ⟨fun k hk => ?_, h3, ?_⟩
  · have e : k * ω = ω * (ω⁻¹ * k * ω) := by group
    rw [← pi_mul, e, pi_mul, h1 _ ((hn k).1 hk)]
  · have e : ∀ x ∈ R, ρ.π x (ρ.π ω (ρ.π ω y)) = ρ.π (ω * ω) (ρ.π x y) := fun x _ => by
      rw [← pi_mul, ← pi_mul, ← pi_mul, hz x, mul_assoc]
    rw [Finset.sum_congr rfl e, ← map_sum, h2, map_zero]

theorem exists_eig (hz : ∀ g, ω * ω * g = g * (ω * ω)) (hn : ∀ k, k ∈ I ↔ ω⁻¹ * k * ω ∈ I)
    (W₀ : Submodule ℂ ρ.Y) (hf : FiniteDimensional ℂ W₀) (hW₀ : ∀ ξ, (∀ j ∈ I, ρ.π j ξ = ξ) → ξ ∈ W₀)
    (v : ρ.Y) (hv : v ≠ 0 ∧ (∀ k ∈ I, ρ.π k v = v) ∧ ∑ x ∈ R, ρ.π x v = 0 ∧ ∑ x ∈ R, ρ.π x (ρ.π ω v) = 0) :
    ∃ (y : ρ.Y) (c : ℂ), y ≠ 0 ∧ (∀ k ∈ I, ρ.π k y = y) ∧ ∑ x ∈ R, ρ.π x y = 0 ∧ ρ.π ω y = c • y ∧ c ≠ 0 := by
  have hle : IwahoriNewSubspace ρ I R ω ≤ W₀ := fun y hy => hW₀ y hy.1
  have : FiniteDimensional ℂ (IwahoriNewSubspace ρ I R ω) := Submodule.finiteDimensional_of_le hle
  have : Nontrivial (IwahoriNewSubspace ρ I R ω) := ⟨⟨⟨v, hv.2⟩, 0, fun e => hv.1 (congrArg Subtype.val e)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((ρ.π ω).restrict (maps ρ I R ω hz hn))
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  have e : ρ.π ω y.1 = c • y.1 := congrArg Subtype.val hy.apply_eq_smul
  have y0 : y.1 ≠ 0 := fun e0 => hy.2 (Subtype.ext e0)
  refine ⟨y.1, c, y0, y.2.1, y.2.2.1, e, fun c0 => y0 ?_⟩
  have e2 : y.1 = ρ.π ω⁻¹ (ρ.π ω y.1) := by rw [← pi_mul, inv_mul_cancel, map_one]; rfl
  rw [e2, e, c0, zero_smul, map_zero]
end eig

end PhiModuleTheory.F.IwahoriHeckeEigenvector
end
end
section

open scoped Classical
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace PhiModuleTheory.F

theorem newVectorSteinbergRefinement₂ (h : UnitaryTraceFormula.SpectralInputs) (hl : NonPolarizableAndCovers.IwahoriRefinements) : NewVectorSteinbergRefinement := fun E _ w => by
  refine ⟨IwahoriAtkinLehnerLocalData.IwahoriTransversal w, IwahoriAtkinLehnerLocalData.atkinLehnerElement w, IwahoriAtkinLehnerLocalData.locDat, fun ρ v hg hv => ?_⟩
  obtain ⟨hI, hHL, -, -, -, -, -, hLOC, -⟩ := h
  have hOS : UnitaryTraceFormula.LocalOrbitalIntegralBasics := hI.2.2.1
  obtain ⟨-, hadm⟩ := (hLOC hOS hHL E 2 w (by norm_num) ρ hg).1
  obtain ⟨W₀, hf, hW₀⟩ := hadm (AutomorphicRepresentationsGL.Iw w 2) IwahoriAtkinLehnerLocalData.locDat.op
  obtain ⟨y, c, y0, hy, hs, hω, -⟩ := IwahoriHeckeEigenvector.exists_eig ρ (AutomorphicRepresentationsGL.Iw w 2) (IwahoriAtkinLehnerLocalData.IwahoriTransversal w) (IwahoriAtkinLehnerLocalData.atkinLehnerElement w)
    IwahoriAtkinLehnerLocalData.atkinLehnerElement_sq_central IwahoriAtkinLehnerLocalData.mem_iwahori_iff_conj_atkinLehner_mem W₀ hf hW₀ v hv
  have hyf : y ∈ UnitaryBaseChange.fx ρ (AutomorphicRepresentationsGL.Iw w 2) := (Representation.mem_invariants _ _).2 fun g => hy g.1 g.2
  let cc : ℕ → ℂ := fun k => if k = 0 then 1 else if k = 1 then -c else c ^ 2
  have hcc : ∀ k ≤ 2, UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w 2) (SymplecticTransfer.tμ 2 w (NonPolarizableAndCovers.fundamentalCoweight 2 k)) y = cc k • y := by
    intro k hk
    interval_cases k
    · rw [IwahoriAtkinLehnerLocalData.torusElement_fundamentalWeight_zero, IwahoriTraceSums.hecke_one_apply_of_fixed ρ hy]; simp [cc]
    · rw [IwahoriAtkinLehnerLocalData.torusCocharacter_one_eq_weyl_mul_atkinLehner, IwahoriTraceSums.hk_mul_eq_sum_filter ρ hy IwahoriAtkinLehnerLocalData.locDat.le IwahoriAtkinLehnerLocalData.trv_iwahoriTransversal IwahoriAtkinLehnerLocalData.mem_iwahori_iff_conj_atkinLehner_mem IwahoriAtkinLehnerLocalData.longestWeylElement_notMem_iwahori
        (fun k hk hn => IwahoriAtkinLehnerLocalData.bruhat hk hn) HilbertGaloisRepresentation.w0_K, hω]
      simp_rw [map_smul]
      rw [← Finset.smul_sum, IwahoriTraceSums.sum_out ρ hy IwahoriAtkinLehnerLocalData.trv_iwahoriTransversal, hs]
      simp [cc]
    · rw [IwahoriAtkinLehnerLocalData.torusCocharacter_two_eq_atkinLehner_sq, IwahoriTraceSums.hk_eq_of_central ρ hy IwahoriAtkinLehnerLocalData.atkinLehnerElement_sq_central, IwahoriTraceSums.pi_mul, hω, map_smul, hω, smul_smul]
      simp [cc, sq]
  obtain ⟨α, hα, hαc⟩ := (hl E w 2 ρ (by norm_num) hg).2.1 y hyf y0 cc hcc
  refine ⟨α, hα, IwahoriHeckeEigenvector.alpha_rel w α c (hα.1 0) ?_ ?_⟩
  · simpa [cc] using hαc 1 (by norm_num)
  · simpa [cc] using hαc 2 (by norm_num)

end PhiModuleTheory.F
end
end
section

noncomputable section
namespace PhiModuleTheory.F.CosetImageCardinality
section grp
variable {G H : Type} [Group G] [Group H] {j : H →* G} {p : G →* H}

def bb (j : H →* G) (p : G →* H) (g : G) : G := (j (p g))⁻¹ * g

theorem proj_complementFactor_eq_one (pj : ∀ a, p (j a) = a) (g : G) : p (bb j p g) = 1 := by
  simp [bb, pj]

theorem eq_section_proj_mul_complementFactor (g : G) : g = j (p g) * bb j p g := by
  simp [bb]

theorem bb_conj_eq (pj : ∀ a, p (j a) = a) (comm : ∀ a b, p b = 1 → j a * b = b * j a) (ω : H) (g : G) :
    bb j p ((j ω)⁻¹ * g * j ω) = bb j p g := by
  have hc := comm ω (bb j p g) (proj_complementFactor_eq_one pj g)
  have e : (j ω)⁻¹ * g * j ω = j (ω⁻¹ * p g * ω) * bb j p g := by
    conv_lhs => rw [eq_section_proj_mul_complementFactor (j := j) (p := p) g]
    rw [map_mul, map_mul, map_inv, mul_assoc _ _ (j ω), mul_assoc (j (p g)), ← hc]
    group
  rw [e]
  show (j (p (j _ * bb j p g)))⁻¹ * (j _ * bb j p g) = bb j p g
  rw [map_mul, pj, proj_complementFactor_eq_one pj, mul_one]
  group

variable {K : Subgroup G} {Kw Iw : Subgroup H}

theorem mem_I_iff (hK : ∀ a ∈ Kw, j a ∈ K) (hle : Iw ≤ Kw) (g : G) :
    g ∈ K ⊓ Iw.comap p ↔ bb j p g ∈ K ∧ p g ∈ Iw := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mul_mem (inv_mem (hK _ (hle h2))) h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [eq_section_proj_mul_complementFactor (j := j) (p := p) g]
    exact mul_mem (hK _ (hle h2)) h1

theorem nrm_I (pj : ∀ a, p (j a) = a) (comm : ∀ a b, p b = 1 → j a * b = b * j a) (hK : ∀ a ∈ Kw, j a ∈ K)
    (hle : Iw ≤ Kw) (ω : H) (nrm : ∀ k, k ∈ Iw ↔ ω⁻¹ * k * ω ∈ Iw) (k : G) :
    k ∈ K ⊓ Iw.comap p ↔ (j ω)⁻¹ * k * j ω ∈ K ⊓ Iw.comap p := by
  rw [mem_I_iff hK hle, mem_I_iff hK hle, bb_conj_eq pj comm, nrm (p k)]
  simp [map_mul, map_inv, pj]

theorem j_inj (pj : ∀ a, p (j a) = a) : Function.Injective j := fun a b e => by
  rw [← pj a, ← pj b, e]

theorem trv_image [DecidableEq G] (pj : ∀ a, p (j a) = a) (hK : ∀ a ∈ Kw, j a ∈ K) (hpK : ∀ k ∈ K, p k ∈ Kw) {R : Finset H}
    (h : IsCosetTransversal₂ Kw Iw R) : IsCosetTransversal₂ K (K ⊓ Iw.comap p) (R.image j) := by
  refine ⟨fun r hr => ?_, fun k hk => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
    exact hK _ (h.1 x hx)
  · obtain ⟨x, ⟨hx, hxk⟩, hu⟩ := h.2 (p k) (hpK k hk)
    refine ⟨j x, ⟨Finset.mem_image_of_mem _ hx, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (hK _ (h.1 x hx))) hk, ?_⟩⟩, ?_⟩
    · show p ((j x)⁻¹ * k) ∈ Iw
      rw [map_mul, map_inv, pj]; exact hxk
    · rintro r ⟨hr, hr1⟩
      have hr2 := (Subgroup.mem_inf.1 hr1).2
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hr
      have : p ((j x')⁻¹ * k) ∈ Iw := hr2
      rw [map_mul, map_inv, pj] at this
      rw [hu x' ⟨hx', this⟩]

theorem sum_image_j {inst : DecidableEq G} {V : Type} [AddCommMonoid V] (pj : ∀ a, p (j a) = a) (R : Finset H)
    (f : G → V) : ∑ x ∈ @Finset.image H G inst j R, f x = ∑ x ∈ R, f (j x) :=
  Finset.sum_image fun a _ b _ e => j_inj pj e

theorem card_map [DecidableEq G] (pj : ∀ a, p (j a) = a) (R : Finset H) : (R.image j).card = R.card :=
  Finset.card_image_of_injective _ (j_inj pj)

end grp
end PhiModuleTheory.F.CosetImageCardinality
end
end
section

open scoped Matrix Classical
noncomputable section
namespace PhiModuleTheory.F.ProductHomTrace
section pih
variable {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J] {d : J → ℕ}

theorem piHom_one_of (τ : ∀ j, Γ →* WeilDeligneTheory.Mat (d j) ℂ) (g : Γ) (h : ∀ j, τ j g = 1) : DefiniteUnitaryGroup.piHom τ g = 1 := by
  have e : DefiniteUnitaryGroup.piHom τ g = DefiniteUnitaryGroup.piHom τ 1 := by
    ext a b
    show (∏ j, τ j g (a j) (b j)) = ∏ j, τ j 1 (a j) (b j)
    simp only [h, map_one]
  rw [e, map_one]

theorem trace_piHom (τ : ∀ j, Γ →* WeilDeligneTheory.Mat (d j) ℂ) (g : Γ) :
    (DefiniteUnitaryGroup.piHom τ g).trace = ∏ j, (τ j g).trace := by
  simp only [Matrix.trace, Matrix.diag]
  show ∑ a : (∀ j, Fin (d j)), ∏ j, τ j g (a j) (a j) = _
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem norm_trace_le (τ : ∀ j, Γ →* WeilDeligneTheory.Mat (d j) ℂ) (g : Γ) (b : J → ℝ)
    (h : ∀ j, ‖(τ j g).trace‖ ≤ b j) : ‖(DefiniteUnitaryGroup.piHom τ g).trace‖ ≤ ∏ j, b j := by
  rw [trace_piHom, norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => h j

end pih

theorem card_ge {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (d : J → ℕ) (m : ℕ) (h : ∀ j, m ≤ d j) :
    m ≤ Fintype.card (∀ j, Fin (d j)) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact (h j₀).trans (Nat.le_of_dvd (Finset.prod_pos fun j _ => hm.trans_le (h j))
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j₀)))

theorem scal_of_map {K L : Type} [Field K] [Field L] (f : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) (c : L)
    (h : M.map f = c • 1) : ∃ c' : K, M = c' • 1 := by
  have e : ∀ i j, f (M i j) = (c • (1 : Matrix (Fin 2) (Fin 2) L)) i j := fun i j => by
    rw [← h]; rfl
  have h01 : M 0 1 = 0 := f.injective (by rw [e]; simp)
  have h10 : M 1 0 = 0 := f.injective (by rw [e]; simp)
  have h11 : M 1 1 = M 0 0 := f.injective (by rw [e, e]; simp)
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]

end PhiModuleTheory.F.ProductHomTrace
end
end
section

open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.F.BoundedTraceDichotomy
open PhiModuleTheory.F.ProductHomTrace PhiModuleTheory.F.FiniteOrderDichotomy
variable {k : Fld} [NumberField k] [IsCMField k] (q : HermitianMatrixFrame (A0 k 1)) (qe : q.e = e0 k (1 + 1))
include qe

theorem e_rat (γ : UnitaryBaseChange.UnitarySubgroupOfUnits (StandardMatrixAlgebra k (1 + 1))) : (q.e (rationalUnitaryInclusion γ).1).val = γ.1.val.map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := by
  rw [qe]; exact e0_rat γ.1

theorem pG_ratU_val (w : Pl k) (γ : UnitaryBaseChange.UnitarySubgroupOfUnits (StandardMatrixAlgebra k (1 + 1))) :
    (pG q w (rationalUnitaryInclusion γ)).val = γ.1.val.map ((AutomorphicRepresentationsGL.ev w).comp (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k))) := by
  show (q.e (rationalUnitaryInclusion γ).1).val.map (AutomorphicRepresentationsGL.ev w) = _
  rw [e_rat q qe]; rfl

theorem center_of (γ : UnitaryBaseChange.UnitarySubgroupOfUnits (StandardMatrixAlgebra k (1 + 1))) (c : k) (h : γ.1.val = c • 1) :
    rationalUnitaryInclusion γ ∈ Subgroup.center (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (1 + 1))) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  apply q.e.injective
  show q.e (g.1 * (rationalUnitaryInclusion γ).1) = q.e ((rationalUnitaryInclusion γ).1 * g.1)
  rw [map_mul, map_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, e_rat q qe, h, map_scal, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

theorem scalar_mem_iwahori {w : Pl k} {R ω} (hd : LocDat w R ω) (γ : UnitaryBaseChange.UnitarySubgroupOfUnits (StandardMatrixAlgebra k (1 + 1))) (c : k) (h : γ.1.val = c • 1)
    (hK : rationalUnitaryInclusion γ ∈ U1 q) : pG q w (rationalUnitaryInclusion γ) ∈ AutomorphicRepresentationsGL.Iw w 2 :=
  hd.scal _ (((mem_U1 q).1 hK) w) _ (by rw [pG_ratU_val q qe, h, map_scal])

theorem finite_order_or_trace_bounded (hC : GL2HighestWeightCharacters) {w : Pl k} {R ω} (hd : LocDat w R ω) (l : ℕ → AlgebraicWeight₂ (A0 k 1))
    (hl : ∀ (m : ℕ) τ, (l m).a τ 0 = m ∧ (l m).a τ 1 = -m) (γ : UnitaryBaseChange.UnitarySubgroupOfUnits (StandardMatrixAlgebra k (1 + 1))) (hγ : IsOfFinOrder γ) :
    ((∀ m, (l m).ρ γ = 1) ∧ rationalUnitaryInclusion γ ∈ Subgroup.center (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (1 + 1))) ∧
      (rationalUnitaryInclusion γ ∈ U1 q → rationalUnitaryInclusion γ ∈ U1 q ⊓ (AutomorphicRepresentationsGL.Iw w 2).comap (pG q w))) ∨
    ∃ c : ℝ, ∀ m, ‖((l m).ρ γ).trace‖ ≤ c := by
  by_cases hs : ∃ c : k, γ.1.val = c • 1
  · obtain ⟨c, hc⟩ := hs
    left
    refine ⟨fun m => ?_, center_of q qe γ c hc, fun hK => Subgroup.mem_inf.2 ⟨hK, scalar_mem_iwahori q qe hd γ c hc hK⟩⟩
    show DefiniteUnitaryGroup.piHom _ γ = 1
    refine piHom_one_of _ γ fun i => ?_
    show (l m).ξ i ((A0 k 1).gl i γ.1) = 1
    refine (hC.1 m ((l m).d i) ((l m).a ((A0 k 1).φ i)) ((l m).ξ i) (hl m _).1 (hl m _).2 ((l m).hw i)).2 _
      (AutomorphicRepresentationsGL.coE i c) ?_
    show γ.1.val.map (AutomorphicRepresentationsGL.coE i) = _
    rw [hc, map_scal]
  · right
    push Not at hs
    have ns : ∀ i : (A0 k 1).I, ∀ c : ℂ, ((A0 k 1).gl i γ.1).val ≠ c • 1 := fun i c e => by
      obtain ⟨c', h'⟩ := scal_of_map (AutomorphicRepresentationsGL.coE i) γ.1.val c e
      exact hs c' h'
    have fo : ∀ i, IsOfFinOrder ((A0 k 1).gl i γ.1) := fun i =>
      (((A0 k 1).gl i).comp (UnitaryBaseChange.UnitarySubgroupOfUnits (StandardMatrixAlgebra k (1 + 1))).subtype).isOfFinOrder hγ
    choose b hb0 hb using fun i => hC.2 _ (fo i) (ns i)
    exact ⟨∏ i, b i, fun m => norm_trace_le (fun i => ((l m).ξ i).comp (((A0 k 1).gl i).comp
      (UnitaryBaseChange.UnitarySubgroupOfUnits (StandardMatrixAlgebra k (1 + 1))).subtype)) γ b fun i =>
        hb i m ((l m).d i) ((l m).a ((A0 k 1).φ i)) ((l m).ξ i) (hl m _).1 (hl m _).2 ((l m).hw i)⟩

end PhiModuleTheory.F.BoundedTraceDichotomy
end
end
section

open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.F
open PhiModuleTheory.F.CosetImageCardinality PhiModuleTheory.F.ProductHomTrace PhiModuleTheory.F.FiniteOrderDichotomy PhiModuleTheory.F.BoundedTraceDichotomy

namespace IwahoriNewVectorExistence
theorem fin_step {k : Fld} [NumberField k] [IsCMField k] (q : HermitianMatrixFrame (A0 k 1)) {w : Pl k} (hw : cP w ≠ w) {R ω}
    (hd : LocDat w R ω) (SA : SoftAt (A0 k 1)) (l : AlgebraicWeight₂ (A0 k 1)) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (1 + 1))))
    (i : M.Y →ₗ[ℂ] (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (1 + 1)) → (∀ i, Fin (l.d i)) → ℂ)) (af : IsAlgebraicAutomorphicForms M l i)
    (F : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (1 + 1)) → (∀ i, Fin (l.d i)) → ℂ) (F0 : F ≠ 0) (Fa : ∀ γ g, F (rationalUnitaryInclusion γ * g) = l.ρ γ *ᵥ F g)
    (Fr : ∀ u ∈ U1 q ⊓ (AutomorphicRepresentationsGL.Iw w 2).comap (pG q w), ∀ g, F (g * u) = F g)
    (Fs : ∀ g, ∑ x ∈ R, F (g * jG q hw x) = 0) (Fw : ∀ g, ∑ x ∈ R, F (g * jG q hw x * jG q hw ω) = 0) :
    ∃ y, (∀ g ∈ U1 q, pG q w g ∈ AutomorphicRepresentationsGL.Iw w 2 → M.π g y = y) ∧ IsIwahoriNewVector R ω (fun g => M.π (jG q hw g)) y := by
  have sp := UnitaryTraceFormula.SplitPlaceFrame.spl q hw
  have oI : IsOpen ((U1 q ⊓ (AutomorphicRepresentationsGL.Iw w 2).comap (pG q w) : Subgroup _) : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (1 + 1)))) :=
    (U1_open q SA).inter (hd.op.preimage sp.cp)
  obtain ⟨y, hy⟩ := (af.2.1 F).2 ⟨Fa, _, oI, Fr⟩
  have fix : ∀ g ∈ U1 q ⊓ (AutomorphicRepresentationsGL.Iw w 2).comap (pG q w), M.π g y = y := fun g hg =>
    af.1 (funext fun h => by rw [af.2.2, hy]; exact Fr g hg h)
  have sumR : ∀ (z : M.Y) (h : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (1 + 1))),
      i (∑ x ∈ R, M.π (jG q hw x) z) h = ∑ x ∈ R, i z (h * jG q hw x) := fun z h => by
    rw [map_sum, Finset.sum_apply]
    simp only [af.2.2]
  have key : ∀ z : M.Y, (∀ h, ∑ x ∈ R, i z (h * jG q hw x) = 0) → ∑ x ∈ R, M.π (jG q hw x) z = 0 :=
    fun z hz => af.1 (funext fun h => by rw [sumR, hz, map_zero]; rfl)
  refine ⟨y, fun g hg hg' => fix g (Subgroup.mem_inf.2 ⟨hg, hg'⟩),
    fun e => F0 (by rw [← hy, e, map_zero]), fun a ha => fix _ (Subgroup.mem_inf.2 ⟨jG_mem_U1 q hw (hd.le ha), ?_⟩),
    key y fun h => by rw [hy]; exact Fs h, key _ fun h => ?_⟩
  · show pG q w (jG q hw a) ∈ AutomorphicRepresentationsGL.Iw w 2
    rw [sp.pj]; exact ha
  · simp only [af.2.2, hy]
    exact Fw h

end IwahoriNewVectorExistence

set_option maxHeartbeats 1000000 in
theorem exN (I : UnitaryTraceFormula.SpectralInputs) (hD : NewFormsExistInLargeWeight) (hC : GL2HighestWeightCharacters) : GlobalNewVectorExists := by
  intro k _ _ w hw R ω hB hd
  obtain ⟨h0, -, -, -, -, -, -, -, -, -, fr, -, gd, -⟩ := id I
  obtain ⟨-, q, qe, -⟩ := fr.1 k 1
  have SA : SoftAt (A0 k 1) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (1 + 1)) (1 + 1) (A0 k 1) (by norm_num)
  have hs : ∀ i a, (A0 k 1).sg i a = 1 := fun _ _ => rfl
  have L := UnitaryBaseChange.CocompactLatticeForms.lat (A0 k 1) (by norm_num) hs
  choose l hl using fun m => ex_l (k := k) I m
  have sp := UnitaryTraceFormula.SplitPlaceFrame.spl q hw
  have hK : ∀ a ∈ Kw w 2, jG q hw a ∈ U1 q := fun a ha => jG_mem_U1 q hw ha
  have hpK : ∀ g ∈ U1 q, pG q w g ∈ Kw w 2 := fun g h => ((mem_U1 q).1 h) w
  have := L.finite_doubleCoset_quotient (U1_open q SA)
  have := Fintype.ofFinite (Quotient (dcS (rationalUnitaryInclusion (E := k) (𝔅 := StandardMatrixAlgebra k (1 + 1))) (U1 q)))
  have hT : ∀ g, ∃ γ, ∃ t ∈ Finset.univ.image fun c : Quotient (dcS (rationalUnitaryInclusion (E := k) (𝔅 := StandardMatrixAlgebra k (1 + 1))) (U1 q)) => c.out,
      ∃ u ∈ U1 q, g = rationalUnitaryInclusion γ * t * u := fun g => by
    obtain ⟨γ, u, hu, e⟩ := Quotient.mk_out (s := dcS (rationalUnitaryInclusion (E := k) (𝔅 := StandardMatrixAlgebra k (1 + 1))) (U1 q)) g
    exact ⟨γ, _, Finset.mem_image_of_mem _ (Finset.mem_univ _), u, hu, e⟩
  have hfin : ∀ g, {γ | g⁻¹ * rationalUnitaryInclusion γ * g ∈ U1 q}.Finite := fun g => Set.finite_coe_iff.1 (L.stab (U1_cpt q SA) g)
  have : Nonempty (A0 k 1).I := (Fintype.card_pos_iff.1 (by have := hB.2.2; omega) : Nonempty (AutomorphicRepresentationsGL.CP k))
  have tend : Tendsto (fun m => Fintype.card (∀ i : (A0 k 1).I, Fin ((l m).d i))) atTop atTop :=
    tendsto_atTop_mono (fun m => card_ge _ m fun i =>
      (hC.1 m _ ((l m).a ((A0 k 1).φ i)) _ (hl m _).1 (hl m _).2 ((l m).hw i)).1) tendsto_id
  obtain ⟨m₀, hm⟩ := hD _ _ rationalUnitaryInclusion (U1 q) (U1 q ⊓ (AutomorphicRepresentationsGL.Iw w 2).comap (pG q w)) (R.image (jG q hw)) _ (jG q hw ω)
    (fun m => ∀ i : (A0 k 1).I, Fin ((l m).d i)) (fun m => (l m).ρ) inf_le_left (trv_image sp.pj hK hpK hd.isCosetTransversal₄)
    (by rw [card_map sp.pj]; exact hd.three) (nrm_I sp.pj sp.comm hK hd.le ω hd.nrm) hT hfin tend
    (fun γ hγ => finite_order_or_trace_bounded q qe hC hd l hl γ hγ)
  refine ⟨m₀, fun m hm' => ?_⟩
  obtain ⟨F, F0, Fa, Fr, Fs, Fw⟩ := hm m hm'
  obtain ⟨M, i, af, tr⟩ := gd h0 k (1 + 1) (StandardMatrixAlgebra k (1 + 1)) (A0 k 1) q (by norm_num) hs (l m)
  obtain ⟨y, h1, h2⟩ := IwahoriNewVectorExistence.fin_step q hw hd SA (l m) M i af F F0 Fa Fr
    (fun g => (sum_image_j sp.pj R _).symm.trans (Fs g)) (fun g => (sum_image_j sp.pj R _).symm.trans (Fw g))
  exact ⟨l m, ⟨q, qe, M, i, af, tr⟩, y, hl m, h1, h2⟩

end PhiModuleTheory.F
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.F.TraceKernelSubspace
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {n : ℕ} {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A)
def FixedTraceKernelSubmodule (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) {w : Pl E} (hw : cP w ≠ w) (R : Finset (GLv (Fin (n + 1)) w)) (ω : GLv (Fin (n + 1)) w) :
    Submodule ℂ M.Y where
  carrier := {z | (∀ g ∈ U1 q, pG q w g ∈ AutomorphicRepresentationsGL.Iw w (n + 1) → M.π g z = z) ∧
    (∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), M.π (jG q hw k) z = z) ∧ ∑ x ∈ R, M.π (jG q hw x) z = 0 ∧
    ∑ x ∈ R, M.π (jG q hw x) (M.π (jG q hw ω) z) = 0}
  add_mem' := fun {a b} ha hb => ⟨fun g hg hp => by rw [map_add, ha.1 g hg hp, hb.1 g hg hp],
    fun k hk => by rw [map_add, ha.2.1 k hk, hb.2.1 k hk],
    by simp only [map_add, Finset.sum_add_distrib, ha.2.2.1, hb.2.2.1, add_zero],
    by simp only [map_add, Finset.sum_add_distrib, ha.2.2.2, hb.2.2.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ => map_zero _, fun _ _ => map_zero _, by simp, by simp⟩
  smul_mem' := fun c a ha => ⟨fun g hg hp => by rw [map_smul, ha.1 g hg hp],
    fun k hk => by rw [map_smul, ha.2.1 k hk],
    by simp only [map_smul, ← Finset.smul_sum, ha.2.2.1, smul_zero],
    by simp only [map_smul, ← Finset.smul_sum, ha.2.2.2, smul_zero]⟩
theorem fn_Dsub (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) {w : Pl E} (hw : cP w ≠ w) (R : Finset (GLv (Fin (n + 1)) w)) (ω : GLv (Fin (n + 1)) w) :
    UnitaryDescentAscent.Fn M (FixedTraceKernelSubmodule q M hw R ω) := fun f hf' z hz =>
  have hf : ∀ g y, f (M.π g y) = M.π g (f y) := hf'
  ⟨fun g hg hp => by rw [← hf, hz.1 g hg hp], fun k hk => by rw [← hf, hz.2.1 k hk],
    by simp only [← hf, ← map_sum, hz.2.2.1, map_zero], by simp only [← hf, ← map_sum, hz.2.2.2, map_zero]⟩
theorem irr_z {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {w : Pl E} (hw : cP w ≠ w) (R : Finset (GLv (Fin (n + 1)) w))
    (ω : GLv (Fin (n + 1)) w) {y : M.Y} (yD : y ∈ FixedTraceKernelSubmodule q M hw R ω) (y0 : y ≠ 0) :
    ∃ N : Submodule ℂ M.Y, IsIrreducibleSubrepresentation M N ∧ ∃ z ∈ N, z ≠ 0 ∧ z ∈ FixedTraceKernelSubmodule q M hw R ω := by
  have h := (UnitaryDescentAscent.ss Sf.locallyProfinite_finAdelicUnitary hM).span_fn (Y := ⊤) (D := FixedTraceKernelSubmodule q M hw R ω) (fun _ _ _ => trivial) (fn_Dsub q M hw R ω)
    ⟨Submodule.mem_top, yD⟩
  obtain ⟨N, hND⟩ : ∃ N : {N // IsIrreducibleSubrepresentation M N ∧ N ≤ ⊤}, N.1 ⊓ FixedTraceKernelSubmodule q M hw R ω ≠ ⊥ := by
    by_contra hc
    push Not at hc
    rw [iSup_eq_bot.2 hc] at h
    exact y0 ((Submodule.mem_bot ℂ).1 h)
  obtain ⟨z, hz, z0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hND
  exact ⟨N.1, N.2.1, z, (Submodule.mem_inf.1 hz).1, z0, (Submodule.mem_inf.1 hz).2⟩
theorem span_st (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) {w : Pl E} (hw : cP w ≠ w) (z : M.Y) (a : GLv (Fin (n + 1)) w) :
    ∀ x ∈ Submodule.span ℂ (Set.range fun b => M.π (jG q hw b) z), M.π (jG q hw a) x ∈
      Submodule.span ℂ (Set.range fun b => M.π (jG q hw b) z) := fun x hx => by
  have : (Submodule.span ℂ (Set.range fun b => M.π (jG q hw b) z)).map (M.π (jG q hw a)) ≤
      Submodule.span ℂ (Set.range fun b => M.π (jG q hw b) z) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨b, rfl⟩
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul]
    exact Submodule.subset_span ⟨a * b, rfl⟩
  exact this ⟨x, hx, rfl⟩
theorem exists_localComponent_newVector {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {w : Pl E} (hw : cP w ≠ w) (R : Finset (GLv (Fin (n + 1)) w))
    (ω : GLv (Fin (n + 1)) w) {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) {z : M.Y} (zN : z ∈ N) (z0 : z ≠ 0)
    (zD : z ∈ FixedTraceKernelSubmodule q M hw R ω) : ∃ (ρ : Rp (GLv (Fin (n + 1)) w)) (v : ρ.Y), IsSplitLocalComponent q M N w ρ ∧ v ≠ 0 ∧
      (∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), ρ.π k v = v) ∧ ∑ x ∈ R, ρ.π x v = 0 ∧ ∑ x ∈ R, ρ.π x (ρ.π ω v) = 0 := by
  set X := Submodule.span ℂ (Set.range fun b => M.π (jG q hw b) z)
  have zX : z ∈ X := by
    have := Submodule.subset_span (R := ℂ) ⟨1, rfl⟩ (s := Set.range fun b => M.π (jG q hw b) z)
    simpa using this
  have XN : ∀ x ∈ X, x ∈ N := fun x hx => (Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩; exact hN.2.1 _ _ zN) : X ≤ N) hx
  let r : GLv (Fin (n + 1)) w → X →ₗ[ℂ] X := fun a => (M.π (jG q hw a)).restrict (span_st q M hw z a)
  obtain ⟨ρ, ho, -, t', t0, ht⟩ := exists_admissible_constituent_of_ne_zero (spl q hw) hN hM X.subtype (fun x => XN x.1 x.2) (x₀ := ⟨z, zX⟩) z0 ⊤ r
    fun k _ x => rfl
  have ht' : ∀ k x, t' (r k x) = ρ.π k (t' x) := fun k x => ht k (Subgroup.mem_top k) x
  have v0 : t' ⟨z, zX⟩ ≠ 0 := fun e => t0 (by
    have hK : X ≤ (LinearMap.ker t').map X.subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, rfl⟩
      exact ⟨r b ⟨z, zX⟩, show t' (r b ⟨z, zX⟩) = 0 by rw [ht', e, map_zero], rfl⟩
    refine LinearMap.ext fun x => ?_
    obtain ⟨x', hx', e'⟩ := hK x.2
    rw [show x = x' from Subtype.ext e'.symm]
    exact hx')
  refine ⟨ρ, t' ⟨z, zX⟩, (UnitaryTraceFormula.SmallMatrixCongruences.localComponent_iff_occurs q hw).2 ho, v0, fun k hk => ?_, ?_, ?_⟩
  · rw [← ht' k]
    congr 1
    exact Subtype.ext (zD.2.1 k hk)
  · have : ∑ x ∈ R, r x ⟨z, zX⟩ = 0 := Subtype.ext (by simpa [Submodule.coe_sum, r] using zD.2.2.1)
    rw [Finset.sum_congr rfl fun x _ => (ht' x _).symm, ← map_sum, this, map_zero]
  · have : ∑ x ∈ R, r x (r ω ⟨z, zX⟩) = 0 := Subtype.ext (by simpa [Submodule.coe_sum, r] using zD.2.2.2)
    rw [← ht' ω, Finset.sum_congr rfl fun x _ => (ht' x _).symm, ← map_sum, this, map_zero]
end PhiModuleTheory.F.TraceKernelSubspace
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.F
theorem extN : UnitaryTraceFormula.SpectralInputs → GlobalNewVectorConstituent := fun _ k _ _ w hw R ω l D y hy hn => by
  have hM : IsSmoothAdmissibleUnitarisable D.M := D.tr.1
  have yD : y ∈ TraceKernelSubspace.FixedTraceKernelSubmodule D.q D.M hw R ω := ⟨hy, hn.2.1, hn.2.2.1, hn.2.2.2⟩
  obtain ⟨N, hN, z, zN, z0, zD⟩ := TraceKernelSubspace.irr_z D.q hM hw R ω yD hn.1
  have off : ∀ u, ∃ s, u ∉ ({w, cP w} : Set (Pl k)) → cP u ≠ u →
      ∃ ρ, IsSplitLocalComponent D.q D.M N u ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = s := fun u => by
    by_cases h : u ∉ ({w, cP w} : Set (Pl k)) ∧ cP u ≠ u
    · have h1 : w ≠ u := fun e => h.1 (Or.inl e.symm)
      have h2 : w ≠ cP u := fun e => h.1 (Or.inr (show u = cP w by rw [e, UnitaryTraceFormula.SplitPlaceFrame.conjPlace_conjPlace_eq_self]))
      obtain ⟨ρ, a, v, v0, b⟩ := UnitaryTraceFormula.SmallMatrixCongruences.exists_local_eigenvector D.q h.2 hM hN zN z0 (Kw u (1 + 1)) (fun _ => 1) fun c hc => by
        rw [zD.1 _ (UnitaryTraceFormula.SmallMatrixCongruences.jG_mem_U1 D.q h.2 hc) (by rw [UnitaryTraceFormula.SmallMatrixCongruences.pG_jG_eq_one_of_ne D.q h.2 h1 h2 c]; exact one_mem _), one_smul]
      exact ⟨_, fun _ _ => ⟨ρ, a, ⟨v, v0, by simpa using b⟩, rfl⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose lam hlam using off
  obtain ⟨ρ, v, hl, hv⟩ := TraceKernelSubspace.exists_localComponent_newVector D.q hM hw R ω hN zN z0 zD
  exact ⟨N, lam, hN, ⟨z, zN, z0, fun g hg => zD.1 g (UnitaryTraceFormula.SmallMatrixCongruences.sph_U1 D.q hg)
    (by rw [UnitaryTraceFormula.SmallMatrixCongruences.sph_one D.q hg hw]; exact one_mem _)⟩, hlam, ρ, v, hl, hv⟩
end PhiModuleTheory.F
end
end
