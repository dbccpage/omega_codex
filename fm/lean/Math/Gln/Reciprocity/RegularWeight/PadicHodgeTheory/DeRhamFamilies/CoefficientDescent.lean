import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.AverageBounds
section

open scoped Matrix
open PadicHodge Matrix

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace FixedFieldOpenStabilizer

def FixE (E : PadicCoeffField p) (β : Γ p) : Prop := ∀ a ∈ E, β a = a

theorem lift_emb (E : PadicCoeffField p) (L : IntermediateField E (Qp p)) (e : L →ₐ[E] Qp p) :
    ∃ β : Γ p, FixE E β ∧ ∀ x : L, β (x : Qp p) = e x := by
  have : IsAlgClosure E (Qp p) := ⟨inferInstance, inferInstance⟩
  have : Normal E (Qp p) := IsAlgClosure.normal E (Qp p)
  let f : Qp p →ₐ[E] Qp p := e.liftNormal (Qp p)
  have hb : Function.Bijective f := Algebra.IsAlgebraic.algHom_bijective f
  let β : Γ p := AlgEquiv.ofBijective (f.restrictScalars ℚ_[p]) hb
  refine ⟨β, fun a ha => ?_, fun x => ?_⟩
  · exact f.commutes ⟨a, ha⟩
  · exact e.liftNormal_commutes (Qp p) x

theorem fld (E : PadicCoeffField p) (d : ℕ) (u : Fin d → Qp p) :
    ∃ (N : ℕ) (b : Fin N → Qp p) (cf : Fin d → Fin N → E) (τ : Fin N → E),
      (∀ l, u l = ∑ i, (cf l i : Qp p) * b i) ∧
      (∀ v : Fin N → Qp p, (∀ β, FixE E β → ∑ i, v i * β (b i) = 0) → ∀ i, v i = 0) ∧
      ∀ (v : Fin N → Qp p) (y : Qp p), (∀ β, FixE E β → y = ∑ i, v i * β (b i)) →
        y = ∑ i, (τ i : Qp p) * v i := by
  let L : IntermediateField E (Qp p) := IntermediateField.adjoin E (Set.range u)
  have : FiniteDimensional E L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let N := Module.finrank E L
  let B : Module.Basis (Fin N) E L := Module.finBasis E L
  have hcard : Fintype.card (L →ₐ[E] Qp p) = N := AlgHom.card E L (Qp p)
  have hN : (N : E) ≠ 0 := by
    have : 0 < N := Module.finrank_pos
    exact_mod_cast this.ne'
  let e : Fin N ≃ (L →ₐ[E] Qp p) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨N, fun i => (B i : Qp p), fun l i => B.repr ⟨u l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ i,
    fun i => Algebra.trace E L (B i) / N, fun l => ?_, fun v hv => ?_, fun v y hv => ?_⟩
  · have h := B.sum_repr ⟨u l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
    have h2 := congrArg (fun z : L => (z : Qp p)) h
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  · have hdet : (Algebra.embeddingsMatrixReindex E (Qp p) B e).det ≠ 0 := by
      intro h0
      have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two E (Qp p) B e
      rw [h0] at h1
      have h2 := Algebra.discr_not_zero_of_basis E B
      refine h2 ((map_eq_zero (algebraMap E (Qp p))).1 ?_)
      simpa using h1
    have hz : v ᵥ* (Algebra.embeddingsMatrixReindex E (Qp p) B e) = 0 := by
      funext j
      obtain ⟨β, h1, h2⟩ := lift_emb E L (e j)
      have := hv β h1
      simp only [vecMul, dotProduct, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by
        rw [h2]; rfl
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet hz) i
  · have h1 : ∀ σ : L →ₐ[E] Qp p, y = ∑ i, v i * σ (B i) := fun σ => by
      obtain ⟨β, h1, h2⟩ := lift_emb E L σ
      rw [hv β h1]
      exact Finset.sum_congr rfl fun i _ => by rw [h2]
    have h2 : (N : Qp p) * y = ∑ i, algebraMap E (Qp p) (Algebra.trace E L (B i)) * v i := by
      calc (N : Qp p) * y = ∑ σ : L →ₐ[E] Qp p, y := by simp [hcard]
        _ = ∑ σ : L →ₐ[E] Qp p, ∑ i, v i * σ (B i) := Finset.sum_congr rfl fun σ _ => h1 σ
        _ = ∑ i, ∑ σ : L →ₐ[E] Qp p, v i * σ (B i) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [trace_eq_sum_embeddings, Finset.sum_mul]
          exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
    have hN' : (N : Qp p) ≠ 0 := by
      have : 0 < N := Module.finrank_pos
      exact_mod_cast this.ne'
    apply mul_left_cancel₀ hN'
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (((Algebra.trace E L (B i) / (N : E) : E)) : Qp p) =
        algebraMap E (Qp p) (Algebra.trace E L (B i)) / N := by
      simp [IntermediateField.algebraMap_apply]
    rw [this]
    field_simp

theorem mem_H (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (δ : Γ p) (E : PadicCoeffField p)
    (hf : ∀ a : Qp p, (∀ g ∈ H, g a = a) → δ a ∈ E) (β : Γ p) (hβ : FixE E β) :
    δ⁻¹ * β * δ ∈ H := by
  have hc : IsClosed (H : Set (Γ p)) := H.isClosed_of_isOpen hH
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H, hc⟩ : ClosedSubgroup (Γ p))
  change _ ∈ H
  have e' : (IntermediateField.fixedField H).fixingSubgroup = H := e
  rw [← e', IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  have h1 : δ a ∈ E := hf a fun g hg => ha ⟨g, hg⟩
  simp only [AlgEquiv.mul_apply]
  rw [hβ _ h1]
  exact δ.symm_apply_apply a

def conjugateFieldStabilizer (E : PadicCoeffField p) (δ : Γ p) : Subgroup (Γ p) :=
  E.fixingSubgroup.comap (MulAut.conj δ).toMonoidHom

theorem isOpen_fieldStabilizer (E : PadicCoeffField p) (hE : FiniteDimensional ℚ_[p] E) (δ : Γ p) :
    IsOpen (conjugateFieldStabilizer E δ : Set (Γ p)) := by
  have h : IsOpen (E.fixingSubgroup : Set (Γ p)) :=
    IntermediateField.fixingSubgroup_isOpen E
  have hc : Continuous fun g : Γ p => δ * g * δ⁻¹ := by fun_prop
  exact h.preimage hc

theorem apply_inv_apply_eq_of_mem_stb {E : PadicCoeffField p} {δ g : Γ p} (hg : g ∈ conjugateFieldStabilizer E δ) (a : Qp p) (ha : a ∈ E) :
    g (δ⁻¹ a) = δ⁻¹ a := by
  have h : δ * g * δ⁻¹ ∈ E.fixingSubgroup := hg
  have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h a ha
  have h3 := congrArg (fun z => δ⁻¹ z) h2
  simpa [AlgEquiv.mul_apply] using h3

end FixedFieldOpenStabilizer
end
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace FamilyPointFixedElements
open FixedFieldOpenStabilizer

theorem bdRPlus_eq_zero_of_fixed_of_theta_eq_zero (Z : Subgroup (Γ p)) (hZ : IsOpen (Z : Set (Γ p))) (y : BdRPlus p)
    (h : ∀ g ∈ Z, σDp g y = y) (h0 : thD p y = 0) : y = 0 := by
  obtain ⟨a, ha⟩ := W.D_inv hZ (W.dD p y) fun g hg => by rw [W.sD_d, h g hg]
  have e : y = G.fD p a := W.dD_injective ha
  have h1 : ((a : Qp p) : ℂ_[p]) = 0 := by rw [← G.thetaBdR_algClosureToBdRPlus, ← e, h0]
  have h2 : a = 0 := by
    have := G.cA (p := p)
    exact (map_eq_zero (G.cA (p := p))).1 h1
  rw [e, h2, map_zero]

abbrev iq : Qp p →+* ℂ_[p] := (G.cA (p := p)).toRingHom

theorem iq_eq_coe (a : Qp p) : iq a = (a : ℂ_[p]) := rfl

theorem algClosure_to_padicComplex_injective : Function.Injective (iq (p := p)) := (iq (p := p)).injective

theorem iq_galois_equivariant (g : Γ p) (a : Qp p) : iq (g a) = σC g (iq a) := (σC_coe g a).symm

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]

structure Pt (θ : BdRPlusWithCoefficients p A →+* Λ) (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E) (δ : Γ p)
    (ev : BdRPlusWithCoefficients p A →+* BdRPlus p) (eL : Λ →+* ℂ_[p]) : Prop where
  th : ∀ y, thD p (ev y) = eL (θ y)
  j : ∀ b, ev (jD p A b) = b
  r : ∀ a, ev (coeffAinfToBdRPlus p A (aR p A a)) = G.fD p (δ⁻¹ (x a))
  nrm : ∀ y, ‖eL y‖ ≤ ‖y‖
  alg : ∀ z : ℂ_[p], eL (algebraMap _ _ z) = z
  eqv : ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ y, ev (gD A g y) = σDp g (ev y)

structure Fam {n : ℕ} (σ : Γ p → Λ →+* Λ) (θ : BdRPlusWithCoefficients p A →+* Λ) (ℓ : Λ → BdRPlusWithCoefficients p A)
    (ρ : Γ p → GL (Fin n) A) (U : Subgroup (Γ p)) (γ : Γ p) (M : GL (Fin n) (BdRPlusWithCoefficients p A))
    (V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) (Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧) : Prop where
  act : IsIsometricSemilinearAction σ
  dif : IsAdicThickening (BdRPlusWithCoefficients p A) σ (gD A) θ (jD p A (W.tD p)) ((jD p A).comp (G.fD p)) ℓ
  psc : IsPowerSeriesCocycle U γ (chU Λ) Y
  fx : ∀ g ∈ U, ∀ κ i k, Fxd σ U (coeff κ (Y g i k))
  ex : ∀ g ∈ U, ∀ i k, HasAdicExpansion (jD p A (W.tD p)) ℓ (V g i k) (Y g i k)
  eq : ∀ g ∈ U, (ρ g).val.map (fun a => coeffAinfToBdRPlus p A (aR p A a)) * M.val.map (gD A g) = M.val * V g

variable {θ : BdRPlusWithCoefficients p A →+* Λ} {E : PadicCoeffField p} {x : A →ₐ[ℤ_[p]] OE E} {δ : Γ p}
  {ev : BdRPlusWithCoefficients p A →+* BdRPlus p} {eL : Λ →+* ℂ_[p]} {n : ℕ} {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}

theorem Pt.equiv (P : Pt θ E x δ ev eL) (hs : Function.Surjective θ)
    (hθ : ∀ g y, θ (gD A g y) = σ g (θ y)) {g : Γ p} (hg : g ∈ conjugateFieldStabilizer E δ) (y : Λ) :
    eL (σ g y) = σC g (eL y) := by
  obtain ⟨b, rfl⟩ := hs y
  rw [← hθ, ← P.th, P.eqv g (apply_inv_apply_eq_of_mem_stb hg), G.thetaBdR_galois, P.th]

abbrev StabilizerInter (U : Subgroup (Γ p)) (E : PadicCoeffField p) (δ : Γ p) : Subgroup (Γ p) := U ⊓ conjugateFieldStabilizer E δ

theorem isOpen_stabilizerInter (hU : IsOpen (U : Set (Γ p))) (hE : FiniteDimensional ℚ_[p] E) (δ : Γ p) :
    IsOpen (StabilizerInter U E δ : Set (Γ p)) := hU.inter (isOpen_fieldStabilizer E hE δ)

theorem Pt.fixed (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) {y : Λ} (hy : Fxd σ U y) {g : Γ p}
    (hg : g ∈ StabilizerInter U E δ) : σC g (eL y) = eL y := by
  rw [← P.equiv F.dif.surj F.dif.θτ hg.2, hy g hg.1]

theorem Pt.alg_of (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y)
    (hE : FiniteDimensional ℚ_[p] E) {y : Λ} (hy : Fxd σ U y) : ∃ a : Qp p, iq a = eL y := by
  obtain ⟨a, -, e⟩ := (tate (p := p) _ (isOpen_stabilizerInter F.psc.op hE δ) (eL y)).1 fun g hg => P.fixed F hy hg
  exact ⟨a, e.symm⟩

end
end FamilyPointFixedElements
end
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace DeRhamCriterionEquations
open FixedFieldOpenStabilizer FamilyPointFixedElements

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {E : PadicCoeffField p} {x : A →ₐ[ℤ_[p]] OE E} {δ : Γ p}
  {ev : BdRPlusWithCoefficients p A →+* BdRPlus p} {eL : Λ →+* ℂ_[p]} {n : ℕ} {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}
  {Q : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧}

def IsSeriesMatrixImage (U : Subgroup (Γ p)) (eL : Λ →+* ℂ_[p]) (Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧)
    (Q : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) : Prop :=
  ∀ g ∈ U, ∀ κ i k, iq (coeff κ (Q g i k)) = eL (coeff κ (Y g i k))

theorem ex_Q (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (hE : FiniteDimensional ℚ_[p] E) :
    ∃ Q, IsSeriesMatrixImage U eL Y Q := by
  have h : ∀ (g : Γ p) (i k : Fin n) (κ : ℕ), ∃ a : Qp p, g ∈ U → iq a = eL (coeff κ (Y g i k)) :=
    fun g i k κ => by
      by_cases hg : g ∈ U
      · obtain ⟨a, ha⟩ := P.alg_of F hE (F.fx g hg κ i k)
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => absurd h hg⟩
  choose a ha using h
  exact ⟨fun g i k => PowerSeries.mk (a g i k), fun g hg κ i k => by
    simpa using ha g i k κ hg⟩

theorem IsSeriesMatrixImage.map_eq (R : IsSeriesMatrixImage U eL Y Q) {g : Γ p} (hg : g ∈ U) :
    (Q g).map (PowerSeries.map iq) = (Y g).map (PowerSeries.map eL) := by
  ext i k κ
  simpa [coeff_map] using R g hg κ i k

theorem map_eval_cyclotomicUnit (P : Pt θ E x δ ev eL) (g : Γ p) :
    Units.map (eL : Λ →* ℂ_[p]) (chU Λ g) = Units.map (iq (p := p) : Qp p →* ℂ_[p]) (epsL g) := by
  ext
  simp only [chU, Units.coe_map]
  exact P.alg _

theorem map_inj : Function.Injective fun Z : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧ =>
    Z.map (PowerSeries.map (iq (p := p))) :=
  Matrix.map_injective (PowerSeries.map_injective _ algClosure_to_padicComplex_injective)

theorem matrix_map_rescale_map (f : Λ →+* ℂ_[p]) (u : Λ) (Z : Matrix (Fin n) (Fin n) Λ⟦X⟧) :
    (Z.map (rescale u)).map (PowerSeries.map f) = (Z.map (PowerSeries.map f)).map (rescale (f u)) := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.map_apply]
  exact PowerSeriesVectorOperators.map_rescale f u _

theorem matrix_map_rescale_map_iq (u : Qp p) (Z : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) :
    (Z.map (rescale u)).map (PowerSeries.map (iq (p := p))) =
      (Z.map (PowerSeries.map iq)).map (rescale (iq u)) := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.map_apply]
  exact PowerSeriesVectorOperators.map_rescale iq u _

theorem cyclotomicKernelSubgroup_le₂ (U : Subgroup (Γ p)) : CyclotomicKernelSubgroup₃ U ≤ U := fun _ h =>
  (Subgroup.mem_iInf.1 h 0).1

theorem Point₂.psc (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (R : IsSeriesMatrixImage U eL Y Q) :
    IsPowerSeriesCocycle U γ epsL Q where
  op := F.psc.op
  mem := F.psc.mem
  ne := F.psc.ne
  two := F.psc.two
  gen := F.psc.gen
  mul g hg h hh := by
    apply map_inj
    have e : eL (chU Λ g : Λ) = iq (epsL g : Qp p) := congrArg Units.val (map_eval_cyclotomicUnit P g)
    simp only
    rw [R.map_eq (U.mul_mem hg hh), F.psc.mul g hg h hh, Matrix.map_mul, Matrix.map_mul,
      R.map_eq hg, matrix_map_rescale_map, matrix_map_rescale_map_iq, R.map_eq hh, e]
  inf h hh := by
    apply map_inj
    simp only
    rw [R.map_eq (cyclotomicKernelSubgroup_le₂ U hh), F.psc.inf h hh, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  cont k i j := by
    have h1 : Continuous eL := AddMonoidHomClass.continuous_of_bound eL 1 fun y => by
      simpa using P.nrm y
    have h2 : ContinuousOn (fun g => eL (coeff k (Y g i j))) U :=
      h1.comp_continuousOn (F.psc.cont k i j)
    have h3 : Isometry (iq (p := p)) := AddMonoidHomClass.isometry_of_norm _ fun a =>
      PadicComplex.norm_extends p a
    refine (h3.isEmbedding.isInducing.continuousOn_iff).2 (h2.congr fun g hg => ?_)
    exact R g hg k i j
  sm g hg i j := by
    have h := F.psc.sm g hg i j
    have e : iq (((Q g).map constantCoeff - 1) i j) = eL (((Y g).map constantCoeff - 1) i j) := by
      simp only [Matrix.sub_apply, Matrix.map_apply, map_sub, ← coeff_zero_eq_constantCoeff_apply]
      rw [R g hg 0 i j]
      congr 1
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [Matrix.one_apply_ne hij]
    have h4 : ‖iq (((Q g).map constantCoeff - 1) i j)‖ = ‖((Q g).map constantCoeff - 1) i j‖ :=
      PadicComplex.norm_extends p _
    rw [← h4, e]
    exact (P.nrm _).trans h

theorem Point₂.cof (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (R : IsSeriesMatrixImage U eL Y Q) {g : Γ p}
    (hg : g ∈ U) : CoF (StabilizerInter U E δ) (Q g) := fun z hz κ i k => by
  apply algClosure_to_padicComplex_injective
  rw [iq_galois_equivariant, R g hg κ i k, P.fixed F (F.fx g hg κ i k) hz]

theorem Point₂.ev_ell (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (hE : FiniteDimensional ℚ_[p] E)
    {y : Λ} (hy : Fxd σ U y) {q : Qp p} (hq : iq q = eL y) : ev (ℓ y) = G.fD p q := by
  have hs := F.dif.sec U F.psc.op y hy
  have hfix : ∀ g ∈ StabilizerInter U E δ, g q = q := fun g hg => by
    apply algClosure_to_padicComplex_injective
    rw [iq_galois_equivariant, hq, P.fixed F hy hg]
  rw [← sub_eq_zero]
  refine bdRPlus_eq_zero_of_fixed_of_theta_eq_zero _ (isOpen_stabilizerInter F.psc.op hE δ) _ (fun g hg => ?_) ?_
  · rw [map_sub, ← P.eqv g (apply_inv_apply_eq_of_mem_stb hg.2), hs.2 g hg.1, G.galois_algClosureToBdRPlus, hfix g hg]
  · rw [map_sub, P.th, hs.1, G.thetaBdR_algClosureToBdRPlus, ← hq]
    exact sub_eq_zero.2 rfl

theorem Point₂.ev_V (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (hE : FiniteDimensional ℚ_[p] E)
    (R : IsSeriesMatrixImage U eL Y Q) {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e) {g : Γ p} (hg : g ∈ U) (i k : Fin n) :
    ev (V g i k) = e (Q g i k) := by
  refine he.2.1 _ _ fun κ => ?_
  have h0 := F.ex g hg i k κ
  have h := map_dvd ev h0
  simp only [map_sub, map_sum, map_mul, map_pow, P.j] at h
  have e2 : ∑ j ∈ Finset.range κ, G.fD p (coeff j (Q g i k)) * W.tD p ^ j =
      ∑ j ∈ Finset.range κ, ev (ℓ (coeff j (Y g i k))) * W.tD p ^ j :=
    Finset.sum_congr rfl fun j _ => by
      rw [Point₂.ev_ell P F hE (F.fx g hg j i k) (R g hg j i k)]
  rw [e2]
  exact h

theorem Point₂.crit_eq (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (hE : FiniteDimensional ℚ_[p] E)
    (R : IsSeriesMatrixImage U eL Y Q) {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e) {g : Γ p} (hg : g ∈ StabilizerInter U E δ) :
    (spc x ρ g).val.map (fun a => G.fD p (δ⁻¹ a)) *
      (GeneralLinearGroup.map ev M).val.map (σDp g) =
      (GeneralLinearGroup.map ev M).val * (Q g).map e := by
  have h := congrArg (fun Z => Z.map ev) (F.eq g hg.1)
  simp only [Matrix.map_mul] at h
  have h1 : ((ρ g).val.map fun a => coeffAinfToBdRPlus p A (aR p A a)).map ev =
      (spc x ρ g).val.map (fun a => G.fD p (δ⁻¹ a)) := by
    ext i k
    exact P.r _
  have h2 : (M.val.map (gD A g)).map ev = (GeneralLinearGroup.map ev M).val.map (σDp g) := by
    ext i k
    exact P.eqv g (apply_inv_apply_eq_of_mem_stb hg.2) _
  have h3 : (V g).map ev = (Q g).map e := by
    ext i k
    exact Point₂.ev_V P F hE R he hg.1 i k
  rw [h1, h2, h3] at h
  exact h

theorem Point₂.crit (hC : EigenbasisCriterionAtPoint p) (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y)
    (hE : FiniteDimensional ℚ_[p] E) (R : IsSeriesMatrixImage U eL Y Q) {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e)
    (a : ℤ) (k : ℕ) :
    (∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs (spc x ρ) δ w) ↔
      ∀ z, eqn (Q γ) (epsL γ) a k z = 0 :=
  hC n U (StabilizerInter U E δ) (StabilizerInter U E δ) γ Q e (spc x ρ) δ (GeneralLinearGroup.map ev M) a k he
    (Point₂.psc P F R) (isOpen_stabilizerInter F.psc.op hE δ) inf_le_left (isOpen_stabilizerInter F.psc.op hE δ)
    (fun _ hg => Point₂.cof P F R hg) fun _ hg => Point₂.crit_eq P F hE R he hg

theorem Point₂.eqn_eq (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (R : IsSeriesMatrixImage U eL Y Q) (a : ℤ) (k : ℕ)
    (z : (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin k × Fin k)) :
    iq (eqn (Q γ) (epsL γ) a k z) = eL (eqn (Y γ) (chU Λ γ) a k z) := by
  rw [eqn_map, eqn_map, R.map_eq F.psc.mem, map_eval_cyclotomicUnit P]

end
end DeRhamCriterionEquations
end
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace ClearingDenominatorsNorm
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations

theorem algClosure_norm_prime : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [Padic.norm_p] at h
  simpa using h

theorem exists_norm_prime_pow_mul_le_one₄ (c : Qp p) : ∃ D : ℕ, ‖(p : Qp p) ^ D * c‖ ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (show 0 < (‖c‖ + 1)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ hp)
  refine ⟨D, ?_⟩
  rw [norm_mul, norm_pow, algClosure_norm_prime]
  have h1 : ((p : ℝ)⁻¹ ^ D) * (‖c‖ + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hD.le (show 0 ≤ ‖c‖ + 1 by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have h2 : 0 ≤ (p : ℝ)⁻¹ ^ D := by positivity
  nlinarith [norm_nonneg c]

theorem norm_prime_pow_mul_le_one_mono {c : Qp p} {D D' : ℕ} (h : D ≤ D') (hc : ‖(p : Qp p) ^ D * c‖ ≤ 1) :
    ‖(p : Qp p) ^ D' * c‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm ((p : Qp p) ^ D), mul_assoc, norm_mul, norm_pow, algClosure_norm_prime]
  exact mul_le_one₀ (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))) (norm_nonneg _) hc

theorem clr {ι : Type} [Fintype ι] (c : ι → Qp p) : ∃ D : ℕ, ∀ i, ‖(p : Qp p) ^ D * c i‖ ≤ 1 := by
  choose D hD using fun i => exists_norm_prime_pow_mul_le_one₄ (c i)
  exact ⟨∑ i, D i, fun i => norm_prime_pow_mul_le_one_mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)) (hD i)⟩

def cO {E : PadicCoeffField p} (D : ℕ) (c : E) (h : ‖(p : Qp p) ^ D * (c : Qp p)‖ ≤ 1) : OE E :=
  ⟨(p : Qp p) ^ D * (c : Qp p), mul_mem (pow_mem (natCast_mem E p) D) c.2, h⟩

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {E : PadicCoeffField p} {x : A →ₐ[ℤ_[p]] OE E} {δ : Γ p}
  {ev : BdRPlusWithCoefficients p A →+* BdRPlus p} {eL : Λ →+* ℂ_[p]}

def pointToAlgebraicClosure (x : A →ₐ[ℤ_[p]] OE E) : A →+* Qp p := (OE E).val.toRingHom.comp x.toRingHom

theorem xq_apply (x : A →ₐ[ℤ_[p]] OE E) (a : A) : pointToAlgebraicClosure x a = (x a : Qp p) := rfl

theorem Point₃.val (P : Pt θ E x δ ev eL) (a : A) :
    eL (θ (coeffAinfToBdRPlus p A (aR p A a))) = iq (δ⁻¹ (pointToAlgebraicClosure x a)) := by
  rw [← P.th, P.r, G.thetaBdR_algClosureToBdRPlus]
  rfl

theorem iq_prime_pow (k : ℕ) : iq ((p : Qp p) ^ k) = (p : ℂ_[p]) ^ k := by simp

theorem Point₃.sum (P : Pt θ E x δ ev eL) {d : ℕ} {y : Λ} {K : ℕ} {k : Fin d → Qp p} {w : Fin d → Λ}
    {a : Fin d → A} (hy : y = ∑ l, ((k l : Qp p) : ℂ_[p]) • w l)
    (hw : ∀ l, (p : Λ) ^ K * w l = θ (coeffAinfToBdRPlus p A (aR p A (a l)))) {q : Qp p} (hq : iq q = eL y) :
    (p : Qp p) ^ K * δ q = ∑ l, δ (k l) * pointToAlgebraicClosure x (a l) := by
  have h1 : iq ((p : Qp p) ^ K * q) = iq (∑ l, k l * δ⁻¹ (pointToAlgebraicClosure x (a l))) := by
    have e : (p : Λ) ^ K * y = ∑ l, algebraMap ℂ_[p] Λ (iq (k l)) * θ (coeffAinfToBdRPlus p A (aR p A (a l))) := by
      rw [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hw, Algebra.smul_def]
      change _ = algebraMap ℂ_[p] Λ ((k l : Qp p) : ℂ_[p]) * _
      ring
    have e2 := congrArg eL e
    simp only [map_mul, map_pow, map_natCast, map_sum, P.alg, Point₃.val P] at e2
    rw [map_mul, hq, iq_prime_pow, e2, map_sum]
    simp only [map_mul]
  have h2 := algClosure_to_padicComplex_injective h1
  have h3 := congrArg δ h2
  simp only [map_mul, map_pow, map_natCast, map_sum] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  exact δ.apply_symm_apply _

end
end ClearingDenominatorsNorm
end
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenOperatorAtPoint
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations ClearingDenominatorsNorm

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ}

theorem xq_apply_of_comp_eq_inc {E E' : PadicCoeffField p} {h : E ≤ E'} {o : OE E →ₐ[ℤ_[p]] A} {x : A →ₐ[ℤ_[p]] OE E'}
    (hx : x.comp o = inc h) (c : OE E) : pointToAlgebraicClosure x (o c) = (c : Qp p) := by
  have := congrArg (fun f : OE E →ₐ[ℤ_[p]] OE E' => ((f c : OE E') : Qp p)) hx
  exact this

theorem extr {d N : ℕ} {k : Fin d → Qp p} (δ : Γ p) (E : PadicCoeffField p) (o : OE E →ₐ[ℤ_[p]] A)
    {b : Fin N → Qp p} {cf : Fin d → Fin N → E}
    (hcf : ∀ l, δ (k l) = ∑ i, (cf l i : Qp p) * b i) {y : Λ} {w : Fin d → Λ}
    (hy : y = ∑ l, ((k l : Qp p) : ℂ_[p]) • w l)
    (top : ∀ l, ∃ (K : ℕ) (a : A), (p : Λ) ^ K * w l = θ (coeffAinfToBdRPlus p A (aR p A a))) :
    ∃ (D : ℕ) (a' : Fin N → A), ∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E') (β : Γ p)
      (ev : BdRPlusWithCoefficients p A →+* BdRPlus p) (eL : Λ →+* ℂ_[p]), x.comp o = inc h → FixE E β →
      Pt θ E' x (β * δ) ev eL → ∀ q, iq q = eL y →
        (p : Qp p) ^ D * (β * δ) q = ∑ i, pointToAlgebraicClosure x (a' i) * β (b i) := by
  choose κ a hκ using top
  let K := ∑ l, κ l
  have hK : ∀ l, κ l ≤ K := fun l =>
    Finset.single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  let a1 : Fin d → A := fun l => (p : A) ^ (K - κ l) * a l
  have hw : ∀ l, (p : Λ) ^ K * w l = θ (coeffAinfToBdRPlus p A (aR p A (a1 l))) := fun l => by
    simp only [a1, map_mul, map_pow, map_natCast]
    rw [← hκ l, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hK l)]
  obtain ⟨D0, hD⟩ := clr (fun z : Fin d × Fin N => (cf z.1 z.2 : Qp p))
  let cc : Fin d → Fin N → OE E := fun l i => cO D0 (cf l i) (hD (l, i))
  refine ⟨D0 + K, fun i => ∑ l, o (cc l i) * a1 l, fun E' h x β ev eL hx hβ P q hq => ?_⟩
  have h1 := Point₃.sum P hy hw hq
  have h2 : ∀ l, (β * δ) (k l) = ∑ i, (cf l i : Qp p) * β (b i) := fun l => by
    rw [AlgEquiv.mul_apply, hcf l, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hβ _ (cf l i).2]
  rw [pow_add, mul_assoc, h1]
  simp only [h2, map_sum, map_mul, xq_apply_of_comp_eq_inc hx, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  change _ = ((p : Qp p) ^ D0 * (cf l i : Qp p)) * _ * _
  ring

variable {E : PadicCoeffField p} {x : A →ₐ[ℤ_[p]] OE E} {δ : Γ p}
  {ev : BdRPlusWithCoefficients p A →+* BdRPlus p} {eL : Λ →+* ℂ_[p]} {n : ℕ} {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}
  {Q : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧}

theorem th_e (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) {e : (Qp p)⟦X⟧ →+* BdRPlus p}
    (he : IsEv p e) (f : (Qp p)⟦X⟧) : thD p (e f) = iq (constantCoeff f) := by
  have ht : thD p (W.tD p) = 0 := by
    have := (F.dif.ker (jD p A (W.tD p))).2 dvd_rfl
    rw [← P.j (W.tD p), P.th, this, map_zero]
  obtain ⟨c, hc⟩ := he.1 f 1
  have h := congrArg (thD p) hc
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one, map_sub, map_mul,
    ht, zero_mul, G.thetaBdR_algClosureToBdRPlus, sub_eq_zero] at h
  rw [h, coeff_zero_eq_constantCoeff_apply]
  rfl

theorem Point₄.senOp (P : Pt θ E x δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (hE : FiniteDimensional ℚ_[p] E)
    (R : IsSeriesMatrixImage U eL Y Q) {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e)
    {Θ : Matrix (Fin n) (Fin n) Λ} {T : Matrix (Fin n) (Fin n) (Qp p)}
    (hT : ∀ i j, iq (T i j) = eL (Θ i j))
    (hS : ∀ ε : ℝ, 0 < ε → ∃ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) ∧ U' ≤ U ∧ ∀ g ∈ U',
      EntriesNormLe₃ (ε * ‖chC g - 1‖) ((Y g).map constantCoeff - 1 - (chC g - 1) • Θ)) :
    SenOp (spc x ρ) δ T := by
  refine ⟨StabilizerInter U E δ, GeneralLinearGroup.map (thD p) (GeneralLinearGroup.map ev M),
    fun g => (Q g).map constantCoeff, isOpen_stabilizerInter F.psc.op hE δ, fun g hg => ?_, fun g hg h hh => ?_,
    fun ε hε => ?_⟩
  · have h := congrArg (fun Z => Z.map (thD p)) (Point₂.crit_eq P F hE R he hg)
    simp only [Matrix.map_mul] at h
    have h1 : ((spc x ρ g).val.map (fun a => G.fD p (δ⁻¹ a))).map (thD p) =
        (spc x ρ g).val.map (W.cI δ) := by
      ext i k
      exact G.thetaBdR_algClosureToBdRPlus _
    have h2 : ((GeneralLinearGroup.map ev M).val.map (σDp g)).map (thD p) =
        (GeneralLinearGroup.map (thD p) (GeneralLinearGroup.map ev M)).val.map (σC g) := by
      ext i k
      exact G.thetaBdR_galois _ _
    have h3 : ((Q g).map e).map (thD p) =
        ((Q g).map constantCoeff).map (fun a => (a : ℂ_[p])) := by
      ext i k
      exact th_e P F he _
    rw [h1, h2, h3] at h
    exact h
  · refine Matrix.ext fun i k => ?_
    simp only [Matrix.map_apply]
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Point₂.cof P F R hg.1 h hh 0 i k
  · obtain ⟨U', h1, h2, h3⟩ := hS ε hε
    refine ⟨U', h1, fun g hg i j => ?_⟩
    have h4 := h3 g hg i j
    have e1 : iq (((Q g).map constantCoeff - 1 - ((epsL g : Qp p) - 1) • T) i j) =
        eL (((Y g).map constantCoeff - 1 - (chC g - 1) • Θ) i j) := by
      have a1 : iq (((Q g).map constantCoeff) i j) = eL (((Y g).map constantCoeff) i j) := by
        simp only [Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply]
        exact R _ (h2 hg) 0 i j
      have a2 : iq ((1 : Matrix (Fin n) (Fin n) (Qp p)) i j) =
          eL ((1 : Matrix (Fin n) (Fin n) Λ) i j) := by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [Matrix.one_apply_ne hij]
      have a3 : iq ((((epsL g : Qp p) - 1) • T) i j) = eL (((chC g - 1) • Θ) i j) := by
        rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hT, Algebra.smul_def, map_mul,
          P.alg, map_sub, map_one]
        rfl
      simp only [Matrix.sub_apply, map_sub]
      rw [a1, a2, a3]
    have e2 : ∀ a : Qp p, ‖iq a‖ = ‖a‖ := fun a => PadicComplex.norm_extends p a
    have e3 : ‖chC g - 1‖ = ‖(epsL g : Qp p) - 1‖ := by
      rw [← e2, map_sub, map_one]
      rfl
    rw [← e2, e1, ← e3]
    exact (P.nrm _).trans h4

end
end SenOperatorAtPoint
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenFamilyExistence
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations ClearingDenominatorsNorm SenOperatorAtPoint

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ} {H : Subgroup (Γ p)}
  {ρ : Γ p → GL (Fin n) A}

theorem rho_one (hh : BreuilKisin.Hom H ρ) : ρ 1 = 1 := by
  have := hh 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem ev_dvd (hh : BreuilKisin.Hom H ρ) (hc : BreuilKisin.IsPadicContinuousAtOne H ρ) {g : Γ p} (hg : g ∈ H) (k : ℕ) :
    ∀ᶠ h in 𝓝[(H : Set (Γ p))] g, ∀ i j, (p : A) ^ k ∣ (ρ h).val i j - (ρ g).val i j := by
  obtain ⟨Uk, hU, hk⟩ := hc k
  have hm : Continuous fun h : Γ p => g⁻¹ * h := by fun_prop
  have ho : {h : Γ p | g⁻¹ * h ∈ Uk} ∈ 𝓝 g :=
    (hU.preimage hm).mem_nhds (by simp [Uk.one_mem])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ho] with h hS hO i j
  have h1 : g⁻¹ * h ∈ H := H.mul_mem (H.inv_mem hg) hS
  have e : (ρ h).val = (ρ g).val * (ρ (g⁻¹ * h)).val := by
    rw [← Units.val_mul, ← hh g hg _ h1, mul_inv_cancel_left]
  have e2 : (ρ h).val i j - (ρ g).val i j = ((ρ g).val * ((ρ (g⁻¹ * h)).val - 1)) i j := by
    rw [mul_sub, mul_one, ← e]
    rfl
  rw [e2, Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => (hk _ hO h1 l j).mul_left _

theorem isRepL_spc (hH : IsOpen (H : Set (Γ p))) (hh : BreuilKisin.Hom H ρ) (hc : BreuilKisin.IsPadicContinuousAtOne H ρ) {E : PadicCoeffField p}
    (x : A →ₐ[ℤ_[p]] OE E) : IsRepL H (spc x ρ) := by
  refine ⟨hH, fun a ha b hb => ?_, ?_⟩
  · simp only [spc, toL]
    rw [hh a ha b hb, map_mul, map_mul]
  · intro g hg
    refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_
    refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
    filter_upwards [ev_dvd hh hc hg k] with h hd
    obtain ⟨c, hc'⟩ := hd i j
    have e : (spc x ρ h).val i j - (spc x ρ g).val i j = (p : Qp p) ^ k * pointToAlgebraicClosure x c := by
      have := congrArg (pointToAlgebraicClosure x) hc'
      simp only [map_sub, map_mul, map_pow, map_natCast] at this
      exact this
    rw [dist_eq_norm]
    change ‖(spc x ρ h).val i j - (spc x ρ g).val i j‖ < ε
    rw [e, norm_mul, norm_pow, algClosure_norm_prime]
    have h1 : ‖pointToAlgebraicClosure x c‖ ≤ 1 := (x c).2.2
    have h2 : 0 ≤ (p : ℝ)⁻¹ ^ k := by positivity
    nlinarith [norm_nonneg (pointToAlgebraicClosure x c)]
end

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]

theorem norm_prime_pow_mul_le₂ (k : ℕ) (y : Λ) : ‖(p : Λ) ^ k * y‖ ≤ (p : ℝ) ^ (-k : ℤ) * ‖y‖ := by
  have e : (p : Λ) ^ k * y = ((p : ℂ_[p]) ^ k) • y := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  have e2 : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    have : ‖((p : Qp p) : ℂ_[p])‖ = ‖(p : Qp p)‖ := PadicComplex.norm_extends p _
    rw [← algClosure_norm_prime, ← this]
    simp
  rw [e]
  refine (norm_smul_le _ _).trans ?_
  rw [norm_pow, e2, _root_.zpow_neg, zpow_natCast, inv_pow]
end

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [CompleteSpace Λ] [IsUltrametricDist Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)] {n : ℕ}

theorem fam_ex (hT : NormalisedTracesExist p) (hL : TateSenCoordinatewise p) (hD : DecompletionOverAdicThickening p) {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) {ρ : Γ p → GL (Fin n) A} (hh : BreuilKisin.Hom H ρ) (hc : BreuilKisin.IsPadicContinuousAtOne H ρ)
    {σ : Γ p → Λ →+* Λ} {I : Type} {c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]} {θ : BdRPlusWithCoefficients p A →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
    (act : IsIsometricSemilinearAction σ) (crd : IsFixedOrthonormalBasis σ I c)
    (dif : IsAdicThickening (BdRPlusWithCoefficients p A) σ (gD A) θ (jD p A (W.tD p)) ((jD p A).comp (G.fD p)) ℓ)
    (gfix : ∀ g a, gD A g (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p A (aR p A a))
    (nr : ∀ a, ‖θ (coeffAinfToBdRPlus p A (aR p A a))‖ ≤ 1)
    (cn : ∀ (f : Γ p → A) (S : Set (Γ p)), (∀ g ∈ S, ∀ k : ℕ, ∀ᶠ h in 𝓝[S] g, (p : A) ^ k ∣ f h - f g) →
      ContinuousOn (fun g => coeffAinfToBdRPlus p A (aR p A (f g))) S) :
    ∃ (U : Subgroup (Γ p)) (γ : Γ p) (M : GL (Fin n) (BdRPlusWithCoefficients p A))
      (V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) (Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧),
      Fam σ θ ℓ ρ U γ M V Y := by
  obtain ⟨C, hC1, hC⟩ := hT
  obtain ⟨cc, hc0, hDc⟩ := hD C hC1
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c0, hc1⟩ := exists_pow_lt_of_lt_one hc0 (inv_lt_one_of_one_lt₀ hp)
  have hc2 : (p : ℝ) ^ (-c0 : ℤ) ≤ cc := by
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact hc1.le
  obtain ⟨U0, hU0, hUk⟩ := hc c0
  let H1 : Subgroup (Γ p) := H ⊓ U0
  have hH1 : IsOpen (H1 : Set (Γ p)) := hH.inter hU0
  obtain ⟨m0, hm⟩ := hC H1 hH1
  let m := max m0 c0
  obtain ⟨γ, R, hTS⟩ := hm m (le_max_left _ _)
  obtain ⟨R', hTS'⟩ := (hL Λ σ I c act crd).1 H1 m γ C R (by linarith) hTS
  let r : A →+* BdRPlusWithCoefficients p A := (coeffAinfToBdRPlus p A).comp (aR p A)
  let Uc : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A) := fun g => (ρ g).val.map r
  have hpm : (p : ℝ) ^ (-m : ℤ) ≤ cc := (zpow_le_zpow_right₀ hp.le (by
    have : c0 ≤ m := le_max_right _ _
    omega)).trans hc2
  have hCo : IsContinuousMatrixOneCocycle (gD A) H1 Uc := by
    refine ⟨?_, fun g hg h hh' => ?_, ?_⟩
    · simp only [Uc, rho_one hh]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    · have e : (Uc h).map (gD A g) = Uc h := by
        ext i k
        exact gfix g _
      rw [e]
      simp only [Uc]
      rw [hh g hg.1 h hh'.1, Units.val_mul, Matrix.map_mul]
    · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      refine cn (fun g => (ρ g).val i j) _ fun g hg k => ?_
      have := (ev_dvd hh hc hg.1 k).filter_mono (nhdsWithin_mono g (inf_le_left : H1 ≤ H))
      filter_upwards [this] with h hh'
      exact hh' i j
  have hSm : ∀ g ∈ H1, EntriesNormLe₃ cc ((Uc g).map θ - 1) := fun g hg i j => by
    obtain ⟨b, hb⟩ := hUk g hg.2 hg.1 i j
    let ψ : A →+* Λ := θ.comp r
    have e : ((Uc g).map θ - 1) i j = (p : Λ) ^ c0 * ψ b := by
      have e1 := congrArg ψ hb
      simp only [map_mul, map_pow, map_natCast, Matrix.sub_apply, map_sub] at e1
      rw [← e1]
      simp only [Matrix.sub_apply, Matrix.map_apply, Uc]
      congr 1
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [Matrix.one_apply_ne hij]
    rw [e]
    refine (norm_prime_pow_mul_le₂ c0 _).trans ?_
    have h1 : ‖ψ b‖ ≤ 1 := nr b
    have h2 : (0 : ℝ) ≤ (p : ℝ) ^ (-c0 : ℤ) := by positivity
    nlinarith [norm_nonneg (ψ b)]
  obtain ⟨M, V, Y, hP, hR⟩ := hDc Λ (BdRPlusWithCoefficients p A) σ (gD A) θ _ _ ℓ H1 m γ R' n Uc act dif hTS' hpm hCo hSm
  exact ⟨Hmm H1 m, γ, M, V, Y, act, dif, hP, fun g hg κ i k => (hR g hg).2.2 κ i k,
    fun g hg i k => (hR g hg).2.1 i k, fun g hg => (hR g hg).1⟩

end
end SenFamilyExistence
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace FixedCharpolyEquations
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations ClearingDenominatorsNorm SenOperatorAtPoint SenFamilyExistence

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {n : ℕ} {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}

theorem map_galois_cyclotomicUnit (F : Fam σ θ ℓ ρ U γ M V Y) (g h : Γ p) :
    Units.map (σ g : Λ →* Λ) (chU Λ h) = chU Λ h := by
  ext
  simp only [chU, Units.coe_map]
  change σ g (algebraMap ℂ_[p] Λ (G.eC h)) = algebraMap ℂ_[p] Λ (G.eC h)
  rw [F.act.alg, G.galois_cyclotomicCharacter_padicComplex]

theorem eqn_fix (F : Fam σ θ ℓ ρ U γ M V Y) (a : ℤ) (k : ℕ)
    (z : (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin k × Fin k)) :
    Fxd σ U (eqn (Y γ) (chU Λ γ) a k z) := fun g hg => by
  have e : (Y γ).map (PowerSeries.map (σ g)) = Y γ := by
    ext i k κ
    simpa [coeff_map] using F.fx γ F.psc.mem κ i k g hg
  rw [eqn_map, e, map_galois_cyclotomicUnit F]

def fxR (_F : Fam σ θ ℓ ρ U γ M V Y) : Subring Λ where
  carrier := {y | Fxd σ U y}
  mul_mem' := fun {a b} ha hb g hg => by rw [map_mul, ha g hg, hb g hg]
  one_mem' := fun g _ => map_one _
  add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
  zero_mem' := fun g _ => map_zero _
  neg_mem' := fun {a} ha g hg => by rw [map_neg, ha g hg]

theorem isClosed_fixedSubring (F : Fam σ θ ℓ ρ U γ M V Y) : IsClosed (fxR F : Set Λ) := by
  have e : (fxR F : Set Λ) = ⋂ g ∈ U, {y | σ g y = y} := by
    ext y
    simp only [Set.mem_iInter]
    rfl
  rw [e]
  refine isClosed_biInter fun g _ => isClosed_eq ?_ continuous_id
  exact (AddMonoidHomClass.isometry_of_norm (σ g) (F.act.iso g)).continuous

theorem sen_ex (hS : SenDerivativeAtOne p) [CompleteSpace Λ] [IsUltrametricDist Λ] (F : Fam σ θ ℓ ρ U γ M V Y) :
    ∃ Θ : Matrix (Fin n) (Fin n) Λ, (∀ i j, Fxd σ U (Θ i j)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) ∧ U' ≤ U ∧ ∀ g ∈ U',
        EntriesNormLe₃ (ε * ‖chC g - 1‖) ((Y g).map constantCoeff - 1 - (chC g - 1) • Θ) := by
  have hc : ∀ (f : Λ⟦X⟧) (u : Λ), constantCoeff (rescale u f) = constantCoeff f := fun f u => by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simp
  obtain ⟨Θ, h1, h2⟩ := hS Λ U n (fun g => (Y g).map constantCoeff) F.act.nrm F.psc.op
    (fun g hg h hh => by
      have e : ((Y h).map (rescale (chU Λ g : Λ))).map constantCoeff = (Y h).map constantCoeff := by
        ext i k
        exact hc _ _
      rw [F.psc.mul g hg h hh]
      have := Matrix.map_mul (L := Y g) (M := (Y h).map (rescale (chU Λ g : Λ)))
        (f := (constantCoeff (R := Λ)))
      rw [e] at this
      exact this)
    (by
      refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      have := F.psc.cont 0 i j
      simp only [coeff_zero_eq_constantCoeff_apply] at this
      exact this)
    (fun h hh => by
      change (Y h).map constantCoeff = 1
      rw [F.psc.inf h hh]
      exact Matrix.map_one _ (map_zero _) (map_one _))
  refine ⟨Θ, fun i j => ?_, h1⟩
  refine h2 (fxR F) (isClosed_fixedSubring F) (fun a g _ => ?_) (fun g hg i j => ?_) i j
  · rw [F.act.alg]
    exact congrArg _ ((σCa g).commutes a)
  · have := F.fx g hg 0 i j
    simp only [coeff_zero_eq_constantCoeff_apply] at this
    exact this

theorem fixed_charpoly_neg_coeff {Θ : Matrix (Fin n) (Fin n) Λ} (hΘ : ∀ i j, Fxd σ U (Θ i j)) (i : ℕ) :
    Fxd σ U ((-Θ).charpoly.coeff i) := fun g hg => by
  have e : (-Θ).map (σ g) = -Θ := by
    ext a b
    simp [hΘ a b g hg]
  have h := Matrix.charpoly_map (-Θ) (σ g)
  rw [e] at h
  rw [← Polynomial.coeff_map, ← h]

theorem eval_charpoly_neg_coeff {eL : Λ →+* ℂ_[p]} {Θ : Matrix (Fin n) (Fin n) Λ} {T : Matrix (Fin n) (Fin n) (Qp p)}
    (hT : ∀ i j, iq (T i j) = eL (Θ i j)) (i : ℕ) :
    iq ((-T).charpoly.coeff i) = eL ((-Θ).charpoly.coeff i) := by
  have e : (-T).map iq = (-Θ).map eL := by
    ext a b
    simp only [Matrix.map_apply, Matrix.neg_apply, map_neg]
    rw [hT]
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map, e]

end
end FixedCharpolyEquations
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SpecializationConjugacy
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations ClearingDenominatorsNorm SenOperatorAtPoint SenFamilyExistence FixedCharpolyEquations

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]

def Ext (θ : BdRPlusWithCoefficients p A →+* Λ) (E : PadicCoeffField p) (o : OE E →ₐ[ℤ_[p]] A) (δ : Γ p) {N : ℕ} (b : Fin N → Qp p)
    (y : Λ) (D : ℕ) (a' : Fin N → A) : Prop :=
  ∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E') (β : Γ p)
    (ev : BdRPlusWithCoefficients p A →+* BdRPlus p) (eL : Λ →+* ℂ_[p]), x.comp o = inc h → FixE E β →
    Pt θ E' x (β * δ) ev eL → ∀ q, iq q = eL y →
      (p : Qp p) ^ D * (β * δ) q = ∑ i, pointToAlgebraicClosure x (a' i) * β (b i)

variable {θ : BdRPlusWithCoefficients p A →+* Λ} {n : ℕ} {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}
  {H : Subgroup (Γ p)} {E : PadicCoeffField p} {δ : Γ p} {o : OE E →ₐ[ℤ_[p]] A} {N : ℕ} {b : Fin N → Qp p}
  {e : (Qp p)⟦X⟧ →+* BdRPlus p}

def Spc (θ : BdRPlusWithCoefficients p A →+* Λ) : Prop := ∀ (E' : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E') (δ' : Γ p),
  FiniteDimensional ℚ_[p] E' → ∃ ev eL, Pt θ E' x δ' ev eL

theorem conj_eq (δ β : Γ p) : β * δ = δ * (δ⁻¹ * β * δ) := by group

open Classical in
theorem boxes (hD : DeRhamBasisLaws p) (hC : EigenbasisCriterionAtPoint p) (hH : IsOpen (H : Set (Γ p))) (hh : BreuilKisin.Hom H ρ)
    (hc : BreuilKisin.IsPadicContinuousAtOne H ρ) (F : Fam σ θ ℓ ρ U γ M V Y) (he : IsEv p e) (sp : Spc θ)
    (hb : ∀ β, FixE E β → δ⁻¹ * β * δ ∈ H)
    (dec : ∀ y, Fxd σ U y → ∃ D a', Ext θ E o δ b y D a')
    (nd : ∀ v : Fin N → Qp p, (∀ β, FixE E β → ∑ i, v i * β (b i) = 0) → ∀ i, v i = 0) (a c : ℤ) :
    ∃ S : Finset A, ∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E'),
      FiniteDimensional ℚ_[p] E' → x.comp o = inc h →
      (IsTauDeRham H (spc x ρ) δ a c ↔ ∀ s ∈ S, x s = 0) := by
  let k := (c - a + 1).toNat
  choose D a' hx using fun z => dec _ (eqn_fix F a k z)
  refine ⟨Finset.univ.image fun zi : ((Fin n × Fin n) ⊕ (Fin n × Fin n × Fin k × Fin k)) × Fin N =>
    a' zi.1 zi.2, fun E' h x fd hxo => ?_⟩
  have rep := isRepL_spc hH hh hc x
  have key : ∀ β, FixE E β →
      ((∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs (spc x ρ) (β * δ) w) ↔
        ∀ z, ∑ i, pointToAlgebraicClosure x (a' z i) * β (b i) = 0) := fun β hβ => by
    obtain ⟨ev, eL, P⟩ := sp E' x (β * δ) fd
    obtain ⟨Q, R⟩ := ex_Q P F fd
    rw [Point₂.crit hC P F fd R he a k]
    refine forall_congr' fun z => ?_
    rw [← hx z E' h x β ev eL hxo hβ P _ (Point₂.eqn_eq P F R a k z)]
    constructor
    · intro h0
      rw [h0]
      simp
    · intro h0
      have hp : (p : Qp p) ^ D z ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      have h1 := (mul_eq_zero.1 h0).resolve_left hp
      exact (map_eq_zero_iff _ (AlgEquiv.injective _)).1 h1
  have dep : ∀ β, FixE E β →
      ((∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs (spc x ρ) (β * δ) w) ↔
        ∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs (spc x ρ) δ w) := fun β hβ => by
    rw [conj_eq δ β]
    exact exists_congr fun w => and_congr_right fun _ => hD.dep n H _ δ w rep _ (hb β hβ)
  have e0 : IsTauDeRham H (spc x ρ) δ a c ↔
      ∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs (spc x ρ) δ w := by
    have hb' : ∀ w : ℤ, (a ≤ w ∧ w ≤ c) ↔ (a ≤ w ∧ w < a + k) := fun w => by
      simp only [k]
      omega
    simp only [IsTauDeRham, hb']
    exact and_iff_right rep
  rw [e0]
  constructor
  · intro hw s hs
    obtain ⟨⟨z, i⟩, -, rfl⟩ := Finset.mem_image.1 hs
    have := nd (fun i => pointToAlgebraicClosure x (a' z i)) (fun β hβ => (key β hβ).1 ((dep β hβ).2 hw) z) i
    exact Subtype.ext this
  · intro hs
    have h1 : FixE E (1 : Γ p) := fun _ _ => rfl
    refine (dep 1 h1).1 ((key 1 h1).2 fun z => Finset.sum_eq_zero fun i _ => ?_)
    have : x (a' z i) = 0 := hs _ (Finset.mem_image.2 ⟨(z, i), Finset.mem_univ _, rfl⟩)
    have e2 : pointToAlgebraicClosure x (a' z i) = 0 := congrArg Subtype.val this
    rw [e2, zero_mul]

end
end SpecializationConjugacy
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SenPolynomialAtPoint
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations ClearingDenominatorsNorm SenOperatorAtPoint SenFamilyExistence FixedCharpolyEquations SpecializationConjugacy

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [CompleteSpace Λ] [IsUltrametricDist Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {n : ℕ} {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}
  {H : Subgroup (Γ p)} {E : PadicCoeffField p} {δ : Γ p} {o : OE E →ₐ[ℤ_[p]] A} {N : ℕ} {b : Fin N → Qp p}
  {e : (Qp p)⟦X⟧ →+* BdRPlus p}

theorem pt_sen (hS : SenPolynomialLaws p) (hH : IsOpen (H : Set (Γ p))) (hh : BreuilKisin.Hom H ρ)
    (hc : BreuilKisin.IsPadicContinuousAtOne H ρ) (F : Fam σ θ ℓ ρ U γ M V Y) (he : IsEv p e) (sp : Spc θ)
    (hb : ∀ β, FixE E β → δ⁻¹ * β * δ ∈ H) {Θ : Matrix (Fin n) (Fin n) Λ}
    (hΘf : ∀ i j, Fxd σ U (Θ i j))
    (hΘ : ∀ ε : ℝ, 0 < ε → ∃ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) ∧ U' ≤ U ∧ ∀ g ∈ U',
      EntriesNormLe₃ (ε * ‖chC g - 1‖) ((Y g).map constantCoeff - 1 - (chC g - 1) • Θ))
    {D : ℕ → ℕ} {a' : ℕ → Fin N → A} (hx : ∀ i, Ext θ E o δ b ((-Θ).charpoly.coeff i) (D i) (a' i))
    (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E') (fd : FiniteDimensional ℚ_[p] E')
    (hxo : x.comp o = inc h) (P : Polynomial (Qp p)) (hP : IsSen (spc x ρ) δ P) (β : Γ p) (hβ : FixE E β) :
    P.natDegree ≤ n ∧ ∀ i, (p : Qp p) ^ D i * P.coeff i = ∑ j, pointToAlgebraicClosure x (a' i j) * β (b j) := by
  have rep := isRepL_spc hH hh hc x
  obtain ⟨ev, eL, Pt'⟩ := sp E' x (β * δ) fd
  obtain ⟨Q, R⟩ := ex_Q Pt' F fd
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin n) (Fin n) (Qp p), ∀ i j, iq (T i j) = eL (Θ i j) := by
    choose T hT using fun i j => Pt.alg_of Pt' F fd (hΘf i j)
    exact ⟨T, hT⟩
  have so : SenOp (spc x ρ) (β * δ) T := Point₄.senOp Pt' F fd R he hT hΘ
  have i1 : IsSen (spc x ρ) (β * δ) ((-T).charpoly.map ((β * δ : Γ p) : Qp p →+* Qp p)) := ⟨T, so, rfl⟩
  have i2 : IsSen (spc x ρ) (β * δ) P := by
    rw [conj_eq δ β]
    exact (hS.dep n H _ δ P rep _ (hb β hβ)).2 hP
  have e1 := hS.uq n _ _ _ _ i2 i1
  constructor
  · rw [e1]
    refine Polynomial.natDegree_map_le.trans ?_
    rw [Matrix.charpoly_natDegree_eq_dim]
    simp
  · intro i
    rw [← hx i E' h x β ev eL hxo hβ Pt' _ (eval_charpoly_neg_coeff hT i), e1, Polynomial.coeff_map]
    rfl

theorem senPolynomial_coeff_specialization (hS : SenPolynomialLaws p) (hL : SenDerivativeAtOne p) (hH : IsOpen (H : Set (Γ p))) (hh : BreuilKisin.Hom H ρ)
    (hc : BreuilKisin.IsPadicContinuousAtOne H ρ) (F : Fam σ θ ℓ ρ U γ M V Y) (he : IsEv p e) (sp : Spc θ)
    (hb : ∀ β, FixE E β → δ⁻¹ * β * δ ∈ H)
    (dec : ∀ y, Fxd σ U y → ∃ D a', Ext θ E o δ b y D a') {τ : Fin N → E}
    (ht : ∀ (v : Fin N → Qp p) (y : Qp p), (∀ β, FixE E β → y = ∑ i, v i * β (b i)) →
      y = ∑ i, (τ i : Qp p) * v i) :
    ∃ (k : ℕ) (s : ℕ → A), ∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E'),
      FiniteDimensional ℚ_[p] E' → x.comp o = inc h → ∀ P, IsSen (spc x ρ) δ P →
        ∀ i, (p : Qp p) ^ k * P.coeff i = x (s i) := by
  obtain ⟨Θ, hΘf, hΘ⟩ := sen_ex hL F
  choose D a' hx using fun i => dec _ (fixed_charpoly_neg_coeff hΘf i)
  obtain ⟨D1, hD1⟩ := clr fun j => (τ j : Qp p)
  let tt : Fin N → OE E := fun j => cO D1 (τ j) (hD1 j)
  let K := ∑ i ∈ Finset.range (n + 1), D i
  have hK : ∀ i, i ≤ n → D i ≤ K := fun i hi =>
    Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine ⟨D1 + K, fun i => if i ≤ n then (p : A) ^ (K - D i) * ∑ j, o (tt j) * a' i j else 0,
    fun E' h x fd hxo P hP i => ?_⟩
  have h1 : FixE E (1 : Γ p) := fun _ _ => rfl
  have hp := fun β hβ => pt_sen hS hH hh hc F he sp hb hΘf hΘ hx E' h x fd hxo P hP β hβ
  change _ = pointToAlgebraicClosure x _
  by_cases hi : i ≤ n
  · simp only [hi, if_true, map_mul, map_pow, map_natCast, map_sum, xq_apply_of_comp_eq_inc hxo]
    have e1 := ht (fun j => pointToAlgebraicClosure x (a' i j)) ((p : Qp p) ^ D i * P.coeff i) fun β hβ => (hp β hβ).2 i
    have e2 : (p : Qp p) ^ (D1 + K) = (p : Qp p) ^ (K - D i) * (p : Qp p) ^ D1 * (p : Qp p) ^ D i := by
      rw [← pow_add, ← pow_add]
      congr 1
      have := hK i hi
      omega
    rw [e2, mul_assoc, mul_assoc, e1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ((p : Qp p) ^ D1 * (τ j : Qp p)) * _
    ring
  · have h3 := (hp 1 h1).1
    have e1 : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hi, e1]

end
end SenPolynomialAtPoint
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

namespace PhiModuleTheory.T
noncomputable section

open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations ClearingDenominatorsNorm SenOperatorAtPoint SenFamilyExistence FixedCharpolyEquations SpecializationConjugacy SenPolynomialAtPoint in
theorem clA (p : ℕ) [Fact p.Prime] : NormalisedTracesExist p → TateSenCoordinatewise p → DecompletionOverAdicThickening p → SenDerivativeAtOne p → EvP p → EigenbasisCriterionAtPoint p → FamilyRingsAndPointsExist p →
    DeRhamBasisLaws p → SenPolynomialLaws p → ClA p := by
  intro hT hL hD hSL hEv hCr hSp hLD hLS n H E δ A _ _ o ρ hH _ hf hA hh hc
  obtain ⟨e, he⟩ := hEv
  obtain ⟨Λ, _, _, _, _, _, σ, I, c, θ, ℓ, act, crd, dif, gfix, nr, top, cn, pts⟩ := hSp A hA
  have sp : Spc θ := fun E' x δ' fd => by
    obtain ⟨ev, eL, h1, h2, h3, h4, h5, h6⟩ := pts E' x δ' fd
    exact ⟨ev, eL, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨U, γ, M, V, Y, F⟩ := fam_ex hT hL hD hH hh hc act crd dif gfix nr cn
  obtain ⟨d, kk, π, -, -, hπ⟩ := (hL Λ σ I c act crd).2 U F.psc.op
  obtain ⟨N, b, cf, τ, h1, h2, h3⟩ := fld E d fun l => δ (kk l)
  have hb : ∀ β, FixE E β → δ⁻¹ * β * δ ∈ H := fun β hβ => mem_H H hH δ E hf β hβ
  have dec : ∀ y, Fxd σ U y → ∃ D a', Ext θ E o δ b y D a' := fun y hy =>
    extr δ E o h1 (hπ y hy).2 fun l => top _ ((hπ y hy).1 l)
  exact ⟨fun a c' => boxes hLD hCr hH hh hc F he sp hb dec h2 a c',
    senPolynomial_coeff_specialization hLS hSL hH hh hc F he sp hb dec h3⟩

end
end PhiModuleTheory.T
end
