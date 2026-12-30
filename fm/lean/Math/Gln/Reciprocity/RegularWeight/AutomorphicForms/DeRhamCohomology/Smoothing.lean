import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.FlatFrame
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.FrameCalculus
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.InvariantCutoff
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.InvariantExtension
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ContinuousRepresentatives
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.WeakClosedness
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.SmoothLocalSections
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.PolynomialResolution
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.DifferenceOperator
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ConjugateStar
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise Kronecker
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SmoothingOperatorProof
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ} {c c' : Frm G Gf ι δ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}

open CoefficientSmoothing SmoothingCommutationBounds PairingCovariantDerivative BiequivariantKernelDerivative BiequivariantKernelFubini SmoothingDerivativeBound BiequivariantKernelTranslation in
theorem smoothing_of_flat (hF : Flat) : SmoothingProperties := by
  intro G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w lgf μ _
  have F := (hF G A ι κ Gf δ S w lgf).2.1
  have hs : ∀ c : Frm G Gf ι δ, IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (flt w c a) := fun c => (F c).1
  have hd : ∀ c : Frm G Gf ι δ, IsSmoothForm S c → ∀ a, flt w (dExt w c) a = LocallySymmetricDeRham.dExt S (flt w c a) :=
    fun c hc a => ((F c).2.2.1 hc a).1
  have he : ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) (c : Frm G Gf ι δ), IsEquivariantForm w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.IsEquivariantForm₃ S ⊥ L (flt w c a) :=
    fun L c => ((F c).2.2.2.1 L).1
  refine ⟨fun Φ h Γ L => ⟨fun c hc => ⟨form_formSmoothing hs he h hc, fun k hk => smoo_phiModuleDegree h hc.2 hk, compactSupport_formSmoothing h.cs',
    fun hf => dExt_formSmoothing_comm hs hd h hf.2, fun c' s hc' => formSmoothing_smul_add h.eulerPoincareKernel_smooth.cont h.cs' hc.2 hc'.2 s⟩, norm_formSmoothing_and_dExt_le hs hd h⟩, ?_, ?_⟩
  · intro Φ h g L e hL γ c' f0 bγ f2 bc bd dc
    subst e
    obtain ⟨Q, C, -, b⟩ := norm_formSmoothing_and_dExt_le hs hd (w := w) (Gf := Gf) h
    obtain ⟨Bγ, hB⟩ := id bγ
    have b1 : IsBoundedForm (formSmoothing w g.μG Φ γ) := ⟨C * Bγ, fun x => (b γ f0.2 x Bγ fun q _ => hB _).1⟩
    exact formInnerProduct_dExt_eq_zero_of_dCod_eq_zero (g := g) (L := L) ⟨hL, form_formSmoothing hs he h f0, f2, dominated_of_isBoundedForm b1 bc,
      fun Z => dominated_of_isBoundedForm (bounded_rightDerivative_smoothing hs hd h f0.2 bγ Z) bc, fun Z => dominated_of_isBoundedForm b1 (bd Z)⟩ dc
  · obtain ⟨V, oV, kV, hV⟩ := UnitaryBaseChange.eulerPoincare_homotopic_id G A ι κ S μ inferInstance inferInstance
    refine ⟨V, oV, kV, fun Φ h hz g L e hL c c' f1 f2 dc dd hcp => ?_⟩
    subst e
    have k1 := continuous_of_form hL f1
    have k2 := continuous_of_form hL f2
    have P : MatrixCoefficientHypotheses w g L c c' := ⟨hL, f1, f2, dominated_of_compactSupport k1 k2 f1.1.inv f2.1.inv hcp,
      fun Z => dominated_of_compactSupport (continuous_rightDerivative_of_form hL f1 Z) k2 (invariant_rightDerivative f1.1.inv Z) f2.1.inv (hcp.imp (fun a => cpt_d a Z) id),
      fun Z => dominated_of_compactSupport k1 (continuous_rightDerivative_of_form hL f2 Z) f1.1.inv (invariant_rightDerivative f2.1.inv Z) (hcp.imp id fun a => cpt_d a Z)⟩
    rw [fubini_inner_smoothing P h, hV Φ h hz (bq w g c c') (fun Q R x => smooth_bq_entry P hcp Q R x)
      (fun k hk x => ⟨bq_mul_left_of_mem_K P hk x, bq_mul_right_of_mem_K P hk x⟩) (sum_eps_mul_deriv_bq_eq_zero_of_closed P dc) (sum_deriv_bq_mul_eps_eq_zero_of_coclosed P dd), trace_bq_one_eq_formInnerProduct P]
end SmoothingOperatorProof
theorem smoothingProperties_holds : SmoothingProperties := SmoothingOperatorProof.smoothing_of_flat flat_holds
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem deRhamInputs_holds : DeRhamInputs := ⟨LocallySymmetricDeRham.eulerPoincareProperties_holds, flat_holds, calc_holds, flowC_holds, smoothingProperties_holds, cut_holds, decayingFormReduction_holds, dual_holds,
  harmonicCochainsSmoothDecaying_holds, hodge_holds⟩
end AutomorphicCohomology
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DegreePartKroneckerTwist
open PolynomialRealEvaluation
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]
theorem mv {α β : Type} [Fintype β] (M : Matrix α β ℂ) (v : β → ℂ) (a : α) : M.mulVec v a = ∑ b, M a b * v b := rfl
theorem ev_aff (A : Matrix κ κ ℝ) (v : κ → ℝ) (q : MvPolynomial κ ℂ) (y : κ → ℝ) :
    ev y (PolynomialFormStatements.aff A v q) = ev (A.mulVec (y - v)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [PolynomialFormStatements.aff, ev]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : ev y (PolynomialFormStatements.aff A v (MvPolynomial.X i)) = ((A.mulVec (y - v) i : ℝ) : ℂ) := by
      simp only [PolynomialFormStatements.aff, MvPolynomial.aeval_X, ev, map_sum, MvPolynomial.smul_eval, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.mulVec, dotProduct, Pi.sub_apply]
      push_cast
      rfl
    have hm : ∀ (z : κ → ℝ) (a b : MvPolynomial κ ℂ), ev z (a * b) = ev z a * ev z b := fun _ _ _ => map_mul _ _ _
    rw [map_mul, hm, hm, hp, hX]
    simp [ev]
theorem ev_act (A : Matrix κ κ ℝ) (v : κ → ℝ) (Wg : Matrix δ δ ℂ) (j : ℕ) (φ : PolynomialFormStatements.PolynomialForms κ δ j) (y : κ → ℝ) (P) :
    ev y (PolynomialFormStatements.act A v Wg j φ P) = ∑ P', (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) P.1.1 P'.1.1 * Wg P.2 P'.2) * ev (A.mulVec (y - v)) (φ P') := by
  show MvPolynomial.eval _ (∑ P', _ • PolynomialFormStatements.aff A v (φ P')) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun P' _ => ?_
  rw [MvPolynomial.smul_eval]
  exact congrArg _ (ev_aff A v _ y)
theorem ev_act_one (e : κ → ℝ) (Wg : Matrix δ δ ℂ) (j : ℕ) (φ : PolynomialFormStatements.PolynomialForms κ δ j) (y : κ → ℝ) (s a) :
    ev y (PolynomialFormStatements.act 1 e Wg j φ (s, a)) = Wg.mulVec (fun b => ev (y - e) (φ (s, b))) a := by
  rw [ev_act, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp [UnitaryBaseChange.Lam_one, mv]
  · intro s' _ h
    have : s.1 ≠ s'.1 := fun e => h (Subtype.ext e.symm)
    simp [UnitaryBaseChange.Lam_one, this]
  · simp
def tw (L : Matrix (Finset κ) (Finset κ) ℂ) (Wg : Matrix δ δ ℂ) (j : ℕ) (c : {s : Finset κ // s.card = j} × δ → ℂ) :
    {s : Finset κ // s.card = j} × δ → ℂ :=
  fun P => ∑ s', L P.1.1 s'.1 * Wg.mulVec (fun b => c (s', b)) P.2
section
variable {U : (κ → ℝ) → Matrix δ δ ℂ} {Pm : δ → δ → MvPolynomial κ ℂ}
theorem act_Phi (hP : ∀ y a b, U y a b = ev y (Pm a b)) (A : Matrix κ κ ℝ) (Wg : Matrix δ δ ℂ)
    (hE : ∀ y, Wg * U (A.mulVec y) = U y * Wg) (j : ℕ) (c) :
    PolynomialFormStatements.act A 0 Wg j (Phi Pm j c) = Phi Pm j (tw (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose)) Wg j c) := by
  funext ⟨s, a⟩
  apply real_ext
  intro y
  rw [ev_act, ev_Phi hP, Fintype.sum_prod_type, sub_zero]
  simp only [ev_Phi hP]
  have hR : ∀ s' : {s : Finset κ // s.card = j}, ∑ b', (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) s.1 s'.1 * Wg a b') *
      (U (A.mulVec y)).mulVec (fun b => c (s', b)) b' =
      LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A.transpose) s.1 s'.1 * (U y).mulVec (Wg.mulVec fun b => c (s', b)) a := by
    intro s'
    rw [Matrix.mulVec_mulVec, ← hE, ← Matrix.mulVec_mulVec, mv Wg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [hR]
  rw [mv (U y)]
  simp only [tw, mv (U y), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s' _ => ?_
  ring
theorem act_Phi_one (hP : ∀ y a b, U y a b = ev y (Pm a b)) (hom : ∀ y y', U (y + y') = U y * U y') (e : κ → ℝ) (j : ℕ) (c) :
    PolynomialFormStatements.act 1 e (U e) j (Phi Pm j c) = Phi Pm j c := by
  funext ⟨s, a⟩
  apply real_ext
  intro y
  rw [ev_act_one]
  simp only [ev_Phi hP]
  rw [Matrix.mulVec_mulVec, ← hom, add_sub_cancel]
theorem per_of {j : ℕ} (e : κ → ℝ) (φ : PolynomialFormStatements.PolynomialForms κ δ j) (h : PolynomialFormStatements.act 1 e (U e) j φ = φ) (z s) :
    (U e).mulVec (fun c => ev (z - e) (φ (s, c))) = fun c => ev z (φ (s, c)) := by
  funext a
  rw [← ev_act_one, h]
theorem ev0_Phi (hP : ∀ y a b, U y a b = ev y (Pm a b)) (h0 : U 0 = 1) (j : ℕ) (c) : ev0 (Phi Pm j c) = c := by
  funext ⟨s, a⟩
  show ev 0 _ = _
  rw [ev_Phi hP, h0, Matrix.one_mulVec]
end
def res (j : ℕ) (d : Finset κ × δ → ℂ) : {s : Finset κ // s.card = j} × δ → ℂ := fun P => d (P.1.1, P.2)
def ext (j : ℕ) (c : {s : Finset κ // s.card = j} × δ → ℂ) : Finset κ × δ → ℂ :=
  fun P => if h : P.1.card = j then c (⟨P.1, h⟩, P.2) else 0
theorem res_ext (j : ℕ) (c) : res j (ext (κ := κ) (δ := δ) j c) = c := by
  funext ⟨s, a⟩
  simp [res, ext, s.2]
theorem sum_card (j : ℕ) (f : Finset κ → ℂ) (h : ∀ P, P.card ≠ j → f P = 0) :
    ∑ P, f P = ∑ s : {s : Finset κ // s.card = j}, f s.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun s : Finset κ => s.card = j) (by simp) f]
  refine (Finset.sum_subset (Finset.subset_univ _) fun P _ hP => h P (by simpa using hP)).symm
theorem res_W (L : Matrix (Finset κ) (Finset κ) ℂ) (hL : ∀ P Q, P.card ≠ Q.card → L P Q = 0) (Wg : Matrix δ δ ℂ) (j : ℕ)
    (d : Finset κ × δ → ℂ) :
    res j ((Matrix.kroneckerMap (· * ·) L Wg).mulVec d) = tw L Wg j (res j d) := by
  funext ⟨s, b⟩
  show (Matrix.kroneckerMap (· * ·) L Wg).mulVec d (s.1, b) = _
  rw [mv, Fintype.sum_prod_type, sum_card j]
  · refine Finset.sum_congr rfl fun s' _ => ?_
    rw [mv Wg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp [res, mul_assoc]
  · intro P hP
    simp [hL s.1 P (by rw [s.2]; exact fun e => hP e.symm)]
theorem ext_tw (L : Matrix (Finset κ) (Finset κ) ℂ) (hL : ∀ P Q, P.card ≠ Q.card → L P Q = 0) (Wg : Matrix δ δ ℂ) (j : ℕ) (c) :
    ext j (tw L Wg j c) = (Matrix.kroneckerMap (· * ·) L Wg).mulVec (ext j c) := by
  funext ⟨P, b⟩
  by_cases h : P.card = j
  · have := congrFun (res_W L hL Wg j (ext j c)) (⟨P, h⟩, b)
    rw [res_ext] at this
    simp only [ext, h, dite_true]
    exact this.symm
  · simp only [ext, h, dite_false]
    rw [mv]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    by_cases h' : x.1.card = j
    · have : L P x.1 = 0 := hL _ _ (by rw [h']; exact h)
      simp [this]
    · simp [ext, h']
end DegreePartKroneckerTwist
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedActionValues
open PolynomialRealEvaluation DegreePartKroneckerTwist
variable {T Q M 𝒬 ℳ κ δ : Type} [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ]
def ff (Pm : δ → δ → MvPolynomial κ ℂ) (j : ℕ) : (Finset κ × δ → ℂ) →ₗ[ℂ] PolynomialFormStatements.PolynomialForms κ δ j where
  toFun d := Phi Pm j (res j d)
  map_add' d d' := by
    funext P
    simp [Phi, res, mul_add, Finset.sum_add_distrib]
  map_smul' c d := by
    funext P
    simp [Phi, res, Finset.smul_sum, MvPolynomial.smul_eq_C_mul, mul_left_comm]
def ee (j : ℕ) : PolynomialFormStatements.PolynomialForms κ δ j →ₗ[ℂ] (Finset κ × δ → ℂ) where
  toFun φ := ext j (ev0 φ)
  map_add' φ ψ := by
    funext P
    show ext j (ev0 (φ + ψ)) P = ext j (ev0 φ) P + ext j (ev0 ψ) P
    by_cases h : P.1.card = j
    · simp only [ext, dif_pos h, ev0]
      exact map_add (MvPolynomial.eval _) _ _
    · simp [ext, h]
  map_smul' c φ := by
    funext P
    show ext j (ev0 (c • φ)) P = c • ext j (ev0 φ) P
    by_cases h : P.1.card = j
    · simp only [ext, dif_pos h, ev0, smul_eq_mul]
      exact MvPolynomial.smul_eval _ _ _
    · simp [ext, h]
theorem transl_lin {S 𝒢 N N' : Type} [CommRing S] [Group 𝒢] [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
    (l : N →ₗ[S] N') (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => l (f y)) g = l (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
theorem transl_p {N : Type} [AddCommGroup N] [Module ℂ N] (p : 𝒬 →* ℳ) (t : MonoidAlgebra ℂ 𝒬) (G : ℳ → N) (g : 𝒬) :
    ArithmeticGroupCohomology.transl N (MonoidAlgebra.mapDomain p t) G (p g) = ArithmeticGroupCohomology.transl N t (fun y => G (p y)) g := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht, MonoidAlgebra.mapDomain_add]
  | single h c => simp [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.mapDomain_single]
structure Dat {j : ℕ} (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬)
    (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ) (U : (κ → ℝ) → Matrix δ δ ℂ)
    (ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)) (Pm : δ → δ → MvPolynomial κ ℂ) : Prop where
  par : AbPar ι ι' π σ p K W ad u U
  hP : ∀ y a b, U y a b = ev y (Pm a b)
  h0 : U 0 = 1
  rn : ∀ n : π.ker, ρ n = PolynomialFormStatements.act 1 (u n) (U (u n)) j
  rs : ∀ m, ρ (σ m) = PolynomialFormStatements.act (ad m⁻¹) 0 (W (σ m)) j
theorem dat {j : ℕ} {ι : Q →* 𝒬} {ι' : M →* ℳ} {π : Q →* M} {σ : M →* Q} {p : 𝒬 →* ℳ} {K : Subgroup 𝒬}
    {W : Q →* Matrix δ δ ℂ} {ad : M →* Matrix κ κ ℝ} {u : π.ker → κ → ℝ} {U : (κ → ℝ) → Matrix δ δ ℂ} {v : Q → κ → ℝ}
    {ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)} {Pm : δ → δ → MvPolynomial κ ℂ}
    (h : AbPar ι ι' π σ p K W ad u U) (hv : PolynomialFormStatements.Split π σ u v) (hP : ∀ y a b, U y a b = ev y (Pm a b))
    (hρ : ∀ g, ρ g = PolynomialFormStatements.act (ad (π g)⁻¹) (v g) (W g) j) : Dat ι ι' π σ p K W ad u U ρ Pm := by
  have u1 : u 1 = 0 := by
    have := h.add 1 1
    rw [mul_one] at this
    simpa using this
  have hn : ∀ n : π.ker, π n = 1 := fun n => n.2
  refine ⟨h, hP, ?_, fun n => ?_, fun m => ?_⟩
  · have := h.act 1
    rw [u1] at this
    simpa using this.symm
  · obtain ⟨n', h1, h2⟩ := hv n
    have : n' = n := Subtype.ext (by simpa [hn n] using h1)
    subst this
    rw [hρ, hn, ← h2, h.act]
    simp
  · obtain ⟨n', h1, h2⟩ := hv (σ m)
    have : n' = 1 := Subtype.ext (by simpa [h.sec m] using h1)
    subst this
    rw [hρ, h.sec, ← h2, u1]
section
variable {j : ℕ} {ι : Q →* 𝒬} {ι' : M →* ℳ} {π : Q →* M} {σ : M →* Q} {p : 𝒬 →* ℳ} {K : Subgroup 𝒬}
  {W : Q →* Matrix δ δ ℂ} {ad : M →* Matrix κ κ ℝ} {u : π.ker → κ → ℝ} {U : (κ → ℝ) → Matrix δ δ ℂ}
  {ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)} {Pm : δ → δ → MvPolynomial κ ℂ} {a : (Level.triv ℂ K).Act T}
def Inv (a : (Level.triv ℂ K).Act T) (ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)) (ι : Q →* 𝒬) (π : Q →* M)
    (f : ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j)) : Prop :=
  ∀ (n : π.ker) g, ρ n (f.val ((ι n)⁻¹ * g)) = f.val g
theorem fn_right (f : ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j)) (g : 𝒬) {k : 𝒬} (hk : k ∈ K) : f.val (g * k) = f.val g := by
  have := f.2 (⟨k, hk⟩ : K) g
  exact this.trans (one_smul ℂ _)
theorem fix (f : ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j)) (hf : Inv a ρ ι π f) (n : π.ker) (g : 𝒬) : ρ n (f.val g) = f.val (ι n * g) := by
  have := hf n (ι n * g)
  rwa [inv_mul_cancel_left] at this
theorem phi_of (h : Dat ι ι' π σ p K W ad u U ρ Pm) (f : ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j)) (hf : Inv a ρ ι π f) (g : 𝒬) :
    f.val g = Phi Pm j (ev0 (f.val g)) := by
  obtain ⟨b, hb⟩ := h.par.lat g
  refine per h.hP h.par.hom h.h0 _ b fun i z s => ?_
  obtain ⟨n, hu, hg⟩ := (hb (b i)).1 (Submodule.subset_span (Set.mem_range_self i))
  have h1 : ρ n (f.val g) = f.val g := by
    rw [fix f hf, show ι n * g = g * (g⁻¹ * ι n * g) by group, fn_right f g hg]
  rw [h.rn, hu] at h1
  exact per_of _ _ h1 z s
theorem act_one_phi (h : Dat ι ι' π σ p K W ad u U ρ Pm) (n : π.ker) (c) : ρ n (Phi Pm j c) = Phi Pm j c := by
  rw [h.rn]
  exact congrFun (congrArg _ rfl) _ |>.trans (by rw [act_Phi_one h.hP h.par.hom])
theorem val_eq (h : Dat ι ι' π σ p K W ad u U ρ Pm) (f : ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j)) (hf : Inv a ρ ι π f) {g g' : 𝒬}
    (e : p g = p g') : f.val g' = f.val g := by
  have hx : g' * g⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]
  obtain ⟨n, hn⟩ := h.par.dense g _ hx
  have h1 : g' = ι n * g * (g⁻¹ * ((ι n)⁻¹ * (g' * g⁻¹)) * g) := by group
  rw [h1, fn_right f _ hn, ← fix f hf, phi_of h f hf g, act_one_phi h]
end
end TwistedActionValues
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeLinearInvariantsMap
open PolynomialRealEvaluation DegreePartKroneckerTwist TwistedActionValues
variable {T Q M 𝒬 ℳ κ δ : Type} [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ]
theorem val_mul_right_of_mem_level {G N : Type} [Group G] [AddCommGroup N] [Module ℂ N] {K : Subgroup G} {a : (Level.triv ℂ K).Act T}
    (f : ArithmeticGroupCohomology.Fn a N) (g : G) {k : G} (hk : k ∈ K) : f.val (g * k) = f.val g :=
  (f.2 (⟨k, hk⟩ : K) g).trans (one_smul ℂ _)
theorem hLam (A : Matrix κ κ ℝ) (P R : Finset κ) (h : P.card ≠ R.card) : LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam A) P R = 0 := by
  simp [UnitaryBaseChange.Lam_deg A P R h]
theorem mat_apply {Γ : Type} [Group Γ] {I : Type} [Fintype I] [DecidableEq I] (V : Γ →* Matrix I I ℂ) (m : Γ) (d : I → ℂ) :
    matRep V m d = (V m).mulVec d := by
  simp [matRep]
section
variable {j : ℕ} {ι : Q →* 𝒬} {ι' : M →* ℳ} {π : Q →* M} {σ : M →* Q} {p : 𝒬 →* ℳ} {K : Subgroup 𝒬}
  {W : Q →* Matrix δ δ ℂ} {ad : M →* Matrix κ κ ℝ} {u : π.ker → κ → ℝ} {U : (κ → ℝ) → Matrix δ δ ℂ}
  {ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)} {Pm : δ → δ → MvPolynomial κ ℂ} {a : (Level.triv ℂ K).Act T}
  {a' : (Level.triv ℂ (K.map p)).Act T} {W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ}
theorem hEq (h : Dat ι ι' π σ p K W ad u U ρ Pm) (m : M) (y : κ → ℝ) :
    W (σ m) * U ((ad m⁻¹).mulVec y) = U y * W (σ m) := by
  rw [h.par.eqv, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
theorem ff_matRep_equivariant (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (hW : ∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) (m : M) (d) :
    ff Pm j (matRep W' m d) = ρ (σ m) (ff Pm j d) := by
  show Phi Pm j (res j (matRep W' m d)) = ρ (σ m) (Phi Pm j (res j d))
  rw [h.rs, act_Phi h.hP _ _ (hEq h m), mat_apply, hW, res_W _ (hLam _)]
theorem ee_Phi_equivariant (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (hW : ∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) (m : M) (c) :
    ee j (ρ (σ m) (Phi Pm j c)) = matRep W' m (ee j (Phi Pm j c)) := by
  rw [h.rs, act_Phi h.hP _ _ (hEq h m), mat_apply, hW]
  show ext j (ev0 (Phi _ _ _)) = Matrix.mulVec _ (ext j (ev0 (Phi _ _ _)))
  rw [ev0_Phi h.hP h.h0, ev0_Phi h.hP h.h0, ext_tw _ (hLam _)]
theorem ff_ee_eq_Phi_ev0 (φ : PolynomialFormStatements.PolynomialForms κ δ j) : ff Pm j (ee j φ) = Phi Pm j (ev0 φ) := by
  show Phi Pm j (res j (ext j (ev0 φ))) = _
  rw [res_ext]
variable (Pm a) in
def ToPolynomialFormFun (c : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) : ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j) :=
  ⟨fun g => ff Pm j (c.val (p g)), fun k g => by
    show ff Pm j (c.val (p (g * k))) = _
    rw [map_mul, val_mul_right_of_mem_level c _ (Subgroup.mem_map_of_mem p k.2)]
    exact (one_smul ℂ _).symm⟩
theorem toPolynomialFormFun_val (c : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) (g : 𝒬) : (ToPolynomialFormFun (j := j) Pm a c).val g = ff Pm j (c.val (p g)) := rfl
variable (Pm) in
def ToPolynomialFormHom (ha : ∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) :
    ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) →ₗ[T] ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j) where
  toFun := ToPolynomialFormFun Pm a
  map_add' c c' := ArithmeticGroupCohomology.Fn.ext fun g => map_add (ff Pm j) _ _
  map_smul' t c := ArithmeticGroupCohomology.Fn.ext fun g => by
    rw [RingHom.id_apply, ArithmeticGroupCohomology.Fn.smul_val, toPolynomialFormFun_val, ArithmeticGroupCohomology.Fn.smul_val]
    have e1 : ArithmeticGroupCohomology.transl (PolynomialFormStatements.PolynomialForms κ δ j) (a.op t) (ToPolynomialFormFun (j := j) Pm a c).val g =
        ff Pm j (ArithmeticGroupCohomology.transl _ (a.op t) (fun y => c.val (p y)) g) := transl_lin _ _ _ _
    have e2 : ArithmeticGroupCohomology.transl (Finset κ × δ → ℂ) (a'.op t) c.val = ArithmeticGroupCohomology.transl (Finset κ × δ → ℂ) (MonoidAlgebra.mapDomain p (a.op t)) c.val :=
      Level.Act.congr _ (ha t) c.2
    rw [e1, ← transl_p, e2]
abbrev KernelRestrictedFunctionRep (a : (Level.triv ℂ K).Act T) (ρ : Representation ℂ Q (PolynomialFormStatements.PolynomialForms κ δ j)) (ι : Q →* 𝒬) (π : Q →* M) : Rep T π.ker :=
  Rep.res π.ker.subtype (coefficientModule a ρ ι)
def inc (y : groupCohomology (KernelRestrictedFunctionRep a ρ ι π) 0) : ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j) := cohomologyZeroIncl (KernelRestrictedFunctionRep a ρ ι π) y
theorem inc_inv (y : groupCohomology (KernelRestrictedFunctionRep a ρ ι π) 0) : Inv a ρ ι π (inc y) := fun n g =>
  congrArg (fun f : ArithmeticGroupCohomology.Fn a (PolynomialFormStatements.PolynomialForms κ δ j) => f.val g) (rho_cohomologyZeroIncl (KernelRestrictedFunctionRep a ρ ι π) y n)
theorem invariant_Ef0 (h : Dat ι ι' π σ p K W ad u U ρ Pm) (c : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) : Inv a ρ ι π (ToPolynomialFormFun Pm a c) := by
  intro n g
  show ρ n (ff Pm j (c.val (p ((ι n)⁻¹ * g)))) = ff Pm j (c.val (p g))
  have e : p ((ι n)⁻¹ * g) = p g := by
    have hn : π n = 1 := n.2
    rw [map_mul, map_inv, h.par.cmp, hn, map_one, inv_one, one_mul]
  rw [e]
  exact act_one_phi h n _
theorem exE (h : Dat ι ι' π σ p K W ad u U ρ Pm) (c : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) :
    ∃ y : groupCohomology (KernelRestrictedFunctionRep a ρ ι π) 0, inc y = ToPolynomialFormFun Pm a c :=
  exists_cohomologyZeroIncl_eq_of_invariant (KernelRestrictedFunctionRep a ρ ι π) (ToPolynomialFormFun Pm a c) fun n => ArithmeticGroupCohomology.Fn.ext fun g => invariant_Ef0 h c n g
def lE (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (ha : ∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) :
    ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) →ₗ[T] groupCohomology (KernelRestrictedFunctionRep a ρ ι π) 0 where
  toFun c := (exE h c).choose
  map_add' c c' := cohomologyZeroIncl_injective (KernelRestrictedFunctionRep a ρ ι π) (by
    rw [map_add]
    exact ((exE h (c + c')).choose_spec.trans ((ToPolynomialFormHom Pm ha).map_add c c')).trans
      (congrArg₂ (· + ·) (exE h c).choose_spec.symm (exE h c').choose_spec.symm))
  map_smul' t c := cohomologyZeroIncl_injective (KernelRestrictedFunctionRep a ρ ι π) (by
    rw [RingHom.id_apply, map_smul]
    exact ((exE h (t • c)).choose_spec.trans ((ToPolynomialFormHom Pm ha).map_smul t c)).trans
      (congrArg (t • ·) (exE h c).choose_spec.symm))
theorem inc_lE (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (ha : ∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal)
    (c : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) : inc (lE h ha c) = ToPolynomialFormFun Pm a c := (exE h c).choose_spec
def R0 (a' : (Level.triv ℂ (K.map p)).Act T) (h : Dat ι ι' π σ p K W ad u U ρ Pm) (y : groupCohomology (KernelRestrictedFunctionRep a ρ ι π) 0) :
    ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) :=
  ⟨fun x => ee j ((inc y).val (Function.surjInv h.par.surj x)), fun k x => by
    obtain ⟨k0, hk0, e⟩ : ∃ k0 ∈ K, p k0 = k.1 := k.2
    have e' : p (Function.surjInv h.par.surj x * k0) = p (Function.surjInv h.par.surj (x * k.1)) := by
      rw [map_mul, Function.surjInv_eq h.par.surj, Function.surjInv_eq h.par.surj, e]
    show ee j ((inc y).val (Function.surjInv h.par.surj (x * k.1))) = _
    rw [val_eq h _ (inc_inv y) e', fn_right _ _ hk0]
    exact (one_smul ℂ _).symm⟩
theorem R0_p (h : Dat ι ι' π σ p K W ad u U ρ Pm) (y : groupCohomology (KernelRestrictedFunctionRep a ρ ι π) 0) (g : 𝒬) :
    (R0 a' h y).val (p g) = ee j ((inc y).val g) := by
  show ee j ((inc y).val (Function.surjInv h.par.surj (p g))) = _
  rw [val_eq h (inc y) (inc_inv y) (Function.surjInv_eq h.par.surj (p g)).symm]
def lR (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (ha : ∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) :
    groupCohomology (KernelRestrictedFunctionRep a ρ ι π) 0 →ₗ[T] ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) where
  toFun := R0 a' h
  map_add' y y' := ArithmeticGroupCohomology.Fn.ext fun x => by
    have e : inc (y + y') = inc y + inc y' := map_add (cohomologyZeroIncl (KernelRestrictedFunctionRep a ρ ι π)) y y'
    show ee j ((inc (y + y')).val _) = ee j ((inc y).val _) + ee j ((inc y').val _)
    rw [e]
    exact map_add (ee j) _ _
  map_smul' t y := ArithmeticGroupCohomology.Fn.ext fun x => by
    rw [RingHom.id_apply, ArithmeticGroupCohomology.Fn.smul_val]
    have e0 : inc (t • y) = t • inc y := map_smul (cohomologyZeroIncl (KernelRestrictedFunctionRep a ρ ι π)) t y
    have e1 : (R0 a' h (t • y)).val x =
        ee j (ArithmeticGroupCohomology.transl _ (a.op t) (inc y).val (Function.surjInv h.par.surj x)) := by
      show ee j ((inc (t • y)).val _) = _
      rw [e0, ArithmeticGroupCohomology.Fn.smul_val]
    have e2 := transl_lin (ee j) (a.op t) (inc y).val (Function.surjInv h.par.surj x)
    have e3 : (fun z => ee j ((inc y).val z)) = fun z => (R0 a' h y).val (p z) := funext fun z => (R0_p h y z).symm
    have e4 : ArithmeticGroupCohomology.transl (Finset κ × δ → ℂ) (a'.op t) (R0 a' h y).val =
        ArithmeticGroupCohomology.transl (Finset κ × δ → ℂ) (MonoidAlgebra.mapDomain p (a.op t)) (R0 a' h y).val :=
      Level.Act.congr _ (ha t) (R0 a' h y).2
    rw [e1, ← e2, e3, ← transl_p, ← e4, Function.surjInv_eq h.par.surj]
theorem coefficientTransfer_equivariant (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (hW : ∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) (m : M)
    (c : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) :
    ToPolynomialFormFun Pm a (coefficientRepresentation a' (matRep W') ι' m c) = coefficientRepresentation a ρ ι (σ m) (ToPolynomialFormFun Pm a c) := ArithmeticGroupCohomology.Fn.ext fun g => by
  show ff Pm j (matRep W' m (c.val ((ι' m)⁻¹ * p g))) = ρ (σ m) (ff Pm j (c.val (p ((ι (σ m))⁻¹ * g))))
  rw [ff_matRep_equivariant h hW, map_mul p, map_inv, h.par.cmp, h.par.sec]
theorem degreeZeroTransfer_equivariant (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (hW : ∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) (m : M)
    (y y' : groupCohomology (KernelRestrictedFunctionRep a ρ ι π) 0) (hy : inc y' = coefficientRepresentation a ρ ι (σ m) (inc y)) :
    R0 a' h y' = coefficientRepresentation a' (matRep W') ι' m (R0 a' h y) := ArithmeticGroupCohomology.Fn.ext fun x => by
  show ee j ((inc y').val (Function.surjInv h.par.surj x)) = matRep W' m ((R0 a' h y).val ((ι' m)⁻¹ * x))
  rw [hy]
  show ee j (ρ (σ m) ((inc y).val ((ι (σ m))⁻¹ * Function.surjInv h.par.surj x))) = _
  have hp : p ((ι (σ m))⁻¹ * Function.surjInv h.par.surj x) = (ι' m)⁻¹ * x := by
    rw [map_mul, map_inv, h.par.cmp, h.par.sec, Function.surjInv_eq h.par.surj]
  rw [← hp, R0_p h, phi_of h _ (inc_inv y) ((ι (σ m))⁻¹ * Function.surjInv h.par.surj x)]
  exact ee_Phi_equivariant h hW m _
theorem lE_rhoW_equivariant (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (hW : ∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m)))
    (ha : ∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) (m : M)
    (x : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) :
    lE h ha (coefficientRepresentation a' (matRep W') ι' m x) = (cohomologyQuotientRep π.ker (coefficientModule a ρ ι) 0).ρ ((σ m : Q) : Q ⧸ π.ker) (lE h ha x) := by
  apply cohomologyZeroIncl_injective (KernelRestrictedFunctionRep a ρ ι π)
  refine ((inc_lE h ha _).trans (coefficientTransfer_equivariant h hW m x)).trans ?_
  refine Eq.trans ?_ (cohomologyZeroIncl_coh (conjRepMap π.ker (coefficientModule a ρ ι) (σ m)) (lE h ha x)).symm
  show _ = coefficientRepresentation a ρ ι (σ m) (inc (lE h ha x))
  rw [inc_lE]
def mE (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (hW : ∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m)))
    (ha : ∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) :
    EquivariantRepMap (QuotientGroup.kerLift π) (coefficientModule a' (matRep W') ι') (cohomologyQuotientRep π.ker (coefficientModule a ρ ι) 0) where
  l := lE h ha
  h g x := by
    induction g using QuotientGroup.induction_on with
    | H q =>
      have e : ((q : Q) : Q ⧸ π.ker) = ((σ (π q) : Q) : Q ⧸ π.ker) := QuotientGroup.eq.2 (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, h.par.sec, inv_mul_cancel])
      rw [QuotientGroup.kerLift_mk, e]
      exact lE_rhoW_equivariant h hW ha (π q) x
def mR (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (hW : ∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m)))
    (ha : ∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) :
    EquivariantRepMap ((QuotientGroup.mk' π.ker).comp σ) (cohomologyQuotientRep π.ker (coefficientModule a ρ ι) 0) (coefficientModule a' (matRep W') ι') where
  l := lR h ha
  h m y := degreeZeroTransfer_equivariant h hW m y _ (cohomologyZeroIncl_coh (conjRepMap π.ker (coefficientModule a ρ ι) (σ m)) y)
theorem lE_lR (h : Dat ι ι' π σ p K W ad u U ρ Pm)
    (ha : ∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal)
    (y : groupCohomology (KernelRestrictedFunctionRep a ρ ι π) 0) : lE h ha (lR h ha y) = y := by
  apply cohomologyZeroIncl_injective (KernelRestrictedFunctionRep a ρ ι π)
  refine (inc_lE h ha _).trans (ArithmeticGroupCohomology.Fn.ext fun g => ?_)
  show ff Pm j ((R0 a' h y).val (p g)) = (inc y).val g
  rw [R0_p, ff_ee_eq_Phi_ev0, ← phi_of h _ (inc_inv y) g]
end
end HeckeLinearInvariantsMap
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology
namespace InvariantsProof
theorem invK_holds : LatticeVanishingStatements.KernelInvariantsCohomology := by
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U v W' a a' hP hv hW' ha j ρ hρ t k ht x
  choose Pm hPm using hP.pol
  have h : TwistedActionValues.Dat ι ι' π σ p K W ad u U ρ Pm := TwistedActionValues.dat hP hv (fun y a b => hPm a b y) hρ
  let mR := HeckeLinearInvariantsMap.mR (a := a) (a' := a') h hW' ha
  let mE := HeckeLinearInvariantsMap.mE (a := a) (a' := a') h hW' ha
  let i0 : EquivariantRepMap (MonoidHom.id (Q ⧸ π.ker)) (cohomologyQuotientRep π.ker (coefficientModule a ρ ι) 0) (cohomologyQuotientRep π.ker (coefficientModule a ρ ι) 0) :=
    ⟨LinearMap.id, fun _ _ => rfl⟩
  have e : ∀ g : Q ⧸ π.ker, ((QuotientGroup.mk' π.ker).comp σ) (QuotientGroup.kerLift π g) = MonoidHom.id _ g := by
    intro g
    induction g using QuotientGroup.induction_on with
    | H q =>
      rw [QuotientGroup.kerLift_mk]
      exact (QuotientGroup.eq.2 (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hP.sec, inv_mul_cancel]) : ((q : Q) : Q ⧸ π.ker) = ((σ (π q) : Q) : Q ⧸ π.ker)).symm
  have h1 := coh_comp mR mE i0 e (fun y => HeckeLinearInvariantsMap.lE_lR h ha y) k x
  rw [coh_id i0 (fun _ => rfl) (fun _ => rfl)] at h1
  rw [← h1, ← map_smul, ht, map_zero]
end InvariantsProof
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialResolution
theorem polRes_of_parts (hO : OrbitShapiroStatements.OrbSh) (hR : IntegerLatticeInduction.TranslationRepExists) (hS : IntegerLatticeInduction.IntegerFactorCohomologyReduction) (hZL : IntegerLatticeInduction.FinalTranslationSurjective) (hN : IntegerLatticeInduction.LatticeVariableRenaming)
    (hL : LatticeIsomorphismStatements.LatIso) (hI : LatticeVanishingStatements.KernelInvariantsCohomology) : PolRes :=
  PolynomialResolutionStatements.polRes_of DimensionShifting.dimShift_holds (PolynomialAcyclicity.polAcyc_of PolynomialPoincareLemma.polynomialPoincare_holds PolynomialFormEquivariance.polEqv_holds PolynomialFormEquivariance.polMul_holds
    PolynomialPoincareLemma.fnEx_holds (PolynomialCohomologyVanishing.polAc_of (NormalSubgroupVanishing.nVan_of hO (LatticePolynomialVanishing.latPol_of (LatticeTranslationAcyclicity.zPol_of hR hS hZL hN) hL)) hI))
end PolynomialResolution
theorem polRes_holds : PolRes :=
  PolynomialResolution.polRes_of_parts OrbitShapiroLemma.orbSh_holds PolynomialTranslationRep.zRep_holds (LatticeRankInductionStep.zStep_of CyclicShiftSurjective.zCyc_holds) PolynomialTranslationRep.zLast_holds
    PolynomialTranslationRep.latticeVariableRenaming_holds LatticeIsomorphism.latIso_holds InvariantsProof.invK_holds
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector CuspLev)
open LocallySymmetricDeRham.ConjugateHodgeStar (StD dl dualLevel_dualLevel openLev_dl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ConjugateStarHarmonic
open ConjugateStarOnVectors ConjugateStarInnerProduct FormInnerProductVanishing HarmonicFormExistence
section main
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  {w w' : S.CoefficientSystem δ} {M M' : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι δ}
  {i' : M'.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h' : M'.Y →ₗ[ℂ] Frm G Gf ι δ} {L : ArithmeticGroupCohomology.Level ℂ Gf}
  {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ}
theorem J_harm (hD : IsDual w w') (ev : HarmonicModuleProperties g w i h) (ev' : HarmonicModuleProperties g w' i' h') (hst : StD st s) (ol : OpenLev L) {y : M'.Y}
    (hy : Form w' (latticeImage g) (dl L) (h' y)) : ∃ b, h b = J stᵀ (h' y) := by
  have hD' := dual_symm hD
  have fJ : Form w (latticeImage g) L (J stᵀ (h' y)) := by
    have := J_form hD' hst.tr (openLev_dl ol).1 hy
    rwa [dualLevel_dualLevel] at this
  refine harm_of ev ol fJ (J_bdd (ev'.bd y)) (fun j => ?_) (J_closed hD' hst.tr (ev'.hr.sm y) (ev'.hr.cl y).2)
    (J_coclosed hD' hst.tr (ev'.hr.sm y) (ev'.hr.cl y).1) (repr_J stᵀ fun q => ⟨_, ev'.hr.rep y q⟩)
  have e : rightDerivative S (S.Y j) (J stᵀ (h' y)) = J stᵀ (rightDerivative S (S.Y j) (h' y)) := funext fun x => rightDerivative_J (ev'.hr.sm y) _ x
  rw [e]
  exact J_bdd (ev'.rightDerivativeBounded y _)
theorem ann (CA : Calc) (FL : GeodesicAction) (SM : SmoothingProperties) (CU : Cut) (DE : DecayingFormReduction) (hLG : HasCompactOpenSubgroupBasis Gf) [IsTwoSidedHaarMeasure g.μG] (hD : IsDual w w')
    (ev : HarmonicModuleProperties g w i h) (ev' : HarmonicModuleProperties g w' i' h') (hst : StD st s) {Φ} (hΦ : EulerPoincareKernel S g.μG Φ) {Kf m} (C : Cusps S (latticeImage g) Kf m)
    (HOD : ∀ c k, Form w' (latticeImage g) (dl L) c → HasFormDegree (k + 1) c → IsBoundedForm c → dExt w' c = 0 →
      (∀ p, ∃ v, Repr g v fun x => c x p) → (∀ y, formInnerProduct g c (h' y) = 0) →
      ∃ β, Form w' (latticeImage g) (dl L) β ∧ HasFormDegree k β ∧ Dec C β ∧ dExt w' β = formSmoothing w' g.μG Φ c)
    (hs3 : ∀ c c', Form w' (latticeImage g) (dl L) c → Form w' (latticeImage g) (dl L) c' → dExt w' c = 0 → dCod w' c' = 0 →
      HasCompactSupportModLattice (latticeImage g) c ∨ HasCompactSupportModLattice (latticeImage g) c' → formInnerProduct g (formSmoothing w' g.μG Φ c) c' = formInnerProduct g c c')
    (ol : OpenLev L) (hK : L.K ≤ Kf) (cK : IsCompact (L.K : Set Gf)) (cl : CuspLev L g) (hM' : IsSmoothAdmissibleUnitarisable M')
    {c : Frm G Gf ι δ} (fc : Form w (latticeImage g) L c) (dc : dExt w c = 0) {k : ℕ} {φ : Frm G Gf ι δ} (fφ : Form w (latticeImage g) L φ)
    (dφ : HasFormDegree k φ) (cφ : HasCompactSupportModLattice (latticeImage g) φ) (δφ : dCod w φ = 0) (hφ : ∀ b, IsIsotypicVector L M b → formInnerProduct g φ (h b) = 0) :
    formInnerProduct g φ c = 0 := by
  have ol' := openLev_dl ol
  have fψ : Form w' (latticeImage g) (dl L) (J st φ) := J_form hD hst ol.1 fφ
  have ctφ := cont_form CA hLG ol fφ
  have bφ := bdd_cpt ctφ fφ.1.inv cφ
  have dψ : dExt w' (J st φ) = 0 := J_closed hD hst fφ.2 δφ
  have cψ : HasCompactSupportModLattice (latticeImage g) (J st φ) := J_cpt cφ
  have bψ : IsBoundedForm (J st φ) := J_bdd bφ
  have rψ := repr_J (g := g) st (repr_cpt cl fφ.1 ctφ bφ)
  have orth : ∀ y, formInnerProduct g (J st φ) (h' y) = 0 := avg CA hLG ev'.hr ev'.iso ev'.bd ol' cK hM' fψ bψ fun y iy => by
    have fy := (ev'.iso _ y).1 iy
    obtain ⟨b, eb⟩ := J_harm hD ev ev' hst ol fy
    have fb : Form w (latticeImage g) L (h b) := by
      have := J_form (dual_symm hD) hst.tr ol'.1 fy
      rwa [dualLevel_dualLevel, ← eb] at this
    rw [formInnerProduct_J_left, ← eb, hφ b ((ev.iso L b).2 fb), map_zero]
  have fe : Form w' (latticeImage g) (dl L) (J st c) := J_form hD hst ol.1 fc
  have δe : dCod w' (J st c) = 0 := J_coclosed hD hst fc.2 dc
  have c0 := CA G A ι κ Gf δ S w' hLG (latticeImage g) (dl L)
  suffices hz : formInnerProduct g (J st φ) (J st c) = 0 by
    rw [formInnerProduct_J_left, J_tr hst] at hz
    simpa using hz
  have dg := J_phiModuleDegree (k := k) hst (c := φ) dφ
  rcases hn : Fintype.card ι - k with _ | k'
  · rw [hn] at dg
    have dc' := ((c0.2.1 _ fψ).2.2.2.2.2.1 0 dg).2.2 rfl
    obtain ⟨y₁, e₁⟩ := harm_of ev' ol' fψ bψ (fun j => d0 fψ.2 dg dψ bψ j) dψ dc' rψ
    have z1 := orth y₁
    rw [e₁] at z1
    have z2 := (c0.2.2.2.2 g rfl ol').2 _ (form_implies_isContinuousEquivariantForm fψ) ?_ z1
    · rw [z2]; simp [formInnerProduct]
    · have : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
      obtain ⟨B, hB⟩ := bψ
      exact MemLp.of_bound ((cont_form CA hLG ol' fψ).comp g.e.continuous).aestronglyMeasurable B (.of_forall fun x => hB _)
  · rw [hn] at dg
    obtain ⟨β, fβ, dβ, decβ, eβ⟩ := HOD _ k' fψ dg bψ dψ rψ orth
    have s0 := SM G A ι κ Gf δ S w' hLG g.μG
    have s1 := s0.1 Φ hΦ (latticeImage g) (dl L)
    have cut := ((CU G A ι κ Gf δ S w' hLG (latticeImage g) Kf).2.2 m C).2.2
    have c1 : HasCompactSupportModLattice (latticeImage g) (dExt w' β) := by rw [eβ]; exact (s1.1 _ (form_implies_isContinuousEquivariantForm fψ)).2.2.1 cψ
    obtain ⟨T, vT⟩ := (cut _ (c0.2.1 _ fβ).1.1.inv).1 c1
    obtain ⟨T', hT'⟩ := DE CA FL SM CU G A ι κ Gf δ S w' hLG g.μG Φ hΦ (latticeImage g) (dl L) Kf m C hK ol' T
    obtain ⟨β₀, γ, fb, db, vb, fγ, bγ, eq⟩ := hT' β k' fβ dβ decβ vT
    have cb : HasCompactSupportModLattice (latticeImage g) β₀ := (cut _ fb.1.inv).2 ⟨T', vb⟩
    have I1 : ∀ j, Form w' (latticeImage g) (dl L) ((formSmoothing w' g.μG Φ)^[j] β) ∧
        dExt w' ((formSmoothing w' g.μG Φ)^[j] β) = (formSmoothing w' g.μG Φ)^[j] (dExt w' β) := fun j => by
      induction j with
      | zero => exact ⟨fβ, rfl⟩
      | succ j ih =>
        simp only [Function.iterate_succ_apply']
        have q := s1.1 _ (form_implies_isContinuousEquivariantForm ih.1)
        exact ⟨q.1, by rw [q.2.2.2.1 ih.1, ih.2]⟩
    have I2 : ∀ j, Form w' (latticeImage g) (dl L) ((formSmoothing w' g.μG Φ)^[j] (J st φ)) ∧ dExt w' ((formSmoothing w' g.μG Φ)^[j] (J st φ)) = 0 ∧
        HasCompactSupportModLattice (latticeImage g) ((formSmoothing w' g.μG Φ)^[j] (J st φ)) ∧ formInnerProduct g ((formSmoothing w' g.μG Φ)^[j] (J st φ)) (J st c) = formInnerProduct g (J st φ) (J st c) := fun j => by
      induction j with
      | zero => exact ⟨fψ, dψ, cψ, rfl⟩
      | succ j ih =>
        simp only [Function.iterate_succ_apply']
        have q := s1.1 _ (form_implies_isContinuousEquivariantForm ih.1)
        refine ⟨q.1, ?_, q.2.2.1 ih.2.2.1, ?_⟩
        · rw [q.2.2.2.1 ih.1, ih.2.1]; funext x; simp [formSmoothing]
        · rw [hs3 _ _ ih.1 fe ih.2.1 δe (Or.inl ih.2.2.1), ih.2.2.2]
    have hf' := (s1.1 γ (⟨fγ.1, fγ.2⟩)).1
    have c2 := c0.2.1 _ hf'
    have e1 : β₀ = (-1 : ℂ) • dExt w' (formSmoothing w' g.μG Φ γ) + (formSmoothing w' g.μG Φ)^[m] β := by rw [eq]; simp [sub_eq_add_neg, add_comm]
    have l := c0.1 _ _ (-1) c2.1 (I1 m).1
    have e2 : dExt w' β₀ = (formSmoothing w' g.μG Φ)^[m + 1] (J st φ) := by
      rw [e1, l.2.1, c2.2.2.1, (I1 m).2, eβ, Function.iterate_succ_apply]; simp
    have ibp := (c0.2.2.2.2 g rfl ol').1 β₀ _ fb fe (Or.inl cb)
    rw [e2, δe, formInnerProduct_zero_eq_zero, (I2 (m + 1)).2.2.2] at ibp
    exact ibp
end main
end ConjugateStarHarmonic
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector CuspLev IsStarShapedChart)
open LocallySymmetricDeRham.ConjugateHodgeStar (StD dl dualLevel_dualLevel openLev_dl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HarmonicSurjectivity
open ConjugateStarOnVectors ConjugateStarInnerProduct FormInnerProductVanishing HarmonicFormExistence ConjugateStarHarmonic
section main
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {g : Glob G Gf}
  {w w' : S.CoefficientSystem δ} {M M' : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι δ}
  {i' : M'.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h' : M'.Y →ₗ[ℂ] Frm G Gf ι δ} {L : ArithmeticGroupCohomology.Level ℂ Gf}
  {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ}
theorem form_zero {Γ : Subgroup (G × Gf)} : Form w Γ L (0 : Frm G Gf ι δ) :=
  ⟨⟨fun k _ x => by simp, fun _ _ _ => rfl, fun u x => by simp⟩, fun y => UnitaryBaseChange.smooth_const_lieGroup _⟩
theorem cod_zero : dCod w (0 : Frm G Gf ι δ) = 0 := by
  funext x
  simp [dCod, rightDerivative]
theorem cpt_zero {Γ : Subgroup (G × Gf)} : HasCompactSupportModLattice Γ (0 : Frm G Gf ι δ) :=
  ⟨∅, isCompact_empty, fun x hx => absurd rfl hx⟩
variable (w g L) in
def Zs (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) (k : ℕ) : Submodule ℂ (Frm G Gf ι δ) :=
  have comb : ∀ (a b : Frm G Gf ι δ) (t : ℂ), (Form w (latticeImage g) L a ∧ HasFormDegree k a ∧ HasCompactSupportModLattice (latticeImage g) a ∧ dCod w a = 0) →
      (Form w (latticeImage g) L b ∧ HasFormDegree k b ∧ HasCompactSupportModLattice (latticeImage g) b ∧ dCod w b = 0) →
      (Form w (latticeImage g) L (t • a + b) ∧ HasFormDegree k (t • a + b) ∧ HasCompactSupportModLattice (latticeImage g) (t • a + b) ∧ dCod w (t • a + b) = 0) := fun a b t ha hb => by
    have l := (CA G A ι κ Gf δ S w hLG (latticeImage g) L).1 a b t ha.1 hb.1
    refine ⟨l.1, fun x P hP => ?_, ?_, ?_⟩
    · simp [ha.2.1 x P hP, hb.2.1 x P hP]
    · obtain ⟨Q, hQ, sQ⟩ := ha.2.2.1
      obtain ⟨Q', hQ', sQ'⟩ := hb.2.2.1
      refine ⟨Q ∪ Q', hQ.union hQ', fun x hx => ?_⟩
      by_cases z : a x = 0
      · have : b x ≠ 0 := fun z' => hx (by simp [z, z'])
        obtain ⟨γ, hγ, q, hq, e⟩ := sQ' x this
        exact ⟨γ, hγ, q, Or.inr hq, e⟩
      · obtain ⟨γ, hγ, q, hq, e⟩ := sQ x z
        exact ⟨γ, hγ, q, Or.inl hq, e⟩
    · rw [l.2.2, ha.2.2.2, hb.2.2.2]; simp
  have zero : Form w (latticeImage g) L (0 : Frm G Gf ι δ) ∧ HasFormDegree k (0 : Frm G Gf ι δ) ∧ HasCompactSupportModLattice (latticeImage g) (0 : Frm G Gf ι δ) ∧ dCod w (0 : Frm G Gf ι δ) = 0 :=
    ⟨form_zero, fun _ _ _ => rfl, cpt_zero, cod_zero⟩
  { carrier := {a | Form w (latticeImage g) L a ∧ HasFormDegree k a ∧ HasCompactSupportModLattice (latticeImage g) a ∧ dCod w a = 0}
    add_mem' := fun {a b} ha hb => by simpa using comb a b 1 ha hb
    zero_mem' := zero
    smul_mem' := fun t a ha => by simpa using comb a 0 t ha zero }
def testFormPairing (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) (k : ℕ) (ol : OpenLev L) (b : Frm G Gf ι δ) (cb : Continuous b)
    (ib : ∀ γ ∈ latticeImage g, ∀ x, b (γ * x) = b x) : Zs g w L CA hLG k →ₗ[ℂ] ℂ :=
  have p : ∀ φ : Zs g w L CA hLG k, HasBoundedPointwisePairing g φ.1 b := fun φ =>
    pi2_cpt (cont_form CA hLG ol φ.2.1) cb φ.2.1.1.inv ib (Or.inl φ.2.2.2.1)
  { toFun := fun φ => formInnerProduct g φ.1 b
    map_add' := fun φ φ' => by
      have := formInnerProduct_smul_add_left_of_pointwisePairing 1 (p φ) (p φ')
      simpa using this
    map_smul' := fun t φ => by
      have := formInnerProduct_smul_add_left_of_pointwisePairing t (p φ) (p 0)
      simpa [zero_left] using this }
theorem surj_core (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) (ev : HarmonicModuleProperties g w i h) (hM : IsSmoothAdmissibleUnitarisable M) (ol : OpenLev L) 
    (ANN : ∀ {c : Frm G Gf ι δ} {k : ℕ} {φ : Frm G Gf ι δ}, Form w (latticeImage g) L c → dExt w c = 0 → Form w (latticeImage g) L φ → HasFormDegree k φ →
      HasCompactSupportModLattice (latticeImage g) φ → dCod w φ = 0 → (∀ b, IsIsotypicVector L M b → formInnerProduct g φ (h b) = 0) → formInnerProduct g φ c = 0)
    (DU0 : ∀ (c : Frm G Gf ι δ) k, Form w (latticeImage g) L c → HasFormDegree k c → dExt w c = 0 →
      (∀ c', Form w (latticeImage g) L c' → HasFormDegree k c' → HasCompactSupportModLattice (latticeImage g) c' → dCod w c' = 0 → formInnerProduct g c c' = 0) → IsExactForm w (latticeImage g) L c)
    {c : Frm G Gf ι δ} {k : ℕ} (fc : Form w (latticeImage g) L c) (dk : HasFormDegree k c) (dc : dExt w c = 0) :
    ∃ y, IsIsotypicVector L M y ∧ HasFormDegree k (h y) ∧ IsExactForm w (latticeImage g) L (c - h y) := by
  obtain ⟨nrm, J₀, o, cJ, q, e⟩ := id ol
  let B : Submodule ℂ M.Y :=
    { carrier := {y | IsIsotypicVector L M y}
      add_mem' := fun {a b} ha hb u => by rw [map_add, ha u, hb u, smul_add]
      zero_mem' := fun u => by simp
      smul_mem' := fun t a ha u => by rw [map_smul, ha u, smul_comm] }
  obtain ⟨Wd, fd, hW⟩ := hM.2.1.2 J₀ o
  have hBW : B ≤ Wd := fun y hy => hW y fun j hj => by
    have := hy ⟨j, q hj⟩
    rw [show L.χ ⟨j, q hj⟩ = 1 from e j hj] at this
    simpa using this
  have : FiniteDimensional ℂ B := Submodule.finiteDimensional_of_le hBW
  let bs := Module.finBasis ℂ B
  have fj : ∀ j, Form w (latticeImage g) L (h (bs j)) := fun j => (ev.iso L _).1 (bs j).2
  have cj : ∀ j, Continuous (h (bs j)) := fun j => cont_form CA hLG ol (fj j)
  have cc := cont_form CA hLG ol fc
  let Lj := fun j : Fin (Module.finrank ℂ B) => testFormPairing (S := S) (g := g) (L := L) (w := w) CA hLG k ol (h (bs j)) (cj j) (fj j).1.inv
  let Kc := testFormPairing (S := S) (g := g) (L := L) (w := w) CA hLG k ol c cc fc.1.inv
  have hk : ⨅ j, LinearMap.ker (Lj j) ≤ LinearMap.ker Kc := fun φ hφ => by
    have hφ' : ∀ j, formInnerProduct g φ.1 (h (bs j)) = 0 := fun j => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hφ j)
    have hm : Form w (latticeImage g) L φ.1 ∧ HasFormDegree k φ.1 ∧ HasCompactSupportModLattice (latticeImage g) φ.1 ∧ dCod w φ.1 = 0 := φ.2
    show formInnerProduct g φ.1 c = 0
    refine ANN fc dc hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 fun b hb => ?_
    have e1 : h b = ∑ j, (bs.repr ⟨b, hb⟩ j) • h (bs j) := by
      have t : ((∑ j, bs.repr ⟨b, hb⟩ j • bs j : B) : M.Y) = b := by rw [bs.sum_repr]
      conv_lhs => rw [← t]
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, map_sum, map_smul]
    rw [e1, formInnerProduct_sum_smul_right _ _ _ _ fun j _ => pi2_cpt (cont_form CA hLG ol hm.1) (cj j) hm.1.1.inv (fj j).1.inv (Or.inl hm.2.2.1)]
    simp [hφ']
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (mem_span_of_iInf_ker_le_ker hk)
  let y₀ : M.Y := ∑ j, conj (a j) • ((bs j : B) : M.Y)
  have hy₀ : h y₀ = ∑ j, conj (a j) • h (bs j) := by simp only [y₀, map_sum, map_smul]
  have iy₀ : IsIsotypicVector L M y₀ := B.sum_mem fun j _ => B.smul_mem _ (bs j).2
  have fy₀ := (ev.iso L y₀).1 iy₀
  have a1 : ∀ φ : Zs g w L CA hLG k, formInnerProduct g φ.1 c = formInnerProduct g φ.1 (h y₀) := fun φ => by
    have hm : Form w (latticeImage g) L φ.1 ∧ HasFormDegree k φ.1 ∧ HasCompactSupportModLattice (latticeImage g) φ.1 ∧ dCod w φ.1 = 0 := φ.2
    have t := LinearMap.congr_fun ha φ
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at t
    have t' : ∑ j, a j * formInnerProduct g φ.1 (h (bs j)) = formInnerProduct g φ.1 c := t
    rw [hy₀, formInnerProduct_sum_smul_right _ _ _ _ fun j _ => pi2_cpt (cont_form CA hLG ol hm.1) (cj j) hm.1.1.inv (fj j).1.inv (Or.inl hm.2.2.1), ← t']
    simp
  obtain ⟨y₁, hy₁⟩ := ev.deg y₀ k
  have c0 := CA G A ι κ Gf δ S w hLG (latticeImage g) L
  have fy₁ : Form w (latticeImage g) L (h y₁) := by rw [hy₁]; exact (c0.2.1 _ fy₀).2.2.2.2.2.2.1 k |>.1
  have dy₁ : HasFormDegree k (h y₁) := fun x P hP => by rw [hy₁]; simp [degreePart₂, hP]
  have cy₁ := cont_form CA hLG ol fy₁
  have ec : c - h y₁ = (-1 : ℂ) • h y₁ + c := by simp [sub_eq_add_neg, add_comm]
  have l := c0.1 (h y₁) c (-1) fy₁ fc
  refine ⟨y₁, (ev.iso L y₁).2 fy₁, dy₁, DU0 _ k ?_ ?_ ?_ ?_⟩
  · rw [ec]; exact l.1
  · exact fun x P hP => by simp [dk x P hP, dy₁ x P hP]
  · rw [ec, l.2.1, (ev.hr.cl y₁).1, dc]; simp
  · intro φ fφ dφ cφ δφ
    have cφ' := cont_form CA hLG ol fφ
    have b1 := a1 ⟨φ, fφ, dφ, cφ, δφ⟩
    have b2 : formInnerProduct g φ (h y₁) = formInnerProduct g φ (h y₀) := by
      simp only [formInnerProduct]
      refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun P _ => ?_)
      by_cases hP : P.1.card = k
      · rw [hy₁]; simp [degreePart₂, hP]
      · simp [dφ _ P hP]
    rw [ec, formInnerProduct_smul_add_left_of_pointwisePairing (-1) (pi2_cpt cy₁ cφ' fy₁.1.inv fφ.1.inv (Or.inr cφ)) (pi2_cpt cc cφ' fc.1.inv fφ.1.inv (Or.inr cφ)),
      formInnerProduct_swap_eq_conj φ (h y₁), formInnerProduct_swap_eq_conj φ c, b2]
    simp only at b1
    rw [b1]; simp
end main
end HarmonicSurjectivity
theorem cuspidalLevelClassesHarmonic_holds : CuspidalLevelClassesHarmonic := by
  intro H G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG g M i hS hH star h hh L Kf m C hA ol hK cK cl c k fc dk dc
  obtain ⟨EA, FT, CA, FL, SM, CU, DE, DU, HR, HO⟩ := H
  have := g.hG
  obtain ⟨⟨w', hD⟩, -⟩ := FT G A ι κ Gf δ S w hLG
  obtain ⟨st, a, b, c', s, d, e⟩ := LocallySymmetricDeRham.star_holds ι
  have hst : LocallySymmetricDeRham.ConjugateHodgeStar.StD st s := ⟨a, b, c', d, fun i => (e i).1, fun i => (e i).2⟩
  have ev := HarmonicFormExistence.ev_of EA CA SM HR hLG hS hH hh
  have hH' := HarmonicFormExistence.harm_ex (g := g) EA hLG w'
  obtain ⟨h', r', -⟩ := HR EA CA SM G A ι κ Gf δ S w' hLG g _ _ hS hH'
  have ev' := HarmonicFormExistence.ev_of EA CA SM HR hLG hS hH' r'
  obtain ⟨_, _, V₂, o₂, k₂, s3⟩ := SM G A ι κ Gf δ S w' hLG g.μG
  obtain ⟨hEx, -⟩ := id EA
  obtain ⟨Φ, hΦ, sΦ⟩ := (hEx G A ι κ S g.μG inferInstance inferInstance).1 V₂ o₂ k₂
  have ol' := LocallySymmetricDeRham.ConjugateHodgeStar.openLev_dl ol
  exact HarmonicSurjectivity.surj_core CA hLG ev hH.hm ol
    (fun fc dc fφ dφ cφ δφ hφ => ConjugateStarHarmonic.ann CA FL SM CU DE hLG hD ev ev' hst hΦ C
      (fun c k a b d e f g' => HO EA CA SM HR G A ι κ Gf δ S w' hLG g _ _ hS hH' h' r' (LocallySymmetricDeRham.ConjugateHodgeStar.dl L) Kf m C hA ol' Φ hΦ c k a b d e f g')
      (fun c c' => s3 Φ hΦ sΦ g (LocallySymmetricDeRham.ConjugateHodgeStar.dl L) rfl ol' c c') ol hK cK cl hH'.hm fc dc fφ dφ cφ δφ hφ)
    (fun c k => DU FT CA G A ι κ Gf δ S w hLG star g L ol cK c k) fc dk dc
end AutomorphicCohomology
end
end
