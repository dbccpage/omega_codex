import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeFiniteness
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FibreVanishing
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.TorusConjugation
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.Derivatives
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriULDecomposition
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.UnitriangularMinors
import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.RegularParameters
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.Filtration
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.LeftInverseOverPID
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FamilyFibre
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ClassicalAccumulation
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.CoefficientRing
import Gln.Reciprocity.RegularWeight.Families.Classicality.TwistedCocycleKernel
section

noncomputable section
namespace ChangeOfWeight.LoCc
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing ChangeOfWeight.TateRestrictedSeries

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}

theorem identity_theorem_quotient_coeff (hL : LocalHypotheses₂ L s ϖ) (S : Finset L.Emb) {A : Type} [CommRing A] [Algebra O A] (I : Ideal A)
    [I.IsPrime] (hinj : Function.Injective (algebraMap O (A ⧸ I)))
    (hcpl : IsAdicComplete (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) (A ⧸ I))
    (c : CosetMonomialIndex L s S → A ⧸ I) (hc : IsNull (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) c)
    (h : ∀ p, IsLimSum (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)})
      (fun l => c l * cosetMonomialValue L s S (A ⧸ I) l p) 0) : c = 0 := by
  have e : algebraMap O (A ⧸ I) ϖ = algebraMap A (A ⧸ I) (algebraMap O A ϖ) :=
    IsScalarTower.algebraMap_apply O A (A ⧸ I) ϖ
  refine PhiModuleTheory.D.PositiveRootVariablesFinite.ident_c L s S hcpl ?_ e c hc h
  rw [← e]
  exact fun h0 => hL.ne (hinj (h0.trans (map_zero _).symm))

variable (hR : ClassicalMonomialExpansion) (hL : LocalHypotheses₂ L s ϖ) {S : Finset L.Emb} {μ ν₀ : L.Emb → Fin L.m → ℤ} (hμ : ∀ e, Antitone (μ e))
  (hν : ∀ e, Antitone (ν₀ e)) {β : Type} [Fintype β] [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
  (D : classicalSpace μ s Finset.univ →ₗ[O] (β → classicalSpace μ s S)) {A : Type} [CommRing A] [Algebra O A]
  (I : Ideal A) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → A ⧸ I)) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
  (εV : V.X ≃+ (classicalSpace μ s Finset.univ →ₗ[O] A ⧸ I))
  (hsm : ∀ (a : A) x f, εV (a • x) f = Ideal.Quotient.mk I a * εV x f)
  [IsAdicComplete (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) (A ⧸ I)]
  (𝔪 : Ideal A) (K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → A ⧸ I)

theorem gMap_equivariant
    (hD : ∀ (γ : L.IwahoriTorusMonoid) (f : classicalSpace μ s Finset.univ) (c' : β) (p : Pt L s S),
      ((D (hL.act μ hμ Finset.univ γ f) c' : classicalSpace μ s S) : PointFunctionSpace L s S O) p =
      (algebraicWeightChar μ S (lowerDiagonalUnits γ.1 p) : O) * ∑ c, LinearMap.toMatrix b b (hL.act ν₀ hν Sᶜ γ) c' c *
        ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) (ptAct γ.1 p))
    (hact : ∀ γ x f, εV (V.act γ x) f = εV x (hL.act μ hμ Finset.univ γ f))
    (hK : Ker A L.IwahoriTorusMonoid (algebraMap O A ϖ) 𝔪 (A ⧸ I) (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) K)
    (hM : IsDistributionModule (algebraMap O A ϖ) 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) K M ε)
    (hRep : ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A (A ⧸ I) (algebraMap O A ϖ)) (cosetMonomialValue L s S (A ⧸ I)) (ptAct γ.1)
      (clW (A ⧸ I) β (fun e : S => μ e.1) (hL.rho ν₀ hν Sᶜ b (A ⧸ I)) γ.1) (K γ))
    (hid : ∀ c : CosetMonomialIndex L s S → A ⧸ I, IsNull (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) c →
      (∀ p, IsLimSum (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)})
        (fun l => c l * cosetMonomialValue L s S (A ⧸ I) l p) 0) → c = 0)
    (γ : L.IwahoriTorusMonoid) (x : M.X) :
    gMap hR hL D I M ε V εV hsm (M.act γ x) = V.act γ (gMap hR hL D I M ε V εV hsm x) := by
  apply εV.injective
  refine LinearMap.ext fun f => ?_
  rw [hact, gMap_apply_eq_pair_quotientCoeffs, gMap_apply_eq_pair_quotientCoeffs]
  have e1 : ε (M.act γ x) = fun j => pair (algebraMap O A ϖ) (K γ j) (ε x) := funext (hM.act γ x)
  rw [e1, PhiModuleTheory.D.AdicPairingComposition.pair_comp (algebraMap O A ϖ) (isNull_quotientCoeffs hR hL D I f)
    (fun j => PhiModuleTheory.D.KernelNullFamily.ker_null hK γ j) (ε x)]
  congr 1
  refine PhiModuleTheory.D.NullFamilyRows.rows_unique (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ I)) hid ?_
    (rows_quotientCoeffs hR hL D I (hL.act μ hμ Finset.univ γ f))
  have h2 := PhiModuleTheory.D.KernelRowComposition.rows_comp (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ I))
    (fun j => PhiModuleTheory.D.KernelNullFamily.ker_null hK γ j) (hRep γ) (rows_quotientCoeffs hR hL D I f)
  rwa [← fn_act hL hμ hν b D I hD γ f] at h2

omit [DecidableEq β] in
theorem gMap_adic_continuous {ι : Type} [Fintype ι] (bb : Module.Basis ι O (classicalSpace μ s Finset.univ))
    (hmem : algebraMap O A ϖ ∈ 𝔪) (hM : IsDistributionModule (algebraMap O A ϖ) 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) K M ε) (i : ℕ) :
    ∃ k, ∀ v ∈ M.F k, gMap hR hL D I M ε V εV hsm v ∈ 𝔪 ^ i • (⊤ : Submodule A V.X) := by
  classical
  let Dm := Finset.univ.sup fun t => (decomposedCoeffs hR hL D (bb t)).support.sup fun q => monomialWeightedDegree₂ L s S q.1
  refine ⟨i + Dm, fun v hv => mem_pow_V bb I εV hsm 𝔪 i _ fun t => ?_⟩
  rw [gMap_apply_eq_pair_quotientCoeffs, pair_fin]
  refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ ?_
  have h1 := (hM.fil (i + Dm) v).1 hv q
  have hq' : monomialWeightedDegree₂ L s S q.1 ≤ Dm :=
    le_trans (Finset.le_sup (f := fun q : CosetMonomialIndex L s S × β => monomialWeightedDegree₂ L s S q.1) hq)
      (Finset.le_sup (f := fun t => (decomposedCoeffs hR hL D (bb t)).support.sup fun q => monomialWeightedDegree₂ L s S q.1)
        (Finset.mem_univ t))
  rw [Ideal.Quotient.algebraMap_eq] at h1
  have hA : Ideal.span {Ideal.Quotient.mk I (algebraMap O A ϖ) ^ (i + Dm - monomialWeightedDegree₂ L s S q.1)} ≤
      Ideal.map (Ideal.Quotient.mk I) (𝔪 ^ i) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.map_pow]
    exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hmem) _)
  have hB : Ideal.map (Ideal.Quotient.mk I) (𝔪 ^ (i + Dm)) ≤ Ideal.map (Ideal.Quotient.mk I) (𝔪 ^ i) :=
    Ideal.map_mono (Ideal.pow_le_pow_right (by omega))
  exact sup_le hA hB h1

end
end ChangeOfWeight.LoCc
end
end
section

noncomputable section
namespace ChangeOfWeight.LoCc
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ}

theorem cos_zero_subsingleton (c c' : Cos L 0) : c = c' := by
  induction c using Quotient.ind
  induction c' using Quotient.ind
  rename_i n n'
  apply Quotient.sound
  have hD : DiagonalPow L.ϖp (scaledReverseExponent L.m 0) = 1 := by
    ext i j
    simp [DiagonalPow, scaledReverseExponent, Matrix.one_apply, Matrix.diagonal_apply]
  refine ⟨uni_mul (uni_inv n.2) n'.2, n.1⁻¹ * n'.1, uni_mul (uni_inv n.2) n'.2, ?_⟩
  rw [hD, Matrix.mul_one, Matrix.one_mul]

variable {β : Type} [DecidableEq β] {A : Type} [CommRing A] [Algebra O A] (I : Ideal A)

def coordinateFunctionMod {S : Finset L.Emb} (c : β) (h : PointFunctionSpace L s S O) : Pt L s S → β → A ⧸ I :=
  fun p b => if b = c then algebraMap O (A ⧸ I) (h p) else 0

theorem coordinateFunctionMod_mem_span {S : Finset L.Emb} {μ : L.Emb → Fin L.m → ℤ} (c : β) (h : PointFunctionSpace L s S O)
    (hh : h ∈ classicalSpace μ s S) :
    coordinateFunctionMod I c h ∈ Submodule.span (A ⧸ I) (clV (s := s) (S := S) (A ⧸ I) β (fun e : S => μ e.1) 0) := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c', rfl⟩ := hx
    refine Submodule.subset_span ⟨fun _ => 1, c', c, ?_⟩
    funext p b
    simp only [coordinateFunctionMod, clFn]
    split_ifs
    · rw [one_mul, map_prod]; rfl
    · rfl
  | zero =>
    have : coordinateFunctionMod I c (0 : PointFunctionSpace L s S O) = 0 := by
      funext p b; simp only [coordinateFunctionMod]; split_ifs <;> simp
    rw [this]; exact zero_mem _
  | add x y _ _ hx hy =>
    have : coordinateFunctionMod I c (x + y) = coordinateFunctionMod I c x + coordinateFunctionMod I c y := by
      funext p b; simp only [coordinateFunctionMod, Pi.add_apply]; split_ifs <;> simp
    rw [this]; exact add_mem hx hy
  | smul r x _ hx =>
    have : coordinateFunctionMod I c (r • x) = algebraMap O (A ⧸ I) r • coordinateFunctionMod I c x := by
      funext p b; simp only [coordinateFunctionMod, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    rw [this]; exact Submodule.smul_mem _ _ hx

end
end ChangeOfWeight.LoCc
end
end
section

noncomputable section
namespace ChangeOfWeight.LoCc
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}
  (hR : ClassicalMonomialExpansion) (hL : LocalHypotheses₂ L s ϖ) {S : Finset L.Emb} {μ ν₀ : L.Emb → Fin L.m → ℤ}
  {β : Type} [Fintype β] [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
  (D : classicalSpace μ s Finset.univ →ₗ[O] (β → classicalSpace μ s S)) {A : Type} [CommRing A] [Algebra O A] (I : Ideal A)

omit [IsLocalRing O] in
theorem quotientValuedFunction_eq_sum (f : classicalSpace μ s Finset.univ) :
    quotientValuedFunction D I f = ∑ c, coordinateFunctionMod I c ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) := by
  funext p b'
  simp only [quotientValuedFunction, coordinateFunctionMod, Finset.sum_apply]
  rw [Finset.sum_ite_eq]
  simp

omit [IsLocalRing O] in
theorem clV_eq
    (hD1 : ∀ (f : classicalSpace μ s Finset.univ) (p : Pt L s Finset.univ), (f : PointFunctionSpace L s Finset.univ O) p =
      ∑ c, ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) * ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p))
    (hD2 : ∀ g : β → classicalSpace μ s S, (∀ p : Pt L s Finset.univ,
      ∑ c, ((g c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) * ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p) = 0) →
      g = 0)
    (hD3 : ∀ (h : classicalSpace μ s S) (c₀ : β), (fun p => ((h : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) *
      ((b c₀ : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p)) ∈ classicalSpace μ s Finset.univ)
    (f' : Pt L s S → β → A ⧸ I) (hf' : f' ∈ clV (s := s) (S := S) (A ⧸ I) β (fun e : S => μ e.1) 0) :
    ∃ (φ₀ : A ⧸ I) (f₀ : classicalSpace μ s Finset.univ), f' = φ₀ • quotientValuedFunction D I f₀ := by
  obtain ⟨φ, c, b₀, rfl⟩ := hf'
  let h : classicalSpace μ s S := ⟨clFn μ s S c, Submodule.subset_span ⟨c, rfl⟩⟩
  let f₀ : classicalSpace μ s Finset.univ := ⟨fun p => (h : PointFunctionSpace L s S O) (resP S p) *
    ((b b₀ : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p), hD3 h b₀⟩
  have hDf : D f₀ = Pi.single b₀ h := by
    refine sub_eq_zero.1 (hD2 _ fun p => ?_)
    simp only [Pi.sub_apply, Submodule.coe_sub, sub_mul, Finset.sum_sub_distrib, ← hD1]
    rw [Finset.sum_eq_single b₀]
    · simp [f₀]
    · intro c' _ hc'
      rw [Pi.single_eq_of_ne hc', Submodule.coe_zero, Pi.zero_apply, zero_mul]
    · intro hb; exact absurd (Finset.mem_univ b₀) hb
  let c₀ : Cos L 0 := Quotient.mk _ ⟨1, uni_one⟩
  refine ⟨φ c₀, f₀, ?_⟩
  funext p b'
  simp only [quotientValuedFunction, hDf, Pi.smul_apply, smul_eq_mul]
  by_cases hb : b' = b₀
  · subst hb
    rw [if_pos rfl, Pi.single_eq_same, cos_zero_subsingleton (levelCoset 0 p) c₀]
    congr 1
    show _ = algebraMap O (A ⧸ I) (clFn μ s S c p)
    rw [clFn, map_prod]
    rfl
  · rw [if_neg hb, Pi.single_eq_of_ne hb, Submodule.coe_zero, Pi.zero_apply, map_zero, mul_zero]

variable (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → A ⧸ I)) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
  (εV : V.X ≃+ (classicalSpace μ s Finset.univ →ₗ[O] A ⧸ I))
  (hsm : ∀ (a : A) x f, εV (a • x) f = Ideal.Quotient.mk I a * εV x f)
  [IsAdicComplete (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) (A ⧸ I)] [I.IsPrime]

theorem ker_eq
    (hD1 : ∀ (f : classicalSpace μ s Finset.univ) (p : Pt L s Finset.univ), (f : PointFunctionSpace L s Finset.univ O) p =
      ∑ c, ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) * ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p))
    (hD2 : ∀ g : β → classicalSpace μ s S, (∀ p : Pt L s Finset.univ,
      ∑ c, ((g c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) * ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p) = 0) →
      g = 0)
    (hD3 : ∀ (h : classicalSpace μ s S) (c₀ : β), (fun p => ((h : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) *
      ((b c₀ : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p)) ∈ classicalSpace μ s Finset.univ)
    (hid : ∀ c : CosetMonomialIndex L s S → A ⧸ I, IsNull (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) c →
      (∀ p, IsLimSum (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)})
        (fun l => c l * cosetMonomialValue L s S (A ⧸ I) l p) 0) → c = 0)
    (N : Submodule A M.X) (hN : (N : Set M.X) = AnnihilatorDistributions (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ I)) M ε
      (clV (s := s) (S := S) (A ⧸ I) β (fun e : S => μ e.1) 0)) :
    N = LinearMap.ker (gMap hR hL D I M ε V εV hsm) := by
  have h𝒱 : ∀ f' ∈ clV (s := s) (S := S) (A ⧸ I) β (fun e : S => μ e.1) 0,
      ∃ T, Rows (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ I)) f' T := fun f' hf' => by
    obtain ⟨φ₀, f₀, rfl⟩ := clV_eq b D I hD1 hD2 hD3 f' hf'
    exact ⟨_, PhiModuleTheory.D.NullFamilyRows.rows_smul _ _ (rows_quotientCoeffs hR hL D I f₀) φ₀⟩
  ext x
  rw [← SetLike.mem_coe, hN, LinearMap.mem_ker]
  constructor
  · intro hx
    apply εV.injective
    refine LinearMap.ext fun f => ?_
    rw [gMap_apply_eq_pair_quotientCoeffs, map_zero, LinearMap.zero_apply]
    refine PhiModuleTheory.D.AdicPairingComposition.pair_eq_zero_of_smul_mem_span (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ I)) hid (ε x) _ h𝒱 hx (r := 1) one_ne_zero
      ?_ (rows_quotientCoeffs hR hL D I f)
    rw [one_smul, quotientValuedFunction_eq_sum]
    exact Submodule.sum_mem _ fun c _ => coordinateFunctionMod_mem_span I c _ (D f c).2
  · intro hx f' hf' T hT
    obtain ⟨φ₀, f₀, rfl⟩ := clV_eq b D I hD1 hD2 hD3 f' hf'
    have hT' := PhiModuleTheory.D.NullFamilyRows.rows_smul _ _ (rows_quotientCoeffs hR hL D I f₀) φ₀
    rw [PhiModuleTheory.D.NullFamilyRows.rows_unique _ _ hid hT hT', PhiModuleTheory.D.NullFamilyRows.pair_smul_left _ (isNull_quotientCoeffs hR hL D I f₀),
      ← gMap_apply_eq_pair_quotientCoeffs hR hL D I M ε V εV hsm, hx, map_zero, LinearMap.zero_apply, mul_zero]

end
end ChangeOfWeight.LoCc
end
end
section

noncomputable section
namespace ChangeOfWeight.LoCc
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing ChangeOfWeight.TateRestrictedSeries

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}
  (hR : ClassicalMonomialExpansion) (hL : LocalHypotheses₂ L s ϖ) {S : Finset L.Emb} {μ ν₀ : L.Emb → Fin L.m → ℤ}
  {β : Type} [Fintype β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
  (D : classicalSpace μ s Finset.univ →ₗ[O] (β → classicalSpace μ s S))

theorem rowU_injective
    (hD1 : ∀ (f : classicalSpace μ s Finset.univ) (p : Pt L s Finset.univ), (f : PointFunctionSpace L s Finset.univ O) p =
      ∑ c, ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) * ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p)) :
    Function.Injective (decomposedCoeffs hR hL D) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h0 : ∀ c, ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) = 0 := fun c => by
    have : monomialCoeffsLinear hR hL S μ (D f c) = 0 := Finsupp.ext fun l => by
      rw [← decomposedCoeffs_apply hR hL D f l c, hf, Finsupp.zero_apply, Finsupp.zero_apply]
    funext p
    rw [monomialCoeffsLinear_spec hR hL S μ (D f c) p, this, Finsupp.sum_zero_index, Pi.zero_apply]
  ext p
  rw [hD1 f p]
  simp [h0]

variable {A : Type} [CommRing A] [Algebra O A] (I : Ideal A)
  (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → A ⧸ I)) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
  (εV : V.X ≃+ (classicalSpace μ s Finset.univ →ₗ[O] A ⧸ I))
  (hsm : ∀ (a : A) x f, εV (a • x) f = Ideal.Quotient.mk I a * εV x f)
  [IsAdicComplete (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) (A ⧸ I)]

theorem exists_pow_smul_mem_range_gMap (hLin : LeftInverseUpToScalar)
    (hD1 : ∀ (f : classicalSpace μ s Finset.univ) (p : Pt L s Finset.univ), (f : PointFunctionSpace L s Finset.univ O) p =
      ∑ c, ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) * ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p))
    (p e : ℕ) (hpos : 0 < e) (hram : ∃ w : Oˣ, ((p : ℕ) : O) = ϖ ^ e * w) :
    ∃ c : ℕ, ∀ y : V.X, ((p : ℕ) : A) ^ c • y ∈ LinearMap.range (gMap hR hL D I M ε V εV hsm) := by
  classical
  have : IsPrincipalIdealRing O := hL.pid
  have : Module.Finite O (classicalSpace μ s Finset.univ) := Module.Finite.iff_fg.2 (classicalSpace_fg μ s Finset.univ)
  obtain ⟨d, P, hd, hP⟩ := hLin O (classicalSpace μ s Finset.univ) (CosetMonomialIndex L s S × β) (decomposedCoeffs hR hL D) (rowU_injective hR hL b D hD1)
  obtain ⟨k, hk⟩ := hL.dvr d hd
  obtain ⟨w, hw⟩ := hram
  have hdp : d ∣ ((p : ℕ) : O) ^ k := by
    refine hk.trans ?_
    rw [hw, mul_pow, ← pow_mul]
    exact Dvd.dvd.mul_right (pow_dvd_pow ϖ (Nat.le_mul_of_pos_left k hpos)) _
  obtain ⟨z, hz⟩ := hdp
  refine ⟨k, fun y => ⟨algebraMap O A z • ε.symm (fun q => εV y (P (Finsupp.single q 1))), ?_⟩⟩
  rw [map_smul]
  apply εV.injective
  refine LinearMap.ext fun f => ?_
  rw [hsm, gMap_apply_eq_pair_quotientCoeffs, LinearEquiv.apply_symm_apply, hsm, pair_fin]
  have key : ∑ q ∈ (decomposedCoeffs hR hL D f).support, quotientCoeffs hR hL D I f q * εV y (P (Finsupp.single q 1)) =
      algebraMap O (A ⧸ I) d * εV y f := by
    have e1 : ∀ q, quotientCoeffs hR hL D I f q * εV y (P (Finsupp.single q 1)) =
        εV y (P (Finsupp.single q (decomposedCoeffs hR hL D f q))) := fun q => by
      conv_rhs => rw [← Finsupp.smul_single_one]
      rw [map_smul, map_smul, quotientCoeffs, Algebra.smul_def]
    simp_rw [e1]
    rw [← map_sum, ← map_sum, ← Finsupp.sum.eq_def, Finsupp.sum_single, hP, map_smul, Algebra.smul_def]
  rw [key, Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.algebraMap_eq, map_pow, map_natCast,
    ← map_natCast (algebraMap O (A ⧸ I)), ← map_pow, hz, map_mul]
  ring

end
end ChangeOfWeight.LoCc
end
end
section

noncomputable section
namespace ChangeOfWeight.LoCc
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing ChangeOfWeight.TateRestrictedSeries

theorem clCmp_of (hDec : ClassicalTensorDecomposition) (hR : ClassicalMonomialExpansion) (hLin : LeftInverseUpToScalar) (hIm : ImL) : ChangeOfWeight.T.ClCmp := by
  intro F _ _ O _ L s ϖ hL S A _ _ _ I p h e u ν₀ hν μ hμ β _ _ b K M ε N hN V hC hI hinj hμν hAlg hNeq hStd
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ := hDec F O L s ϖ hL S ν₀ hν μ hμ β b hμν
  obtain ⟨hK, hM, hRep, -⟩ := hAlg
  obtain ⟨εV, hsm, hact, hVF⟩ := hStd
  have : IsAdicComplete (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) (A ⧸ I) := hK.cpl
  have hid := identity_theorem_quotient_coeff hL S I hinj hK.cpl
  have : IsPrincipalIdealRing O := hL.pid
  have : Module.Finite O (classicalSpace μ s Finset.univ) := Module.Finite.iff_fg.2 (classicalSpace_fg μ s Finset.univ)
  have : Module.Free O (classicalSpace μ s Finset.univ) := Module.free_of_finite_type_torsion_free'
  let bb := Module.Free.chooseBasis O (classicalSpace μ s Finset.univ)
  let g : ProfiniteCoefficientModule.Hom M V := ⟨gMap hR hL D I M ε V εV hsm,
    fun δ v => gMap_equivariant hR hL hμ hν b D I M ε V εV hsm (maximalIdeal A) K hD4 hact hK hM hRep hid δ v,
    fun i => by
      obtain ⟨k, hk⟩ := gMap_adic_continuous hR hL D I M ε V εV hsm (maximalIdeal A) K bb hC.mem hM i
      exact ⟨k, fun v hv => (hVF i).symm ▸ hk v hv⟩⟩
  obtain ⟨c, hc⟩ := exists_pow_smul_mem_range_gMap hR hL b D I M ε V εV hsm hLin hD1 p e hC.pos hC.ram
  have hker := ker_eq hR hL b D I M ε V εV hsm hD1 hD2 hD3 hid N hNeq
  subst hker
  have hFle : ∀ i, maximalIdeal A ^ i • (⊤ : Submodule A M.X) ≤ M.F i := fun i x hx => by
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun x y hx hy => add_mem hx hy)
    refine (hM.fil i (a • y)).2 fun j => ?_
    rw [map_smul, Pi.smul_apply, Algebra.smul_def]
    exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha))
  obtain ⟨C, hSes, hCk⟩ := hIm A L.IwahoriTorusMonoid (maximalIdeal A) p c M V g hN hC.noe (finite_V bb I εV hsm) hVF hFle hc
  exact ⟨C, c, hSes, hCk⟩

end ChangeOfWeight.LoCc
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.LoCc

namespace ChangeOfWeight.ClassicalSpaceComparison
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ}

def clGen {T : Finset L.Emb} (l : T → Fin L.m → ℤ) (c : ∀ e : T, Mono (wMult (l e))) : PointFunctionSpace L s T O :=
  fun p => ∏ e : T, minorMonomial (wMult (l e)) (c e) (pointMatrixIntegral p e)

theorem classicalSpace_congr {T : Finset L.Emb} {lam lam' : L.Emb → Fin L.m → ℤ} (h : ∀ e ∈ T, lam e = lam' e) :
    classicalSpace lam s T = classicalSpace lam' s T := by
  have e1 : (fun e : T => lam e) = fun e : T => lam' e := funext fun e => h e e.2
  have key : ∀ l l' : T → Fin L.m → ℤ, l = l' → Submodule.span O (Set.range (clGen (s := s) l)) =
      Submodule.span O (Set.range (clGen (s := s) l')) := by
    rintro l l' rfl; rfl
  exact key _ _ e1

theorem clFn_split (μ : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb)
    (c : ∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (μ e))) (p : Pt L s Finset.univ) :
    clFn μ s Finset.univ c p = clFn μ s S (fun e => c ⟨e.1, Finset.mem_univ _⟩) (resP S p) *
      clFn μ s Sᶜ (fun e => c ⟨e.1, Finset.mem_univ _⟩) (resP Sᶜ p) := by
  let φ : L.Emb → O := fun e => minorMonomial (wMult (μ e)) (c ⟨e, Finset.mem_univ e⟩) (pointMatrixIntegral p ⟨e, Finset.mem_univ e⟩)
  have h1 : clFn μ s Finset.univ c p = ∏ e ∈ Finset.univ, φ e := Finset.prod_coe_sort Finset.univ φ
  have h2 : clFn μ s S (fun e => c ⟨e.1, Finset.mem_univ _⟩) (resP S p) = ∏ e ∈ S, φ e :=
    Finset.prod_coe_sort S φ
  have h3 : clFn μ s Sᶜ (fun e => c ⟨e.1, Finset.mem_univ _⟩) (resP Sᶜ p) = ∏ e ∈ Sᶜ, φ e :=
    Finset.prod_coe_sort Sᶜ φ
  rw [h1, h2, h3, Finset.prod_mul_prod_compl]

def glue {μ : L.Emb → Fin L.m → ℤ} {S : Finset L.Emb} (c₁ : ∀ e : S, Mono (wMult (μ e)))
    (c₂ : ∀ e : (Sᶜ : Finset L.Emb), Mono (wMult (μ e))) :
    ∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (μ e)) :=
  fun e => if h : e.1 ∈ S then c₁ ⟨e.1, h⟩ else c₂ ⟨e.1, Finset.mem_compl.2 h⟩

theorem clFn_glue (μ : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb) (c₁ : ∀ e : S, Mono (wMult (μ e)))
    (c₂ : ∀ e : (Sᶜ : Finset L.Emb), Mono (wMult (μ e))) (p : Pt L s Finset.univ) :
    clFn μ s S c₁ (resP S p) * clFn μ s Sᶜ c₂ (resP Sᶜ p) = clFn μ s Finset.univ (glue c₁ c₂) p := by
  rw [clFn_split μ S]
  have e1 : (fun e : S => glue c₁ c₂ ⟨e.1, Finset.mem_univ _⟩) = c₁ := funext fun e => by
    simp only [glue, dif_pos e.2]
  have e2 : (fun e : (Sᶜ : Finset L.Emb) => glue c₁ c₂ ⟨e.1, Finset.mem_univ _⟩) = c₂ := funext fun e => by
    simp only [glue, dif_neg (Finset.mem_compl.1 e.2)]
  rw [e1, e2]

theorem kapL_univ_eq_mul_compl (μ : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb) (γ : L.IntegralMatrix₂) (p : Pt L s Finset.univ) :
    algebraicWeightChar μ Finset.univ (lowerDiagonalUnits γ p) = algebraicWeightChar μ S (lowerDiagonalUnits γ (resP S p)) * algebraicWeightChar μ Sᶜ (lowerDiagonalUnits γ (resP Sᶜ p)) := by
  let φ : L.Emb → Oˣ := fun e => ∏ i : Fin L.m, lowerDiagonalUnits γ p (⟨e, Finset.mem_univ e⟩, i) ^ μ e i.rev
  have h1 : algebraicWeightChar μ Finset.univ (lowerDiagonalUnits γ p) = ∏ e ∈ Finset.univ, φ e := by
    rw [← Finset.prod_coe_sort Finset.univ φ]
    exact Fintype.prod_prod_type _
  have h2 : algebraicWeightChar μ S (lowerDiagonalUnits γ (resP S p)) = ∏ e ∈ S, φ e := by
    rw [← Finset.prod_coe_sort S φ]
    exact Fintype.prod_prod_type _
  have h3 : algebraicWeightChar μ Sᶜ (lowerDiagonalUnits γ (resP Sᶜ p)) = ∏ e ∈ Sᶜ, φ e := by
    rw [← Finset.prod_coe_sort Sᶜ φ]
    exact Fintype.prod_prod_type _
  rw [h1, h2, h3, Finset.prod_mul_prod_compl]

theorem resP_ptAct (S : Finset L.Emb) (γ : L.IntegralMatrix₂) (p : Pt L s Finset.univ) :
    resP S (ptAct γ p) = ptAct γ (resP S p) := rfl

theorem act_apply [IsLocalRing O] {ϖ : O} (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ)
    (hlam : ∀ e, Antitone (lam e)) (T : Finset L.Emb) (γ : L.IwahoriTorusMonoid) (f : classicalSpace lam s T) (p : Pt L s T) :
    ((hL.act lam hlam T γ f : classicalSpace lam s T) : PointFunctionSpace L s T O) p =
      (algebraicWeightChar lam T (lowerDiagonalUnits γ.1 p) : O) * (f : PointFunctionSpace L s T O) (ptAct γ.1 p) := by
  change ((wtFac ⊤ (algebraicWeightCharTop lam T) γ.1 p : Oˣ) : O) * _ = _
  rw [wtFac_top]
  rfl

end ChangeOfWeight.ClassicalSpaceComparison
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.LoCc

namespace ChangeOfWeight.ClassicalSpaceComparison
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {μ ν₀ : L.Emb → Fin L.m → ℤ} {β : Type} [Fintype β]

def pureTensorCompl (h : PointFunctionSpace L s S O) (k : PointFunctionSpace L s Sᶜ O) : PointFunctionSpace L s Finset.univ O :=
  fun p => h (resP S p) * k (resP Sᶜ p)

theorem pureTensorCompl_mem_aux {h : PointFunctionSpace L s S O} (hh : h ∈ Set.range (clFn μ s S)) {k : PointFunctionSpace L s Sᶜ O}
    (hk : k ∈ classicalSpace μ s Sᶜ) : pureTensorCompl h k ∈ classicalSpace μ s Finset.univ := by
  obtain ⟨c₁, rfl⟩ := hh
  induction hk using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c₂, rfl⟩ := hy
    have e : pureTensorCompl (clFn μ s S c₁) (clFn μ s Sᶜ c₂) = clFn μ s Finset.univ (glue c₁ c₂) :=
      funext (clFn_glue μ S c₁ c₂)
    rw [e]; exact Submodule.subset_span ⟨_, rfl⟩
  | zero =>
    convert (classicalSpace μ s Finset.univ).zero_mem using 1
    funext p; simp [pureTensorCompl]
  | add y z _ _ hy hz =>
    convert add_mem hy hz using 1
    funext p; simp [pureTensorCompl, mul_add]
  | smul a y _ hy =>
    convert Submodule.smul_mem _ a hy using 1
    funext p; simp only [pureTensorCompl, Pi.smul_apply, smul_eq_mul]; ring

theorem pureTensorCompl_mem {h : PointFunctionSpace L s S O} (hh : h ∈ classicalSpace μ s S) {k : PointFunctionSpace L s Sᶜ O}
    (hk : k ∈ classicalSpace μ s Sᶜ) : pureTensorCompl h k ∈ classicalSpace μ s Finset.univ := by
  induction hh using Submodule.span_induction with
  | mem y hy => exact pureTensorCompl_mem_aux hy hk
  | zero =>
    convert (classicalSpace μ s Finset.univ).zero_mem using 1
    funext p; simp [pureTensorCompl]
  | add y z _ _ hy hz =>
    convert add_mem hy hz using 1
    funext p; simp [pureTensorCompl, add_mul]
  | smul a y _ hy =>
    convert Submodule.smul_mem _ a hy using 1
    funext p; simp only [pureTensorCompl, Pi.smul_apply, smul_eq_mul]; ring

def tensL (hc : classicalSpace ν₀ s Sᶜ = classicalSpace μ s Sᶜ) (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ)) :
    (β → classicalSpace μ s S) →ₗ[O] classicalSpace μ s Finset.univ where
  toFun g := ⟨∑ c, pureTensorCompl (g c : PointFunctionSpace L s S O) (b c : PointFunctionSpace L s Sᶜ O),
    Submodule.sum_mem _ fun c _ => pureTensorCompl_mem (g c).2 (hc ▸ (b c).2)⟩
  map_add' g g' := by
    apply Subtype.ext
    funext p
    simp [pureTensorCompl, Finset.sum_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a g := by
    apply Subtype.ext
    funext p
    simp [pureTensorCompl, Finset.sum_apply, Finset.mul_sum, mul_assoc]

theorem tensL_apply (hc : classicalSpace ν₀ s Sᶜ = classicalSpace μ s Sᶜ) (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
    (g : β → classicalSpace μ s S) (p : Pt L s Finset.univ) :
    ((tensL hc b g : classicalSpace μ s Finset.univ) : PointFunctionSpace L s Finset.univ O) p =
      ∑ c, ((g c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) * ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p) := by
  change (∑ c, pureTensorCompl (g c : PointFunctionSpace L s S O) (b c : PointFunctionSpace L s Sᶜ O)) p = _
  rw [Finset.sum_apply]; rfl

end ChangeOfWeight.ClassicalSpaceComparison
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.LoCc

namespace ChangeOfWeight.ClassicalSpaceComparison
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {μ ν₀ : L.Emb → Fin L.m → ℤ} {β : Type} [Fintype β]

theorem tens_uniq [CharZero F] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
    (g : β → classicalSpace μ s S) (hg : ∀ p : Pt L s Finset.univ, ∑ c, ((g c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) *
      ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p) = 0) : g = 0 := by
  have hq : ∀ q : Pt L s S, ∑ c, ((g c : classicalSpace μ s S) : PointFunctionSpace L s S O) q • b c = 0 := by
    intro q
    apply Subtype.ext
    funext p'
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    refine fib_zero ν₀ hτ (Submodule.coe_mem _) q.1 (fun y => ?_) p'
    let p : Pt L s Finset.univ :=
      (q.1, fun e => if h : e.1 ∈ S then q.2 ⟨e.1, h⟩ else y ⟨e.1, Finset.mem_compl.2 h⟩)
    have h1 : resP S p = q := Prod.ext rfl (funext fun e => dif_pos e.2)
    have h2 : resP Sᶜ p = ptOf q.1 y := Prod.ext rfl (funext fun e => dif_neg (Finset.mem_compl.1 e.2))
    have := hg p
    rw [h1, h2] at this
    simpa [Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using this
  funext c₀
  apply Subtype.ext
  funext q
  have := Fintype.linearIndependent_iff.1 b.linearIndependent
    (fun c => ((g c : classicalSpace μ s S) : PointFunctionSpace L s S O) q) (hq q) c₀
  simpa using this

theorem tens_surj (hc : classicalSpace ν₀ s Sᶜ = classicalSpace μ s Sᶜ) (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ)) :
    Function.Surjective (tensL hc b) := by
  intro f
  have hle : classicalSpace μ s Finset.univ ≤
      (LinearMap.range (tensL hc b)).map (classicalSpace μ s Finset.univ).subtype := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_map]
    let cS : ∀ e : S, Mono (wMult (μ e)) := fun e => c ⟨e.1, Finset.mem_univ _⟩
    let cC : ∀ e : (Sᶜ : Finset L.Emb), Mono (wMult (μ e)) := fun e => c ⟨e.1, Finset.mem_univ _⟩
    let k : classicalSpace ν₀ s Sᶜ := ⟨clFn μ s Sᶜ cC, hc ▸ Submodule.subset_span ⟨cC, rfl⟩⟩
    let h0 : classicalSpace μ s S := ⟨clFn μ s S cS, Submodule.subset_span ⟨cS, rfl⟩⟩
    refine ⟨tensL hc b (fun c' => b.repr k c' • h0), LinearMap.mem_range_self _ _, ?_⟩
    funext p
    have hk := congrArg (fun v : classicalSpace ν₀ s Sᶜ => (v : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p)) (b.sum_repr k)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hk
    show ((tensL hc b _ : classicalSpace μ s Finset.univ) : PointFunctionSpace L s Finset.univ O) p = _
    rw [tensL_apply, clFn_split μ S c p]
    change _ = (h0 : PointFunctionSpace L s S O) (resP S p) * (k : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p)
    rw [← hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hle f.2
  exact ⟨g, Subtype.ext hg⟩

end ChangeOfWeight.ClassicalSpaceComparison
end
end
section

noncomputable section
namespace PhiModuleTheory.WeightedDegreeTruncation
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

theorem finite_setOf_weightedDegree_le {ι : Type} [Fintype ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i) (M : ℕ) :
    {j : ι →₀ ℕ | weightedDegree w j ≤ M}.Finite := by
  classical
  exact (PhiModuleTheory.WMain.expBox ι M).finite_toSet.subset fun j hj => PhiModuleTheory.WMain.memBox w hw M j hj

theorem spanPowLe {A : Type} [CommRing A] {I : Ideal A} {p : A} (hp : p ∈ I) (n : ℕ) :
    Ideal.span {p ^ n} ≤ I ^ n := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.pow_mem_pow hp n

theorem isResOfWtB {A : Type} [CommRing A] {ι : Type} [Fintype ι] {I : Ideal A} {p : A}
    (hp : p ∈ I) {w : ι → ℕ} (hw : ∀ i, 0 < w i) {e : ℕ} {h : MvPowerSeries ι A}
    (hh : HasWeightedBound p w e h) : IsRes I h := by
  intro k
  refine (finite_setOf_weightedDegree_le w hw (k + e)).subset fun j hj => ?_
  by_contra hlt
  apply hj
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  exact Ideal.pow_le_pow_right (by omega) (spanPowLe hp _ (hh j))

theorem mapPowMem {O A : Type} [CommRing O] [CommRing A] (φ : O →+* A) {ϖ : O} {J : Ideal A}
    (hϖ : φ ϖ ∈ J) {k : ℕ} {x : O} (hx : x ∈ Ideal.span {ϖ} ^ k) : φ x ∈ J ^ k := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨t, rfl⟩ := hx
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖ k)

theorem mapMval {O A : Type} [CommRing O] [CommRing A] {ι : Type} (φ : O →+* A) (x : ι → O)
    (j : ι →₀ ℕ) : φ (monomialValue₄ x j) = monomialValue₄ (fun i => φ (x i)) j := by
  simp only [monomialValue₄, map_finsuppProd, map_pow]

theorem mapEvF {O A : Type} [CommRing O] [CommRing A] {ι : Type} (φ : O →+* A) {ϖ : O}
    {J : Ideal A} [IsPrecomplete (Ideal.span {ϖ}) O] [IsAdicComplete J A] (hϖ : φ ϖ ∈ J)
    {z : MvPowerSeries ι O} (hz : IsRes (Ideal.span {ϖ}) z) (x : ι → O) :
    φ (evF (Ideal.span {ϖ}) z x) = evF J (MvPowerSeries.map φ z) (fun i => φ (x i)) := by
  have hs := isLimSum_nsum (hz.isNull_terms x)
  have e : (fun j => MvPowerSeries.coeff j (MvPowerSeries.map φ z) * monomialValue₄ (fun i => φ (x i)) j) =
      fun j => φ (MvPowerSeries.coeff j z * monomialValue₄ x j) := by
    funext j; rw [map_mul, mapMval, MvPowerSeries.coeff_map]
  have hn : IsNull J (fun j => φ (MvPowerSeries.coeff j z * monomialValue₄ x j)) := fun k =>
    (hz.isNull_terms x k).subset fun j hj h => hj (mapPowMem φ hϖ h)
  unfold evF
  rw [e]
  refine (nsum_eq_of_isNull_of_isLimSum hn fun k => ?_).symm
  obtain ⟨S, hS, hSL⟩ := hs k
  refine ⟨S, fun j hj => mapPowMem φ hϖ (hS j hj), ?_⟩
  have := mapPowMem φ hϖ hSL
  rwa [map_sub, map_sum] at this

section
variable {A : Type} [CommRing A] {I : Ideal A} {ι : Type}

theorem isResSub {f g : MvPowerSeries ι A} (hf : IsRes I f) (hg : IsRes I g) : IsRes I (f - g) := by
  have := hf.add (hg.mul (isRes_C (-1)))
  convert this using 1
  rw [map_neg, map_one]; ring

variable [IsAdicComplete I A]

theorem evFSub {f g : MvPowerSeries ι A} (hf : IsRes I f) (hg : IsRes I g) (b : ι → A) :
    evF I f b - evF I g b = evF I (f - g) b := by
  have := restricted_eval_add (isResSub hf hg) hg b
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem evFMem {h : MvPowerSeries ι A} (hh : IsRes I h) {k : ℕ}
    (hk : ∀ l, MvPowerSeries.coeff l h ∈ I ^ k) (b : ι → A) : evF I h b ∈ I ^ k :=
  nsum_mem_pow (hh.isNull_terms b) fun l => Ideal.mul_mem_right _ _ (hk l)

theorem evFTrunc {f : MvPowerSeries ι A} (hf : IsRes I f) (c : ι → A) {k : ℕ}
    {S : Finset (ι →₀ ℕ)} (hS : ∀ j ∉ S, MvPowerSeries.coeff j f ∈ I ^ k) :
    (∑ j ∈ S, MvPowerSeries.coeff j f * monomialValue₄ c j) - evF I f c ∈ I ^ k :=
  (isLimSum_nsum (hf.isNull_terms c)).sub_mem fun j hj => Ideal.mul_mem_right _ _ (hS j hj)

theorem evFProd (a : ι → A) {y : ι → MvPowerSeries ι A} (hy : ∀ i, IsRes I (y i))
    (j : ι →₀ ℕ) (b : ι → A) :
    IsRes I (j.prod fun i k => (MvPowerSeries.C (a i) + y i) ^ k) ∧
    evF I (j.prod fun i k => (MvPowerSeries.C (a i) + y i) ^ k) b =
      monomialValue₄ (fun i => a i + evF I (y i) b) j := by
  classical
  let Y : ι → RestrictedSeriesSubalgebra I ι := fun i => ⟨MvPowerSeries.C (a i) + y i, (isRes_C (a i)).add (hy i)⟩
  have hQ : ((j.prod fun i k => Y i ^ k : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A) =
      j.prod fun i k => (MvPowerSeries.C (a i) + y i) ^ k := by
    have := map_finsuppProd (RestrictedSeriesSubalgebra I ι).val j (fun i k => Y i ^ k)
    simpa [map_pow] using this
  refine ⟨hQ ▸ (j.prod fun i k => Y i ^ k).2, ?_⟩
  rw [← hQ, ← restricted_evalHom_apply, map_finsuppProd]
  unfold monomialValue₄
  refine Finsupp.prod_congr fun i _ => ?_
  rw [map_pow, restricted_evalHom_apply]
  show evF I (MvPowerSeries.C (a i) + y i) b ^ _ = _
  rw [restricted_eval_add (isRes_C _) (hy i), restricted_eval_C]

end

end PhiModuleTheory.WeightedDegreeTruncation
end
end
section

noncomputable section
namespace PhiModuleTheory.SeriesSubstitutionBound
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

section
variable {A : Type} [CommRing A] (I : Ideal A) {ι : Type}

def shiftedSeriesMonomial (a : ι → A) (y : ι → MvPowerSeries ι A) (j : ι →₀ ℕ) : MvPowerSeries ι A :=
  j.prod fun i k => (MvPowerSeries.C (a i) + y i) ^ k

def shiftedSubstitution (f : MvPowerSeries ι A) (a : ι → A) (y : ι → MvPowerSeries ι A) : MvPowerSeries ι A :=
  fun l => adicSum₂ I (fun j => MvPowerSeries.coeff j f * MvPowerSeries.coeff l (shiftedSeriesMonomial a y j))

variable {I}

theorem coeffSubG (f : MvPowerSeries ι A) (a : ι → A) (y : ι → MvPowerSeries ι A) (l : ι →₀ ℕ) :
    MvPowerSeries.coeff l (shiftedSubstitution I f a y) =
      adicSum₂ I (fun j => MvPowerSeries.coeff j f * MvPowerSeries.coeff l (shiftedSeriesMonomial a y j)) := rfl

theorem coeffPsub (f : MvPowerSeries ι A) (a : ι → A) (y : ι → MvPowerSeries ι A)
    (S : Finset (ι →₀ ℕ)) (l : ι →₀ ℕ) :
    MvPowerSeries.coeff l (psub f a y S) =
      ∑ j ∈ S, MvPowerSeries.coeff j f * MvPowerSeries.coeff l (shiftedSeriesMonomial a y j) := by
  unfold psub
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => MvPowerSeries.coeff_C_mul _ _ _

theorem nullTerms {f : MvPowerSeries ι A} (hf : IsRes I f) (a : ι → A) (y : ι → MvPowerSeries ι A)
    (l : ι →₀ ℕ) : IsNull I (fun j => MvPowerSeries.coeff j f * MvPowerSeries.coeff l (shiftedSeriesMonomial a y j)) :=
  IsNull.mono hf fun _ _ h => Ideal.mul_mem_right _ _ h

variable [IsAdicComplete I A]

theorem isResProdJ (a : ι → A) {y : ι → MvPowerSeries ι A} (hy : ∀ i, IsRes I (y i))
    (j : ι →₀ ℕ) : IsRes I (shiftedSeriesMonomial a y j) :=
  (PhiModuleTheory.WeightedDegreeTruncation.evFProd (I := I) a hy j 0).1

theorem isResSubG {f : MvPowerSeries ι A} (hf : IsRes I f) (a : ι → A)
    {y : ι → MvPowerSeries ι A} (hy : ∀ i, IsRes I (y i)) : IsRes I (shiftedSubstitution I f a y) := by
  intro k
  refine ((hf k).biUnion fun j _ => isResProdJ a hy j k).subset fun l hl => ?_
  by_contra hout
  apply hl
  show MvPowerSeries.coeff l (shiftedSubstitution I f a y) ∈ I ^ k
  rw [coeffSubG]
  refine nsum_mem_pow (nullTerms hf a y l) fun j => ?_
  by_cases hj : MvPowerSeries.coeff j f ∈ I ^ k
  · exact Ideal.mul_mem_right _ _ hj
  · refine Ideal.mul_mem_left _ _ ?_
    by_contra h
    exact hout (Set.mem_biUnion (x := j) hj h)

theorem evFSum {J : Type} (S : Finset J) (F : J → MvPowerSeries ι A) (hF : ∀ j, IsRes I (F j))
    (b : ι → A) : IsRes I (∑ j ∈ S, F j) ∧ evF I (∑ j ∈ S, F j) b = ∑ j ∈ S, evF I (F j) b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using isRes_C (I := I) (ι := ι) (0 : A)
    · simpa using restricted_eval_C (I := I) (0 : A) b
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨(hF j).add ih.1, by rw [restricted_eval_add (hF j) ih.1, ih.2]⟩

theorem evPsub (f : MvPowerSeries ι A) (a : ι → A) {y : ι → MvPowerSeries ι A}
    (hy : ∀ i, IsRes I (y i)) (S : Finset (ι →₀ ℕ)) (b : ι → A) :
    IsRes I (psub f a y S) ∧ evF I (psub f a y S) b =
      ∑ j ∈ S, MvPowerSeries.coeff j f * monomialValue₄ (fun i => a i + evF I (y i) b) j := by
  have hT : ∀ j, IsRes I (MvPowerSeries.C (MvPowerSeries.coeff j f) * shiftedSeriesMonomial a y j) :=
    fun j => (isRes_C _).mul (isResProdJ a hy j)
  obtain ⟨h1, h2⟩ := evFSum S _ hT b
  refine ⟨h1, ?_⟩
  unfold psub
  rw [show (∑ j ∈ S, MvPowerSeries.C (MvPowerSeries.coeff j f) *
      j.prod fun i k => (MvPowerSeries.C (a i) + y i) ^ k) =
      ∑ j ∈ S, MvPowerSeries.C (MvPowerSeries.coeff j f) * shiftedSeriesMonomial a y j from rfl, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [restricted_eval_mul (isRes_C _) (isResProdJ a hy j), restricted_eval_C]
  exact congrArg _ (PhiModuleTheory.WeightedDegreeTruncation.evFProd a hy j b).2

theorem evSubG {f : MvPowerSeries ι A} (hf : IsRes I f) (a : ι → A) {y : ι → MvPowerSeries ι A}
    (hy : ∀ i, IsRes I (y i)) (b : ι → A) :
    evF I (shiftedSubstitution I f a y) b = evF I f (fun i => a i + evF I (y i) b) := by
  classical
  apply eq_of_forall_sub_mem I
  intro k
  have hF : ∀ j ∉ (hf k).toFinset, MvPowerSeries.coeff j f ∈ I ^ k := fun j hj => by
    simpa using hj
  obtain ⟨hp, hpe⟩ := evPsub f a hy (hf k).toFinset b
  have h1 := PhiModuleTheory.WeightedDegreeTruncation.evFTrunc hf (fun i => a i + evF I (y i) b) hF
  have hg := isResSubG hf a hy
  have h2 : evF I (shiftedSubstitution I f a y) b - evF I (psub f a y (hf k).toFinset) b ∈ I ^ k := by
    rw [PhiModuleTheory.WeightedDegreeTruncation.evFSub hg hp]
    refine PhiModuleTheory.WeightedDegreeTruncation.evFMem (PhiModuleTheory.WeightedDegreeTruncation.isResSub hg hp) (fun l => ?_) b
    rw [map_sub, coeffSubG, coeffPsub]
    have := (isLimSum_nsum (nullTerms hf a y l)).sub_mem (S := (hf k).toFinset)
      fun j hj => Ideal.mul_mem_right _ _ (hF j hj)
    rw [← neg_sub]
    exact neg_mem this
  rw [hpe] at h2
  have := Ideal.add_mem _ h2 h1
  rwa [sub_add_sub_cancel] at this

theorem weightedBound_substitution [Fintype ι] {π : A} (hπ : π ∈ I) {w : ι → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ}
    {f : MvPowerSeries ι A} (hfw : HasWeightedBound π w d f) (a : ι → A)
    {y : ι → MvPowerSeries ι A} (hyw : ∀ i, HasWeightedBound π w (w i) (y i)) : HasWeightedBound π w d (shiftedSubstitution I f a y) := by
  classical
  intro l
  have hex : ∀ j, ∃ r : A, MvPowerSeries.coeff j f * MvPowerSeries.coeff l (shiftedSeriesMonomial a y j) =
      π ^ (weightedDegree w l - d) * r ∧
      (weightedDegree w l - d + d ≤ weightedDegree w j → r ∈ Ideal.span {π ^ (weightedDegree w j - d - (weightedDegree w l - d))}) := by
    intro j
    by_cases hj : weightedDegree w l - d + d ≤ weightedDegree w j
    · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hfw j)
      refine ⟨π ^ (weightedDegree w j - d - (weightedDegree w l - d)) * s * MvPowerSeries.coeff l (shiftedSeriesMonomial a y j), ?_,
        fun _ => ?_⟩
      · have e : π ^ (weightedDegree w j - d) =
            π ^ (weightedDegree w l - d) * π ^ (weightedDegree w j - d - (weightedDegree w l - d)) := by
          rw [← pow_add]; congr 1; omega
        rw [← hs, e]; ring
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · have := PhiModuleTheory.WeightedDegreeMembership.termBoundL a hfw hyw j l
      rw [MvPowerSeries.coeff_C_mul, Ideal.mem_span_singleton] at this
      obtain ⟨r, hr⟩ := this
      exact ⟨r, hr, fun h => absurd h hj⟩
  choose r hr1 hr2 using hex
  have hrn : IsNull I r := by
    intro k
    refine (PhiModuleTheory.WeightedDegreeTruncation.finite_setOf_weightedDegree_le w hw (weightedDegree w l - d + d + k)).subset fun j hj => ?_
    by_contra hlt
    apply hj
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    exact Ideal.pow_le_pow_right (by omega) (PhiModuleTheory.WeightedDegreeTruncation.spanPowLe hπ _ (hr2 j (by omega)))
  have e : (fun j => MvPowerSeries.coeff j f * MvPowerSeries.coeff l (shiftedSeriesMonomial a y j)) =
      fun j => π ^ (weightedDegree w l - d) * r j := funext hr1
  rw [coeffSubG, e, nsum_mul_left_of_isNull hrn]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end

end PhiModuleTheory.SeriesSubstitutionBound
end
end
section

noncomputable section
namespace PhiModuleTheory.SubstitutionEvaluation
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

theorem evSubMain : ChangeOfWeight.T.EvSub := by
  intro O A _ _ _ _ ι _ ϖ w d f a z hA hO hϖ hw hf hz
  have := hA
  have := hO
  have hzr : ∀ i, IsRes (Ideal.span {ϖ}) (z i) := fun i =>
    PhiModuleTheory.WeightedDegreeTruncation.isResOfWtB (Ideal.mem_span_singleton_self ϖ) hw (hz i).1
  have hyw : ∀ i, HasWeightedBound (algebraMap O A ϖ) w (w i) (MvPowerSeries.map (algebraMap O A) (z i)) :=
    fun i l => by
      rw [MvPowerSeries.coeff_map]
      have := Ideal.mem_map_of_mem (algebraMap O A) ((hz i).1 l)
      rwa [Ideal.map_span, Set.image_singleton, map_pow] at this
  have hy : ∀ i, IsRes (IsLocalRing.maximalIdeal A) (MvPowerSeries.map (algebraMap O A) (z i)) :=
    fun i => PhiModuleTheory.WeightedDegreeTruncation.isResOfWtB hϖ hw (hyw i)
  refine ⟨PhiModuleTheory.SeriesSubstitutionBound.shiftedSubstitution (IsLocalRing.maximalIdeal A) f (fun i => algebraMap O A (a i))
      (fun i => MvPowerSeries.map (algebraMap O A) (z i)),
    PhiModuleTheory.SeriesSubstitutionBound.isResSubG hf _ hy, fun hfw => PhiModuleTheory.SeriesSubstitutionBound.weightedBound_substitution hϖ hw hfw _ hyw, fun x => ?_⟩
  rw [PhiModuleTheory.SeriesSubstitutionBound.evSubG hf _ hy]
  congr 1
  funext i
  rw [map_add, PhiModuleTheory.WeightedDegreeTruncation.mapEvF (algebraMap O A) hϖ (hzr i) x]

end PhiModuleTheory.SubstitutionEvaluation

theorem ChangeOfWeight.evSubHolds : ChangeOfWeight.T.EvSub := PhiModuleTheory.SubstitutionEvaluation.evSubMain
end
end
section

noncomputable section
namespace ChangeOfWeight.AdicLimitSumFiniteness
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm PhiModuleTheory.D IsLocalRing Matrix

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O} (hL : LocalHypotheses₂ L s ϖ)
  (ν₀ : L.Emb → Fin L.m → ℤ) (hν : ∀ e, Antitone (ν₀ e)) {S : Finset L.Emb} {β : Type} [Fintype β]
  [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))

theorem rho_map {B B' : Type} [CommRing B] [Algebra O B] [CommRing B'] [Algebra O B'] (ψ : B →+* B')
    (hψ : ∀ o, ψ (algebraMap O B o) = algebraMap O B' o) (γ : L.IntegralMatrix₂) :
    hL.rho ν₀ hν Sᶜ b B' γ = (hL.rho ν₀ hν Sᶜ b B γ).map ψ := by
  unfold LocalHypotheses₂.rho
  split_ifs with h
  · ext i j; simp [Matrix.map_apply, hψ]
  · exact (Matrix.map_one ψ (map_zero ψ) (map_one ψ)).symm

theorem rho_one (B : Type) [CommRing B] [Algebra O B] : hL.rho ν₀ hν Sᶜ b B 1 = 1 := by
  unfold LocalHypotheses₂.rho
  rw [dif_pos L.IwahoriTorusMonoid.one_mem]
  have : hL.act ν₀ hν Sᶜ ⟨1, L.IwahoriTorusMonoid.one_mem⟩ = LinearMap.id :=
    LinearMap.ext fun f => clAct_one _ _ _ _ _ _ _ _ _ f
  rw [this, LinearMap.toMatrix_id]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem rho_mul (B : Type) [CommRing B] [Algebra O B] {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid) :
    hL.rho ν₀ hν Sᶜ b B (γ * γ') = hL.rho ν₀ hν Sᶜ b B γ' * hL.rho ν₀ hν Sᶜ b B γ := by
  unfold LocalHypotheses₂.rho
  rw [dif_pos (L.IwahoriTorusMonoid.mul_mem hγ hγ'), dif_pos hγ, dif_pos hγ']
  have : hL.act ν₀ hν Sᶜ ⟨γ * γ', L.IwahoriTorusMonoid.mul_mem hγ hγ'⟩ =
      (hL.act ν₀ hν Sᶜ ⟨γ', hγ'⟩).comp (hL.act ν₀ hν Sᶜ ⟨γ, hγ⟩) :=
    LinearMap.ext fun f => clAct_mul _ _ _ _ _ _ _ _ _ ⟨γ, hγ⟩ ⟨γ', hγ'⟩ f
  rw [this, LinearMap.toMatrix_comp b b b, Matrix.map_mul]

variable {A : Type} [CommRing A] (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ)
include hL

theorem wtFac_one (p : Pt L s S) : wtFac H κ 1 p = 1 := by
  have h1 : lowerDiagonalUnits (1 : L.IntegralMatrix₂) p = 1 := lowerDiagonalUnits_one hL.hyp.hJ hL.hyp.hϖ hL.hyp.hτ hL.hyp.hτu p
  have hm : lowerDiagonalUnits (1 : L.IntegralMatrix₂) p ∈ H := h1 ▸ H.one_mem
  rw [wtFac, dif_pos hm, show (⟨lowerDiagonalUnits 1 p, hm⟩ : H) = 1 from Subtype.ext h1, map_one]

theorem wtFac_mul (hW : LowerDiagonalUnitsMem L s S H) {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid) (p : Pt L s S) :
    wtFac H κ (γ * γ') p = wtFac H κ γ (ptAct γ' p) * wtFac H κ γ' p := by
  have e := lowerDiagonalUnits_mul hL.hyp.hJ hL.hyp.hϖ hL.hyp.hτ hL.hyp.hτu (hL.low S) hγ hγ' p
  rw [wtFac, dif_pos (hW _ (L.IwahoriTorusMonoid.mul_mem hγ hγ') p), wtFac, dif_pos (hW γ hγ _), wtFac,
    dif_pos (hW γ' hγ' p), ← map_mul]
  congr 1
  exact Subtype.ext e

theorem wtFac_tor {g : L.IntegralMatrix₂} (hg : g ∈ L.TpS) (p p' : Pt L s S) : wtFac H κ g p = wtFac H κ g p' := by
  obtain ⟨d, k, hd, hk, rfl⟩ := hg
  have : lowerDiagonalUnits (diagonal d) p = lowerDiagonalUnits (diagonal d) p' := funext fun q => by
    simp only [lowerDiagonalUnits]
    rw [(ptAct_tor hL.hyp.hJ hL.hyp.hϖ hL.hyp.hτ hL.hyp.hτu hd hk p q.1).2.1,
      (ptAct_tor hL.hyp.hJ hL.hyp.hϖ hL.hyp.hτ hL.hyp.hτu hd hk p' q.1).2.1]
  exact wtFac_congr H κ this

def WeightMatrixCocycle (B : Type) [CommRing B] [Algebra O B] [Algebra A B] (γ : L.IntegralMatrix₂) (p : Pt L s S) : Matrix β β B :=
  (algebraMap A B (wtFac H κ γ p : A)) • hL.rho ν₀ hν Sᶜ b B γ

variable (B : Type) [CommRing B] [Algebra O B] [Algebra A B]

theorem wf_one (p : Pt L s S) : WeightMatrixCocycle hL ν₀ hν b H κ B 1 p = 1 := by
  simp [WeightMatrixCocycle, wtFac_one hL H κ p, rho_one hL ν₀ hν b B]

theorem wf_mul (hW : LowerDiagonalUnitsMem L s S H) {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid) (p : Pt L s S) :
    WeightMatrixCocycle hL ν₀ hν b H κ B (γ * γ') p = WeightMatrixCocycle hL ν₀ hν b H κ B γ' p * WeightMatrixCocycle hL ν₀ hν b H κ B γ (ptAct γ' p) := by
  unfold WeightMatrixCocycle
  rw [wtFac_mul hL H κ hW hγ hγ' p, rho_mul hL ν₀ hν b B hγ hγ', Units.val_mul, map_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem wf_tor {g : L.IntegralMatrix₂} (hg : g ∈ L.TpS) (p p' : Pt L s S) :
    WeightMatrixCocycle hL ν₀ hν b H κ B g p = WeightMatrixCocycle hL ν₀ hν b H κ B g p' := by
  unfold WeightMatrixCocycle; rw [wtFac_tor hL H κ hg p p']

end
end ChangeOfWeight.AdicLimitSumFiniteness
end
end
section

noncomputable section
namespace ChangeOfWeight.AdicLimitSumFiniteness
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D IsLocalRing Matrix

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O} (hL : LocalHypotheses₂ L s ϖ)
  (ν₀ : L.Emb → Fin L.m → ℤ) (hν : ∀ e, Antitone (ν₀ e)) {S : Finset L.Emb} {β : Type} [Fintype β]
  [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
  {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Algebra O A]
  (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ)
  (B : Type) [CommRing B] [Algebra O B] [Algebra A B] [IsScalarTower O A B]

theorem hasWeightedBound_C_one : HasWeightedBound (algebraMap O A ϖ) (wtS (L := L) (S := S)) 0 (MvPowerSeries.C (1 : A)) := fun j => by
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp [weightedDegree]
  · exact zero_mem _

theorem wtS_pos : ∀ q : S × ChangeOfWeight.PositiveRoot L.m, 0 < wtS (L := L) (S := S) q := fun q =>
  Nat.sub_pos_of_lt q.2.2

theorem weightMatrixCocycle_eq_evF_of_iwahori (hϖA : algebraMap O A ϖ ∈ maximalIdeal A) {c₀ : ℕ} (hs : c₀ + 1 ≤ s)
    (hK : IsAnalyticJointWeight O A ϖ c₀ H κ) (hHH : ContainsUnitParts L s S ϖ H)
    (hcB : IsAdicComplete (Ideal.span {algebraMap A B (algebraMap O A ϖ)}) B)
    {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (c : Cos L s) :
    ∃ G : β → β → MvPowerSeries (PositiveRootVariables L S) B,
      (∀ b' b0 l, MvPowerSeries.coeff l (G b' b0) ∈
        Ideal.span {algebraMap A B (algebraMap O A ϖ) ^ (weightedDegree (wv L S) l + (fun _ : β => 0) b' - (fun _ : β => 0) b0)}) ∧
      ∀ p : Pt L s S, p.1 = c → ∀ b' b0, WeightMatrixCocycle hL ν₀ hν b H κ B γ p b' b0 =
        evF (Ideal.span {algebraMap A B (algebraMap O A ϖ)}) (G b' b0) fun v => algebraMap O B (p.2 v.1 v.2) := by
  have := hL.cpl
  have hW : LowerDiagonalUnitsMem L s S H := lowerDiagonalUnitsMem_of ChangeOfWeight.claimMatHolds hL.loc (by omega) hHH
  obtain ⟨G₀, hG₀r, hG₀w, hG₀e⟩ := exists_restrictedSeries_of_mem_iwahori ChangeOfWeight.claimMatHolds ChangeOfWeight.evSubHolds hϖA hL.loc hs H κ hK hW hγ
    (fun _ => (1 : A)) 0 c (g := MvPowerSeries.C 1) (isRes_C 1) (fun x => (restricted_eval_C 1 _).symm)
  have hGw := hG₀w (hasWeightedBound_C_one (L := L) (S := S))
  set φ := algebraMap A B with hφ
  set rA := hL.rho ν₀ hν Sᶜ b A γ with hrA
  have hrB : hL.rho ν₀ hν Sᶜ b B γ = rA.map φ :=
    rho_map hL ν₀ hν b φ (fun o => (IsScalarTower.algebraMap_apply O A B o).symm) γ
  have hwt : ∀ b' b0, HasWeightedBound (algebraMap O A ϖ) (wtS (L := L) (S := S)) 0 (MvPowerSeries.C (rA b' b0) * G₀) :=
    fun b' b0 j => by rw [MvPowerSeries.coeff_C_mul]; exact Ideal.mul_mem_left _ _ (hGw j)
  refine ⟨fun b' b0 => MvPowerSeries.map φ (MvPowerSeries.C (rA b' b0) * G₀), fun b' b0 l => ?_, fun p hp b' b0 => ?_⟩
  · have h1 := hwt b' b0 l
    rw [Nat.sub_zero, Ideal.mem_span_singleton] at h1
    rw [Nat.add_zero, Nat.sub_zero, Ideal.mem_span_singleton, MvPowerSeries.coeff_map, ← map_pow]
    exact map_dvd φ h1
  · have hpt : (fun v : PositiveRootVariables L S => algebraMap O B (p.2 v.1 v.2)) = fun q => φ (ptVal (A := A) p.2 q) := by
      funext q; simp [ptVal, hφ, IsScalarTower.algebraMap_apply O A B]
    rw [hpt]
    dsimp only
    have key := evF_map_eq_map_evF φ (algebraMap O A ϖ) hϖA wtS (wtS_pos (L := L) (S := S)) _ (hwt b' b0) hcB
      (ptVal (A := A) p.2)
    refine Eq.trans ?_ key.symm
    rw [restricted_eval_mul (isRes_C _) hG₀r, restricted_eval_C, ← hG₀e]
    have hpp : mkPt c p.2 = p := by rw [← hp]; rfl
    rw [hpp]
    simp only [WeightMatrixCocycle, actF, Matrix.smul_apply, smul_eq_mul, mul_one, hrB, Matrix.map_apply, map_mul]
    ring
end
end ChangeOfWeight.AdicLimitSumFiniteness
end
end
section

noncomputable section
namespace ChangeOfWeight.AdicLimitSumFiniteness
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D IsLocalRing Matrix

theorem torusElement_mem_torusSemigroup {O : Type} [CommRing O] (L : LocalDataAtP O) : L.t0 ∈ L.TpS :=
  ⟨fun i => L.ϖp ^ (L.m - 1 - (i : ℕ)), L.m - 1, fun i j h =>
    pow_dvd_pow _ (Nat.sub_le_sub_left h _), fun i => pow_dvd_pow _ (Nat.sub_le _ _), rfl⟩

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O} (hL : LocalHypotheses₂ L s ϖ)
  (ν₀ : L.Emb → Fin L.m → ℤ) (hν : ∀ e, Antitone (ν₀ e)) {S : Finset L.Emb} {β : Type} [Fintype β]
  [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
  {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Algebra O A]
  (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ)
  (B : Type) [CommRing B] [IsDomain B] [Algebra O B] [Algebra A B] [IsScalarTower O A B]

theorem exists_baseKernel (hϖA : algebraMap O A ϖ ∈ maximalIdeal A) {c₀ : ℕ} (hs : c₀ + 1 ≤ s)
    (hK : IsAnalyticJointWeight O A ϖ c₀ H κ) (hHH : ContainsUnitParts L s S ϖ H)
    (hcB : IsAdicComplete (Ideal.span {algebraMap A B (algebraMap O A ϖ)}) B)
    (hfB : ∀ i, Finite (B ⧸ (maximalIdeal A ^ i).map (algebraMap A B)))
    (hne : algebraMap A B (algebraMap O A ϖ) ≠ 0) :
    ∃ K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B,
      Ker A L.IwahoriTorusMonoid (algebraMap O A ϖ) (maximalIdeal A) B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) K ∧
      (∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B (algebraMap O A ϖ)) (cosetMonomialValue L s S B) (ptAct γ.1)
        (WeightMatrixCocycle hL ν₀ hν b H κ B γ.1) (K γ)) ∧
      ∀ j l, K ⟨L.t0, L.t0_mem⟩ j l ∈ Ideal.span {algebraMap A B (algebraMap O A ϖ) ^ monomialWeightedDegree₂ L s S l.1} ∧
        (monomialWeightedDegree₂ L s S j.1 < monomialWeightedDegree₂ L s S l.1 → K ⟨L.t0, L.t0_mem⟩ j l = 0) := by
  have := hL.cpl
  have hW : LowerDiagonalUnitsMem L s S H := lowerDiagonalUnitsMem_of ChangeOfWeight.claimMatHolds hL.loc (by omega) hHH
  have htor : ∀ g ∈ L.TpS, ∀ c : Cos L s, ∃ W₀ : Matrix β β B,
      (∀ b' b0, W₀ b' b0 ∈ Ideal.span {algebraMap A B (algebraMap O A ϖ) ^ ((fun _ : β => 0) b' - (fun _ : β => 0) b0)}) ∧
      ∀ p : Pt L s S, p.1 = c → WeightMatrixCocycle hL ν₀ hν b H κ B g p = W₀ := fun g hg c =>
    ⟨WeightMatrixCocycle hL ν₀ hν b H κ B g ((c, fun _ _ => 0) : Pt L s S), fun b' b0 => by simp,
      fun p _ => wf_tor hL ν₀ hν b H κ B hg _ _⟩
  have ht0 : ∀ c : Cos L s, ∃ W₀ : Matrix β β B,
      (∀ b' b0, W₀ b' b0 ∈ Ideal.span {algebraMap A B (algebraMap O A ϖ) ^ ((fun _ : β => 0) b')} ∧
        ((fun _ : β => 0) b0 < (fun _ : β => 0) b' → W₀ b' b0 = 0)) ∧
      ∀ p : Pt L s S, p.1 = c → WeightMatrixCocycle hL ν₀ hν b H κ B L.t0 p = W₀ := fun c =>
    ⟨WeightMatrixCocycle hL ν₀ hν b H κ B L.t0 ((c, fun _ _ => 0) : Pt L s S), fun b' b0 => ⟨by simp, fun h => absurd h (lt_irrefl 0)⟩,
      fun p _ => wf_tor hL ν₀ hν b H κ B (torusElement_mem_torusSemigroup L) _ _⟩
  obtain ⟨K, hKer, hRep, -, ht⟩ := conK F O L s S A (algebraMap O A ϖ) (maximalIdeal A) B ϖ β (fun _ => 0)
    (WeightMatrixCocycle hL ν₀ hν b H κ B) hL.hyp ChangeOfWeight.claimMatHolds (IsScalarTower.algebraMap_apply O A B ϖ)
    (fun e => Ideal.mem_span_singleton.1 (hL.loc.inSpan e)) hϖA hcB hfB hne
    (wf_one hL ν₀ hν b H κ B) (fun γ hγ γ' hγ' p => wf_mul hL ν₀ hν b H κ B hW hγ hγ' p)
    (fun γ hγ c => weightMatrixCocycle_eq_evF_of_iwahori hL ν₀ hν b H κ B hϖA hs hK hHH hcB hγ c) htor ht0
  refine ⟨K, ?_, hRep, fun j l => ?_⟩
  · simpa only [add_zero] using hKer
  · simpa only [add_zero] using ht j l
end
end ChangeOfWeight.AdicLimitSumFiniteness
end
end
section

noncomputable section
namespace ChangeOfWeight.AdicLimitSumFiniteness
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D IsLocalRing Matrix

theorem repr_map {B B' J P β : Type} [CommRing B] [CommRing B'] (ψ : B →+* B') (ϖ : B) (ev : J → P → B)
    (a : P → P) (W : P → β → β → B) (K : J × β → J × β → B) (h : Repr ϖ ev a W K) :
    Repr (ψ ϖ) (fun l p => ψ (ev l p)) a (fun p b' b0 => ψ (W p b' b0)) (fun j l => ψ (K j l)) :=
  fun p j b0 b' => by
    have := isLimSum_map ψ ϖ (h p j b0 b')
    simp only [map_mul] at this
    exact this

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem evalMonomial_map {B B' : Type} [CommRing B] [Algebra O B] [CommRing B'] [Algebra O B'] (ψ : B →+* B')
    (hψ : ∀ o, ψ (algebraMap O B o) = algebraMap O B' o) (j : CosetMonomialIndex L s S) (p : Pt L s S) :
    ψ (cosetMonomialValue L s S B j p) = cosetMonomialValue L s S B' j p := by
  unfold cosetMonomialValue
  split_ifs
  · simp [Finsupp.prod, map_prod, map_pow, hψ]
  · exact map_zero ψ

variable [IsLocalRing O] {ϖ : O} (hL : LocalHypotheses₂ L s ϖ)
  (ν₀ : L.Emb → Fin L.m → ℤ) (hν : ∀ e, Antitone (ν₀ e)) {β : Type} [Fintype β]
  [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
  {A : Type} [CommRing A] [Algebra O A] (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ)

theorem weightMatrixCocycle_map_eq_clW {B : Type} [CommRing B] [Algebra O B] [Algebra A B] (I : Ideal A) (ψ : B →+* A ⧸ I)
    (hψA : ∀ y, ψ (algebraMap A B y) = Ideal.Quotient.mk I y)
    (hψO : ∀ o, ψ (algebraMap O B o) = algebraMap O (A ⧸ I) o) (μ : L.Emb → Fin L.m → ℤ)
    (hspec : ∀ x : H, Ideal.Quotient.mk I (κ x : A) =
      (kapPow (A := A ⧸ I) (fun q : S × Fin L.m => μ q.1.1 q.2.rev) x.1 : (A ⧸ I)ˣ))
    (hW : LowerDiagonalUnitsMem L s S H) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (b' b0 : β) :
    ψ (WeightMatrixCocycle hL ν₀ hν b H κ B γ p b' b0) =
      clW (A ⧸ I) β (fun e : S => μ e.1) (hL.rho ν₀ hν Sᶜ b (A ⧸ I)) γ p b' b0 := by
  simp only [WeightMatrixCocycle, clW, Matrix.smul_apply, smul_eq_mul, map_mul, hψA]
  rw [rho_map hL ν₀ hν b ψ hψO γ, Matrix.map_apply]
  rw [wtFac, dif_pos (hW γ hγ p), hspec]
  rfl

end

section
variable {A : Type} [CommRing A]

theorem factor_factor {I J K : Ideal A} (hIJ : I ≤ J) (hJK : J ≤ K) (z : A ⧸ I) :
    Ideal.Quotient.factor hJK (Ideal.Quotient.factor hIJ z) = Ideal.Quotient.factor (hIJ.trans hJK) z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem factor_eq_zero {I J : Ideal A} (x : A) (hJ : J = I ⊔ Ideal.span {x}) (z : A ⧸ I) :
    Ideal.Quotient.factor (show I ≤ J from hJ ▸ le_sup_left) z = 0 ↔ Ideal.Quotient.mk I x ∣ z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, hJ]
  constructor
  · intro hy
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hy2
    refine ⟨Ideal.Quotient.mk I t, ?_⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy1, zero_add, map_mul, mul_comm]
  · rintro ⟨z, hz⟩
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, Ideal.Quotient.eq] at hz
    have : y = (y - x * t) + x * t := by ring
    rw [this]
    exact add_mem (Ideal.mem_sup_left hz) (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)))

end
end ChangeOfWeight.AdicLimitSumFiniteness
end
end
section

noncomputable section
namespace ChangeOfWeight.AdicLimitSumFiniteness
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D IsLocalRing Matrix

theorem repr_map' {B B' J P β : Type} [CommRing B] [CommRing B'] (ψ : B →+* B') (ϖ : B) (ϖ' : B')
    (ev : J → P → B) (ev' : J → P → B') (a : P → P) (W : P → β → β → B) (W' : P → β → β → B')
    (K : J × β → J × β → B) (h : Repr ϖ ev a W K) (hϖ : ψ ϖ = ϖ') (hev : ∀ l p, ψ (ev l p) = ev' l p)
    (hW : ∀ p b' b0, ψ (W p b' b0) = W' p b' b0) : Repr ϖ' ev' a W' (fun j l => ψ (K j l)) := by
  have h1 := repr_map ψ ϖ ev a W K h
  intro p j b0 b'
  have h2 := h1 p j b0 b'
  simp only [hev, hW, hϖ] at h2
  exact h2

end ChangeOfWeight.AdicLimitSumFiniteness

namespace ChangeOfWeight
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.AdicLimitSumFiniteness PhiModuleTheory.D IsLocalRing

theorem famExHolds : T.FamEx := by
  intro F _ O _ L s ϖ hL S A _ _ _ r σ p h e c₁ c u ν₀ hν δ H κ β _ _ b Tp _ U 𝔇 t hC hR hKap hs hD
  have := hC.noe
  have := hC.cpl
  have := hL.cpl
  set ϖA := algebraMap O A ϖ with hϖA
  set I₀ : Ideal A := parI σ 0 (parameterValues A ϖ c₁ (Fin.elim0 : Fin 0 → ℕ)) with hI₀
  have hP₀ : I₀.IsPrime := (hR 0 Fin.elim0).1
  have hI₀b : I₀ = ⊥ := parameterIdeal_zero_eq_bot σ _
  have hne₀ : algebraMap A (A ⧸ I₀) ϖA ≠ 0 := by
    intro h0
    apply hL.ne
    apply (hR 0 Fin.elim0).2.1
    rw [map_zero, IsScalarTower.algebraMap_apply O A (A ⧸ I₀)]
    exact h0
  obtain ⟨K₀, hKer₀, hRep₀, ht₀⟩ := exists_baseKernel hL ν₀ hν b H κ (A ⧸ I₀) hC.mem hs hKap.an hKap.mem
    (isAdicComplete_quotient_span_singleton I₀ ϖA hC.mem) (fun i => finite_quotient_map_maximalIdeal_pow hC.fin I₀ i) hne₀
  have hle : ∀ k (a : Fin k → A), I₀ ≤ parI σ k a := fun k a => by rw [hI₀b]; exact bot_le
  let ψ : ∀ k (a : Fin k → A), (A ⧸ I₀) →ₐ[A] (A ⧸ parI σ k a) := fun k a => Ideal.Quotient.factorₐ A (hle k a)
  have hKer : ∀ k (a : Fin k → A), Ker A L.IwahoriTorusMonoid ϖA (maximalIdeal A) (A ⧸ parI σ k a) (CosetMonomialIndex L s S × β)
      (fun jb => monomialWeightedDegree₂ L s S jb.1) (fun δ j l => ψ k a (K₀ δ j l)) := fun k a =>
    mapK A L.IwahoriTorusMonoid ϖA (maximalIdeal A) (A ⧸ I₀) (A ⧸ parI σ k a) (ψ k a) _ _ K₀ hKer₀ (isAdicComplete_quotient_span_singleton _ ϖA hC.mem)
      (fun i => finite_quotient_map_maximalIdeal_pow hC.fin _ i)
  choose Dp ε hDM using fun k (a : Fin k → A) =>
    exists_distributionModule A L.IwahoriTorusMonoid ϖA (maximalIdeal A) (A ⧸ parI σ k a) (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) _ (hKer k a)
  have hW : LowerDiagonalUnitsMem L s S H := lowerDiagonalUnitsMem_of ChangeOfWeight.claimMatHolds hL.loc (by omega) hKap.mem
  refine ⟨Dp, ?_, ?_, ?_⟩
  · intro k hk n
    have hJ := parameterIdeal_succ_eq_sup σ k hk (parameterValues A ϖ c₁ n)
    have hle' : parI σ k (Fin.init (parameterValues A ϖ c₁ n)) ≤ parI σ (k + 1) (parameterValues A ϖ c₁ n) := hJ ▸ le_sup_left
    have : (parI σ k (Fin.init (parameterValues A ϖ c₁ n))).IsPrime := (hR k (Fin.init n)).1
    have hx : Ideal.Quotient.mk (parI σ k (Fin.init (parameterValues A ϖ c₁ n))) (σ ⟨k, hk⟩ - parameterValues A ϖ c₁ n (Fin.last k)) ≠ 0 :=
      fun h0 => (hR k (Fin.init n)).2.2 hk (n (Fin.last k)) (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    refine mulK A L.IwahoriTorusMonoid ϖA (maximalIdeal A) _ _ (Ideal.Quotient.factorₐ A hle') _ (CosetMonomialIndex L s S × β) _ _
      (Dp k _) (Dp (k + 1) _) (ε k _) (ε (k + 1) _) (hKer k _) inferInstance (fun z => ?_) (fun z => ?_)
      (fun z hz => (mul_eq_zero.1 hz).resolve_left hx) (isAdicComplete_quotient_span_singleton _ ϖA hC.mem) (hDM k _) ?_
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk _ y, rfl⟩
    · exact factor_eq_zero _ hJ z
    · have hK' : (fun δ j l => Ideal.Quotient.factorₐ A hle' (ψ k (Fin.init (parameterValues A ϖ c₁ n)) (K₀ δ j l))) =
          fun δ j l => ψ (k + 1) (parameterValues A ϖ c₁ n) (K₀ δ j l) := by
        funext δ j l
        exact factor_factor (hle k _) hle' (K₀ δ j l)
      rw [hK']
      exact hDM (k + 1) _
  · intro k n
    have : (parI σ k (parameterValues A ϖ c₁ n)).IsPrime := (hR k n).1
    have hϖB : ∀ z : A ⧸ parI σ k (parameterValues A ϖ c₁ n), algebraMap A _ ϖA * z = 0 → z = 0 := fun z hz =>
      (mul_eq_zero.1 hz).resolve_left (by
        intro h0; apply hL.ne; apply (hR k n).2.1
        rw [map_zero, IsScalarTower.algebraMap_apply O A]; exact h0)
    obtain ⟨w, hw⟩ := hC.ram
    have hfin : Module.Finite A (A ⧸ parI σ k (parameterValues A ϖ c₁ n)) :=
      Module.Finite.of_surjective (Algebra.linearMap A (A ⧸ parI σ k (parameterValues A ϖ c₁ n)))
        Ideal.Quotient.mk_surjective
    refine finK A L.IwahoriTorusMonoid Tp U 𝔇 t u p h e ϖA (maximalIdeal A) _ (CosetMonomialIndex L s S × β) _ _ (Dp k _) (ε k _) (hKer k _)
      (hDM k _) inferInstance hfin hϖB hC.slope hC.pos ⟨Units.map (algebraMap O A).toMonoidHom w, ?_⟩
      ⟨L.t0, L.t0_mem⟩ hD fun j l => ?_
    · rw [← map_natCast (algebraMap O A), hw, map_mul, map_pow]; rfl
    · have h1 := (ht₀ j l).1
      rw [Ideal.mem_span_singleton] at h1 ⊢
      have h2 := map_dvd (ψ k (parameterValues A ϖ c₁ n)) h1
      rwa [map_pow, AlgHom.commutes] at h2
  · intro n
    have hψA : ∀ y, ψ r (parameterValues A ϖ c₁ n) (algebraMap A (A ⧸ I₀) y) =
        Ideal.Quotient.mk (parI σ r (parameterValues A ϖ c₁ n)) y := fun y => AlgHom.commutes _ y
    have hψO : ∀ o, ψ r (parameterValues A ϖ c₁ n) (algebraMap O (A ⧸ I₀) o) =
        algebraMap O (A ⧸ parI σ r (parameterValues A ϖ c₁ n)) o := fun o => by
      rw [IsScalarTower.algebraMap_apply O A (A ⧸ I₀), hψA]; rfl
    refine ⟨fun δ j l => ψ r _ (K₀ δ j l), ε r _, hKer r _, hDM r _, fun γ => ?_, fun j l => ⟨?_, fun hlt => ?_⟩⟩
    · exact repr_map' (ψ r (parameterValues A ϖ c₁ n)).toRingHom _ _ _ _ _ _ _ _ (hRep₀ γ) (AlgHom.commutes _ _)
        (fun l q => evalMonomial_map _ hψO l q)
        (fun q b' b0 => weightMatrixCocycle_map_eq_clW hL ν₀ hν b H κ _ (ψ r (parameterValues A ϖ c₁ n)).toRingHom hψA hψO (wtN ν₀ δ n)
          (hKap.spec n) hW γ.2 q b' b0)
    · have h1 := (ht₀ j l).1
      rw [Ideal.mem_span_singleton] at h1 ⊢
      have h2 := map_dvd (ψ r (parameterValues A ϖ c₁ n)) h1
      rwa [map_pow, AlgHom.commutes] at h2
    · dsimp only
      rw [(ht₀ j l).2 hlt, map_zero]

end ChangeOfWeight
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.LoCc

namespace ChangeOfWeight.ClassicalSpaceComparison
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ}

theorem kapL_apply_congr {T : Finset L.Emb} {lam lam' : L.Emb → Fin L.m → ℤ} (h : ∀ e ∈ T, lam e = lam' e)
    (u : T × Fin L.m → Oˣ) : algebraicWeightChar lam T u = algebraicWeightChar lam' T u := by
  change ∏ q, u q ^ lam q.1 q.2.rev = ∏ q, u q ^ lam' q.1 q.2.rev
  exact Finset.prod_congr rfl fun q _ => by rw [h q.1 q.1.2]

theorem basis_act {M : Type*} [AddCommGroup M] [Module O M] {β : Type} [Fintype β] [DecidableEq β]
    (b : Module.Basis β O M) (φ : M →ₗ[O] M) (c : β) :
    φ (b c) = ∑ c', LinearMap.toMatrix b b φ c' c • b c' := by
  conv_lhs => rw [← b.sum_repr (φ (b c))]
  simp only [LinearMap.toMatrix_apply]

theorem alg_sum {β R : Type*} [Fintype β] [CommRing R] (a κ : R) (d e B : β → R) (M : β → β → R)
    (h : ∀ c, κ * e c = ∑ c', M c' c * B c') :
    ∑ c', a * (∑ c, M c' c * d c) * B c' = a * κ * ∑ c, d c * e c := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have h2 : ∀ c, a * κ * (d c * e c) = ∑ c', a * d c * (M c' c * B c') := fun c => by
    rw [← Finset.mul_sum, ← h c]; ring
  rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by ring

end ChangeOfWeight.ClassicalSpaceComparison

namespace ChangeOfWeight.LoCc
open ChangeOfWeight.ClassicalSpaceComparison

theorem decPHolds : ChangeOfWeight.LoCc.ClassicalTensorDecomposition := by
  intro F _ _ O _ L s ϖ hL S ν₀ hν μ hμ β _ _ b hμν
  have hc : classicalSpace ν₀ s Sᶜ = classicalSpace μ s Sᶜ := classicalSpace_congr fun e he => (hμν e (Finset.mem_compl.1 he)).symm
  have hτ := hL.hyp.hτ
  have hinj : Function.Injective (tensL hc b) := by
    refine (injective_iff_map_eq_zero _).2 fun g hg => tens_uniq hτ b g fun p => ?_
    have := congrArg (fun v : classicalSpace μ s Finset.univ => (v : PointFunctionSpace L s Finset.univ O) p) hg
    simpa [tensL_apply] using this
  let E := LinearEquiv.ofBijective (tensL hc b) ⟨hinj, tens_surj hc b⟩
  have hE : ∀ f, tensL hc b (E.symm f) = f := fun f => E.apply_symm_apply f
  refine ⟨E.symm.toLinearMap, fun f p => ?_, fun g hg => tens_uniq hτ b g hg, fun h c₀ => ?_,
    fun γ f c' p => ?_⟩
  · have := congrArg (fun v : classicalSpace μ s Finset.univ => (v : PointFunctionSpace L s Finset.univ O) p) (hE f)
    simp only [tensL_apply] at this
    exact this.symm
  · exact pureTensorCompl_mem h.2 (hc ▸ (b c₀).2)
  · let g' : β → classicalSpace μ s S := fun c' => hL.act μ hμ S γ
      (∑ c, LinearMap.toMatrix b b (hL.act ν₀ hν Sᶜ γ) c' c • E.symm f c)
    have hcl : tensL hc b g' = hL.act μ hμ Finset.univ γ f := by
      apply Subtype.ext
      funext q
      have h1 := congrArg (fun v : classicalSpace μ s Finset.univ => (v : PointFunctionSpace L s Finset.univ O) (ptAct γ.1 q)) (hE f)
      simp only [tensL_apply, resP_ptAct] at h1
      show ((tensL hc b g' : classicalSpace μ s Finset.univ) : PointFunctionSpace L s Finset.univ O) q =
        ((hL.act μ hμ Finset.univ γ f : classicalSpace μ s Finset.univ) : PointFunctionSpace L s Finset.univ O) q
      rw [tensL_apply, act_apply hL, ← h1, kapL_univ_eq_mul_compl μ S γ.1 q,
        kapL_apply_congr (T := Sᶜ) (lam := μ) (lam' := ν₀) (fun e he => hμν e (Finset.mem_compl.1 he))]
      simp only [g', act_apply hL, Units.val_mul]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine alg_sum _ _ _ _ _ _ fun c => ?_
      rw [← act_apply hL ν₀ hν Sᶜ γ (b c), basis_act b]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hD : E.symm (hL.act μ hμ Finset.univ γ f) = g' := by
      rw [LinearEquiv.symm_apply_eq]; exact hcl.symm
    show ((E.symm (hL.act μ hμ Finset.univ γ f) c' : classicalSpace μ s S) : PointFunctionSpace L s S O) p = _
    rw [hD]
    simp only [g', act_apply hL]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl

end ChangeOfWeight.LoCc
end
end
section

namespace ChangeOfWeight

theorem clCmpHolds : ChangeOfWeight.T.ClCmp :=
  ChangeOfWeight.LoCc.clCmp_of ChangeOfWeight.LoCc.decPHolds ChangeOfWeight.LoCc.rowPHolds ChangeOfWeight.LoCc.linPHolds ChangeOfWeight.LoCc.imLHolds

end ChangeOfWeight
end
section

namespace ChangeOfWeight
theorem locExOf (h7 : PhiModuleTheory.O.ClEnd) : T.LocEx :=
  locExHolds famExHolds clCmpHolds accNHolds badFinHolds stdExHolds PhiModuleTheory.D.classicalQuotientSmallSlope_holds h7 PhiModuleTheory.O.badEx
theorem stdFullOf (h7 : PhiModuleTheory.O.ClEnd) : T.StdFull := stdFullHolds h7 clCmpHolds stdExHolds
end ChangeOfWeight
end
