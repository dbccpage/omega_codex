import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.LowerFactorWeight
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.TorusKernelBound
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.Filtration
import Gln.Reciprocity.RegularWeight.Families.Distributions.ConcretePoints
section

noncomputable section
namespace ChangeOfWeight.TorsionFreeModuleFiniteness
open ChangeOfWeight.LoCm IsLocalRing

theorem lat_fin {A Δ : Type} [CommRing A] [Monoid Δ] [IsNoetherianRing A] (p : ℕ) (ϖ : A) (M V : ProfiniteCoefficientModule A Δ)
    (hV : Module.Finite A V.X) (ht : ∀ x : V.X, ϖ • x = 0 → x = 0) (hM : LatIn p M V) :
    Module.Finite A M.X ∧ ∀ x : M.X, ϖ • x = 0 → x = 0 := by
  obtain ⟨C, c, ⟨f, g, hs⟩, -⟩ := hM
  have hinj : Function.Injective f.1 := hs.1
  refine ⟨Module.Finite.of_injective f.1 hinj, fun x hx => hinj ?_⟩
  rw [map_zero]
  apply ht
  rw [← map_smul, hx, map_zero]

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}

theorem std_fin (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) {A : Type}
    [CommRing A] [IsLocalRing A] [Algebra O A] [IsNoetherianRing A] (I : Ideal A) [I.IsPrime]
    (hI : Function.Injective (algebraMap O (A ⧸ I))) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (hV : hL.IsStd lam hlam I V) :
    Module.Finite A V.X ∧ ∀ x : V.X, algebraMap O A ϖ • x = 0 → x = 0 := by
  obtain ⟨ε, hsm, -, -⟩ := hV
  let εl : V.X ≃ₗ[A] (classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I) :=
    { ε with
      map_smul' := fun a x => by
        ext f
        change ε (a • x) f = (a • ε x) f
        rw [hsm, LinearMap.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq] }
  constructor
  · have : Module.Finite O (classicalSpace lam s Finset.univ) := Module.Finite.iff_fg.2 (classicalSpace_fg lam s Finset.univ)
    have : Module.Finite (A ⧸ I) (classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I) := dual_finite _
    have : Module.Finite A (A ⧸ I) :=
      Module.Finite.of_surjective (Algebra.linearMap A (A ⧸ I)) Ideal.Quotient.mk_surjective
    have : Module.Finite A (classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I) := Module.Finite.trans (A ⧸ I) _
    exact Module.Finite.equiv εl.symm
  · intro x hx
    have hne : Ideal.Quotient.mk I (algebraMap O A ϖ) ≠ 0 := by
      rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact fun h0 => hL.ne (hI (by rw [h0, map_zero]))
    apply ε.injective
    rw [map_zero]
    ext f
    have h1 := hsm (algebraMap O A ϖ) x f
    rw [hx, map_zero, LinearMap.zero_apply] at h1
    rw [LinearMap.zero_apply]
    exact (mul_eq_zero.1 h1.symm).resolve_left hne
end

end ChangeOfWeight.TorsionFreeModuleFiniteness

namespace ChangeOfWeight

theorem stdFinHolds : ChangeOfWeight.T.StdFin := by
  intro F _ O _ L s ϖ hL lam hlam A _ _ _ I V p h e u Tp _ U 𝔇 t hc hI hinj hV
  have := hc.noe
  obtain ⟨hfin, ht⟩ := TorsionFreeModuleFiniteness.std_fin hL lam hlam I hinj V hV
  have hp : ∃ w : Aˣ, ((p : ℕ) : A) = algebraMap O A ϖ ^ e * w := by
    obtain ⟨w, hw⟩ := hc.ram
    exact ⟨Units.map (algebraMap O A).toMonoidHom w, by
      rw [← map_natCast (algebraMap O A), hw, map_mul, map_pow]; rfl⟩
  refine ⟨TorsionFreeModuleFiniteness.finDat_of 𝔇 t u p V _ h e hfin hc.pos hc.slope hp ht, fun M hM => ?_⟩
  obtain ⟨hMf, hMt⟩ := TorsionFreeModuleFiniteness.lat_fin p _ M V hfin ht hM
  exact TorsionFreeModuleFiniteness.finDat_of 𝔇 t u p M _ h e hMf hc.pos hc.slope hp hMt

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight.StandardClassicalModule
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm IsLocalRing

theorem basis_ex {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
    (lam : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb) [IsPrincipalIdealRing O] :
    ∃ n : ℕ, Nonempty (Module.Basis (Fin n) O (classicalSpace lam s S)) := by
  have : Module.Finite O (classicalSpace lam s S) := Module.Finite.iff_fg.2 (classicalSpace_fg lam s S)
  have : Module.Free O (classicalSpace lam s S) := inferInstance
  exact ⟨_, ⟨Module.finBasis O (classicalSpace lam s S)⟩⟩

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}

def qAct (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (A : Type)
    [CommRing A] [Algebra O A] (I : Ideal A) :
    L.IwahoriTorusMonoid →* Module.End A (classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I) where
  toFun γ :=
    { toFun := fun μ => μ.comp (hL.act lam hlam Finset.univ γ)
      map_add' := fun μ ν => LinearMap.add_comp _ _ _
      map_smul' := fun a μ => by ext f; simp }
  map_one' := by
    ext μ f
    simp [LocalHypotheses₂.act, clAct_one]
  map_mul' γ γ' := by
    ext μ f
    simp [LocalHypotheses₂.act, clAct_mul]

def stdMod (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (A : Type)
    [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A) (hn : IsNoetherianRing A)
    (hf : Finite (A ⧸ maximalIdeal A)) : ProfiniteCoefficientModule A L.IwahoriTorusMonoid where
  X := classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I
  act := qAct hL lam hlam A I
  F i := maximalIdeal A ^ i • ⊤
  anti i j h := Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  stab i δ v hv := by
    refine Submodule.smul_induction_on hv (fun a ha n _ => ?_) (fun x y hx hy => ?_)
    · rw [map_smul]; exact Submodule.smul_mem_smul ha trivial
    · rw [map_add]; exact add_mem hx hy
  fin i := by
    have : Module.Finite O (classicalSpace lam s Finset.univ) := Module.Finite.iff_fg.2 (classicalSpace_fg lam s Finset.univ)
    have : Module.Finite (A ⧸ I) (classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I) := dual_finite _
    have : Module.Finite A (A ⧸ I) :=
      Module.Finite.of_surjective (Algebra.linearMap A (A ⧸ I)) Ideal.Quotient.mk_surjective
    have : Module.Finite A (classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I) := Module.Finite.trans (A ⧸ I) _
    have : Finite (ResidueField A) := hf
    exact quot_finite _ i

theorem stdMod_isStd (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (A : Type)
    [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A) (hn : IsNoetherianRing A)
    (hf : Finite (A ⧸ maximalIdeal A)) : hL.IsStd lam hlam I (stdMod hL lam hlam A I hn hf) := by
  have key : ∀ (a : A) (x : classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I) f,
      (a • x) f = Ideal.Quotient.mk I a * x f := by
    intro a x f
    rw [LinearMap.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  exact ⟨AddEquiv.refl _, fun a x f => key a x f, fun γ x f => rfl, fun i => rfl⟩
end

end ChangeOfWeight.StandardClassicalModule
end
end
section

namespace ChangeOfWeight
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D IsLocalRing

theorem badFinHolds : ChangeOfWeight.T.BadFin := by
  intro F _ O _ L s ϖ A _ _ _ I p h e u lam w Tp _ U 𝔇 t M hL hC hI hinj hD hB
  obtain ⟨K, ε, hK, hDM, hR⟩ := hB
  haveI := hI
  have hϖB : algebraMap O (A ⧸ I) ϖ = algebraMap A (A ⧸ I) (algebraMap O A ϖ) :=
    IsScalarTower.algebraMap_apply O A (A ⧸ I) ϖ
  have hπ0 : algebraMap A (A ⧸ I) (algebraMap O A ϖ) ≠ 0 := by
    rw [← hϖB]; exact fun h0 => hL.ne (hinj (h0.trans (map_zero _).symm))
  have hfin : Module.Finite A (A ⧸ I) :=
    Module.Finite.of_surjective (Algebra.linearMap A (A ⧸ I)) Ideal.Quotient.mk_surjective
  refine finK A L.IwahoriTorusMonoid Tp U 𝔇 t u p h e (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) _ _ K M ε hK hDM hC.noe
    hfin ?_ hC.slope hC.pos ?_ ⟨L.t0, L.t0_mem⟩ hD ?_
  · intro b hb; exact (mul_eq_zero.1 hb).resolve_left hπ0
  · obtain ⟨w', hw'⟩ := hC.ram
    refine ⟨Units.map (algebraMap O A).toMonoidHom w', ?_⟩
    rw [← map_natCast (algebraMap O A), hw', map_mul, map_pow]
    rfl
  · exact StandardClassicalModule.t0_bd L s hL.hyp (algebraMap O A ϖ) ϖ (fun e => Ideal.mem_span_singleton.1 (hL.loc.inSpan e))
      hϖB hπ0 hK.cpl lam w (K ⟨L.t0, L.t0_mem⟩) hK.lev (hK.wt _) (hR _)

theorem stdExHolds : ChangeOfWeight.T.StdEx := by
  intro F _ O _ L s ϖ hL lam hlam
  haveI := hL.pid
  exact ⟨fun S => StandardClassicalModule.basis_ex L s lam S, fun A _ _ _ I hn hf =>
    ⟨StandardClassicalModule.stdMod hL lam hlam A I hn hf, StandardClassicalModule.stdMod_isStd hL lam hlam A I hn hf⟩⟩

end ChangeOfWeight
end
section

noncomputable section
namespace ChangeOfWeight.LoCc
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ}
def resP (S : Finset L.Emb) (p : Pt L s Finset.univ) : Pt L s S := (p.1, fun e => p.2 ⟨e.1, Finset.mem_univ _⟩)
end

def ClassicalTensorDecomposition : Prop := ∀ (F : Type) [Field F] [CharZero F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (S : Finset L.Emb) (ν₀ : L.Emb → Fin L.m → ℤ) (hν : ∀ e, Antitone (ν₀ e))
  (μ : L.Emb → Fin L.m → ℤ) (hμ : ∀ e, Antitone (μ e)) (β : Type) [Fintype β] [DecidableEq β]
  (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ)), (∀ e ∉ S, μ e = ν₀ e) →
  ∃ D : classicalSpace μ s Finset.univ →ₗ[O] (β → classicalSpace μ s S),
    (∀ (f : classicalSpace μ s Finset.univ) (p : Pt L s Finset.univ), (f : PointFunctionSpace L s Finset.univ O) p =
      ∑ c, ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) * ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p)) ∧
    (∀ g : β → classicalSpace μ s S, (∀ p : Pt L s Finset.univ,
      ∑ c, ((g c : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) * ((b c : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p) = 0) →
      g = 0) ∧
    (∀ (h : classicalSpace μ s S) (c₀ : β), (fun p => ((h : classicalSpace μ s S) : PointFunctionSpace L s S O) (resP S p) *
      ((b c₀ : classicalSpace ν₀ s Sᶜ) : PointFunctionSpace L s Sᶜ O) (resP Sᶜ p)) ∈ classicalSpace μ s Finset.univ) ∧
    ∀ (γ : L.IwahoriTorusMonoid) (f : classicalSpace μ s Finset.univ) (c' : β) (p : Pt L s S), ((D (hL.act μ hμ Finset.univ γ f) c' : classicalSpace μ s S) : PointFunctionSpace L s S O) p =
      (algebraicWeightChar μ S (lowerDiagonalUnits γ.1 p) : O) * ∑ c, LinearMap.toMatrix b b (hL.act ν₀ hν Sᶜ γ) c' c *
        ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) (ptAct γ.1 p)

def ClassicalMonomialExpansion : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (_ : LocalHypotheses₂ L s ϖ) (S : Finset L.Emb) (μ : L.Emb → Fin L.m → ℤ) (h : classicalSpace μ s S),
  ∃ T : CosetMonomialIndex L s S →₀ O, ∀ p, (h : PointFunctionSpace L s S O) p = T.sum fun l t => t * cosetMonomialValue L s S O l p

def LeftInverseUpToScalar : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] (X : Type) [AddCommGroup X]
  [Module O X] [Module.Finite O X] (ι : Type) (R : X →ₗ[O] (ι →₀ O)), Function.Injective R →
  ∃ (d : O) (P : (ι →₀ O) →ₗ[O] X), d ≠ 0 ∧ ∀ x, P (R x) = d • x

def ImL : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (𝔪 : Ideal A) (p c : ℕ) (M V : ProfiniteCoefficientModule A Δ)
  (g : ProfiniteCoefficientModule.Hom M V) (hN : IsStableSubmodule₅ M (LinearMap.ker g.1)), IsNoetherianRing A → Module.Finite A V.X →
  (∀ i, V.F i = 𝔪 ^ i • ⊤) → (∀ i, 𝔪 ^ i • (⊤ : Submodule A M.X) ≤ M.F i) →
  (∀ y : V.X, ((p : ℕ) : A) ^ c • y ∈ LinearMap.range g.1) →
  ∃ C : ProfiniteCoefficientModule A Δ, ProfiniteCoefficientModule.ShortExactExists (stableQuotientFiltered M _ hN) V C ∧ ∀ x : C.X, ((p : ℕ) : A) ^ c • x = 0

end ChangeOfWeight.LoCc
end
end
section

noncomputable section
namespace ChangeOfWeight.LoCc
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing ChangeOfWeight.TateRestrictedSeries

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}

omit [IsLocalRing O] in
theorem algebraMap_evm (S : Finset L.Emb) (B : Type) [CommRing B] [Algebra O B] (l : CosetMonomialIndex L s S) (p : Pt L s S) :
    algebraMap O B (cosetMonomialValue L s S O l p) = cosetMonomialValue L s S B l p := by
  classical
  unfold cosetMonomialValue
  split_ifs
  · rw [map_finsuppProd]; simp only [map_pow, Algebra.algebraMap_self, RingHom.id_apply]
  · exact map_zero _

omit [IsLocalRing O] in
theorem finsupp_sum_eq_sum_of_support_subset {S : Finset L.Emb} {B : Type} [CommRing B] (T : CosetMonomialIndex L s S →₀ O) (g : CosetMonomialIndex L s S → O → B)
    (t : Finset (CosetMonomialIndex L s S)) (ht : T.support ⊆ t) (h0 : ∀ l, g l 0 = 0) :
    T.sum g = ∑ l ∈ t, g l (T l) :=
  Finsupp.sum_of_support_subset T ht g fun l _ => h0 l

theorem monomialCoeffs_unique (hL : LocalHypotheses₂ L s ϖ) (S : Finset L.Emb) (T T' : CosetMonomialIndex L s S →₀ O)
    (h : ∀ p, (T.sum fun l t => t * cosetMonomialValue L s S O l p) = T'.sum fun l t => t * cosetMonomialValue L s S O l p) : T = T' := by
  classical
  have hcp : IsAdicComplete (Ideal.span {ϖ}) O := hL.cpl
  have key : (fun l => T l - T' l) = 0 := by
    refine PhiModuleTheory.D.PositiveRootVariablesFinite.ident_c L s S (B := O) (π := ϖ) hL.cpl hL.ne (ϖO := ϖ) rfl _ ?_ ?_
    · exact IsNull.of_support (T.support ∪ T'.support) fun l hl => by
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hl
        simp [hl.1, hl.2]
    · intro p
      have hs := isLimSum_of_support (I := Ideal.span {ϖ})
        (g := fun l => (T l - T' l) * cosetMonomialValue L s S O l p) (T.support ∪ T'.support) fun l hl => by
          simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hl
          simp [hl.1, hl.2]
      convert hs using 1
      have h1 := h p
      rw [finsupp_sum_eq_sum_of_support_subset T (fun l t => t * cosetMonomialValue L s S O l p) (T.support ∪ T'.support) Finset.subset_union_left
          (fun l => zero_mul _),
        finsupp_sum_eq_sum_of_support_subset T' (fun l t => t * cosetMonomialValue L s S O l p) (T.support ∪ T'.support) Finset.subset_union_right
          (fun l => zero_mul _)] at h1
      simp only [sub_mul, Finset.sum_sub_distrib, h1, sub_self]
  exact Finsupp.ext fun l => sub_eq_zero.1 (congrFun key l)

end

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}
  (hR : ClassicalMonomialExpansion) (hL : LocalHypotheses₂ L s ϖ)

def monomialCoeffs₂ (S : Finset L.Emb) (μ : L.Emb → Fin L.m → ℤ) (h : classicalSpace μ s S) : CosetMonomialIndex L s S →₀ O :=
  Classical.choose (hR F O L s ϖ hL S μ h)

theorem monomialCoeffs_spec (S : Finset L.Emb) (μ : L.Emb → Fin L.m → ℤ) (h : classicalSpace μ s S) (p : Pt L s S) :
    (h : PointFunctionSpace L s S O) p = (monomialCoeffs₂ hR hL S μ h).sum fun l t => t * cosetMonomialValue L s S O l p :=
  Classical.choose_spec (hR F O L s ϖ hL S μ h) p

def monomialCoeffsLinear (S : Finset L.Emb) (μ : L.Emb → Fin L.m → ℤ) : classicalSpace μ s S →ₗ[O] (CosetMonomialIndex L s S →₀ O) where
  toFun := monomialCoeffs₂ hR hL S μ
  map_add' h h' := monomialCoeffs_unique hL S _ _ fun p => by
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      ← monomialCoeffs_spec, ← monomialCoeffs_spec, ← monomialCoeffs_spec]; rfl
  map_smul' c h := monomialCoeffs_unique hL S _ _ fun p => by
    rw [← monomialCoeffs_spec, RingHom.id_apply, Finsupp.sum_smul_index (fun _ => zero_mul _)]
    simp_rw [mul_assoc]
    rw [← Finsupp.mul_sum, ← monomialCoeffs_spec]; rfl

theorem monomialCoeffsLinear_spec (S : Finset L.Emb) (μ : L.Emb → Fin L.m → ℤ) (h : classicalSpace μ s S) (p : Pt L s S) :
    (h : PointFunctionSpace L s S O) p = (monomialCoeffsLinear hR hL S μ h).sum fun l t => t * cosetMonomialValue L s S O l p :=
  monomialCoeffs_spec hR hL S μ h p

variable {S : Finset L.Emb} {μ : L.Emb → Fin L.m → ℤ} {β : Type} [Fintype β]
  (D : classicalSpace μ s Finset.univ →ₗ[O] (β → classicalSpace μ s S))

def decomposedCoeffs : classicalSpace μ s Finset.univ →ₗ[O] (CosetMonomialIndex L s S × β →₀ O) :=
  ∑ c : β, (Finsupp.lmapDomain O O (fun l : CosetMonomialIndex L s S => (l, c))) ∘ₗ (monomialCoeffsLinear hR hL S μ) ∘ₗ
    (LinearMap.proj c) ∘ₗ D

theorem decomposedCoeffs_apply (f : classicalSpace μ s Finset.univ) (l : CosetMonomialIndex L s S) (c : β) :
    decomposedCoeffs hR hL D f (l, c) = monomialCoeffsLinear hR hL S μ (D f c) l := by
  classical
  simp only [decomposedCoeffs, LinearMap.sum_apply, Finsupp.finsetSum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Finsupp.lmapDomain_apply]
  rw [Finset.sum_eq_single c]
  · exact Finsupp.mapDomain_apply_of_injective (fun a b h => (Prod.ext_iff.1 h).1) _ l
  · intro c' _ hc'
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨l', hl'⟩
    exact hc' (Prod.ext_iff.1 hl').2
  · intro h; exact absurd (Finset.mem_univ c) h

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
  (hR : ClassicalMonomialExpansion) (hL : LocalHypotheses₂ L s ϖ) {S : Finset L.Emb} {μ : L.Emb → Fin L.m → ℤ} {β : Type} [Fintype β]
  (D : classicalSpace μ s Finset.univ →ₗ[O] (β → classicalSpace μ s S)) {A : Type} [CommRing A] [Algebra O A] (I : Ideal A)

def quotientCoeffs (f : classicalSpace μ s Finset.univ) : CosetMonomialIndex L s S × β → A ⧸ I :=
  fun q => algebraMap O (A ⧸ I) (decomposedCoeffs hR hL D f q)

def quotientValuedFunction (f : classicalSpace μ s Finset.univ) : Pt L s S → β → A ⧸ I :=
  fun p c => algebraMap O (A ⧸ I) (((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) p)

theorem quotientCoeffs_eq_zero_of_notMem_support (f : classicalSpace μ s Finset.univ) (q : CosetMonomialIndex L s S × β) (hq : q ∉ (decomposedCoeffs hR hL D f).support) :
    quotientCoeffs hR hL D I f q = 0 := by
  rw [quotientCoeffs, Finsupp.notMem_support_iff.1 hq, map_zero]

theorem isNull_quotientCoeffs (f : classicalSpace μ s Finset.univ) :
    IsNull (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) (quotientCoeffs hR hL D I f) :=
  IsNull.of_support _ (quotientCoeffs_eq_zero_of_notMem_support hR hL D I f)

theorem rows_quotientCoeffs (f : classicalSpace μ s Finset.univ) :
    Rows (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ I)) (quotientValuedFunction D I f) (quotientCoeffs hR hL D I f) := by
  classical
  refine ⟨isNull_quotientCoeffs hR hL D I f, fun p c => ?_⟩
  have hs := isLimSum_of_support (I := Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)})
    (g := fun l => quotientCoeffs hR hL D I f (l, c) * cosetMonomialValue L s S (A ⧸ I) l p) (monomialCoeffsLinear hR hL S μ (D f c)).support
    fun l hl => by
      rw [quotientCoeffs, decomposedCoeffs_apply, Finsupp.notMem_support_iff.1 hl, map_zero, zero_mul]
  convert hs using 1
  rw [quotientValuedFunction, monomialCoeffsLinear_spec hR hL S μ (D f c) p, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, algebraMap_evm, quotientCoeffs, decomposedCoeffs_apply]

theorem quotientCoeffs_add (f f' : classicalSpace μ s Finset.univ) :
    quotientCoeffs hR hL D I (f + f') = quotientCoeffs hR hL D I f + quotientCoeffs hR hL D I f' := by
  funext q; simp [quotientCoeffs, map_add]

theorem quotientCoeffs_smul (r : O) (f : classicalSpace μ s Finset.univ) :
    quotientCoeffs hR hL D I (r • f) = algebraMap O (A ⧸ I) r • quotientCoeffs hR hL D I f := by
  funext q; simp [quotientCoeffs, map_smul]

variable [IsAdicComplete (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) (A ⧸ I)]

theorem pair_fin (f : classicalSpace μ s Finset.univ) (v : CosetMonomialIndex L s S × β → A ⧸ I) :
    pair (algebraMap O A ϖ) (quotientCoeffs hR hL D I f) v =
      ∑ q ∈ (decomposedCoeffs hR hL D f).support, quotientCoeffs hR hL D I f q * v q :=
  nsum_eq_sum_of_support_subset _ fun q hq => by rw [quotientCoeffs_eq_zero_of_notMem_support hR hL D I f q hq, zero_mul]

def gLin (v : CosetMonomialIndex L s S × β → A ⧸ I) : classicalSpace μ s Finset.univ →ₗ[O] A ⧸ I where
  toFun f := pair (algebraMap O A ϖ) (quotientCoeffs hR hL D I f) v
  map_add' f f' := by
    rw [quotientCoeffs_add]; exact PhiModuleTheory.D.NullFamilyRows.pair_add_left _ (isNull_quotientCoeffs hR hL D I f) (isNull_quotientCoeffs hR hL D I f') v
  map_smul' r f := by
    rw [quotientCoeffs_smul, PhiModuleTheory.D.NullFamilyRows.pair_smul_left _ (isNull_quotientCoeffs hR hL D I f), RingHom.id_apply, Algebra.smul_def]

theorem gLin_apply (v : CosetMonomialIndex L s S × β → A ⧸ I) (f : classicalSpace μ s Finset.univ) :
    gLin hR hL D I v f = pair (algebraMap O A ϖ) (quotientCoeffs hR hL D I f) v := rfl

end
end ChangeOfWeight.LoCc
end
end
section

noncomputable section
namespace ChangeOfWeight.LoCc

section
variable {O : Type} [CommRing O] {X : Type} [AddCommGroup X] [Module O X] {ι : Type} [Fintype ι]
  (bb : Module.Basis ι O X) {A : Type} [CommRing A] [Algebra O A] (I : Ideal A) {Y : Type} [AddCommGroup Y]
  [Module A Y] (εV : Y ≃+ (X →ₗ[O] A ⧸ I))
  (hsm : ∀ (a : A) y f, εV (a • y) f = Ideal.Quotient.mk I a * εV y f)
include bb hsm

def dualBasisVector (t : ι) : Y := εV.symm ((Algebra.linearMap O (A ⧸ I)).comp (bb.coord t))

theorem eq_sum_dual (y : Y) (a : ι → A) (ha : ∀ t, Ideal.Quotient.mk I (a t) = εV y (bb t)) :
    y = ∑ t, a t • dualBasisVector bb I εV t := by
  classical
  apply εV.injective
  refine bb.ext fun t' => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single t']
  · rw [hsm, dualBasisVector, AddEquiv.apply_symm_apply, LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, Algebra.linearMap_apply, map_one, mul_one, ha]
  · intro t _ ht
    rw [hsm, dualBasisVector, AddEquiv.apply_symm_apply, LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne ht, Algebra.linearMap_apply, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ t') h

theorem finite_V : Module.Finite A Y := by
  classical
  refine ⟨⟨Finset.univ.image (dualBasisVector bb I εV), ?_⟩⟩
  refine eq_top_iff.2 fun y _ => ?_
  choose a ha using fun t => Ideal.Quotient.mk_surjective (I := I) (εV y (bb t))
  rw [eq_sum_dual bb I εV hsm y a ha]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp

theorem mem_pow_V (𝔪 : Ideal A) (i : ℕ) (y : Y)
    (hy : ∀ t, εV y (bb t) ∈ Ideal.map (Ideal.Quotient.mk I) (𝔪 ^ i)) : y ∈ 𝔪 ^ i • (⊤ : Submodule A Y) := by
  classical
  choose a ha ha' using fun t => (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hy t)
  rw [eq_sum_dual bb I εV hsm y a ha']
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem_smul (ha t) trivial

end
end ChangeOfWeight.LoCc
end
end
section

noncomputable section
namespace ChangeOfWeight.LoCc
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing ChangeOfWeight.TateRestrictedSeries

theorem kapPow_eq {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} (lam : L.Emb → Fin L.m → ℤ)
    (S : Finset L.Emb) (B : Type) [CommRing B] [Algebra O B] (w : S × Fin L.m → Oˣ) :
    ((kapPow (A := B) (fun q : S × Fin L.m => lam q.1 q.2.rev) w : Bˣ) : B) =
      algebraMap O B ((algebraicWeightChar lam S w : Oˣ) : O) := by
  have h1 : (algebraMap O B) ((algebraicWeightChar lam S w : Oˣ) : O) =
      ((Units.map (algebraMap O B).toMonoidHom (algebraicWeightChar lam S w) : Bˣ) : B) := (Units.coe_map _ _).symm
  rw [h1]
  congr 1
  simp only [kapPow, algebraicWeightChar, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_zpow]

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}
  (hR : ClassicalMonomialExpansion) (hL : LocalHypotheses₂ L s ϖ) {S : Finset L.Emb} {μ ν₀ : L.Emb → Fin L.m → ℤ} (hμ : ∀ e, Antitone (μ e))
  (hν : ∀ e, Antitone (ν₀ e)) {β : Type} [Fintype β] [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
  (D : classicalSpace μ s Finset.univ →ₗ[O] (β → classicalSpace μ s S)) {A : Type} [CommRing A] [Algebra O A]
  (I : Ideal A)

theorem fn_act
    (hD : ∀ (γ : L.IwahoriTorusMonoid) (f : classicalSpace μ s Finset.univ) (c' : β) (p : Pt L s S),
      ((D (hL.act μ hμ Finset.univ γ f) c' : classicalSpace μ s S) : PointFunctionSpace L s S O) p =
      (algebraicWeightChar μ S (lowerDiagonalUnits γ.1 p) : O) * ∑ c, LinearMap.toMatrix b b (hL.act ν₀ hν Sᶜ γ) c' c *
        ((D f c : classicalSpace μ s S) : PointFunctionSpace L s S O) (ptAct γ.1 p))
    (γ : L.IwahoriTorusMonoid) (f : classicalSpace μ s Finset.univ) :
    quotientValuedFunction D I (hL.act μ hμ Finset.univ γ f) = fun p b' => ∑ c,
      clW (A ⧸ I) β (fun e : S => μ e.1) (hL.rho ν₀ hν Sᶜ b (A ⧸ I)) γ.1 p b' c * quotientValuedFunction D I f (ptAct γ.1 p) c := by
  funext p b'
  rw [quotientValuedFunction, hD, map_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [clW, Matrix.smul_apply, smul_eq_mul, LocalHypotheses₂.rho, dif_pos γ.2, Matrix.map_apply, upt, kapPow_eq, quotientValuedFunction, map_mul]
  ring

variable (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → A ⧸ I)) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
  (εV : V.X ≃+ (classicalSpace μ s Finset.univ →ₗ[O] A ⧸ I))
  (hsm : ∀ (a : A) x f, εV (a • x) f = Ideal.Quotient.mk I a * εV x f)
  [IsAdicComplete (Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ)}) (A ⧸ I)]

def gMap : M.X →ₗ[A] V.X where
  toFun x := εV.symm (gLin hR hL D I (ε x))
  map_add' x y := by
    rw [← map_add]; congr 1
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.add_apply, gLin_apply, gLin_apply, gLin_apply, map_add]
    exact PhiModuleTheory.D.NullFamilyRows.pair_add_right _ (isNull_quotientCoeffs hR hL D I f) _ _
  map_smul' a x := by
    apply εV.injective
    refine LinearMap.ext fun f => ?_
    rw [hsm, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, RingHom.id_apply, gLin_apply, gLin_apply,
      map_smul, PhiModuleTheory.D.NullFamilyRows.pair_smul_right_algebraMap _ (isNull_quotientCoeffs hR hL D I f), Ideal.Quotient.algebraMap_eq]

omit [DecidableEq β] in
include hsm in
theorem gMap_apply_eq_pair_quotientCoeffs (x : M.X) (f : classicalSpace μ s Finset.univ) :
    εV (gMap hR hL D I M ε V εV hsm x) f = pair (algebraMap O A ϖ) (quotientCoeffs hR hL D I f) (ε x) := by
  simp only [gMap, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.apply_symm_apply, gLin_apply]

end
end ChangeOfWeight.LoCc
end
end
