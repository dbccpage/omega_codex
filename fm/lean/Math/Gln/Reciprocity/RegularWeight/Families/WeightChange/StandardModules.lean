import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.LowerFactorWeight
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
import Gln.Reciprocity.RegularWeight.Families.ConeFunctor.Support
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ClassicalAccumulation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RootGaps
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.NonvanishingNearDiagonal
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports

section
open ChangeOfWeight.LoCm
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}
theorem std_finKill (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) {A : Type}
    [CommRing A] [IsLocalRing A] [Algebra O A] [IsNoetherianRing A] (I : Ideal A) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (hV : hL.IsStd lam hlam I V) :
    Module.Finite A V.X ∧ ∀ a ∈ I, ∀ v : V.X, a • v = 0 := by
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
  · intro a ha v
    apply ε.injective
    rw [map_zero]
    ext f
    rw [hsm, LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_mul]
end

theorem mem_iso {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime] (a c : Ob)
    (he : ∀ j, Nonempty (𝒦.K j a ≃ₗ[T] 𝒦.K j c)) (h : 𝒦.Sup P a) (f : T) (hf : ∀ j (v : 𝒦.K j c), f • v = 0) :
    f ∈ P := by
  refine NormFunctor.LengthAnnihilatorSupport.mem_of_sup 𝒦 P a h f fun j v => ?_
  obtain ⟨e⟩ := he j
  apply e.injective
  rw [map_smul, map_zero]
  exact hf j _

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

variable (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem unit_l : IsUnit ((l : ℕ) : Tr b) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := b.𝒜.𝔇.Tr l) ((l : ℕ) : ∀ n, b.𝒜.𝔇.H n)
  simpa using this

theorem standardModule_finite_and_annihilated (hA : RingAndLocalBaseConditions b x) (μ : ClassicalWeightIndex b.LM.Emb Rank.r r) :
    Module.Finite b.A.R (b.Vμ μ).X ∧ ∀ a ∈ Iμ b x μ.2.1 μ.2.2, ∀ v : (b.Vμ μ).X, a • v = 0 :=
  haveI : IsNoetherianRing b.A.R := b.kA.noeth
  std_finKill b.hL μ.1.1 μ.1.2 _ _ (hA.std μ)

theorem k0_fin (hA : RingAndLocalBaseConditions b x) (μ : ClassicalWeightIndex b.LM.Emb Rank.r r) (j : ℕ) :
    Module.Finite (Tr b) (b.𝒜.𝒦₀.K j (b.Vμ μ)) := by
  have hres : Finite (b.A.R ⧸ maximalIdeal b.A.R) := by simpa using PolarisedDeformation.ca2.fin_pow hA.fd b.A 1
  haveI : IsNoetherianRing b.A.R := b.kA.noeth
  have h0 := fin0Holds plainLimit_finite_holds anchored_killing_holds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l Fact.out hres b.A.complete
    b.A.R (RingHom.id _) b.𝒜.𝒦₀ (b.Vμ μ) b.𝒜.anchor₀ (standardModule_finite_and_annihilated b x hA μ).1 (fun a => ⟨a, fun v => by simp⟩)
  exact NormFunctor.LengthAnnihilatorSupport.finite_of_finA _ l (unit_l b) _ (h0.1 j)

variable {b x}
theorem koszul_smul_eq_zero_of_annihilates {s : WeightChangeData₂ b} {k : ℕ} (hs : s.Pre x k) (f : b.A.R) (M : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (hf : ∀ v : M.X, f • v = 0)
    (j : ℕ) (v : s.C.𝒦.K j M) : b.𝒜.𝔇.alg l f • v = 0 :=
  (anchored_killing_holds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l Fact.out _ _ s.C.𝒦 (Or.inl hs.C.isAnchoredToCones₂)).2.1 f M hf j v
theorem lat_iso {s : WeightChangeData₂ b} {k : ℕ} (hs : s.Pre x k) (hF : ConeFunctorHypotheses (s.W x k)) {a : Fin r → b.A.R} (ha : a ∈ s.C.Lf.Cls) (j : ℕ) :
    Nonempty (s.C.𝒦.K j (s.C.Lf.Vc a) ≃ₗ[Tr b] s.C.𝒦.K j (b.Vμ (s.R.μc x a))) :=
  (latIsoHolds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid (Tr b) (b.𝒜.𝔇.alg l) l s.C.𝒦 _ _ (unit_l b)
    (fun a b c h => (hs.C.ses a b c).2 h) (koszul_smul_eq_zero_of_annihilates hs) (hs.C.latC a ha)).1 j

theorem sup_plain {s : WeightChangeData₂ b} {k : ℕ} (hA : RingAndLocalBaseConditions b x) (hs : s.Pre x k) (hF : ConeFunctorHypotheses (s.W x k)) {a : Fin r → b.A.R}
    (ha : a ∈ s.C.Lf.Cls) (z : Tr b →+* Ql l) (h : s.C.𝒦.Sup (RingHom.ker z) (s.C.Lf.Vc a)) :
    b.𝒜.𝒦₀.Sup (RingHom.ker z) (b.Vμ (s.R.μc x a)) :=
  NormFunctor.LengthAnnihilatorSupport.sup_plain s.C.𝒦 b.𝒜.𝒦₀ (RingHom.ker z) _ _
    (fun f hf j v => coneSupHolds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l Fact.out _ _ s.C.𝒦 b.𝒜.𝒦₀ hs.C.isAnchoredToCones₂
      b.𝒜.anchor₀ _ f hf j v)
    (k0_fin b x hA _) (lat_iso hs hF ha) h

theorem koszul_standardModule_smul_eq_zero {s : WeightChangeData₂ b} {k : ℕ} (hA : RingAndLocalBaseConditions b x) (hs : s.Pre x k) (μ : ClassicalWeightIndex b.LM.Emb Rank.r r) (f : b.A.R)
    (hf : f ∈ Iμ b x μ.2.1 μ.2.2) (j : ℕ) (v : s.C.𝒦.K j (b.Vμ μ)) : b.𝒜.𝔇.alg l f • v = 0 :=
  koszul_smul_eq_zero_of_annihilates hs f (b.Vμ μ) ((standardModule_finite_and_annihilated b x hA μ).2 f hf) j v

theorem ideal_zero {s : WeightChangeData₂ b} {k : ℕ} (hA : RingAndLocalBaseConditions b x) (hs : s.Pre x k) (hF : ConeFunctorHypotheses (s.W x k)) {a : Fin r → b.A.R}
    (ha : a ∈ s.C.Lf.Cls) (z : Tr b →+* Ql l) (h : s.C.𝒦.Sup (RingHom.ker z) (s.C.Lf.Vc a)) (f : b.A.R)
    (hf : f ∈ Iμ b x (s.R.μc x a).2.1 (s.R.μc x a).2.2) : z (b.𝒜.𝔇.alg l f) = 0 := by
  exact RingHom.mem_ker.1 (mem_iso s.C.𝒦 (RingHom.ker z) _ _ (lat_iso hs hF ha) h _ (koszul_standardModule_smul_eq_zero hA hs _ f hf))

theorem exists_weight_parameter_eq (R : WeightChangeLocalGaloisData b) (a : Fin r → b.A.R) : ∃ n : Fin r → ℕ,
    (R.μc x a).1.1 = wtN R.ν₀.1 R.dir n ∧ (R.μc x a).2.1 = R.a + n := by
  unfold WeightChangeLocalGaloisData.μc
  split_ifs with h
  · exact ⟨h.choose, rfl, rfl⟩
  · refine ⟨0, ?_, by simp⟩
    funext e j
    simp [wtN]

theorem lam_shape (R : WeightChangeLocalGaloisData b) (e : Fin 2) : (R.lam e).1 = wtN R.ν₀.1 R.dir (R.nE e) := by
  unfold WeightChangeLocalGaloisData.lam WeightChangeLocalGaloisData.nE
  split_ifs with h
  · funext e j
    simp [wtN]
  · rfl

theorem sig_mem (a n : Fin r → ℕ) (y0 : Bool) (i : Fin r) :
    σs b x a i - algebraMap (OE E) b.A.R (x.ϖ ^ x.c₁ * (n i : OE E)) ∈ Iμ b x (a + n) y0 := by
  have e : σs b x a i - algebraMap (OE E) b.A.R (x.ϖ ^ x.c₁ * (n i : OE E)) =
      b.σ i - algebraMap (OE E) b.A.R (x.ϖ ^ x.c₁ * ((a + n) i : OE E)) := by
    unfold σs
    rw [Pi.add_apply, Nat.cast_add, mul_add, map_add, sub_sub]
  rw [e]
  refine Ideal.mem_sup_left (Ideal.subset_span ⟨i, ?_⟩)
  rfl
end ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

variable {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp}

theorem alpha_C₂ (s : WeightChangeData₂ b) (k : ℕ) (a : b.A.R) : (s.W x k).α (MvPolynomial.C a) = b.𝒜.𝔇.alg l a :=
  MvPolynomial.eval₂Hom_C _ _ _
theorem beta_C₂ (s : WeightChangeData₂ b) (k : ℕ) (a : b.A.R) : (s.W x k).β (MvPolynomial.C a) = s.G.aE a :=
  MvPolynomial.eval₂Hom_C _ _ _
theorem alpha_X_inr (s : WeightChangeData₂ b) (k : ℕ) (t : b.LocalRingAtRank.IwahoriDoubleCoset₃) : (s.W x k).α (MvPolynomial.X (Sum.inr t)) = b.𝒜.𝔇.utT l t :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem beta_X_inr₂ (s : WeightChangeData₂ b) (k : ℕ) (t : b.LocalRingAtRank.IwahoriDoubleCoset₃) : (s.W x k).β (MvPolynomial.X (Sum.inr t)) = s.G.f' (s.R.bR t) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem alpha_X_inl (s : WeightChangeData₂ b) (k : ℕ) (γ : {γ : ℕ → G // ∀ n, γ n ∈ b.GaloisSubsetSequence n}) (e : Fin Rank.r) :
    (s.W x k).α (MvPolynomial.X (Sum.inl (γ, e))) = b.𝒜.Th γ.1 e :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem beta_X_inl (s : WeightChangeData₂ b) (k : ℕ) (γ : {γ : ℕ → G // ∀ n, γ n ∈ b.GaloisSubsetSequence n}) (e : Fin Rank.r) :
    (s.W x k).β (MvPolynomial.X (Sum.inl (γ, e))) = s.G.g' (cfZ b γ.1 e) := by
  have h0 : (s.W x k).β (MvPolynomial.X (Sum.inl (γ, e))) =
      (((b.Z.r γ.1).map s.G.g').toBlocks₁₁.charpoly).coeff e := MvPolynomial.eval₂Hom_X' _ _ _
  have h : ((b.Z.r γ.1).map s.G.g').toBlocks₁₁ = (b.Z.r γ.1).toBlocks₁₁.map (s.G.g' : b.Z.R.R →+* s.G.𝓔.R) := rfl
  rw [h0, h, Matrix.charpoly_map, Polynomial.coeff_map]
  rfl

structure NrP (s : WeightChangeData₂ b) (ξ : OPt s.G.𝓔) (z : Tr b →+* Ql l) (ε : ℝ) : Prop where
  A : ∀ a, ‖z (b.𝒜.𝔇.alg l a) - ((ξ (s.G.aE a) : OE E) : Ql l)‖ ≤ ε
  U : ∀ t, ‖z (b.𝒜.𝔇.utT l t) - ((ξ (s.G.f' (s.R.bR t)) : OE E) : Ql l)‖ ≤ ε
  T : ∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, ‖z (b.𝒜.Th γ e) - ((ξ (s.G.g' (cfZ b γ e)) : OE E) : Ql l)‖ ≤ ε

theorem nearbyHeckePoint_of_norm_sub_le {s : WeightChangeData₂ b} {k : ℕ} {ξ : OPt (s.W x k).𝓔} {z : Tr b →+* Ql l} {ε : ℝ}
    (hp : ∀ p : (s.W x k).PP, ‖z ((s.W x k).α p) - ((ξ ((s.W x k).β p) : OE E) : Ql l)‖ ≤ ε) : NrP s ξ z ε := by
  have key : ∀ (p : (s.W x k).PP) (u : Tr b) (w : s.G.𝓔.R), (s.W x k).α p = u → (s.W x k).β p = w →
      ‖z u - ((ξ w : OE E) : Ql l)‖ ≤ ε := by
    intro p u w h1 h2
    subst h1 h2
    exact hp p
  exact ⟨fun a => key _ _ _ (alpha_C₂ s k a) (beta_C₂ s k a), fun t => key _ _ _ (alpha_X_inr s k t) (beta_X_inr₂ s k t),
    fun γ hγ e he => key _ _ _ (alpha_X_inl s k ⟨γ, hγ⟩ ⟨e, he⟩) (beta_X_inl s k ⟨γ, hγ⟩ ⟨e, he⟩)⟩

theorem near_U {s : WeightChangeData₂ b} {e : Fin 2} {ξ : OPt s.G.𝓔} (hξ : ξ.comp s.G.f' = s.R.dg e)
    {z : Tr b →+* Ql l} {ε : ℝ} (hp : NrP s ξ z ε) (t : b.LocalRingAtRank.IwahoriDoubleCoset₃) :
    ‖z (b.𝒜.𝔇.utT l t) - s.R.uE e t‖ ≤ ε := by
  have h := hp.U t
  have h1 : ξ (s.G.f' (s.R.bR t)) = s.R.dg e (s.R.bR t) := AlgHom.congr_fun hξ _
  rw [h1] at h
  exact h

omit [Rank] in
theorem unif_ne {ϖ : OE E} (h : FramedDeformation.Unif ϖ) : (ϖ : Ql l) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := h.2 (l : OE E) (by simpa using LocalLiftingRing.norm_l (l := l))
  have h1 := congrArg ((↑) : OE E → Ql l) hc
  have h2 : (l : Ql l) = (ϖ : Ql l) * (c : Ql l) := by simpa using h1
  rw [h0, zero_mul] at h2
  exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast h2)

omit [Rank] in
theorem wt_near {Em : Type} {m : ℕ} (ν : Em → Fin m → ℤ) (dir : Fin r → Em → Fin m → ℤ) (n n' : Fin r → ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i, ‖(n i : Ql l) - (n' i : Ql l)‖ ≤ ε) (e : Em) (j : Fin m) :
    ‖((wtN ν dir n e j - wtN ν dir n' e j : ℤ) : Ql l)‖ ≤ ε := by
  have h1 : ((wtN ν dir n e j - wtN ν dir n' e j : ℤ) : Ql l) =
      ∑ i, ((n i : Ql l) - (n' i : Ql l)) * ((dir i e j : ℤ) : Ql l) := by
    simp only [wtN, sub_mul, Finset.sum_sub_distrib]
    push_cast
    ring
  rw [h1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one (Ql l) _)).trans (h i)

theorem par_near (hA : RingAndLocalBaseConditions b x) {s : WeightChangeData₂ b} {k : ℕ} (hs : s.Pre x k) {e : Fin 2} {ξ : OPt s.G.𝓔}
    (hξ : ξ.comp s.G.f' = s.R.dg e) {z : Tr b →+* Ql l} (hz : Lin b z) {ε : ℝ}
    (hp : NrP s ξ z (‖(x.ϖ : Ql l) ^ x.c₁‖ * ε)) (n : Fin r → ℕ) (i : Fin r)
    (h0 : z (b.𝒜.𝔇.alg l (σs b x s.R.a i - algebraMap (OE E) b.A.R (x.ϖ ^ x.c₁ * (n i : OE E)))) = 0) :
    ‖(n i : Ql l) - (s.R.nE e i : Ql l)‖ ≤ ε := by
  have hκ : 0 < ‖(x.ϖ : Ql l) ^ x.c₁‖ := norm_pos_iff.2 (pow_ne_zero _ (unif_ne hA.base.1))
  have h1 : z (b.𝒜.𝔇.alg l (σs b x s.R.a i)) = ((x.ϖ ^ x.c₁ * (n i : OE E) : OE E) : Ql l) := by
    have h2 := hz (x.ϖ ^ x.c₁ * (n i : OE E))
    exact (sub_eq_zero.1 (((congrArg z ((b.𝒜.𝔇.alg l).map_sub _ _)).trans (z.map_sub _ _)).symm.trans h0)).trans h2
  have h4 : ξ (s.G.aE (σs b x s.R.a i)) = x.ϖ ^ x.c₁ * (s.R.nE e i : OE E) :=
    (congrArg ξ (hs.G.aσ i)).trans ((AlgHom.congr_fun hξ _).trans (hs.R.σv e i))
  have h3 : ‖((x.ϖ ^ x.c₁ * (n i : OE E) : OE E) : Ql l) - ((x.ϖ ^ x.c₁ * (s.R.nE e i : OE E) : OE E) : Ql l)‖ ≤
      ‖(x.ϖ : Ql l) ^ x.c₁‖ * ε :=
    (congrArg₂ (fun (u : Ql l) (w : OE E) => ‖u - (w : Ql l)‖) h1 h4).symm.trans_le (hp.A (σs b x s.R.a i))
  have h5 : ((x.ϖ ^ x.c₁ * (n i : OE E) : OE E) : Ql l) - ((x.ϖ ^ x.c₁ * (s.R.nE e i : OE E) : OE E) : Ql l) =
      (x.ϖ : Ql l) ^ x.c₁ * ((n i : Ql l) - (s.R.nE e i : Ql l)) := by
    push_cast; ring
  rw [h5, norm_mul] at h3
  exact le_of_mul_le_mul_left h3 hκ

theorem wt_near' (hA : RingAndLocalBaseConditions b x) {s : WeightChangeData₂ b} {k : ℕ} (hs : s.Pre x k) (hF : ConeFunctorHypotheses (s.W x k)) {e : Fin 2} {ξ : OPt s.G.𝓔}
    (hξ : ξ.comp s.G.f' = s.R.dg e) {z : Tr b →+* Ql l} (hz : Lin b z) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : NrP s ξ z (‖(x.ϖ : Ql l) ^ x.c₁‖ * ε)) {a : Fin r → b.A.R} (ha : a ∈ s.C.Lf.Cls)
    (hS : s.C.𝒦.Sup (RingHom.ker z) (s.C.Lf.Vc a)) (e' : b.LM.Emb) (j : Fin Rank.r) :
    ‖(((s.R.μc x a).1.1 e' j - (s.R.lam e).1 e' j : ℤ) : Ql l)‖ ≤ ε := by
  have hsh := exists_weight_parameter_eq (x := x) s.R a
  obtain ⟨n, h1, h2⟩ := hsh
  have h3 := wt_near (l := l) s.R.ν₀.1 s.R.dir n (s.R.nE e) ε hε (fun i => par_near hA hs hξ hz hp n i
    (ideal_zero hA hs hF ha z hS _ (by rw [h2]; exact sig_mem s.R.a n _ i))) e' j
  rw [← h1, ← lam_shape] at h3
  exact h3

theorem eval_ne_zero_of_nearbyHeckePoint (hN : Need b x) (hGN : GenNearAt b) (s : WeightChangeData₂ b) (k : ℕ) (hs : s.Pre x k) (hF : ConeFunctorHypotheses (s.W x k))
    (e : Fin 2) (ξ : OPt s.G.𝓔) (hξ : ξ.comp s.G.f' = s.R.dg e) :
    ∃ ε₃ > (0 : ℝ), ∀ a ∈ s.C.Lf.Cls, ∀ z : Tr b →+* Ql l, s.C.𝒦.Sup (RingHom.ker z) (s.C.Lf.Vc a) →
      Lin b z → NrP s ξ z ε₃ →
      MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun t => z (b.𝒜.𝔇.utT l t)) (b.𝒜.dlP (s.R.μc x a)) ≠ 0 := by
  have hgen : x.iw ∨ BaseGenericCharacter b (s.R.lam e).1 (s.R.uE e) := hs.R.gen e
  refine Or.elim hgen (fun hiw => ?_) (fun hg => ?_)
  · exact ⟨1, one_pos, fun a ha z _ _ _ => hN.H.dlp (s.R.μc x a) (fun t => z (b.𝒜.𝔇.utT l t)) (Or.inl hiw)⟩
  have h0 := hGN (s.R.lam e) (s.R.uE e) hg
  obtain ⟨ε, hε, hGen⟩ := h0
  have hϖ := hN.A.base.1
  have hκ : 0 < ‖(x.ϖ : Ql l) ^ x.c₁‖ := norm_pos_iff.2 (pow_ne_zero _ (unif_ne hϖ))
  have hκ1 : ‖(x.ϖ : Ql l) ^ x.c₁‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hϖ.1.le
  refine ⟨‖(x.ϖ : Ql l) ^ x.c₁‖ * ε, mul_pos hκ hε, fun a ha z hS hz hp => ?_⟩
  exact hN.H.dlp (s.R.μc x a) (fun t => z (b.𝒜.𝔇.utT l t))
    (Or.inr (hGen (s.R.μc x a).1 (fun t => z (b.𝒜.𝔇.utT l t)) (wt_near' hN.A hs hF hξ hz hε.le hp ha hS)
      fun t => (near_U hξ hp t).trans (mul_le_of_le_one_left hε.le hκ1)))
end ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports

section
variable {K : Type} [NormedField K]
theorem ne_of_near {u w : K} (h : ‖u - w‖ < ‖w‖) : u ≠ 0 := by
  intro h0
  rw [h0, zero_sub, norm_neg] at h
  exact lt_irrefl _ h
theorem near_congr {u u' w : K} {ε : ℝ} (h : u = u') (h1 : ‖u' - w‖ ≤ ε) : ‖u - w‖ ≤ ε := h ▸ h1
theorem lt_one_of_near [IsUltrametricDist K] {u w : K} (h : ‖u - w‖ < 1) (h1 : ‖w‖ < 1) : ‖u‖ < 1 := by
  have h2 := IsUltrametricDist.norm_add_le_max (u - w) w
  rw [sub_add_cancel] at h2
  exact h2.trans_lt (max_lt h h1)
theorem ne_of_mon {T : Type} [CommRing T] (z : T →+* K) {N : ℕ} (u : T) (w : Fin N → T) (n : Fin N → ℕ)
    (h0 : z (u - ∏ j, w j ^ n j) = 0) (h : ∀ j, z (w j) ≠ 0) : z u ≠ 0 := by
  rw [map_sub, sub_eq_zero, map_prod] at h0
  rw [h0]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by rw [map_pow]; exact pow_ne_zero _ (h j)
end

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

variable {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp}

theorem over_comp_of_mem {s : WeightChangeData₂ b} {k : ℕ} (hs : s.Pre x k) {e : Fin 2} {c' : ℕ} {ξ : OPt s.G.𝓔} (hc : x.cs k - x.bb ≤ c')
    (hξ : ξ ∈ (s.W x k).DiagonalGaloisPoints e c') : Over b x (k + e) (ξ.comp s.G.g') := by
  refine ⟨by have := hs.hk; have := e.isLt; omega, ?_, near_of_mem_Dg hs hc hξ⟩
  have h1 : ξ.comp s.G.f' = s.R.dg e := hξ.1
  rw [AlgHom.comp_assoc, hs.G.push, ← AlgHom.comp_assoc, h1, hs.R.pt]

theorem aE_eta (hN : Need b x) {s : WeightChangeData₂ b} {k : ℕ} (hs : s.Pre x k) (i : Fin q) (a : Fin 1) :
    s.G.aE (b.𝒜.η i a) = s.G.g' (b.Z.η i a) := by
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo s.R.ν₀ 0 x.c (by omega) hck.2
  have e1 := fo.sη i a
  have e2 := hs.G.sE (MvPowerSeries.X i)
  exact (congrArg s.G.aE e1.2).symm.trans (e2.trans (congrArg s.G.g' e1.1))

theorem eta_lt (hN : Need b x) {ξ : OPt b.Z.R} (h : (PlainSetting b x).Near x.p₀ x.cm ξ) (i : Fin q) (a : Fin 1) :
    ‖((ξ (b.Z.η i a) : OE E) : Ql l)‖ < 1 := by
  have hb := hN.A.base
  obtain ⟨hϖ, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, hG⟩ := hb
  have h0 : b.xΛ (b.Z.η i a) = 0 := hG.xα.2.1 i a
  have h1 := h (b.Z.η i a) 0 (by
    show Ideal.Quotient.mk _ 0 = x.j (b.xΛ (b.Z.η i a))
    rw [h0, map_zero, map_zero])
  rw [map_zero, sub_zero] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
  have hc' : ξ (b.Z.η i a) = x.ϖ ^ x.cm * c := hc
  have hcm : x.cm ≠ 0 := by
    have hck := hN.A.ck.1
    have h2 : (x.Kn + 2) * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
    unfold Cx.cm; omega
  rw [hc']
  have h3 : ((x.ϖ ^ x.cm * c : OE E) : Ql l) = (x.ϖ : Ql l) ^ x.cm * (c : Ql l) := by push_cast; ring
  have h4 : ‖(c : Ql l)‖ ≤ 1 := c.2.2
  rw [h3, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) h4).trans_lt (pow_lt_one₀ (norm_nonneg _) hϖ.1 hcm)

theorem galoisPoint_of_nearbyHeckePoint (hN : Need b x) (s : WeightChangeData₂ b) (k : ℕ) (hs : s.Pre x k) (hF : ConeFunctorHypotheses (s.W x k))
    (e : Fin 2) (c' : ℕ) (ξ : OPt s.G.𝓔) (hc : x.cs k - x.bb ≤ c') (hξ' : ξ ∈ (s.W x k).DiagonalGaloisPoints e c') :
    ∃ ε₂ > (0 : ℝ), ∀ a ∈ s.C.Lf.Cls, ∀ (z : Tr b →+* Ql l) (y : Pt D.R₀),
      s.C.𝒦.Sup (RingHom.ker z) (s.C.Lf.Vc a) → Lin b z →
      NrP s ξ z ε₂ →
      GalPtY { D with J := b.JA (b.Aμ (s.R.μc x a)) } b.U (fun _ => 1) Q b.GaloisSubsetSequence x.ε₀
        (fun i c => z (b.𝒜.𝔇.alg l (b.𝒜.η i c))) (fun γ => z (b.𝒜.X γ)) (fun γ i => z (b.𝒜.Th γ i)) y →
      StepRefinementRelation b (s.R.μc x a) y (fun t => z (b.𝒜.𝔇.utT l t)) := by
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo s.R.ν₀ 0 x.c (by omega) hck.2
  have hov := over_comp_of_mem hs hc hξ'
  have hξ : ξ.comp s.G.f' = s.R.dg e := hξ'.1
  have hg0 := hN.G.galoisCondition (k + e) (ξ.comp s.G.g') hov
  obtain ⟨εg, hεg, hgin⟩ := hg0
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 ∧ ε < εg ∧ ∀ j, ε < ‖s.R.uE e (s.R.tY j)‖ := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.eventually_all.2 fun j => ?_))
    · exact (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
    · exact (eventually_lt_nhds hεg).filter_mono nhdsWithin_le_nhds
    · exact (eventually_lt_nhds (norm_pos_iff.2 (hs.R.ne e _))).filter_mono nhdsWithin_le_nhds
  have hex := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨ε, ⟨hε1, hεle, hεU⟩, hε⟩ := hex
  refine ⟨ε, hε, fun a ha z y hS hz hp hGal => ?_⟩
  have k1 := (anchored_killing_holds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l Fact.out _ _ s.C.𝒦 (Or.inl hs.C.isAnchoredToCones₂)).1
  have hnull : ∀ f : ∀ n, b.𝒜.𝔇.H n, (∀ᶠ n in (b.U : Filter ℕ), f n = 0) → z (algebraMap _ (Tr b) f) = 0 :=
    fun f hf => RingHom.mem_ker.1 (NormFunctor.LengthAnnihilatorSupport.mem_of_sup s.C.𝒦 (RingHom.ker z) _ hS _
      (k1 _ f fun Wo => hf.mono fun n hn j v => (congrArg (· • v) hn).trans (zero_smul _ v)))
  have hutY : ∀ j, z (b.𝒜.𝔇.utT l (s.R.tY j)) ≠ 0 := by
    intro j h0
    have h1 := near_U hξ hp (s.R.tY j)
    exact ne_of_near (h1.trans_lt (hεU j)) h0
  have hut : ∀ t, z (b.𝒜.𝔇.utT l t) ≠ 0 := by
    intro t
    have ht := hF.tgen t
    obtain ⟨n, -, hn⟩ := ht
    have h0 : z (b.𝒜.𝔇.utT l t - ∏ j, b.𝒜.𝔇.utT l (s.R.tY j) ^ n j) = 0 :=
      RingHom.mem_ker.1 (NormFunctor.LengthAnnihilatorSupport.mem_of_sup s.C.𝒦 (RingHom.ker z) _ hS _ (hn _))
    exact ne_of_mon z _ _ n h0 hutY
  have hηn : ∀ i c, ‖z (b.𝒜.𝔇.alg l (b.𝒜.η i c)) - (((ξ.comp s.G.g') (b.Z.η i c) : OE E) : Ql l)‖ ≤ ε := by
    intro i c
    exact (congrArg (fun w => ‖z (b.𝒜.𝔇.alg l (b.𝒜.η i c)) - ((ξ w : OE E) : Ql l)‖) (aE_eta hN hs i c)).symm.trans_le
      (hp.A (b.𝒜.η i c))
  have hη1 : ∀ i c, ‖z (b.𝒜.𝔇.alg l (b.𝒜.η i c))‖ < 1 := by
    intro i c
    exact lt_one_of_near ((hηn i c).trans_lt hε1) (eta_lt hN hov.2.2 i c)
  have hCY : GaloisPointsArePatchedPoints b.Z b.U (fun _ => 1) Q := fo.galoisPointsArePatched
  have hψ := hCY _ b.GaloisSubsetSequence x.ε₀ _ _ _ y fo.εlt hη1 hGal
  obtain ⟨ψ, -, hψη, hψf, hψnear, hψtr⟩ := hψ
  have hGin := hgin ψ z hz hnull (fun γ hγ i hi => by
      have h1 : ψ (cfZ b γ i) = z (b.𝒜.Th γ i) := (hψtr γ hγ fun n => fo.den n (hγ n)).2 i
      have h2 := hp.T γ hγ i hi
      exact ⟨h1.symm, near_congr h1 (h2.trans hεle.le)⟩)
    (fun i c => ⟨(hψη i c).symm, near_congr (hψη i c) ((hηn i c).trans hεle.le)⟩) hψnear hut
  subst hψf
  choose cj hcj using b.Gl.pair
  obtain ⟨-, -, -, hyV, -⟩ := hGal
  exact (hN.G.plain_limit (s.R.μc x a) z _ cj hz (sup_plain hN.A hs hF ha z hS) hcj hGin (hN.G.dR _ _ hyV)).2
end ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports
def reAut {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
    {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]
    {Wt : Type} {V : Wt → ProfiniteCoefficientModule A Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
    {x₀ : (ℕ → G) → Ql l} (𝒜 : AutDat E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀)
    (Ref' : Wt → Pt D.R₀ → (Tp → Ql l) → Prop) (t : Tp) (u : A) (𝒦 : DeltaFunctor (𝒜.𝔇.Tr l) (ProfiniteCoefficientModule A Δ))
    (h : ∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝒜.𝔇.Tr l]
      LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝒜.𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝒜.𝔇 t u M j))) :
    AutDat E m q k D U ex Q Dn A Δ Tp Wt V J Ref' x₀ :=
  { 𝒜 with t := t, u := u, 𝒦 := 𝒦, g := 1, anchor := h }

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

section
variable (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)
theorem thn_rank_eq_one_and_eq_zero (hH : AutomorphicDatumConditions b x) (n : ℕ) (g : G) (hg : g ∈ b.GaloisSubsetSequence n) :
    b.levelwiseMap n g Rank.r = 1 ∧ ∀ e > Rank.r, b.levelwiseMap n g e = 0 := by
  have h := hH.hkD n g hg
  rcases h with ⟨i, rfl⟩ | ⟨a, -, ⟨a', -, -, h1, h0⟩⟩
  · exact (hH.hkQ n i).2
  · exact ⟨h1, h0⟩

theorem th_one (hH : AutomorphicDatumConditions b x) (γ : ℕ → G) (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) : b.𝒜.Th γ Rank.r = 1 := by
  have h1 : (fun n => b.W.φ n (MvPolynomial.C (b.levelwiseMap n (γ n) Rank.r))) = (1 : ∀ n, b.𝒜.𝔇.H n) :=
    funext fun n => (congrArg ((b.W.φ n).toRingHom.comp MvPolynomial.C) (thn_rank_eq_one_and_eq_zero b x hH n _ (hγ n)).1).trans
      ((b.W.φ n).toRingHom.comp MvPolynomial.C).map_one
  exact (hH.th γ _).trans ((congrArg (algebraMap (∀ n, b.𝒜.𝔇.H n) (Tr b)) h1).trans
    (algebraMap (∀ n, b.𝒜.𝔇.H n) (Tr b)).map_one)

theorem th_zero (hH : AutomorphicDatumConditions b x) (γ : ℕ → G) (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) (e : ℕ) (he : Rank.r < e) : b.𝒜.Th γ e = 0 := by
  have h1 : (fun n => b.W.φ n (MvPolynomial.C (b.levelwiseMap n (γ n) e))) = (0 : ∀ n, b.𝒜.𝔇.H n) :=
    funext fun n => (congrArg ((b.W.φ n).toRingHom.comp MvPolynomial.C) ((thn_rank_eq_one_and_eq_zero b x hH n _ (hγ n)).2 e he)).trans
      ((b.W.φ n).toRingHom.comp MvPolynomial.C).map_zero
  exact (hH.th γ _).trans ((congrArg (algebraMap (∀ n, b.𝒜.𝔇.H n) (Tr b)) h1).trans
    (algebraMap (∀ n, b.𝒜.𝔇.H n) (Tr b)).map_zero)

theorem th_top (hH : AutomorphicDatumConditions b x) (γ : ℕ → G) (e : ℕ) (he : Rank.r ≤ e) (hγ : ∀ n, γ n ∈ b.GaloisSubsetSequence n) (z : Tr b →+* Ql l) :
    z (b.𝒜.Th γ e) = b.𝒜.th₀ γ e := by
  have h0 := hH.top γ e hγ he
  by_cases h : e = Rank.r
  · subst h
    exact ((congrArg z (th_one b x hH γ hγ)).trans z.map_one).trans (h0.trans (if_pos rfl)).symm
  · exact ((congrArg z (th_zero b x hH γ hγ e (by omega))).trans z.map_zero).trans (h0.trans (if_neg h)).symm
end

theorem norm_sub_le_radius {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} (hN : Need b x) {s : WeightChangeData₂ b} {k : ℕ} (hs : s.Pre x k)
    (e : Fin 2) (c' : ℕ) (ξ : OPt s.G.𝓔) (hc : x.cs k - x.bb ≤ c') (hξ : ξ ∈ (s.W x k).DiagonalGaloisPoints e c') :
    (∀ i a, ‖((ξ (s.G.aE (b.𝒜.η i a)) : OE E) : Ql l)‖ ≤ b.𝒜.rad x.ε₀) ∧
    ∀ (γ : {γ : ℕ → G // ∀ n, γ n ∈ b.GaloisSubsetSequence n}) (i : Fin Rank.r) (w : s.G.𝓔.R), w = s.G.g' (cfZ b γ.1 i) →
      ‖((ξ w : OE E) : Ql l) - b.𝒜.th₀ γ.1 i‖ ≤ b.𝒜.rad x.ε₀ := by
  have hb := hN.G.ball _ (near_of_mem_Dg hs hc hξ)
  refine ⟨fun i a => ?_, fun γ i w hw => ?_⟩
  · exact (congrArg (fun w => ‖((ξ w : OE E) : Ql l)‖) (aE_eta hN hs i a)).trans_le (hb.2.2.1 i a)
  · subst hw
    exact hb.2.2.2 γ.1 γ.2 i i.isLt

set_option maxHeartbeats 1000000 in
theorem galois_of_functional_step (hG : _root_.ChangeOfWeight.T.GalDOf) (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hN : Need b x)
    (hGN : GenNearAt b) (s : WeightChangeData₂ b) (k : ℕ) (hs : s.Pre x k) (hF : ConeFunctorHypotheses (s.W x k)) : GaloisPointHypothesis (s.W x k) x.ε₀ := by
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo s.R.ν₀ 0 x.c (by omega) hck.2
  have hA := (anchored_killing_holds b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l Fact.out b.𝒜.t b.𝒜.u b.𝒜.𝒦₀
    (Or.inr b.𝒜.anchor₀)).2.1
  have hG' := @hG l _ E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (s.W x k)
    (reAut b.𝒜 (StepRefinementRelation b) b.LocalRingAtRank.t0c (slopeElement b s.R.uc) s.C.𝒦 hs.C.isAnchoredToCones₂) x.ε₀ rfl fo.εpos fo.εlt coneSupHolds latIsoHolds
  have h1 := hG' hs.C.ses (koszul_smul_eq_zero_of_annihilates hs) hN.H.datumShortExactIff hA hs.C.latC (fun γ e he hγ z _ => th_top b x hN.H γ e he hγ z)
  have h2 := h1 (fun e c' ξ hc hξ => ⟨(norm_sub_le_radius hN hs e c' ξ hc hξ).1,
    fun γ i => (norm_sub_le_radius hN hs e c' ξ hc hξ).2 γ i _ (beta_X_inl s k γ i)⟩)
  have h3 := h2 (fun e c' ξ hc hξ => (hN.G.gne (k + e) (AlgHom.comp ξ s.G.g') (over_comp_of_mem hs hc hξ)).imp fun ε h =>
    ⟨h.1, fun z hz hM hp μ => h.2 z hz hM (nearbyHeckePoint_of_norm_sub_le (x := x) (k := k) hp).T μ⟩)
  have h4 := h3 (fun e c' ξ hc hξ => (eval_ne_zero_of_nearbyHeckePoint hN hGN s k hs hF e ξ hξ.1).imp fun ε h =>
      ⟨h.1, fun a ha z hS hz hp => h.2 a ha z hS hz (nearbyHeckePoint_of_norm_sub_le (x := x) (k := k) hp)⟩)
  exact h4 (fun e c' ξ hc hξ => (galoisPoint_of_nearbyHeckePoint hN s k hs hF e c' ξ hc hξ).imp fun ε h =>
      ⟨h.1, fun a ha z y hS hz hp hy => h.2 a ha z y hS hz (nearbyHeckePoint_of_norm_sub_le (x := x) (k := k) hp) hy⟩)
end ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports
end
end
section

namespace ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports
theorem galY_of (hG : _root_.ChangeOfWeight.T.GalDOf) : ChangeOfWeight.WeightChangeSteps.T.GaloisPointHypothesisHolds := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN hGN s k hs hF
  exact galois_of_functional_step hG b x hN hGN s k hs hF
theorem galY_holds : ChangeOfWeight.WeightChangeSteps.T.GaloisPointHypothesisHolds := galY_of NormFunctor.GaloisDatumConstruction.galDOf
end ChangeOfWeight.WeightChangeSteps.StandardModuleFiniteSupports

end
