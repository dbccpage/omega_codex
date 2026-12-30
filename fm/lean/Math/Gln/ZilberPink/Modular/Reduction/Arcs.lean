import Mathlib
import Gln.ZilberPink.Modular.Reduction.Statement
import Gln.ZilberPink.Modular.Reduction.FieldEmbeddings
import Gln.ZilberPink.ModularCurves.GeneralField.DescentMain
import Gln.ZilberPink.ModularCurves.GeneralField.Algebraicity
import Gln.ZilberPink.ModularCurves.GeneralField.LargeOrbitsConditional
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas
import Gln.ZilberPink.ModularCurves.LocalBranches.Germs
import Gln.ZilberPink.ModularCurves.LocalBranches.ImplicitFunction
import Gln.ZilberPink.ModularCurves.LocalBranches.LocalInverse
import Gln.ZilberPink.ModularCurves.LocalBranches.PointNeighbourhood
import Gln.ZilberPink.ModularCurves.LocalBranches.Dichotomy
import Gln.ZilberPink.ModularCurves.JInvariant.Surjectivity
import Gln.ZilberPink.ModularCurves.Analysis.TaylorEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves (ModRel IsCMValue ComplexZeroSet Qb)

noncomputable section

def relPoly {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial Qb)) : MvPolynomial (Fin n) Qb :=
  MvPolynomial.rename (Sum.elim Fin.elim0 ![i, k]) (ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.toMv (r := 0) Ψ)

theorem aeval_relPoly {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial Qb)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (relPoly i k Ψ) =
      Polynomial.evalEval (v i) (v k) (ZilberPinkModularCurves.C.mapBivariatePolynomial Qb Ψ) := by
  unfold relPoly
  rw [MvPolynomial.aeval_rename, ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.aeval_toMv]
  rfl

theorem modRel_spread {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ)
    (hgen : ∀ F : MvPolynomial (Fin n) Qb, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap Qb ℂ) F ∈ q)
    (N : ℕ) (i k : Fin n) (hN : ModRel N (x i) (x k)) (y : Fin n → ℂ) (hy : y ∈ ComplexZeroSet q) :
    ModRel N (y i) (y k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN (ZilberPinkModularCurves.not_modRel_zero _ _)
    · exact h
  obtain ⟨m, Ψ, hΨ⟩ := ZilberPinkModularCurves.C.C3_holds N hN1
  rw [hΨ] at hN ⊢
  intro j
  have h1 := hgen (relPoly i k (Ψ j)) (by rw [aeval_relPoly]; exact hN j)
  have h2 := hy _ h1
  rw [MvPolynomial.aeval_map_algebraMap, aeval_relPoly] at h2
  exact h2

theorem T5b_holds : ZilberPinkModular.Z.T5b := by
  intro n q _ x hx hgen
  have part1 : ∀ (N : ℕ) (i k : Fin n), ModRel N (x i) (x k) → ∀ y ∈ ComplexZeroSet q, ModRel N (y i) (y k) :=
    fun N i k hN y hy => modRel_spread q x hgen N i k hN y hy
  refine ⟨part1, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, hcv⟩ | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨c, hc, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hcv x hx⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hN x hx⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, hcv⟩ | ⟨a, ha, N, hN⟩
    · left
      refine ⟨c, hc, fun y hy => ?_⟩
      have hxc : x i = c := hcv x (Set.mem_singleton x)
      obtain ⟨N, hN2, hNc⟩ := (ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds c).1 hc
      have hcQ : c ∈ algebraicClosure ℚ ℂ := ZilberPinkModularCurves.C.modularRelSelfAlgebraic_holds N hN2 c hNc
      have h1 := hgen (MvPolynomial.X i - MvPolynomial.C (⟨c, hcQ⟩ : Qb)) (by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxc]
        exact sub_eq_zero.2 rfl)
      have h2 := hy _ h1
      rw [MvPolynomial.aeval_map_algebraMap, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h2
      exact sub_eq_zero.1 h2
    · right
      exact ⟨a, ha, N, fun y hy => part1 N a i (hN x (Set.mem_singleton x)) y hy⟩

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves (ModRel IsCMValue ComplexZeroSet Qb)

noncomputable section

theorem aeval_map_incl {σ : Type} {K0 k1 : IntermediateField ℚ ℂ} (h : K0 ≤ k1) (y : σ → ℂ)
    (P : MvPolynomial σ K0) :
    MvPolynomial.aeval y (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* k1) P) =
      MvPolynomial.aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem map_map_incl {σ : Type} {K0 k1 : IntermediateField ℚ ℂ} (h : K0 ≤ k1)
    (P : MvPolynomial σ K0) :
    MvPolynomial.map (algebraMap k1 ℂ)
        (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* k1) P) =
      MvPolynomial.map (algebraMap K0 ℂ) P := by
  rw [MvPolynomial.map_map]
  rfl

theorem indep_of_le {ι : Type} {K0 k1 : IntermediateField ℚ ℂ} (h : K0 ≤ k1) {y : ι → ℂ}
    (hy : AlgebraicIndependent k1 y) : AlgebraicIndependent K0 y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro P hP
  have h1 := hy _ (by rw [aeval_map_incl h]; exact hP)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h1, map_zero])

theorem aeval_mk {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem c_side {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (SC : Type) (_ : Finite SC) (g : SC → Fin n), Nat.card SC = ZilberPinkModular.transcendenceDimension q ∧
      AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s))) := by
  classical
  let xC : Fin n → MvPolynomial (Fin n) ℂ ⧸ q := fun i => Ideal.Quotient.mk q (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ (MvPolynomial (Fin n) ℂ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xC)) (MvPolynomial (Fin n) ℂ ⧸ q) := by
    constructor
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : Ideal.Quotient.mk q F ∈ Algebra.adjoin ℂ (Set.range xC) := by
      rw [← aeval_mk, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨SC, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite SC := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : ZilberPinkModular.transcendenceDimension q = Nat.card SC := by
    unfold ZilberPinkModular.transcendenceDimension
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : SC → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : SC → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨SC, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

theorem descent {n : ℕ} (k1 : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ))
    {SC : Type} (g : SC → Fin n)
    (hC : AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s)))) :
    AlgebraicIndependent k1 (fun s => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap k1 ℂ))) (MvPolynomial.X (g s))) := by
  rw [algebraicIndependent_iff] at hC ⊢
  intro P hP
  have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap k1 ℂ))) (MvPolynomial.X i))
      (MvPolynomial.rename g P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  rw [aeval_mk, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h4 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk q (MvPolynomial.X i))
      (MvPolynomial.rename g (MvPolynomial.map (algebraMap k1 ℂ) P)) = 0 := by
    rw [← MvPolynomial.map_rename, aeval_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [MvPolynomial.aeval_rename] at h4
  have h6 := hC _ h4
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h6, map_zero])

theorem alg_frac {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (hv : ∀ a : A, a ∈ Algebra.adjoin K (Set.range v)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))))
      (FractionRing A) := by
  have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈
      IntermediateField.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    intro c
    apply IntermediateField.algebra_adjoin_le_adjoin
    have h1 : (IsScalarTower.toAlgHom K A (FractionRing A)) c ∈
        (Algebra.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K A (FractionRing A)) :=
      Subalgebra.mem_map.2 ⟨c, hv c, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    exact h1
  have htop : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (hmem a) (hmem b)
  apply IntermediateField.isAlgebraic_adjoin_iff_top.1
  constructor
  intro z
  have hz : z ∈ IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    rw [htop]; exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))))

theorem embed_indep (h3a : T3a) (h3b : T3b) (k1 : IntermediateField ℚ ℂ) (hk1 : Countable k1)
    {L : Type} [Field L] [Algebra k1 L] {n : ℕ} (xL : Fin n → L)
    [Algebra.IsAlgebraic (Algebra.adjoin k1 (Set.range xL)) L] {SC : Type} (g : SC → Fin n)
    (hu : AlgebraicIndependent k1 (fun s => xL (g s))) :
    ∃ ι : L →ₐ[k1] ℂ, AlgebraicIndependent k1 (fun s => ι (xL (g s))) := by
  classical
  obtain ⟨u, hsu, hut, hub⟩ := exists_isTranscendenceBasis_between (R := k1)
    (Set.range (fun s => xL (g s))) (Set.range xL) (by rintro _ ⟨s, rfl⟩; exact ⟨g s, rfl⟩)
    hu.to_subtype_range
  haveI : Finite u := ((Set.finite_range xL).subset hut).to_subtype
  let e : u ≃ Fin (Nat.card u) := Finite.equivFin u
  let b : Fin (Nat.card u) → L := fun j => (e.symm j : L)
  have hb : AlgebraicIndependent k1 b := hub.1.comp e.symm e.symm.injective
  have hrb : Set.range b = Set.range ((↑) : u → L) := e.symm.surjective.range_comp _
  have halgb : Algebra.IsAlgebraic (IntermediateField.adjoin k1 (Set.range b)) L := by
    rw [hrb]
    exact hub.isAlgebraic_field
  obtain ⟨t, ht⟩ := h3a k1 hk1 (Nat.card u)
  obtain ⟨ι, hι⟩ := h3b k1 L (Nat.card u) b hb halgb t ht
  have hmem : ∀ s, xL (g s) ∈ u := fun s => hsu ⟨s, rfl⟩
  let φ : SC → Fin (Nat.card u) := fun s => e ⟨xL (g s), hmem s⟩
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := e.injective h
    have h2 : xL (g s) = xL (g s') := congrArg Subtype.val h1
    exact hu.injective h2
  have hxφ : ∀ s, ι (xL (g s)) = t (φ s) := by
    intro s
    rw [← hι (φ s)]
    have hb' : b (φ s) = xL (g s) := by
      show ((e.symm (e ⟨xL (g s), hmem s⟩) : u) : L) = xL (g s)
      rw [Equiv.symm_apply_apply]
    rw [hb']
  have h3 : (fun s => ι (xL (g s))) = t ∘ φ := funext hxφ
  refine ⟨ι, ?_⟩
  rw [h3]
  exact ht.comp φ hφ

theorem indep_frac {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (h : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => algebraMap A (FractionRing A) (v i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A (FractionRing A)) (IsFractionRing.injective A _)

theorem aeval_frac {K A B : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B]
    [Algebra K B] {σ : Type} (v : σ → A) (ι : FractionRing A →ₐ[K] B) (F : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ι (algebraMap A (FractionRing A) (v i))) F =
      ι (algebraMap A (FractionRing A) (MvPolynomial.aeval v F)) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval v (ι.comp (IsScalarTower.toAlgHom K A
    (FractionRing A)))) F).symm

theorem k_side (h3a : T3a) (h3b : T3b) {n : ℕ} (k1 : IntermediateField ℚ ℂ)
    (hk1 : Countable k1) (p : Ideal (MvPolynomial (Fin n) k1)) [p.IsPrime]
    {SC : Type} (g : SC → Fin n)
    (hind : AlgebraicIndependent k1 (fun s => Ideal.Quotient.mk p (MvPolynomial.X (g s)))) :
    ∃ x : Fin n → ℂ, (∀ F : MvPolynomial (Fin n) k1, MvPolynomial.aeval x F = 0 → F ∈ p) ∧
      (∀ F ∈ p, MvPolynomial.aeval x F = 0) ∧ AlgebraicIndependent k1 (fun s => x (g s)) := by
  classical
  haveI := alg_frac (K := k1) (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) (by
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_mk, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨F, rfl⟩)
  have hu := indep_frac (K := k1) _ hind
  obtain ⟨ι, hι⟩ := embed_indep h3a h3b k1 hk1
    (fun i => algebraMap (MvPolynomial (Fin n) k1 ⧸ p) (FractionRing (MvPolynomial (Fin n) k1 ⧸ p))
      (Ideal.Quotient.mk p (MvPolynomial.X i))) g hu
  have hax : ∀ F : MvPolynomial (Fin n) k1,
      MvPolynomial.aeval (fun i => ι (algebraMap (MvPolynomial (Fin n) k1 ⧸ p)
        (FractionRing (MvPolynomial (Fin n) k1 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i)))) F =
        ι (algebraMap (MvPolynomial (Fin n) k1 ⧸ p) (FractionRing (MvPolynomial (Fin n) k1 ⧸ p))
          (Ideal.Quotient.mk p F)) := by
    intro F
    rw [aeval_frac, aeval_mk]
  refine ⟨fun i => ι (algebraMap (MvPolynomial (Fin n) k1 ⧸ p)
      (FractionRing (MvPolynomial (Fin n) k1 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i))),
    fun F hF => ?_, fun F hF => ?_, hι⟩
  · rw [hax] at hF
    have h1 := ι.toRingHom.injective (hF.trans (map_zero ι).symm)
    have h2 : Ideal.Quotient.mk p F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) k1 ⧸ p) _ (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  · rw [hax, Ideal.Quotient.eq_zero_iff_mem.2 hF, map_zero, map_zero]

theorem exists_point (h3a : T3a) (h3b : T3b) {n : ℕ} (k1 : IntermediateField ℚ ℂ)
    (hk1 : Countable k1) (q : Ideal (MvPolynomial (Fin n) ℂ)) (hq : q.IsPrime)
    (gs : Finset (MvPolynomial (Fin n) ℂ))
    (hgs : Ideal.span (gs : Set (MvPolynomial (Fin n) ℂ)) = q)
    (hk : ∀ g ∈ gs, g ∈ Set.range (MvPolynomial.map (algebraMap k1 ℂ))) :
    ∃ x ∈ ComplexZeroSet q, (∃ (SC : Type) (_ : Finite SC) (y : SC → Fin n), Nat.card SC = ZilberPinkModular.transcendenceDimension q ∧
        AlgebraicIndependent k1 (fun s => x (y s))) ∧
      ∀ F : MvPolynomial (Fin n) k1, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap k1 ℂ) F ∈ q := by
  have : q.IsPrime := hq
  have : (q.comap (MvPolynomial.map (algebraMap k1 ℂ))).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨SC, hfin, g, hcard, hC⟩ := c_side q
  obtain ⟨x, hrel, hvan, hind⟩ :=
    k_side h3a h3b k1 hk1 (q.comap (MvPolynomial.map (algebraMap k1 ℂ))) g (descent k1 q g hC)
  refine ⟨x, ?_, ⟨SC, hfin, g, hcard, hind⟩, fun F hF => hrel F hF⟩
  intro F hF
  have hle : Ideal.span (gs : Set (MvPolynomial (Fin n) ℂ)) ≤
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro G hG
    obtain ⟨G', rfl⟩ := hk G hG
    have hG' : G' ∈ q.comap (MvPolynomial.map (algebraMap k1 ℂ)) := by
      rw [Ideal.mem_comap, ← hgs]
      exact Ideal.subset_span hG
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact hvan G' hG'
  rw [← hgs] at hF
  exact RingHom.mem_ker.1 (hle hF)

theorem T5a_of (h3a : T3a) (h3b : T3b) : T5a := by
  intro n q hq K0 hK0
  classical
  obtain ⟨gs, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let Cs : Finset ℂ := gs.biUnion (fun g => g.coeffs)
  let Sg : Set ℂ := (K0 : Set ℂ) ∪ (algebraicClosure ℚ ℂ : Set ℂ) ∪ (Cs : Set ℂ)
  let k1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ Sg
  have hSg : Sg.Countable := by
    refine ((Set.countable_coe_iff.1 hK0).union ?_).union Cs.countable_toSet
    exact (Algebraic.countable ℚ ℂ).mono
      (fun z hz => (ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure z hz).isAlgebraic)
  have hk1 : Countable k1 := by
    have e : (k1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ Sg) : Set ℂ) := by
      show ((k1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ Sg)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ Sg) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union hSg)
    have h3 : ((k1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have hK0k : K0 ≤ k1 := fun z hz => IntermediateField.subset_adjoin ℚ Sg (Or.inl (Or.inl hz))
  have hQk : algebraicClosure ℚ ℂ ≤ k1 :=
    fun z hz => IntermediateField.subset_adjoin ℚ Sg (Or.inl (Or.inr hz))
  have hk : ∀ g ∈ gs, g ∈ Set.range (MvPolynomial.map (algebraMap k1 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    have hc1 : c ∈ k1 :=
      IntermediateField.subset_adjoin ℚ Sg (Or.inr (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
    exact ⟨⟨c, hc1⟩, rfl⟩
  obtain ⟨x, hx, ⟨SC, _, y, hcard, hind⟩, hrel⟩ := exists_point h3a h3b k1 hk1 q hq gs hgs hk
  refine ⟨x, hx, ?_, ?_⟩
  · have hind0 : AlgebraicIndependent K0 (fun s => x (y s)) := indep_of_le hK0k hind
    unfold ZilberPinkModular.rk
    rw [← hcard]
    calc ((Nat.card SC : ℕ) : ℕ∞) = ENat.card SC := (ENat.card_eq_coe_natCard SC).symm
      _ ≤ (Set.range (fun s => x (y s))).encard := hind0.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk (Set.range x) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun s => x (y s)), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨y s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact hind0.to_subtype_range
  · intro F hF
    have h1 := hrel (MvPolynomial.map (IntermediateField.inclusion hQk : _ →+* k1) F)
      (by rw [aeval_map_incl hQk]; exact hF)
    rwa [map_map_incl] at h1

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves.P

noncomputable section

def constO : ℂ →+* O where
  toFun := O.const
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem ev_constO (c : ℂ) : ev (constO c) = c := rfl

theorem ev_comp_constO : ev.comp constO = RingHom.id ℂ := RingHom.ext fun _ => rfl

theorem isUnit_of_ev {f : O} (hf : ev f ≠ 0) : IsUnit f := by
  have hf0 : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨k, u, hu, rfl⟩ := ZilberPinkModularCurves.P.P0_holds.2.1 f hf0
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, one_mul]; exact hu
  · exfalso
    apply hf
    rw [map_mul, map_pow, ev_coordinateGerm, zero_pow (Nat.pos_iff_ne_zero.1 hk), zero_mul]

theorem ev_eval₂ {k0 σ : Type} [Field k0] [Algebra k0 ℂ] (Y : σ → O) (F : MvPolynomial σ k0) :
    ev (MvPolynomial.eval₂ (constO.comp (algebraMap k0 ℂ)) Y F) =
      MvPolynomial.aeval (fun i => ev (Y i)) F := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

theorem base_map (k0 : Type) [Field k0] [Algebra k0 ℂ] {n : ℕ} (x0 : Fin n → ℂ)
    (I : Finset (Fin n)) (hind : AlgebraicIndependent k0 (fun i : I => x0 i))
    (Y : I → O) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ φ0 : IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n))) →+* O,
      (∀ a, ev (φ0 a) = a) ∧
      (∀ i : I, φ0 ⟨x0 i, IntermediateField.subset_adjoin k0 _ (Set.mem_image_of_mem x0 i.2)⟩ = Y i) ∧
      ∀ c : k0, φ0 (algebraMap k0 _ c) = constO (algebraMap k0 ℂ c) := by
  classical
  have hK : IntermediateField.adjoin k0 (Set.range (fun i : I => x0 i)) =
      IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n))) := by
    congr 1
    ext z
    simp
  let E : FractionRing (MvPolynomial I k0) ≃ₐ[k0] IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n))) :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq hK)
  have hE : ∀ F : MvPolynomial I k0,
      ((E (algebraMap (MvPolynomial I k0) (FractionRing (MvPolynomial I k0)) F) : ℂ)) =
        MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ((hind.aevalEquivField (algebraMap _ _ F) : ℂ)) = _
    exact hind.aevalEquivField_algebraMap_apply_coe F
  let ψ : MvPolynomial I k0 →+* O := MvPolynomial.eval₂Hom (constO.comp (algebraMap k0 ℂ)) Y
  have hψ : ∀ F, ev (ψ F) = MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ev (MvPolynomial.eval₂ _ Y F) = _
    rw [ev_eval₂]
    simp only [hY]
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial I k0), IsUnit (ψ y) := by
    intro y
    apply isUnit_of_ev
    rw [hψ]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y ((algebraicIndependent_iff.1 hind) _ h0)
  let lift : FractionRing (MvPolynomial I k0) →+* O :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I k0)) hunit
  have hlift : ∀ F, lift (algebraMap _ _ F) = ψ F := fun F => IsLocalization.lift_eq hunit F
  have hev : ev.comp lift = (algebraMap (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) ℂ).comp
      (E : FractionRing (MvPolynomial I k0) →+* _) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial I k0))
    ext F
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
  refine ⟨lift.comp (E.symm : _ →+* FractionRing (MvPolynomial I k0)), fun a => ?_, fun i => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun hev (E.symm a)
    simp only [RingHom.comp_apply] at h1
    show ev (lift (E.symm a)) = (a : ℂ)
    rw [h1]
    show algebraMap _ ℂ (E (E.symm a)) = (a : ℂ)
    rw [AlgEquiv.apply_symm_apply]
    rfl
  · have h1 : E.symm ⟨x0 i, IntermediateField.subset_adjoin k0 _ (Set.mem_image_of_mem x0 i.2)⟩ =
        algebraMap (MvPolynomial I k0) (FractionRing (MvPolynomial I k0)) (MvPolynomial.X i) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hE, MvPolynomial.aeval_X]
    rw [RingHom.comp_apply]
    erw [h1]
    rw [hlift]
    exact MvPolynomial.eval₂_X _ _ _
  · rw [RingHom.comp_apply]
    erw [AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply k0 (MvPolynomial I k0) (FractionRing (MvPolynomial I k0)), hlift]
    exact MvPolynomial.eval₂_C _ _ _

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves.P

noncomputable section

theorem ext_field {K1 : Type} [Field K1] [Algebra K1 ℂ] (L : IntermediateField K1 ℂ)
    [FiniteDimensional K1 L] (φ0 : K1 →+* O) (hφ0 : ∀ a, ev (φ0 a) = algebraMap K1 ℂ a) :
    ∃ η : L →+* O, (∀ z : L, ev (η z) = z) ∧ ∀ a : K1, η (algebraMap K1 L a) = φ0 a := by
  haveI : CharZero K1 := ⟨fun a b h => by
    have h' := congrArg (algebraMap K1 ℂ) h
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  haveI : Algebra.IsSeparable K1 L := inferInstance
  let pb := Field.powerBasisOfFiniteOfSeparable K1 L
  let _ : Algebra K1 O := φ0.toAlgebra
  have hint : IsIntegral K1 pb.gen := pb.isIntegral_gen
  have hsep : (minpoly K1 pb.gen).Separable := Algebra.IsSeparable.isSeparable K1 pb.gen
  have hmapev : ((minpoly K1 pb.gen).map φ0).map ev =
      (minpoly K1 pb.gen).map (algebraMap K1 ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext hφ0
  have hroot : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).IsRoot (pb.gen : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : (pb.gen : ℂ) = algebraMap L ℂ pb.gen := rfl
    rw [h1, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hne : (minpoly K1 pb.gen).map (algebraMap K1 ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hmult : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).rootMultiplicity (pb.gen : ℂ) = 1 := by
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap K1 ℂ)) (pb.gen : ℂ)
    have h2 := (Polynomial.rootMultiplicity_pos hne).2 hroot
    omega
  obtain ⟨y, hy0, hyr⟩ := ZilberPinkModularCurves.P.P1_holds ((minpoly K1 pb.gen).map φ0) (pb.gen : ℂ)
    (by rw [hmapev]; exact hmult)
  have hy : Polynomial.aeval y (minpoly K1 pb.gen) = 0 := by
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hyr
    exact hyr
  let η := pb.lift y hy
  let evA : O →ₐ[K1] ℂ := { ev with commutes' := fun a => hφ0 a }
  have hext : evA.comp η = IsScalarTower.toAlgHom K1 L ℂ := by
    apply pb.algHom_ext
    show ev (η pb.gen) = (pb.gen : ℂ)
    rw [pb.lift_gen]
    exact hy0
  refine ⟨η.toRingHom, fun z => ?_, fun a => η.commutes a⟩
  exact DFunLike.congr_fun hext z

theorem alg_ext (k0 : Type) [Field k0] [Algebra k0 ℂ] {n : ℕ} (x0 : Fin n → ℂ) (I : Finset (Fin n))
    (hind : AlgebraicIndependent k0 (fun i : I => x0 i))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) (x0 i))
    (Y : I → O) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ Z : Fin n → O, (∀ i : I, Z i = Y i) ∧ (∀ i, ev (Z i) = x0 i) ∧
      ∀ F : MvPolynomial (Fin n) k0, MvPolynomial.aeval x0 F = 0 →
        MvPolynomial.eval₂ (constO.comp (algebraMap k0 ℂ)) Z F = 0 := by
  classical
  obtain ⟨φ0, hφev, hφY, hφc⟩ := base_map k0 x0 I hind Y hY
  let L : IntermediateField (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) ℂ :=
    IntermediateField.adjoin (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) (Set.range x0)
  haveI : FiniteDimensional (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) L :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      obtain ⟨i, rfl⟩ := hz
      exact (halg i).isIntegral)
  obtain ⟨η, hηev, hηc⟩ := ext_field L φ0 hφev
  have hmem : ∀ i, x0 i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let Z : Fin n → O := fun i => η ⟨x0 i, hmem i⟩
  refine ⟨Z, fun i => ?_, fun i => hηev _, fun F hF => ?_⟩
  · have h1 : (⟨x0 i, hmem i⟩ : L) = algebraMap (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) L
        ⟨x0 i, IntermediateField.subset_adjoin k0 _ (Set.mem_image_of_mem x0 i.2)⟩ := Subtype.ext rfl
    show η ⟨x0 i, hmem i⟩ = Y i
    rw [h1, hηc, hφY]
  · let ρ : MvPolynomial (Fin n) k0 →+* L := MvPolynomial.eval₂Hom
      ((algebraMap (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) L).comp
        (algebraMap k0 (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))))) (fun i => ⟨x0 i, hmem i⟩)
    have hρ : (algebraMap L ℂ).comp ρ = (MvPolynomial.aeval x0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    have hθ : (MvPolynomial.eval₂Hom (constO.comp (algebraMap k0 ℂ)) Z) = η.comp ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        show constO (algebraMap k0 ℂ c) = η (ρ (MvPolynomial.C c))
        rw [show ρ (MvPolynomial.C c) = algebraMap _ L
          (algebraMap k0 (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) c) from
            MvPolynomial.eval₂_C _ _ _, hηc, hφc]
      · intro i
        rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        show Z i = η (ρ (MvPolynomial.X i))
        rw [show ρ (MvPolynomial.X i) = ⟨x0 i, hmem i⟩ from MvPolynomial.eval₂_X _ _ _]
    have h0 : ρ F = 0 := by
      apply Subtype.ext
      have h2 := RingHom.congr_fun hρ F
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      rw [show ((ρ F : L) : ℂ) = algebraMap L ℂ (ρ F) from rfl, h2, hF]
      rfl
    have h3 := RingHom.congr_fun hθ F
    rw [RingHom.comp_apply, h0, map_zero] at h3
    exact h3

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves.P Filter Topology

noncomputable section

theorem modularJComplex_eq_on_upperHalfPlane {z : ℂ} (hz : 0 < z.im) : ZilberPinkModular.modularJComplex z = ZilberPinkModularCurves.modularJComplex₂ z := by
  unfold ZilberPinkModular.modularJComplex ZilberPinkModularCurves.modularJComplex₂
  rw [dif_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem shift_analytic {z0 : ℂ} (hz0 : 0 < z0.im) :
    AnalyticAt ℂ (fun s => ZilberPinkModular.modularJComplex (z0 + s)) 0 := by
  have h := ZilberPinkModularCurves.P.LocalBranches.analyticAt_jInvariant_add (z0 := z0) hz0
  refine h.congr ?_
  have hT : Tendsto (fun s : ℂ => z0 + s) (𝓝 0) (𝓝 z0) := by
    simpa using (continuous_const_add z0).tendsto 0
  filter_upwards [hT.eventually ((ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open).mem_nhds hz0)] with s hs
  exact (modularJComplex_eq_on_upperHalfPlane hs).symm

theorem germ_aeval {k0 σ : Type} [Field k0] [Algebra k0 ℂ] (H : σ → ℂ → ℂ)
    (F : MvPolynomial σ k0) :
    (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : G0) =
      MvPolynomial.eval₂ ((O.subtype.comp constO).comp (algebraMap k0 ℂ))
        (fun k => ((H k : ℂ → ℂ) : G0)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    rw [← hp, ← hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [← hp]
    rfl

theorem analytic_aeval {k0 σ : Type} [Field k0] [Algebra k0 ℂ] (H : σ → ℂ → ℂ) (u : ℂ)
    (hH : ∀ k, AnalyticAt ℂ (H k) u) (F : MvPolynomial σ k0) :
    AnalyticAt ℂ (fun v => MvPolynomial.aeval (fun k => H k v) F) u := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hH i)

theorem germ_ne_zero {z0 : ℂ} (hz0 : 0 < z0.im) (x : ℂ)
    (A : AnalyticAt ℂ (fun s => ZilberPinkModular.modularJComplex (z0 + s) - x) 0) :
    JInvariantLift.mkO (fun s => ZilberPinkModular.modularJComplex (z0 + s) - x) A ≠ 0 := by
  intro h0
  have h1 : (fun s => ZilberPinkModular.modularJComplex (z0 + s) - x) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := by
    have h2 := JInvariantLift.fn_mkO_eventuallyEq _ A
    rw [h0] at h2
    have h3 : fn (0 : O) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := Germ.coe_eq.1 (fn_germ (0 : O))
    exact h2.symm.trans h3
  have h3 : ∀ᶠ w in 𝓝 z0, ZilberPinkModularCurves.modularJComplex₂ w = (fun _ => x) w := by
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      simpa using (continuous_sub_right z0).tendsto z0
    filter_upwards [hT.eventually h1, (ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open).mem_nhds hz0] with w hw hwim
    simp only [Pi.zero_apply, add_sub_cancel] at hw
    rw [← modularJComplex_eq_on_upperHalfPlane hwim]
    exact sub_eq_zero.1 hw
  have hAn : AnalyticOnNhd ℂ ZilberPinkModularCurves.modularJComplex₂ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
    intro z hz
    have h4 := ZilberPinkModularCurves.P.LocalBranches.analyticAt_jInvariant_add hz
    have h5 : AnalyticAt ℂ (fun w => ZilberPinkModularCurves.modularJComplex₂ (z + (w - z))) z :=
      h4.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
    simpa using h5
  have hEq := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_preconnected hz0 h3
  obtain ⟨w, hw, hne⟩ := ZilberPinkModularCurves.P.LocalBranches.exists_jC_ne_const ZilberPinkModularCurves.J.J1_holds x
  exact hne (hEq hw)

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves.P Filter Topology

noncomputable section

theorem inv_data {z0 : ℂ} (hz0 : 0 < z0.im) (x : ℂ) (hx : ZilberPinkModular.modularJComplex z0 = x) (Zk : O)
    (hZ : ev Zk = x) (H : ℂ → ℂ) (hH : fn Zk =ᶠ[𝓝 0] H) :
    ∃ (m : ℕ+) (gψ : ℂ → ℂ), AnalyticAt ℂ gψ 0 ∧ gψ 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, ZilberPinkModular.modularJComplex (z0 + gψ u) = H (u ^ (m : ℕ)) := by
  have hA : AnalyticAt ℂ (fun s => ZilberPinkModular.modularJComplex (z0 + s) - x) 0 :=
    (shift_analytic hz0).sub analyticAt_const
  let h := JInvariantLift.mkO (fun s => ZilberPinkModular.modularJComplex (z0 + s) - x) hA
  let y := Zk - constO x
  have hh0 : h ≠ 0 := germ_ne_zero hz0 x hA
  have hevh : ev h = 0 := by
    show ZilberPinkModular.modularJComplex (z0 + 0) - x = 0
    rw [add_zero, hx, sub_self]
  have hevy : ev y = 0 := by
    show ev (Zk - constO x) = 0
    rw [map_sub, hZ, ev_constO, sub_self]
  obtain ⟨m, ψ, hψ0, hcomp⟩ := ZilberPinkModularCurves.P.germ_local_inverse h y hh0 hevh hevy
  obtain ⟨gψ, hgψ, hfψ, hgψ0⟩ := JInvariantLift.exists_rep ψ
  refine ⟨m, gψ, hgψ, hgψ0.trans hψ0, ?_⟩
  have h1 : fn h =ᶠ[𝓝 0] (fun s => ZilberPinkModular.modularJComplex (z0 + s) - x) := JInvariantLift.fn_mkO_eventuallyEq _ _
  have hT : Tendsto gψ (𝓝 0) (𝓝 0) := by
    have h2 := hgψ.continuousAt.tendsto
    rwa [hgψ0, hψ0] at h2
  have hTf : Tendsto (fn ψ) (𝓝 0) (𝓝 0) := hT.congr' hfψ.symm
  have h2 : ∀ᶠ s in 𝓝 0, fn h (fn ψ s) = ZilberPinkModular.modularJComplex (z0 + fn ψ s) - x := hTf.eventually h1
  have h3 : fn (ram m y) =ᶠ[𝓝 0] fun s => fn y (s ^ (m : ℕ)) := JInvariantLift.fn_ram m y
  have h4 : fn y =ᶠ[𝓝 0] fun u => H u - x := by
    apply Germ.coe_eq.1
    rw [fn_germ]
    show ((Zk : G0) - ((constO x : O) : G0)) = _
    rw [← fn_germ Zk, Germ.coe_eq.2 hH]
    rfl
  have h5 : ∀ᶠ s in 𝓝 0, fn y (s ^ (m : ℕ)) = H (s ^ (m : ℕ)) - x :=
    (tendsto_pow_zero m).eventually h4
  filter_upwards [hcomp, h2, h3, h5, hfψ] with s a b c d e'
  have h6 := b.symm.trans (a.trans (c.trans d))
  rw [e'] at h6
  exact sub_left_injective h6

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves.P Filter Topology

noncomputable section

theorem T2_holds : ZilberPinkModular.Z.T2 := by
  intro k0 _ _ n x0 I _ hind halg
  classical
  choose τ hτ using fun i => ZilberPinkModularCurves.J.J2_holds (x0 i)
  let z0 : Fin n → ℂ := fun i => (τ i : ℂ)
  have hz0 : ∀ i, 0 < (z0 i).im := fun i => (τ i).im_pos
  have hjz0 : ∀ i, ZilberPinkModular.modularJComplex (z0 i) = x0 i := by
    intro i
    show ZilberPinkModular.modularJComplex (τ i : ℂ) = x0 i
    rw [modularJComplex_eq_on_upperHalfPlane (τ i).coe_im_pos, ZilberPinkModularCurves.jC_coe_eq_jF]
    exact hτ i
  let Y : I → O := fun i => JInvariantLift.mkO (fun s => ZilberPinkModular.modularJComplex (z0 i + s)) (shift_analytic (hz0 i))
  have hY : ∀ i : I, ev (Y i) = x0 i := fun i => by
    show ZilberPinkModular.modularJComplex (z0 i + 0) = x0 i
    rw [add_zero, hjz0]
  obtain ⟨Z, hZY, hZev, hZrel⟩ := alg_ext k0 x0 I hind halg Y hY
  choose H hHan hHfn hH0 using fun k => JInvariantLift.exists_rep (Z k)
  have hdata : ∀ k : Fin n, ∃ (m : ℕ+) (gψ : ℂ → ℂ), AnalyticAt ℂ gψ 0 ∧ gψ 0 = 0 ∧
      (k ∈ I → m = 1 ∧ gψ = id) ∧ ∀ᶠ u in 𝓝 0, ZilberPinkModular.modularJComplex (z0 k + gψ u) = H k (u ^ (m : ℕ)) := by
    intro k
    by_cases hk : k ∈ I
    · refine ⟨1, id, analyticAt_id, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      have h1 : fn (Z k) =ᶠ[𝓝 0] fun s => ZilberPinkModular.modularJComplex (z0 k + s) := by
        rw [show Z k = Y ⟨k, hk⟩ from hZY ⟨k, hk⟩]
        exact JInvariantLift.fn_mkO_eventuallyEq _ _
      filter_upwards [h1.symm.trans (hHfn k)] with u hu
      simpa using hu
    · obtain ⟨m, gψ, hg, hg0, hev⟩ :=
        inv_data (hz0 k) (x0 k) (hjz0 k) (Z k) (hZev k) (H k) (hHfn k)
      exact ⟨m, gψ, hg, hg0, fun h => absurd h hk, hev⟩
  choose m gψ hgψ hgψ0 hI hev using hdata
  let e : ℕ := ∏ k, (m k : ℕ)
  have hme : ∀ k, (m k : ℕ) ∣ e := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have he0 : 0 < e := Finset.prod_pos (fun k _ => (m k).pos)
  let qk : Fin n → ℕ := fun k => e / (m k : ℕ)
  have hq : ∀ k, qk k * (m k : ℕ) = e := fun k => Nat.div_mul_cancel (hme k)
  have hq0 : ∀ k, 0 < qk k := fun k => Nat.div_pos (Nat.le_of_dvd he0 (hme k)) (m k).pos
  let Zf : Fin n → ℂ → ℂ := fun k s => z0 k + gψ k (s ^ qk k)
  have hZI : ∀ k ∈ I, ∀ s, Zf k s = z0 k + s ^ e := by
    intro k hk s
    obtain ⟨h1, h2⟩ := hI k hk
    have h3 : qk k = e := by
      have h4 := hq k
      rw [h1, PNat.one_coe, mul_one] at h4
      exact h4
    show z0 k + gψ k (s ^ qk k) = _
    rw [h2, h3]
    rfl
  have hT : ∀ k, Tendsto (fun s : ℂ => s ^ qk k) (𝓝 0) (𝓝 0) := fun k => by
    have h1 := (continuous_pow (qk k)).tendsto (0 : ℂ)
    rwa [zero_pow (hq0 k).ne'] at h1
  have hZan : ∀ k, AnalyticAt ℂ (Zf k) 0 := fun k =>
    analyticAt_const.add ((hgψ k).comp_of_eq (analyticAt_id.pow _) (by simp [(hq0 k).ne']))
  have hZ0 : ∀ k, Zf k 0 = z0 k := fun k => by simp [Zf, zero_pow (hq0 k).ne', hgψ0 k]
  have hjZ : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), ZilberPinkModular.modularJComplex (Zf k s) = H k (s ^ e) := by
    intro k
    filter_upwards [(hT k).eventually (hev k)] with s hs
    rw [← pow_mul, hq k] at hs
    exact hs
  have hIm : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (Zf k s).im := by
    intro k
    have h1 : ∀ᶠ w in 𝓝 (Zf k 0), 0 < w.im :=
      (ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open).mem_nhds (by rw [hZ0]; exact hz0 k)
    exact (hZan k).continuousAt.tendsto.eventually h1
  obtain ⟨r, hr, hrH⟩ : ∃ r > 0, ∀ u ∈ Metric.ball (0 : ℂ) r, ∀ k, AnalyticAt ℂ (H k) u :=
    Metric.eventually_nhds_iff_ball.1
      (Filter.eventually_all.2 (fun k => (hHan k).eventually_analyticAt))
  have hpowball : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r := by
    have hTe : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 0) := by
      have h1 := (continuous_pow e).tendsto (0 : ℂ)
      rwa [zero_pow he0.ne'] at h1
    exact hTe.eventually (Metric.ball_mem_nhds 0 hr)
  have hall : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r ∧
      ∀ k, (ZilberPinkModular.modularJComplex (Zf k s) = H k (s ^ e) ∧ 0 < (Zf k s).im ∧ AnalyticAt ℂ (Zf k) s) :=
    hpowball.and (Filter.eventually_all.2 fun k =>
      (hjZ k).and ((hIm k).and (hZan k).eventually_analyticAt))
  obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff_ball.1 hall
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hball : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ((ρ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hρ ht.1)]
    calc ρ * t < ρ * 1 := mul_lt_mul_of_pos_left ht.2 hρ
      _ = ρ := mul_one ρ
      _ < δ := half_lt_self hδ
  let z : Fin n → OpenUnitInterval → ℂ := fun k t => Zf k ((ρ * (t : ℝ) : ℝ) : ℂ)
  have hQ : ∀ (F : MvPolynomial (Fin n) k0) (t : OpenUnitInterval),
      MvPolynomial.aeval (fun i => ZilberPinkModular.modularJComplex (z i t)) F =
        MvPolynomial.aeval (fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e)) F := by
    intro F t
    have h1 := hδall _ (hball t t.2)
    have h2 : (fun i => ZilberPinkModular.modularJComplex (z i t)) = fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e) :=
      funext fun k => (h1.2 k).1
    rw [h2]
  refine ⟨z, fun k => ?_, fun k t => ((hδall _ (hball t t.2)).2 k).2.1,
    fun F => ⟨fun hF => ?_, fun hF => ?_⟩, fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · refine ⟨fun t : ℝ => Zf k ((ρ * t : ℝ) : ℂ), fun t ht => ?_, fun t => rfl⟩
    have h1 : AnalyticAt ℂ (Zf k) ((ρ * t : ℝ) : ℂ) := ((hδall _ (hball t ht)).2 k).2.2
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((ρ * t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := Zf k) (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ)) h1.restrictScalars h2
  · have hcont : ContinuousAt (fun u => MvPolynomial.aeval (fun k => H k u) F) 0 :=
      (analytic_aeval H 0 (fun k => hHan k) F).continuousAt
    let G : ℝ → ℂ := fun t => MvPolynomial.aeval (fun k => H k (((ρ * t : ℝ) : ℂ) ^ e)) F
    have hin : ContinuousAt (fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) 0 :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow e).continuousAt
    have hin0 : ((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e = 0 := by simp [zero_pow he0.ne']
    have hGc : ContinuousAt G 0 := ContinuousAt.comp_of_eq (g := fun u => MvPolynomial.aeval (fun k => H k u) F)
      (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) hcont hin hin0
    have hG0 : G 0 = 0 := by
      have h1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hGc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ((hQ F ⟨t, ht⟩).symm.trans (hF ⟨t, ht⟩)).symm
      exact tendsto_nhds_unique h1 h2
    have h3 : G 0 = MvPolynomial.aeval x0 F := by
      show MvPolynomial.aeval (fun k => H k (((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e)) F = _
      rw [hin0]
      have h4 : (fun k => H k 0) = x0 := funext fun k => by rw [hH0 k, hZev k]
      rw [h4]
    rw [← h3]
    exact hG0
  · have hgerm : (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : G0) =
        ((0 : ℂ → ℂ) : G0) := by
      rw [germ_aeval]
      have h1 : (fun k => ((H k : ℂ → ℂ) : G0)) = fun k => ((Z k : O) : G0) := by
        funext k
        rw [← fn_germ (Z k)]
        exact (Germ.coe_eq.2 (hHfn k)).symm
      rw [h1]
      have h2 := MvPolynomial.eval₂_comp_left O.subtype (constO.comp (algebraMap k0 ℂ)) Z F
      rw [hZrel F hF, map_zero] at h2
      exact h2.symm
    have hzero : (fun u => MvPolynomial.aeval (fun k => H k u) F) =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
      Germ.coe_eq.1 hgerm
    have han : AnalyticOnNhd ℂ (fun u => MvPolynomial.aeval (fun k => H k u) F)
        (Metric.ball 0 r) := fun u hu => analytic_aeval H u (fun k => hrH u hu k) F
    have hEq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hzero
    intro t
    rw [hQ F t]
    exact hEq (hδall _ (hball t t.2)).1
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩
    show Zf i ((ρ * (1 / 2 : ℝ) : ℝ) : ℂ) ≠ Zf i ((ρ * (1 / 4 : ℝ) : ℝ) : ℂ)
    rw [hZI i hi, hZI i hi]
    intro h
    have h1 := add_left_cancel h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h1
    have h2 : (ρ * (1 / 4 : ℝ)) ^ e < (ρ * (1 / 2 : ℝ)) ^ e :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) he0.ne'
    linarith
  · refine ⟨z0 i - z0 i', fun t => ?_⟩
    show Zf i _ - Zf i' _ = _
    rw [hZI i hi, hZI i' hi']
    ring

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

theorem T5a_holds : ZilberPinkModular.Z.T5a := T5a_of ZilberPinkModular.Z.FieldEmbeddingLifts.T3a_holds ZilberPinkModular.Z.FieldEmbeddingLifts.T3b_holds

end ZilberPinkModular.Z.ArcsAndGenericRelations
