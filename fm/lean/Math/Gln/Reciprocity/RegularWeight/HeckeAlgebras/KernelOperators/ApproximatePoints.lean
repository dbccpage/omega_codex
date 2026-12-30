import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.IntegralRounding
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.IntegralLimitHomomorphism
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SphericalRelations.HeckeSums
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FullSymmetricFunctions
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.RamificationBound
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.PolynomialIdentity
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace ApproximateHomomorphism
section
variable {l : ℕ} [Fact l.Prime] {R : Type} [CommRing R]
def IsApproxRingHomUnitBall (f : R → Ql l) (ε : ℝ) : Prop :=
  (∀ b, ‖f b‖ ≤ 1) ∧ ‖f 1 - 1‖ ≤ ε ∧ ∀ b b', ‖f (b + b') - (f b + f b')‖ ≤ ε ∧ ‖f (b * b') - f b * f b'‖ ≤ ε
theorem add_le {ε : ℝ} {a b : Ql l} (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) : ‖a + b‖ ≤ ε :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
theorem comp {S : Type} [CommRing S] {f : R → Ql l} {ε : ℝ} (hf : IsApproxRingHomUnitBall f ε) (h : S →+* R) : IsApproxRingHomUnitBall (f ∘ h) ε := by
  refine ⟨fun b => hf.1 _, ?_, fun b b' => ?_⟩
  · simpa using hf.2.1
  · simpa [map_add, map_mul] using hf.2.2 (h b) (h b')
theorem nat_le {f : R → Ql l} {ε : ℝ} (hf : IsApproxRingHomUnitBall f ε) (m : ℕ) : ‖f (m : R) - (m : Ql l)‖ ≤ ε := by
  induction m with
  | zero =>
    have h := (hf.2.2 0 0).1
    have e : f (0 + 0) - (f 0 + f 0) = -(f 0) := by rw [add_zero]; ring
    rw [e, norm_neg] at h
    simpa using h
  | succ m ih =>
    have h := (hf.2.2 (m : R) 1).1
    have e : f ((m + 1 : ℕ) : R) - ((m + 1 : ℕ) : Ql l) =
        (f ((m : R) + 1) - (f (m : R) + f 1)) + ((f (m : R) - (m : Ql l)) + (f 1 - 1)) := by
      push_cast; ring
    rw [e]
    exact add_le h (add_le ih hf.2.1)
theorem pow_small {f : R → Ql l} {K : ℕ} (hf : IsApproxRingHomUnitBall f (‖(l : Ql l)‖ ^ K)) (w : R) :
    ‖f ((l : R) ^ K * w)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have h1 := nat_le hf (l ^ K)
  have hc : ‖f ((l : R) ^ K)‖ ≤ ‖(l : Ql l)‖ ^ K := by
    have e : f ((l : R) ^ K) = (f ((l ^ K : ℕ) : R) - ((l ^ K : ℕ) : Ql l)) + ((l : Ql l) ^ K) := by
      push_cast; ring
    rw [e]
    exact add_le h1 (by rw [norm_pow])
  have h2 := (hf.2.2 ((l : R) ^ K) w).2
  have e : f ((l : R) ^ K * w) = (f ((l : R) ^ K * w) - f ((l : R) ^ K) * f w) + f ((l : R) ^ K) * f w := by ring
  rw [e]
  refine add_le h2 ?_
  rw [norm_mul]
  calc ‖f ((l : R) ^ K)‖ * ‖f w‖ ≤ ‖(l : Ql l)‖ ^ K * 1 :=
        mul_le_mul hc (hf.1 w) (norm_nonneg _) (by positivity)
    _ = _ := mul_one _
theorem shift {f : R → Ql l} {K : ℕ} (hf : IsApproxRingHomUnitBall f (‖(l : Ql l)‖ ^ K)) (r w : R) :
    ‖f (r + (l : R) ^ K * w) - f r‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have h := (hf.2.2 r ((l : R) ^ K * w)).1
  have e : f (r + (l : R) ^ K * w) - f r = (f (r + (l : R) ^ K * w) - (f r + f ((l : R) ^ K * w))) + f ((l : R) ^ K * w) := by ring
  rw [e]
  exact add_le h (pow_small hf w)
end
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
theorem norm_le_one (w : OE E) : ‖(w : Ql l)‖ ≤ 1 :=
  AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 w.2).2
theorem natCast_ne (K : ℕ) : ((l : OE E)) ^ K ≠ 0 := by
  refine pow_ne_zero _ fun h => ?_
  have h' := congrArg (fun z : OE E => (z : Ql l)) h
  simp only [Subring.coe_natCast, ZeroMemClass.coe_zero] at h'
  exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast h')
theorem quot_finite [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hϖ : Irreducible ϖ) (hf : Finite (IsLocalRing.ResidueField (OE E))) (K : ℕ) :
    Finite (OE E ⧸ Ideal.span {((l : OE E)) ^ K}) := by
  have hne : Ideal.span {((l : OE E)) ^ K} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact natCast_ne K
  obtain ⟨N, hN⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hϖ
  rw [hN, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
  have : Finite (OE E ⧸ IsLocalRing.maximalIdeal (OE E)) := hf
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) N
end
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : Classicality.UnitaryHeckeFrame l E L q U}
def constantCompTERingHom (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n) (n : ℕ) :
    MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E) →+* MvPolynomial (Classicality.IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n) :=
  MvPolynomial.C.comp ((F.𝒬₂.tW F.I n).comp (MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) (OE E)))) (fun x => MvPolynomial.X (e n x))))
theorem tEh_apply (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n) (n : ℕ) (c : MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) :
    constantCompTERingHom e n c = MvPolynomial.C (FramedDeformation.BoundaryPointStatements₂.tE e n c) := rfl
theorem tE_C_eq_s (Z : Classicality.TwistedFamilyData F) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n) (n : ℕ) (o : OE E) :
    FramedDeformation.BoundaryPointStatements₂.tE e n (MvPolynomial.C o) = Z.Pk₂.𝒟.s n o := by
  have h := Z.Pk₂.hD.hs n o
  rw [Z.Pk₂.hE.s, Z.Pk₂.hC.s] at h
  apply (FixedPoints.subring _ _).subtype_injective
  refine Eq.trans ?_ h.symm
  simp [FramedDeformation.BoundaryPointStatements₂.tE, Classicality.GlobalLevelData.tW, Classicality.GlobalLevelData.o]
  rfl
end
end ApproximateHomomorphism
namespace ApproximateInternalPoints
theorem fromIp_holds : FramedDeformation.ApproximateInternalPoints.FromIp := by
  intro hI _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 hG e he K
  obtain ⟨x, hx1, hx2⟩ := hI l E L q U F Z hF hZ hB 𝒢 hG K
  have hfin := ApproximateHomomorphism.quot_finite hF.coefficientConditions.irr hF.coefficientConditions.fin K
  let rep : OE E ⧸ Ideal.span {((l : OE E)) ^ K} → OE E := fun c => (Ideal.Quotient.mk_surjective c).choose
  have hrep : ∀ c, Ideal.Quotient.mk _ (rep c) = c := fun c => (Ideal.Quotient.mk_surjective c).choose_spec
  have hR : ∀ c, ∀ᶠ n in (U : Filter ℕ),
      ‖x n (ApproximateHomomorphism.constantCompTERingHom e n (MvPolynomial.C (rep c))) - (rep c : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K := by
    intro c
    filter_upwards [hx2 (Z.Pk₂.𝒟.al _ (rep c))] with n hn
    rw [hZ.con] at hn
    rw [ApproximateHomomorphism.tEh_apply, ApproximateHomomorphism.tE_C_eq_s Z]
    exact hn
  refine ⟨fun n => x n ∘ ApproximateHomomorphism.constantCompTERingHom e n, ?_, fun b => ?_⟩
  · filter_upwards [hx1, Filter.eventually_all.2 hR] with n hA hRn
    have hA' : ApproximateHomomorphism.IsApproxRingHomUnitBall (x n ∘ ApproximateHomomorphism.constantCompTERingHom e n) (‖(l : Ql l)‖ ^ K) := ApproximateHomomorphism.comp hA _
    have hC := ApproximateHomomorphism.comp hA' MvPolynomial.C
    refine ⟨fun o => ?_, fun b b' => (hA'.2.2 b b').1, fun b b' => (hA'.2.2 b b').2⟩
    set c := Ideal.Quotient.mk (Ideal.span {((l : OE E)) ^ K}) o
    have hmem : o - rep c ∈ Ideal.span {((l : OE E)) ^ K} := by
      rw [← Ideal.Quotient.eq, hrep]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hmem
    have ho : o = rep c + (l : OE E) ^ K * w := by rw [mul_comm, hw]; ring
    have h1 := ApproximateHomomorphism.shift hC (rep c) w
    have h2 := hRn c
    have h3 : ‖((rep c : OE E) : Ql l) - (o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K := by
      rw [ho]
      push_cast
      rw [sub_add_cancel_left, norm_neg, norm_mul, norm_pow]
      calc ‖(l : Ql l)‖ ^ K * ‖(w : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K * 1 :=
            mul_le_mul_of_nonneg_left (ApproximateHomomorphism.norm_le_one w) (by positivity)
        _ = _ := mul_one _
    have e : (x n ∘ ApproximateHomomorphism.constantCompTERingHom e n) (MvPolynomial.C o) - (o : Ql l) =
        ((x n ∘ ApproximateHomomorphism.constantCompTERingHom e n ∘ MvPolynomial.C) (rep c + (l : OE E) ^ K * w) -
          (x n ∘ ApproximateHomomorphism.constantCompTERingHom e n ∘ MvPolynomial.C) (rep c)) +
        ((x n (ApproximateHomomorphism.constantCompTERingHom e n (MvPolynomial.C (rep c))) - (rep c : Ql l)) + (((rep c : OE E) : Ql l) - (o : Ql l))) := by
      rw [← ho]; simp only [Function.comp]; ring
    rw [e]
    exact ApproximateHomomorphism.add_le h1 (ApproximateHomomorphism.add_le h2 h3)
  · filter_upwards [hx2 (fun n => MvPolynomial.C (FramedDeformation.BoundaryPointStatements₂.tE e n (b n)))] with n hn
    exact hn
end ApproximateInternalPoints
end FramedDeformation
end
end
section

open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open AdelicSymplecticBasics (Pl Fv)
open scoped Classical

noncomputable section
namespace NearbyCycles
namespace EmbeddingsOverPlaceNorm
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (Lc : Classicality.LocalDataAtPrime l (OE E) E)

theorem card_over_le (v : Lc.V) : Fintype.card {e // Lc.pl e = v} ≤ Lc.d v := by
  obtain ⟨μ, -⟩ := NonPolarizableAndCovers.LocalEmbeddingIndexing.all_match Lc v
  have : Module.Finite ℚ_[l] (Lc.K v) := Module.Finite.of_basis (Lc.bs v)
  rw [Fintype.card_eq_nat_card, Nat.card_congr μ]
  refine (card_algHom_le_finrank ℚ_[l] (Lc.K v) (Ql l)).trans ?_
  rw [Module.finrank_eq_card_basis (Lc.bs v), Fintype.card_fin]

theorem exists_over (v : Lc.V) : ∃ e, Lc.pl e = v := by
  by_contra h
  simp only [not_exists] at h
  have : Module.Finite ℚ_[l] (Lc.K v) := Module.Finite.of_basis (Lc.bs v)
  have : Module.Free ℚ_[l] (Lc.K v) := Module.Free.of_basis (Lc.bs v)
  have h0 := Lc.nrm v 0
  rw [Finset.filter_false_of_mem (fun e _ => h e), Finset.prod_empty] at h0
  simp at h0

theorem sum_d_le [IwahoriModel.Rank] {L : Fld} [NumberField L] [NumberField.IsCMField L] {pv : Lc.V → Pl L}
    {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (h : Classicality.IsLoc Lc pv κ) : ∑ v, Lc.d v ≤ Module.finrank ℚ L := by
  obtain ⟨b, -, hbL, hbK⟩ := h.bas
  have : ∀ v, Module.Finite ℚ_[l] (Lc.K v) := fun v => Module.Finite.of_basis (Lc.bs v)
  have : ∀ v, Module.Free ℚ_[l] (Lc.K v) := fun v => Module.Free.of_basis (Lc.bs v)
  have h1 : ∑ v, Lc.d v ≤ Fintype.card (AutomorphicRepresentationsGL.CP L) := by
    let f : Fin (Fintype.card (AutomorphicRepresentationsGL.CP L)) → ∀ v, Lc.K v := fun i v => (κ v).symm (algebraMap L _ (b i))
    have hsp : Submodule.span ℚ_[l] (Set.range f) = ⊤ := by
      refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨c, hc, -⟩ := hbK y
      rw [hc]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have := finrank_range_le_card (R := ℚ_[l]) f
    rw [Set.finrank, hsp, finrank_top, Module.finrank_pi_fintype] at this
    simpa [Module.finrank_eq_card_basis (Lc.bs _)] using this
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hs : star (∑ i, g i • b i) = ∑ i, g i • b i := by rw [hg, star_zero]
    obtain ⟨c, -, hu⟩ := hbL _ hs
    have e1 := hu g rfl
    have e2 := hu 0 (by rw [hg]; simp)
    rw [e1, ← e2]
    rfl
  have h2 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2
  omega

theorem tau_eq_of_agree [IwahoriModel.Rank] {L : Fld} [NumberField L] [NumberField.IsCMField L] {pv : Lc.V → Pl L}
    {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} (h : Classicality.IsLoc Lc pv κ) {e e' : Lc.Emb} (hp : Lc.pl e = Lc.pl e')
    (hx : ∀ x : L, NonPolarizableAndCovers.LocalEmbeddingIndexing.embeddingToAlgClosure Lc e ((κ _).symm (algebraMap L _ x)) =
      NonPolarizableAndCovers.LocalEmbeddingIndexing.embeddingToAlgClosure Lc e' ((κ _).symm (algebraMap L _ x))) : e = e' := by
  obtain ⟨b, -, -, hb⟩ := h.bas
  refine NonPolarizableAndCovers.LocalEmbeddingIndexing.emb_eq Lc hp fun y => ?_
  obtain ⟨c, rfl, -⟩ := hb y
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, hx]

theorem norm_prod (v : Lc.V) (x : ∀ u, Lc.K u) :
    algebraMap ℚ_[l] (Ql l) (Algebra.norm ℚ_[l] (x v)) =
      ∏ e ∈ Finset.univ.filter (Lc.pl · = v), NonPolarizableAndCovers.LocalEmbeddingIndexing.embeddingToAlgClosure Lc e (x (Lc.pl e)) := by
  have h2 := congrArg (IntermediateField.val E) (Lc.nrm v x)
  rw [AlgHom.commutes, map_prod] at h2
  exact h2

end EmbeddingsOverPlaceNorm
end NearbyCycles
end
end
section

open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open AdelicSymplecticBasics (Pl Fv)
open NumberField
open scoped Classical

noncomputable section
namespace NearbyCycles

theorem localNormInfiniteOrder_holds : Classicality.UnitLevelNormDefs.LocalNormInfiniteOrder := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢
  obtain ⟨-, -, hM⟩ := h𝒢.loc
  let σ : PadicHodge.Γ l → (L →+* ℂ) := fun δ =>
    (𝒢.ι : Ql l →+* ℂ).comp (((δ : Ql l →+* Ql l)).comp (𝒢.j.comp (algebraMap L CharactersWithLocalConditions.Qb)))
  have hσ : ∀ δ (x : L), σ δ x = 𝒢.ι (δ (𝒢.j x)) := fun _ _ => rfl
  have hval : ∀ δ (x : L), NonPolarizableAndCovers.LocalEmbeddingIndexing.embeddingToAlgClosure F.Lc (𝒢.em δ) ((F.κ _).symm (algebraMap L _ x)) = δ (𝒢.j x) :=
    hM.val
  have hinj : Set.InjOn σ 𝒢.T := by
    intro δ hδ δ' hδ' h
    apply hM.bij.injOn hδ hδ'
    refine EmbeddingsOverPlaceNorm.tau_eq_of_agree F.Lc hF.loc ((hM.pl δ).trans (hM.pl δ').symm) fun x => ?_
    rw [hval, hval]
    have := congrArg (fun f : L →+* ℂ => f x) h
    exact 𝒢.ι.injective this
  have hXc : (𝒢.T.image σ).card ≤ F.Lc.d F.v₀ := by
    calc (𝒢.T.image σ).card ≤ 𝒢.T.card := Finset.card_image_le
      _ ≤ (Finset.univ.filter (F.Lc.pl · = F.v₀)).card :=
          Finset.card_le_card_of_injOn 𝒢.em (fun δ _ => by simp [hM.pl δ]) hM.bij.injOn
      _ = Fintype.card {e // F.Lc.pl e = F.v₀} := (Fintype.card_subtype _).symm
      _ ≤ _ := EmbeddingsOverPlaceNorm.card_over_le F.Lc F.v₀
  refine ⟨𝒢.T.image σ, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := EmbeddingsOverPlaceNorm.exists_over F.Lc F.v₀
    obtain ⟨δ, hδ, -⟩ := hM.bij.surjOn (show e ∈ {e | F.Lc.pl e = F.v₀} from he)
    exact ⟨σ δ, Finset.mem_image_of_mem σ hδ⟩
  · by_contra hc
    simp only [not_exists, not_and_or, not_not] at hc
    have hsub : (Finset.univ : Finset (L →+* ℂ)) ⊆
        𝒢.T.image σ ∪ (𝒢.T.image σ).image ComplexEmbedding.conjugate := by
      intro τ _
      rcases hc τ with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, star_star τ⟩)
    have c1 := Finset.card_le_card hsub
    rw [Finset.card_univ, NumberField.Embeddings.card] at c1
    have c2 := Finset.card_union_le (𝒢.T.image σ) ((𝒢.T.image σ).image ComplexEmbedding.conjugate)
    have c3 := Finset.card_image_le (s := 𝒢.T.image σ) (f := ComplexEmbedding.conjugate)
    have c4 := EmbeddingsOverPlaceNorm.sum_d_le F.Lc hF.loc
    have c5 := hF.many F.v₀
    have c6 := hF.deg F.v₀
    have c7 : 4 * F.Lc.d F.v₀ ≤ (IwahoriModel.Rank.r ^ 2 + 4) * F.Lc.d F.v₀ := Nat.mul_le_mul_right _ (by omega)
    omega
  · intro γ hγ k hk hN
    apply hγ k hk
    have hn := EmbeddingsOverPlaceNorm.norm_prod F.Lc F.v₀ (fun u => (F.κ u).symm (algebraMap L (Fv L (F.pv u)) (γ : L)))
    beta_reduce at hn
    have hp : ∏ τ ∈ 𝒢.T.image σ, τ γ = 𝒢.ι (algebraMap ℚ_[l] (Ql l) (Algebra.norm ℚ_[l]
        ((F.κ F.v₀).symm (algebraMap L (Fv L (F.pv F.v₀)) γ)))) := by
      rw [Finset.prod_image fun a ha b hb h => hinj ha hb h, hn, map_prod]
      refine Finset.prod_nbij 𝒢.em (fun δ _ => by simp [hM.pl δ]) hM.bij.injOn ?_ fun δ _ => ?_
      · intro e he
        simp only [Finset.coe_filter, Finset.mem_univ, true_and] at he
        exact hM.bij.surjOn he
      · rw [hσ, ← hval]
    rw [hp, ← map_pow, ← map_pow, hN, map_one, map_one]

end NearbyCycles
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace IntegralGeneralLinearFactor
section
def subringGeneralLinear {K : Type} [Field K] (R : Subring K) (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι K) where
  carrier := {g | (∀ i j, g.val i j ∈ R) ∧ ∀ i j, (g⁻¹).val i j ∈ R}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (ha i k) (hb k j)
    · rw [mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hb' i k) (ha' k j)
  one_mem' := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
    · simp only [inv_one, Units.val_one, Matrix.one_apply]
      split_ifs
      · exact R.one_mem
      · exact R.zero_mem
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨ha', fun i j => ?_⟩
    rw [inv_inv]
    exact ha i j
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
theorem norm_le_one_iff_valued_le_one₂ (x : Fv F v) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem integralGL_le_subringGeneralLinear (ι : Type) [Fintype ι] [DecidableEq ι] :
    SymplecticTransfer.IntegralGLSubgroup v ι ≤ subringGeneralLinear (Valued.v : Valuation (Fv F v) _).integer ι := by
  refine (Subgroup.closure_le _).2 ?_
  rintro g ⟨hg, hg'⟩
  exact ⟨fun i j => (norm_le_one_iff_valued_le_one₂ v _).1 (hg i j), fun i j => (norm_le_one_iff_valued_le_one₂ v _).1 (hg' i j)⟩
end
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  (F : Classicality.UnitaryHeckeFrame l E L q U)
def generalLinearFactorInclusion : Classicality.InteriorCohomologyKernel.LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r) :=
  (MonoidHom.mulSingle (fun v => GL (Fin (2 * Rank.r)) (F.Lc.K v)) F.v₀).comp
    (Matrix.GeneralLinearGroup.map (F.κ F.v₀).symm.toRingHom)
theorem generalLinearFactorInclusion_at (g : Classicality.InteriorCohomologyKernel.LocalGeneralLinearGroup₂ F) :
    generalLinearFactorInclusion F g F.v₀ = Matrix.GeneralLinearGroup.map (F.κ F.v₀).symm.toRingHom g := by
  simp [generalLinearFactorInclusion]
theorem generalLinearFactorInclusion_isIn : Classicality.InteriorCohomologyKernel.IsIn F (generalLinearFactorInclusion F) := by
  intro g
  refine ⟨fun i j => ?_, fun w hw => ?_⟩
  · rw [generalLinearFactorInclusion_at]
    simp
  · simp [generalLinearFactorInclusion, Pi.mulSingle_eq_of_ne hw]
theorem generalLinearFactorInclusion_int [IsDiscreteValuationRing (OE E)] (hF : F.Ok) :
    ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup (F.pv F.v₀) (Fin (2 * Rank.r)), ∀ i j,
      (generalLinearFactorInclusion F u F.v₀).val i j ∈ F.Lc.Ov F.v₀ ∧ (generalLinearFactorInclusion F u F.v₀)⁻¹.val i j ∈ F.Lc.Ov F.v₀ := by
  intro u hu i j
  obtain ⟨h1, h2⟩ := integralGL_le_subringGeneralLinear _ _ hu
  rw [generalLinearFactorInclusion_at, ← map_inv]
  refine ⟨(hF.loc.int _ _).2 ?_, (hF.loc.int _ _).2 ?_⟩
  · simpa using (Valuation.mem_integer_iff _ _).1 (h1 i j)
  · show Valued.v (F.κ F.v₀ ((F.κ F.v₀).symm ((u⁻¹).val i j))) ≤ 1
    rw [RingEquiv.apply_symm_apply]
    exact (Valuation.mem_integer_iff _ _).1 (h2 i j)
end
end IntegralGeneralLinearFactor
end NearbyCycles
namespace Classicality
namespace InteriorCohomologyKernel
namespace PadicWeightAtPlace
theorem inEx_holds : InEx := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  exact ⟨NearbyCycles.IntegralGeneralLinearFactor.generalLinearFactorInclusion F, NearbyCycles.IntegralGeneralLinearFactor.generalLinearFactorInclusion_isIn F, NearbyCycles.IntegralGeneralLinearFactor.generalLinearFactorInclusion_int F hF⟩
end PadicWeightAtPlace
end InteriorCohomologyKernel
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open scoped Classical

noncomputable section
namespace NearbyCycles.IntegerRingEntryBounds
section
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L]

theorem norm_coe_integer_le_one₈ (o : OE E) : ‖(o : Ql l)‖ ≤ 1 :=
  (AutomorphicCohomology.RamificationPadicEstimate.mem_padicIntegers_iff l _).1 (Subring.mem_inf.1 o.2).2

theorem algebraMap_algebraMap_integer_eq_coe (o : OE E) : algebraMap E (Ql l) (algebraMap (OE E) E o) = (o : Ql l) := rfl

theorem ent_le (Lc : Classicality.LocalDataAtPrime l (OE E) E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v))
    (hint : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1) (e : Lc.Emb) (k : ℕ) (y : Fv L (pv (Lc.pl e)))
    (hy : ‖y‖ ≤ ‖(l : Fv L (pv (Lc.pl e)))‖ ^ k) :
    ‖algebraMap E (Ql l) (Lc.τ e ((κ _).symm y))‖ ≤ ‖(l : Ql l)‖ ^ k := by
  have hp0 : (l : Fv L (pv (Lc.pl e))) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  have h1 : ‖y / (l : Fv L (pv (Lc.pl e))) ^ k‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 hp0) k)]; exact hy
  have h2 : Valued.v (y / (l : Fv L (pv (Lc.pl e))) ^ k) ≤ 1 := by
    have := (SymplecticTransfer.mem_int_iff (v := pv (Lc.pl e)) _).2 h1
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 L) (K := L) (v := pv (Lc.pl e))).1 this
  have h3 : (κ _).symm (y / (l : Fv L (pv (Lc.pl e))) ^ k) ∈ Lc.Ov (Lc.pl e) := (hint _ _).2 (by simpa using h2)
  obtain ⟨o, ho⟩ := Lc.τint e _ h3
  have hy' : y = y / (l : Fv L (pv (Lc.pl e))) ^ k * (l : Fv L (pv (Lc.pl e))) ^ k := by field_simp
  rw [hy', map_mul, map_mul, map_mul, ← ho, algebraMap_algebraMap_integer_eq_coe, norm_mul]
  have h4 : (κ (Lc.pl e)).symm ((l : Fv L (pv (Lc.pl e))) ^ k) = algebraMap ℚ_[l] (Lc.K (Lc.pl e)) ((l : ℚ_[l]) ^ k) := by
    simp
  rw [h4, AlgHom.commutes]
  have h5 : algebraMap E (Ql l) (algebraMap ℚ_[l] E ((l : ℚ_[l]) ^ k)) = (l : Ql l) ^ k := by simp
  rw [h5, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_coe_integer_le_one₈ o)

theorem mat_le (Lc : Classicality.LocalDataAtPrime l (OE E) E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v))
    (hint : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1) {N : ℕ} (v : Lc.V) (e : Lc.Emb) (he : Lc.pl e = v)
    (g : ∀ v, GL (Fin N) (Lc.K v)) (y : Matrix (Fin N) (Fin N) (Fv L (pv v)))
    (hg : ∀ i j, κ v ((g v).val i j) = y i j) (k : ℕ) (hy : ∀ i j, ‖(y - 1) i j‖ ≤ ‖(l : Fv L (pv v))‖ ^ k)
    (i j : Fin N) :
    ‖algebraMap E (Ql l) (Lc.τ e ((g (Lc.pl e)).val i j)) - (1 : Matrix (Fin N) (Fin N) (Ql l)) i j‖ ≤
      ‖(l : Ql l)‖ ^ k := by
  subst he
  have h1 : (g (Lc.pl e)).val i j = (κ _).symm (y i j) := by rw [← hg]; simp
  have h2 := ent_le Lc pv κ hint e k _ (hy i j)
  rw [h1]
  by_cases h : i = j
  · subst h
    simpa [Matrix.sub_apply] using h2
  · simpa [Matrix.sub_apply, Matrix.one_apply_ne h] using h2

theorem m_ex (w : Pl L) (k : ℕ) : ∃ m : ℕ, (SymplecticTransfer.qv w)⁻¹ ^ m ≤ ‖(l : Fv L w)‖ ^ k := by
  have hp0 : (l : Fv L w) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 hp0) k)
    (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
  exact ⟨m, hm.le⟩
end

section
variable {l : ℕ} [hl : Fact l.Prime]

theorem norm_prime_pos₇ : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 (by exact_mod_cast hl.out.ne_zero)

theorem norm_prime_lt_one₁₀ : ‖(l : Ql l)‖ < 1 := by
  have h : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [h, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem span_norm (n : ℕ) (x : Ol l) (hx : x ∈ Ideal.span {(l : Ol l) ^ n}) : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ n := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have ha := (AutomorphicCohomology.RamificationPadicEstimate.mem_padicIntegers_iff l _).1 a.2
  push_cast
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) ha

theorem prod_mod {ι : Type} [Fintype ι] (I : Ideal (Ol l)) (y δ : ι → Ol l) (h : ∀ i, y i - δ i ∈ I) :
    ∏ i, y i - ∏ i, δ i ∈ I := by
  rw [← Ideal.Quotient.eq, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => Ideal.Quotient.eq.2 (h i)

theorem prod_one {S : Type} [Fintype S] [DecidableEq S] {dd : S → ℕ} (c c' : ∀ e, Fin (dd e)) :
    ∏ e, (1 : Matrix (Fin (dd e)) (Fin (dd e)) (Ol l)) (c e) (c' e) = (1 : Matrix (∀ e, Fin (dd e)) (∀ e, Fin (dd e)) (Ol l)) c c' := by
  by_cases h : c = c'
  · subst h; simp
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (Matrix.one_apply_ne he)

theorem core {S : Type} [Fintype S] [DecidableEq S] {dd : S → ℕ} {d : ℕ} (ι : Ql l ≃+* ℂ) (P : Matrix (Fin d) (∀ e, Fin (dd e)) ℂ)
    (P' : Matrix (∀ e, Fin (dd e)) (Fin d) ℂ) (h1 : P * P' = 1) (Wg : Matrix (Fin d) (Fin d) (Ql l))
    (X : ∀ e, Matrix (Fin (dd e)) (Fin (dd e)) ℂ)
    (hT : Wg.map ι * P = P * Matrix.of fun a b => ∏ e, X e (a e) (b e)) (n : ℕ)
    (hX : ∀ e a b, ∃ y : Ol l, (y : Ql l) = ι.symm (X e a b) ∧
      y - (1 : Matrix (Fin (dd e)) (Fin (dd e)) (Ol l)) a b ∈ Ideal.span {(l : Ol l) ^ n})
    (M : ℝ) (hM : 0 ≤ M) (hP : ∀ a c, ‖ι.symm (P a c)‖ ≤ M) (hP' : ∀ c b, ‖ι.symm (P' c b)‖ ≤ M) (a b : Fin d) :
    ‖(Wg - 1) a b‖ ≤ M * ‖(l : Ql l)‖ ^ n * M := by
  choose y hy1 hy2 using hX
  set f : ℂ →+* Ql l := ι.symm.toRingHom
  set T : Matrix (∀ e, Fin (dd e)) (∀ e, Fin (dd e)) ℂ := Matrix.of fun a b => ∏ e, X e (a e) (b e)
  have hQ : Wg.map ι = P * T * P' := by
    calc Wg.map ι = Wg.map ι * P * P' := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = P * T * P' := by rw [hT]; rfl
  have hW : Wg = (P.map f * T.map f) * P'.map f := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← hQ, Matrix.map_map]
    ext i j; simp [f]
  have hPP : P.map f * P'.map f = 1 := by rw [← Matrix.map_mul, h1]; exact Matrix.map_one _ (map_zero f) (map_one f)
  have hD : Wg - 1 = P.map f * (T.map f - 1) * P'.map f := by
    rw [hW, ← hPP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  have hn := (pow_pos (norm_prime_pos₇ (l := l)) n).le
  have hTe : ∀ c c', ‖(T.map f - 1) c c'‖ ≤ ‖(l : Ql l)‖ ^ n := by
    intro c c'
    have h3 := prod_mod _ (fun e => y e (c e) (c' e)) (fun e => (1 : Matrix (Fin (dd e)) (Fin (dd e)) (Ol l)) (c e) (c' e))
      fun e => hy2 e (c e) (c' e)
    rw [prod_one] at h3
    have h4 := span_norm n _ h3
    have h5 : (T.map f - 1) c c' = ((∏ e, y e (c e) (c' e) - (1 : Matrix _ _ (Ol l)) c c' : Ol l) : Ql l) := by
      have h6 : ∀ e, f (X e (c e) (c' e)) = (y e (c e) (c' e) : Ql l) := fun e => (hy1 e _ _).symm
      simp only [Matrix.sub_apply, Matrix.map_apply, T, Matrix.of_apply, map_prod, h6]
      push_cast
      by_cases h : c = c'
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    rw [h5]; exact h4
  rw [hD, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => ?_
  rw [norm_mul, Matrix.mul_apply]
  refine mul_le_mul ?_ (hP' c b) (norm_nonneg _) (by positivity)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c' _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hP a c') (hTe c' c) (norm_nonneg _) hM
end

theorem ent_sum {m n : Type} [Fintype m] [Fintype n] (f : m → n → ℝ) (hf : ∀ a b, 0 ≤ f a b) (a : m) (b : n) :
    f a b ≤ ∑ a', ∑ b', f a' b' := by
  have e1 : f a b ≤ ∑ b', f a b' :=
    Finset.single_le_sum (f := fun b' => f a b') (fun _ _ => hf _ _) (Finset.mem_univ b)
  have e2 : ∑ b', f a b' ≤ ∑ a', ∑ b', f a' b' :=
    Finset.single_le_sum (f := fun a' => ∑ b', f a' b') (fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _) (Finset.mem_univ a)
  linarith

theorem fin_arith (M x : ℝ) (s t : ℕ) (hx0 : 0 ≤ x) (hM : 1 ≤ M) (ht : x ^ t < 1 / (M * M)) :
    M * (x ^ s * x ^ t) * M ≤ x ^ s := by
  have hls := pow_nonneg hx0 s
  have hlt : M * M * x ^ t ≤ 1 := by
    have h3 : x ^ t * (M * M) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at ht; exact ht
    linarith
  calc M * (x ^ s * x ^ t) * M = x ^ s * (M * M * x ^ t) := by ring
    _ ≤ x ^ s * 1 := mul_le_mul_of_nonneg_left hlt hls
    _ = x ^ s := mul_one _
end NearbyCycles.IntegerRingEntryBounds
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace Classicality.InteriorCohomologyKernel.PadicWeightAtPlace

theorem weightCongruentOneAtDeepLevel_holds : WeightCongruentOneAtDeepLevel := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 μ d W inV hW hIn s
  obtain ⟨dd, ξ, P, P', hξ, h1, h2, hT⟩ := hW
  have hc := fun e : {e // F.Lc.pl e = F.v₀} => AutomorphicCohomology.polynomialIdentity_holds l 𝒢.ι (2 * Rank.r) (dd e) _ (ξ e) (hξ e)
  choose c hc using hc
  set M : ℝ := 1 + ∑ a, ∑ b, ‖𝒢.ι.symm (P a b)‖ + ∑ a, ∑ b, ‖𝒢.ι.symm (P' a b)‖ with hMdef
  have hS1 : 0 ≤ ∑ a, ∑ b, ‖𝒢.ι.symm (P a b)‖ := by positivity
  have hS2 : 0 ≤ ∑ a, ∑ b, ‖𝒢.ι.symm (P' a b)‖ := by positivity
  have hM1 : 1 ≤ M := by linarith
  have hP : ∀ a b, ‖𝒢.ι.symm (P a b)‖ ≤ M := fun a b => by
    have := NearbyCycles.IntegerRingEntryBounds.ent_sum (fun a b => ‖𝒢.ι.symm (P a b)‖) (fun _ _ => norm_nonneg _) a b
    linarith
  have hP' : ∀ a b, ‖𝒢.ι.symm (P' a b)‖ ≤ M := fun a b => by
    have := NearbyCycles.IntegerRingEntryBounds.ent_sum (fun a b => ‖𝒢.ι.symm (P' a b)‖) (fun _ _ => norm_nonneg _) a b
    linarith
  have hMM : 0 < 1 / (M * M) := by positivity
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hMM (NearbyCycles.IntegerRingEntryBounds.norm_prime_lt_one₁₀ (l := l))
  obtain ⟨m, hm⟩ := NearbyCycles.IntegerRingEntryBounds.m_ex (l := l) (F.pv F.v₀) ((∑ e, c e) + s + t)
  refine ⟨m, fun x hx a b => ?_⟩
  rw [AutomorphicCohomology.PrincipalCongruenceOpen.mem_congruenceSubgroup_iff₃] at hx
  obtain ⟨-, hx⟩ := hx
  set k := (∑ e, c e) + s + t with hk
  have hsum : ∀ e, c e ≤ ∑ e, c e := fun e => Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have hA : ∀ e : {e // F.Lc.pl e = F.v₀}, ∀ i j,
      ‖algebraMap E (Ql l) (F.Lc.τ e.1 ((inV x (F.Lc.pl e.1)).val i j)) -
        (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Ql l)) i j‖ ≤ ‖(l : Ql l)‖ ^ k :=
    fun e i j => NearbyCycles.IntegerRingEntryBounds.mat_le F.Lc F.pv F.κ hF.loc.int F.v₀ e.1 e.2 (inV x) x.val
      (fun i j => ((hIn x).1 i j)) k (fun i j => (hx i j).trans hm) i j
  have hX : ∀ e : {e // F.Lc.pl e = F.v₀}, ∀ a b, ∃ y : Ol l, (y : Ql l) = 𝒢.ι.symm (ξ e (Matrix.GeneralLinearGroup.map
      (((𝒢.ι : Ql l →+* ℂ).comp (algebraMap E (Ql l))).comp (F.Lc.τ e.1 : F.Lc.K (F.Lc.pl e.1) →+* E)) (inV x (F.Lc.pl e.1))) a b) ∧
      y - (1 : Matrix (Fin (dd e)) (Fin (dd e)) (Ol l)) a b ∈ Ideal.span {(l : Ol l) ^ (k - ∑ e, c e)} := by
    intro e a b
    have hce : c e ≤ k := by have := hsum e; omega
    have hAe : ∀ i j, ∃ z : Ol l, (z : Ql l) = (Matrix.GeneralLinearGroup.map ((algebraMap E (Ql l)).comp
        (F.Lc.τ e.1 : F.Lc.K (F.Lc.pl e.1) →+* E)) (inV x (F.Lc.pl e.1))).val i j ∧
        z - (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Ol l)) i j ∈ Ideal.span {(l : Ol l) ^ k} := by
      intro i j
      refine AutomorphicCohomology.RamificationPadicEstimate.exists_integral_congr_of_norm_sub_le l _ _ k ?_
      have h0 : (((1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Ol l)) i j : Ol l) : Ql l) =
          (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Ql l)) i j := by
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.one_apply_ne h]
      rw [h0]
      exact hA e i j
    obtain ⟨y, hy1, hy2⟩ := hc e k hce _ hAe a b
    refine ⟨y, hy1, ?_⟩
    refine Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ ?_) hy2
    have := hsum e; omega
  have hT' : (padicWeightAt W inV x).map 𝒢.ι * P = P * Matrix.of fun a b => ∏ e, (ξ e (Matrix.GeneralLinearGroup.map
      (((𝒢.ι : Ql l →+* ℂ).comp (algebraMap E (Ql l))).comp (F.Lc.τ e.1 : F.Lc.K (F.Lc.pl e.1) →+* E)) (inV x (F.Lc.pl e.1)))) (a e) (b e) :=
    hT (inV x)
  have key := NearbyCycles.IntegerRingEntryBounds.core 𝒢.ι P P' h1 (padicWeightAt W inV x) _ hT' (k - ∑ e, c e) hX M (by linarith) hP hP' a b
  have hks : k - ∑ e, c e = s + t := by omega
  rw [hks, pow_add] at key
  exact key.trans (NearbyCycles.IntegerRingEntryBounds.fin_arith M _ s t (norm_nonneg _) hM1 ht)

end Classicality.InteriorCohomologyKernel.PadicWeightAtPlace
end
end
section

open Matrix NumberField
open scoped Classical

noncomputable section
namespace NearbyCycles.DiagonalInIwahori
open Classicality

theorem diagonal_mem_iwahori {L : Type} [Field L] [NumberField L] {w : AdelicSymplecticBasics.Pl L} {n : ℕ} (t : Fin n → (AdelicSymplecticBasics.Fv L w)ˣ)
    (ht : ∀ i, ‖(t i).val‖ = 1) : SymplecticTransfer.dg t ∈ AutomorphicRepresentationsGL.Iw w n := by
  refine Subgroup.subset_closure ⟨SymplecticTransfer.diagonal_mem_integralGL_iff.2 ht, fun a b hab => ?_⟩
  rw [SymplecticTransfer.diagonalGL_val, diagonal_apply_ne _ (ne_of_lt hab).symm, norm_zero]
  exact one_pos

end NearbyCycles.DiagonalInIwahori

namespace NearbyCycles
open Classicality
theorem torusElementSameCoset_holds : PhiModuleTheory.HeckeIdealizerStatements.TorusElementSameCoset := by
  intro _ l _ E L _ _ q U F hL k
  let μ : Fin (2 * IwahoriModel.Rank.r) → ℤ := fun i => if (i : ℕ) < k.val then 1 else 0
  let t : Fin (2 * IwahoriModel.Rank.r) → (AdelicSymplecticBasics.Fv L (F.pv F.v₀))ˣ := fun i =>
    (SymplecticTransfer.unif (F.pv F.v₀) ^ μ i)⁻¹ * Units.map (F.κ F.v₀).toRingHom.toMonoidHom (F.Lc.ϖ F.v₀ ^ μ i)
  have he : (UnitaryTraceFormula.tk (F.pv F.v₀) (2 * IwahoriModel.Rank.r) k.val)⁻¹ *
      PhiModuleTheory.LocalFactorProjections.prV F (F.Lc.tor (exU F.v₀ (Sum.inr k : IxU IwahoriModel.Rank.r))) = SymplecticTransfer.dg t := by
    apply Units.ext
    have h1 : UnitaryTraceFormula.tk (F.pv F.v₀) (2 * IwahoriModel.Rank.r) k.val = SymplecticTransfer.dg fun i => SymplecticTransfer.unif (F.pv F.v₀) ^ μ i := rfl
    rw [h1, ← SymplecticTransfer.diagonalGL_inv₃, Units.val_mul, SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val]
    have h2 : (PhiModuleTheory.LocalFactorProjections.prV F (F.Lc.tor (exU F.v₀ (Sum.inr k : IxU IwahoriModel.Rank.r)))).val =
        (F.Lc.tor (exU F.v₀ (Sum.inr k : IxU IwahoriModel.Rank.r)) F.v₀).val.map (F.κ F.v₀) := rfl
    rw [h2, PhiModuleTheory.IwahoriTorusMembership.tor_val, Matrix.diagonal_map (map_zero _), diagonal_mul_diagonal]
    congr 1
    funext i
    simp [t, μ, exU]
  rw [he]
  refine NearbyCycles.DiagonalInIwahori.diagonal_mem_iwahori t fun i => ?_
  have hq : (SymplecticTransfer.qv (F.pv F.v₀)) ≠ 0 := (SymplecticTransfer.residueCard_pos₃ _).ne'
  simp only [t, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, Units.val_inv_eq_inv_val, norm_mul, norm_inv, SymplecticTransfer.norm_unif, Units.val_zpow_eq_zpow_val,
    map_zpow₀, norm_zpow, UnitaryCusps.IwahoriCompletionComparison.norm_ϖ hL]
  rw [_root_.inv_zpow', _root_.zpow_neg, inv_inv, mul_inv_cancel₀ (zpow_ne_zero _ hq)]
end NearbyCycles

end
end
section

open NumberField
open scoped Classical

set_option linter.unusedVariables false

noncomputable section
namespace NearbyCycles.GroupAlgebraInclusionCoeff
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements

section
variable {S 𝒢 H : Type} [Field S] [CharZero S] [Group 𝒢] [Group H] {ι' : H →* 𝒢}

theorem coeff_localGroupAlgebraMap_of (hι : Function.Injective ι') (z : MonoidAlgebra ℚ H) (u : H) :
    (PhiModuleTheory.RightInvariantOperatorEquivalence.localGroupAlgebraMap (S := S) ι' z).coeff (ι' u) = (z.coeff u : S) := by
  simp only [PhiModuleTheory.RightInvariantOperatorEquivalence.localGroupAlgebraMap, RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain]
  rw [Finsupp.mapDomain_apply_of_injective hι, MonoidAlgebra.coeff_mapRingHom, eq_ratCast]

theorem coeff_localGroupAlgebraMap_off (hι : Function.Injective ι') (z : MonoidAlgebra ℚ H) (g : 𝒢)
    (hg : ∀ u ∈ z.coeff.support, ι' u ≠ g) : (PhiModuleTheory.RightInvariantOperatorEquivalence.localGroupAlgebraMap (S := S) ι' z).coeff g = 0 := by
  by_cases h : ∃ u, ι' u = g
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_localGroupAlgebraMap_of hι]
    have : z.coeff u = 0 := by
      by_contra h'
      exact hg u (Finsupp.mem_support_iff.2 h') rfl
    simp [this]
  · simp only [PhiModuleTheory.RightInvariantOperatorEquivalence.localGroupAlgebraMap, RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨u, hu⟩ => h ⟨u, hu⟩
end

theorem kernelOperator_one_apply_mk {l : ℕ} [IwahoriModel.Rank] [Fact l.Prime] {E : LocalLiftingRing.Cf l} {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) (i : ℕ) (B : Matrix (Fin D.d) (Fin D.d) (LocalLiftingRing.OE E)) (x : D.V.X) :
    opK D i B 1 (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (fun a => ∑ b, algebraMap (LocalLiftingRing.OE E) (PolarisedDeformation.PS E 2) (B a b) • x b : D.V.X) := by
  show Submodule.Quotient.mk (p := D.V.F i) (matL D B 1 x) = _
  congr 1
  funext a
  refine (matL_apply_eq_sum D B 1 x a).trans ?_
  simp

end NearbyCycles.GroupAlgebraInclusionCoeff

namespace NearbyCycles
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements NearbyCycles.GroupAlgebraInclusionCoeff

theorem wkZ_holds : WkZ := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD i c z Z hK
  obtain ⟨B, hB, h0, h1⟩ := hK
  intro g
  by_cases hg : ∃ u ∈ z.coeff.support, D.inV u = g
  · obtain ⟨u, hu, rfl⟩ := hg
    right
    refine ⟨B u, 1, ?_, ?_, ?_⟩
    · rw [PhiModuleTheory.LocalFactorProjections.projAwayPlace_localInclusion hD.inv]; simp
    · rw [PhiModuleTheory.LocalFactorProjections.localProjection_localInclusion hD.inv, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        coeff_localGroupAlgebraMap_of (PhiModuleTheory.LocalFactorProjections.localInclusion_injective₂ hD.inv), hB u hu, smul_eq_mul]
    · refine LinearMap.ext fun y => ?_
      induction y using Submodule.Quotient.induction_on with
      | H x => rw [h1 u hu, kernelOperator_one_apply_mk]
  · left
    push Not at hg
    refine ⟨h0 g hg, ?_⟩
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_localGroupAlgebraMap_off (PhiModuleTheory.LocalFactorProjections.localInclusion_injective₂ hD.inv) z g hg, smul_zero]

end NearbyCycles
end
end
