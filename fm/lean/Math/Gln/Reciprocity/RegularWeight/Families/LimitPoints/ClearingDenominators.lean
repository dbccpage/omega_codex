import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing MvPolynomial

noncomputable section
namespace NearbyCycles.PolynomialClearDenominators
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_scale {σ : Type} (p : MvPolynomial σ E) :
    ∃ t : E, t ≠ 0 ∧ ∀ m, (Valued.v : Valuation (Ql l) NNReal) ((t * p.coeff m : E) : Ql l) ≤ 1 := by
  classical
  rcases p.support.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_ne_zero, fun m => ?_⟩
    have : p.coeff m = 0 := by
      by_contra hc
      have hm : m ∈ p.support := mem_support_iff.mpr hc
      rw [h] at hm
      exact Finset.notMem_empty m hm
    simp [this]
  · obtain ⟨m0, hm0, hmax⟩ := p.support.exists_max_image
      (fun m => (Valued.v : Valuation (Ql l) NNReal) ((p.coeff m : E) : Ql l)) h
    have hx0 : p.coeff m0 ≠ 0 := mem_support_iff.mp hm0
    have hpos : 0 < (Valued.v : Valuation (Ql l) NNReal) ((p.coeff m0 : E) : Ql l) := by
      rw [Valuation.pos_iff]
      exact_mod_cast hx0
    refine ⟨(p.coeff m0)⁻¹, inv_ne_zero hx0, fun m => ?_⟩
    by_cases hm : m ∈ p.support
    · have h1 := hmax m hm
      rw [IntermediateField.coe_mul, IntermediateField.coe_inv, map_mul, map_inv₀]
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact h1
    · have : p.coeff m = 0 := by
        by_contra hc
        exact hm (mem_support_iff.mpr hc)
      simp [this]

theorem exists_int {σ : Type} (p : MvPolynomial σ E) :
    ∃ q : MvPolynomial σ (OE E), ∀ val : σ → Ql l,
      eval₂ (algebraMap (OE E) (Ql l)) val q ≠ 0 ↔ eval₂ (algebraMap E (Ql l)) val p ≠ 0 := by
  classical
  obtain ⟨t, ht, hint⟩ := exists_scale p
  have hmem : ∀ m, ((t * p.coeff m : E) : Ql l) ∈ OE E := fun m => by
    simp only [OE, Subring.mem_inf]
    exact ⟨(t * p.coeff m).2, hint m⟩
  refine ⟨∑ m ∈ p.support, monomial m ⟨_, hmem m⟩, fun val => ?_⟩
  have key : eval₂ (algebraMap (OE E) (Ql l)) val (∑ m ∈ p.support, monomial m ⟨_, hmem m⟩) =
      (t : Ql l) * eval₂ (algebraMap E (Ql l)) val p := by
    rw [eval₂_eq _ _ p, ← coe_eval₂Hom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coe_eval₂Hom, eval₂_monomial]
    simp only [Finsupp.prod, IntermediateField.coe_mul, ← mul_assoc]
    rfl
  have ht' : (t : Ql l) ≠ 0 := by exact_mod_cast ht
  rw [key]
  exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero ht' h⟩

end NearbyCycles.PolynomialClearDenominators
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)

noncomputable section
namespace NearbyCycles.GenericityConditionPolynomials

theorem phi_inj {p : ℕ} [Fact p.Prime] {O E' : Type} [CommRing O] [Field E'] [Algebra O E'] [Algebra ℚ_[p] E']
    {O' : Subring E'} {LB : ChangeOfWeight.LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E'} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) {δ δ' : LB.IwahoriTorusMonoid}
    (h : (D.φ δ : LC.G LB.m) = D.φ δ') : δ = δ' := by
  apply Subtype.ext
  ext i j
  apply D.op.injective
  funext v
  apply Subtype.ext
  rw [← D.φ_eq δ v i j, ← D.φ_eq δ' v i j, h]

def LocalGenericityCondition {K : Type} [Field K] (m : ℕ) (u : ℕ → K) (qv : K) : Prop :=
  (∀ k ≤ m, u k ≠ 0) ∧ ∀ a < m, ∀ b < m, a ≠ b → qv ^ a * u (a + 1) / u a ≠ qv * (qv ^ b * u (b + 1) / u b)

theorem cl_of_eq {K : Type} [Field K] {m : ℕ} {u u' : ℕ → K} {qv : K} (h : ∀ k ≤ m, u k = u' k)
    (hc : LocalGenericityCondition m u qv) : LocalGenericityCondition m u' qv := by
  obtain ⟨h1, h2⟩ := hc
  refine ⟨fun k hk => h k hk ▸ h1 k hk, fun a ha b hb hab => ?_⟩
  rw [← h a ha.le, ← h (a + 1) ha, ← h b hb.le, ← h (b + 1) hb]
  exact h2 a ha b hb hab

theorem cl_congr {K : Type} [Field K] {m : ℕ} {u u' : ℕ → K} {qv : K} (h : ∀ k ≤ m, u k = u' k) :
    LocalGenericityCondition m u qv ↔ LocalGenericityCondition m u' qv :=
  ⟨cl_of_eq h, cl_of_eq fun k hk => (h k hk).symm⟩

theorem cl_iff {K : Type} [Field K] (m : ℕ) (u : ℕ → K) (qv : K) :
    LocalGenericityCondition m u qv ↔ (∀ k ∈ Finset.range (m + 1), u k ≠ 0) ∧ ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
      (if a = b then 1 else qv ^ a * u (a + 1) * u b - qv * (qv ^ b * u (b + 1)) * u a) ≠ 0 := by
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha b hb => ?_⟩
    split_ifs with hab
    · exact one_ne_zero
    · have e := h2 a ha b hb hab
      rw [← mul_div_assoc, ne_eq, div_eq_div_iff (h1 a ha.le) (h1 b hb.le)] at e
      exact sub_ne_zero.mpr e
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha b hb hab => ?_⟩
    have e := h2 a ha b hb
    rw [if_neg hab] at e
    rw [← mul_div_assoc, ne_eq, div_eq_div_iff (h1 a ha.le) (h1 b hb.le)]
    exact sub_ne_zero.mp e

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'} {𝔇 : ChangeOfWeight.PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

def SatisfiesGenericityHypothesis (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (v : W.LA.V) (k : ℕ) (d : LB.IwahoriTorusMonoid) : Prop :=
  (W.D.φ d : W.LA.G LB.m) = W.LA.tor fun v' a => if v' = v ∧ a.val < k then 1 else 0

def d0 (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (v : W.LA.V) (k : ℕ) : LB.IwahoriTorusMonoid :=
  if h : ∃ d, SatisfiesGenericityHypothesis W v k d then h.choose else 1

def cE (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (v : W.LA.V) (k : ℕ) : E :=
  ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v), ((LB.τ e LB.ϖp : O') : E) ^
    (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), lam e a.rev)

def placeNorm₅ (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (v : W.LA.V) : E := (Ideal.absNorm (W.pa v).asIdeal : E)

def uQ (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (val : LB.IwahoriDoubleCoset₃ → Ql l) (v : W.LA.V)
    (δ : ℕ → LB.IwahoriTorusMonoid) (k : ℕ) : Ql l :=
  val (LB.cls (δ k)) * ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v),
    (((LB.τ e LB.ϖp : O') : E) : Ql l) ^ (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), lam e a.rev)

theorem genericity_iff_localGenericityCondition (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (val : LB.IwahoriDoubleCoset₃ → Ql l) :
    ChangeOfWeight.IsGenericOperatorValues W lam val ↔ ∀ v (δ : ℕ → LB.IwahoriTorusMonoid), (∀ k ≤ LB.m, SatisfiesGenericityHypothesis W v k (δ k)) →
      LocalGenericityCondition LB.m (uQ W lam val v δ) (Ideal.absNorm (W.pa v).asIdeal : Ql l) := Iff.rfl

def ScaledClassMonomial (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (v : W.LA.V) (k : ℕ) : MvPolynomial LB.IwahoriDoubleCoset₃ E :=
  C (cE W lam v k) * X (LB.cls (d0 W v k))

def PlacePolynomial (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (v : W.LA.V) : MvPolynomial LB.IwahoriDoubleCoset₃ E :=
  if ∀ k ≤ LB.m, ∃ d, SatisfiesGenericityHypothesis W v k d then
    (∏ k ∈ Finset.range (LB.m + 1), ScaledClassMonomial W lam v k) * ∏ a ∈ Finset.range LB.m, ∏ b ∈ Finset.range LB.m,
      if a = b then 1 else C (placeNorm₅ W v ^ a) * ScaledClassMonomial W lam v (a + 1) * ScaledClassMonomial W lam v b -
        C (placeNorm₅ W v) * (C (placeNorm₅ W v ^ b) * ScaledClassMonomial W lam v (b + 1)) * ScaledClassMonomial W lam v a
  else 1

theorem eval_scaledClassMonomial (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (val : LB.IwahoriDoubleCoset₃ → Ql l) (v : W.LA.V)
    (k : ℕ) : eval₂ (algebraMap E (Ql l)) val (ScaledClassMonomial W lam v k) = uQ W lam val v (d0 W v) k := by
  rw [ScaledClassMonomial, eval₂_mul, eval₂_C, eval₂_X, mul_comm, uQ, cE, map_prod]
  simp only [map_zpow₀, IntermediateField.algebraMap_apply]

theorem eval_ne_zero_iff_genericity (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (val : LB.IwahoriDoubleCoset₃ → Ql l) (v : W.LA.V) :
    eval₂ (algebraMap E (Ql l)) val (PlacePolynomial W lam v) ≠ 0 ↔ ∀ δ : ℕ → LB.IwahoriTorusMonoid, (∀ k ≤ LB.m, SatisfiesGenericityHypothesis W v k (δ k)) →
      LocalGenericityCondition LB.m (uQ W lam val v δ) (Ideal.absNorm (W.pa v).asIdeal : Ql l) := by
  unfold PlacePolynomial
  split_ifs with hex
  · have hd : ∀ k ≤ LB.m, SatisfiesGenericityHypothesis W v k (d0 W v k) := fun k hk => by
      have h := hex k hk
      simp only [d0, dif_pos h]
      exact h.choose_spec
    have hu : ∀ δ : ℕ → LB.IwahoriTorusMonoid, (∀ k ≤ LB.m, SatisfiesGenericityHypothesis W v k (δ k)) →
        ∀ k ≤ LB.m, uQ W lam val v (d0 W v) k = uQ W lam val v δ k := by
      intro δ hδ k hk
      simp only [uQ]
      rw [phi_inj W.D ((hd k hk).trans (hδ k hk).symm)]
    have hcl : LocalGenericityCondition LB.m (uQ W lam val v (d0 W v)) (Ideal.absNorm (W.pa v).asIdeal : Ql l) ↔
        ∀ δ : ℕ → LB.IwahoriTorusMonoid, (∀ k ≤ LB.m, SatisfiesGenericityHypothesis W v k (δ k)) →
          LocalGenericityCondition LB.m (uQ W lam val v δ) (Ideal.absNorm (W.pa v).asIdeal : Ql l) :=
      ⟨fun h δ hδ => (cl_congr (hu δ hδ)).mp h, fun h => h _ hd⟩
    rw [← hcl, cl_iff]
    simp only [eval₂_mul, eval₂_prod, eval₂_sub, eval₂_C, eval₂_one, apply_ite (eval₂ (algebraMap E (Ql l)) val),
      eval_scaledClassMonomial]
    simp only [placeNorm₅, map_pow, map_natCast, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  · simp only [eval₂_one, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    intro δ hδ
    exact absurd (fun k hk => ⟨δ k, hδ k hk⟩) hex

end
end NearbyCycles.GenericityConditionPolynomials

namespace ChangeOfWeight.CharpolyCoefficientIndex

theorem dlpExHolds : DlpEx := by
  intro _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ _ LB 𝔇 W lam
  have hP := NearbyCycles.PolynomialClearDenominators.exists_int (σ := LB.IwahoriDoubleCoset₃) (E := E) (∏ v : W.LA.V, NearbyCycles.GenericityConditionPolynomials.PlacePolynomial W lam v)
  obtain ⟨dl, hdl⟩ := hP
  refine ⟨dl, fun val => (hdl val).trans ?_⟩
  rw [NearbyCycles.GenericityConditionPolynomials.genericity_iff_localGenericityCondition, eval₂_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, NearbyCycles.GenericityConditionPolynomials.eval_ne_zero_iff_genericity]

end ChangeOfWeight.CharpolyCoefficientIndex
end
end
section

open scoped NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions

noncomputable section
namespace NearbyCycles.InertiaInfiniteFrobenius

theorem inertia_inf_galois_infinite (k : Fld) [NumberField k] (P : Ideal Zb) [hP : P.IsMaximal] :
    ((Ine P ⊓ Gal k : Subgroup G) : Set G).Infinite := by
  intro hfin
  classical
  have hx : ∀ h : G, ∃ x : Qb, h ≠ 1 → h x ≠ x := by
    intro h
    by_cases h1 : h = 1
    · exact ⟨0, fun h2 => (h2 h1).elim⟩
    · obtain ⟨x, hx⟩ : ∃ x, h x ≠ x := by
        by_contra hc
        push_neg at hc
        exact h1 (AlgEquiv.ext hc)
      exact ⟨x, fun _ => hx⟩
  choose f hf using hx
  set S : Set Qb := f '' ((Ine P ⊓ Gal k : Subgroup G) : Set G) with hSdef
  have hS : S.Finite := hfin.image f
  have : Finite S := hS
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  set k' : Fld := k ⊔ IntermediateField.adjoin ℚ S with hk'
  have : FiniteDimensional ℚ k' := IntermediateField.finiteDimensional_sup _ _
  have := nf k'
  have htriv : ∀ g ∈ Ine P ⊓ Gal k', g = 1 := by
    intro g hg
    have hg2 : g ∈ Gal k ⊓ Gal (IntermediateField.adjoin ℚ S) := by
      rw [← Gal_sup]; exact hg.2
    have hgk : g ∈ Ine P ⊓ Gal k := ⟨hg.1, hg2.1⟩
    by_contra hne
    exact hf g hne (mem_Gal.1 hg2.2 (f g) (IntermediateField.subset_adjoin ℚ S ⟨g, hgk, rfl⟩))
  obtain ⟨π, hπ⟩ := (placeUnderMaximalIdeal₃ k' P).valuation_exists_uniformizer k'
  have hπ0 : π ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set u : k'ˣ := Units.mk0 π hπ0
  have hord : ord (placeUnderMaximalIdeal₃ k' P) u = 1 := by
    simp [ord, u, hπ]
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (((u : k') : Qb)) (by norm_num : 0 < 2)
  have := fd_adjoin y
  obtain ⟨N, hNfd, hle, hnorm⟩ := exists_normal (k' ⊔ IntermediateField.adjoin ℚ {y})
  have hGal : GalOver k' N := ⟨le_sup_left.trans hle, fun g _ h hh => hnorm g h hh⟩
  have hI : Ine P ⊓ Gal k' ≤ Gal N := fun g hg => (htriv g hg) ▸ (Gal N).one_mem
  have hyN : y ∈ N := hle (le_sup_right (a := k') (IntermediateField.mem_adjoin_simple_self ℚ y))
  have h2 := dvd_ord hGal hI u hyN hy
  rw [hord] at h2
  norm_num at h2

theorem frob_mul {k : Fld} [NumberField k] {P : Ideal Zb} [P.IsMaximal] {φ i : G} (h : IsFrob k P φ)
    (hi : i ∈ Ine P ⊓ Gal k) : IsFrob k P (φ * i) := by
  refine ⟨mul_mem h.1 hi.2, fun x => ?_⟩
  have hD := frob_Dec h
  have h1 : φ • (i • x - x) ∈ P := (smul_mem_iff_of_Dec hD _).2 (mem_Ine.1 hi.1 x)
  have : (φ * i) • x - x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) =
      φ • (i • x - x) + (φ • x - x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k))) := by
    rw [smul_sub, mul_smul]; ring
  rw [this]
  exact P.add_mem h1 (h.2 x)

end NearbyCycles.InertiaInfiniteFrobenius

namespace ChangeOfWeight.CharpolyCoefficientIndex

theorem frInfHolds : FrInf := by
  intro L _ w
  obtain ⟨P, hP, hw⟩ := CharactersWithLocalConditions.exists_over (k := L) w
  have hov : TameTaylorWilesSystems.Ov w P := ⟨hP, congrArg HeightOneSpectrum.asIdeal hw⟩
  obtain ⟨φ, hφ⟩ := exists_frob L P
  have := (NearbyCycles.InertiaInfiniteFrobenius.inertia_inf_galois_infinite L P).to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun i : ((Ine P ⊓ Gal L : Subgroup G) : Set G) => (φ * (i : G))⁻¹) ?_ ?_
  · intro a b hab
    exact Subtype.ext (mul_left_cancel (inv_injective hab))
  · intro i
    exact ⟨P, hov, by simpa using NearbyCycles.InertiaInfiniteFrobenius.frob_mul hφ i.2⟩

end ChangeOfWeight.CharpolyCoefficientIndex
end
end
section

open AutomorphyLiftingStatement LocalLiftingRing Filter Topology

noncomputable section
namespace NearbyCycles.IntegerRingCompact

theorem mem_integers_iff_norm_le_one₂ {l : ℕ} [Fact l.Prime] {E : Cf l} {x : Ql l} : x ∈ OE E ↔ x ∈ E ∧ ‖x‖ ≤ 1 := by
  have h : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
    change Valued.v x ≤ 1 ↔ _
    rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  rw [← h]
  exact Iff.rfl

theorem isCompact_integers_of_finiteDimensional {l : ℕ} [Fact l.Prime] (E : Cf l) (hfd : FiniteDimensional ℚ_[l] E) :
    IsCompact {x : Ql l | x ∈ OE E} := by
  let M : Submodule ℚ_[l] (Ql l) := Subalgebra.toSubmodule E.toSubalgebra
  haveI : FiniteDimensional ℚ_[l] M := hfd
  haveI : ProperSpace M := FiniteDimensional.proper ℚ_[l] M
  have hc := (isCompact_closedBall (0 : M) 1).image (continuous_subtype_val (p := fun x => x ∈ M))
  convert hc using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  rw [mem_integers_iff_norm_le_one₂]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h1⟩, h2, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m.2, hm⟩

end NearbyCycles.IntegerRingCompact

namespace ChangeOfWeight.CharpolyCoefficientIndex

theorem cptOHolds : IntegersUltrafilterCompact := by
  intro l _ E U o hfd
  have hK := NearbyCycles.IntegerRingCompact.isCompact_integers_of_finiteDimensional E hfd
  have hle : ((U.map fun n => (o n : Ql l) : Ultrafilter (Ql l)) : Filter (Ql l)) ≤
      𝓟 {x : Ql l | x ∈ OE E} := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact univ_mem' fun n => (o n).2
  obtain ⟨x, hx, hlim⟩ := hK.ultrafilter_le_nhds _ hle
  rw [Ultrafilter.coe_map] at hlim
  exact ⟨⟨x, hx⟩, hlim⟩

end ChangeOfWeight.CharpolyCoefficientIndex
end
end
section

open IsLocalRing

noncomputable section
namespace NearbyCycles
namespace PowerSeriesDecomposition
open MvPowerSeries

variable {R : Type} [CommRing R] {h : ℕ}

def yPart (x : MvPowerSeries (Fin h) R) (i : Fin h) : MvPowerSeries (Fin h) R :=
  fun m => if ∀ j < i, m j = 0 then coeff (m + Finsupp.single i 1) x else 0

theorem coeff_yPart (x : MvPowerSeries (Fin h) R) (i : Fin h) (m : Fin h →₀ ℕ) :
    coeff m (yPart x i) = if ∀ j < i, m j = 0 then coeff (m + Finsupp.single i 1) x else 0 := rfl

theorem coeff_X_mul_yPart (x : MvPowerSeries (Fin h) R) (i : Fin h) (n : Fin h →₀ ℕ) :
    coeff n (X i * yPart x i) = if 1 ≤ n i ∧ ∀ j < i, n j = 0 then coeff n x else 0 := by
  classical
  rw [X_def, coeff_monomial_mul, coeff_yPart]
  by_cases h1 : Finsupp.single i 1 ≤ n
  · have h1' : 1 ≤ n i := Finsupp.single_le_iff.1 h1
    have e : ∀ j < i, (n - Finsupp.single i 1 : Fin h →₀ ℕ) j = n j := fun j hj => by
      simp [Finsupp.tsub_apply, hj.ne']
    rw [if_pos h1, one_mul, tsub_add_cancel_of_le h1]
    by_cases h2 : ∀ j < i, n j = 0
    · rw [if_pos (fun j hj => (e j hj).trans (h2 j hj)), if_pos ⟨h1', h2⟩]
    · rw [if_neg (fun h3 : ∀ j < i, (n - Finsupp.single i 1 : Fin h →₀ ℕ) j = 0 => h2 fun j hj => (e j hj).symm.trans (h3 j hj)),
        if_neg (fun h3 : 1 ≤ n i ∧ ∀ j < i, n j = 0 => h2 h3.2)]
  · rw [if_neg h1, if_neg (fun h3 => h1 (Finsupp.single_le_iff.2 h3.1))]

theorem decomp (x : MvPowerSeries (Fin h) R) : x = C (constantCoeff x) + ∑ i, X i * yPart x i := by
  classical
  ext n
  rw [map_add, map_sum, coeff_C]
  simp_rw [coeff_X_mul_yPart]
  by_cases hn : n = 0
  · subst hn; simp
  · have hne : (Finset.univ.filter fun i => n i ≠ 0).Nonempty := by
      by_contra hc
      apply hn
      ext i
      by_contra hi
      exact hc ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hi0 : n ((Finset.univ.filter fun i => n i ≠ 0).min' hne) ≠ 0 :=
      (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have hlt : ∀ j < (Finset.univ.filter fun i => n i ≠ 0).min' hne, n j = 0 := fun j hj => by
      by_contra hc
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)) (not_le.2 hj)
    rw [if_neg hn, zero_add, Finset.sum_eq_single ((Finset.univ.filter fun i => n i ≠ 0).min' hne)]
    · rw [if_pos ⟨Nat.one_le_iff_ne_zero.2 hi0, hlt⟩]
    · intro b _ hb
      rw [if_neg]
      rintro ⟨hb1, hb2⟩
      rcases lt_or_gt_of_ne hb with hh | hh
      · have := hlt b hh
        omega
      · exact hi0 (hb2 _ hh)
    · intro hh
      exact absurd (Finset.mem_univ _) hh

theorem approx (m : Ideal (MvPowerSeries (Fin h) R)) (hX : ∀ i, (X i : MvPowerSeries (Fin h) R) ∈ m) (e : ℕ) :
    ∀ x : MvPowerSeries (Fin h) R, ∃ p ∈ Algebra.adjoin R (Set.range fun i : Fin h => (X i : MvPowerSeries (Fin h) R)),
      x - p ∈ m ^ e := by
  induction e with
  | zero => intro x; exact ⟨0, Subalgebra.zero_mem _, by simp⟩
  | succ e ih =>
    intro x
    choose p hp hr using fun i => ih (yPart x i)
    refine ⟨C (constantCoeff x) + ∑ i, X i * p i, ?_, ?_⟩
    · refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨i, rfl⟩) (hp i))
      exact Subalgebra.algebraMap_mem _ (constantCoeff x)
    · have e2 : x - (C (constantCoeff x) + ∑ i, X i * p i) = ∑ i, X i * (yPart x i - p i) := by
        calc x - (C (constantCoeff x) + ∑ i, X i * p i)
            = (C (constantCoeff x) + ∑ i, X i * yPart x i) - (C (constantCoeff x) + ∑ i, X i * p i) := by
              rw [← decomp x]
          _ = ∑ i, X i * (yPart x i - p i) := by
              simp only [mul_sub, Finset.sum_sub_distrib]
              abel
      rw [e2, pow_succ']
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hX i) (hr i)

end PowerSeriesDecomposition
end NearbyCycles

namespace ChangeOfWeight
namespace CharpolyCoefficientIndex

theorem powerSeriesGenerated_holds : PowerSeriesGenerated := by
  intro l _ E hA _ e x
  refine NearbyCycles.PowerSeriesDecomposition.approx (maximalIdeal _) (fun i => ?_) e x
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := MvPowerSeries.isUnit_constantCoeff _ hu
  rw [MvPowerSeries.constantCoeff_X] at this
  exact not_isUnit_zero this

end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
