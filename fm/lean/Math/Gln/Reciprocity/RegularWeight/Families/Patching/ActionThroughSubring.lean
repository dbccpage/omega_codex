import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.HomomorphismExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteGenerationOfLimit
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PowerSeriesQuotients
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
section

noncomputable section
namespace ChangeOfWeight
namespace ActionThroughSubring

theorem act_ind {R H σ : Type} {ι : Type*} [CommRing R] [CommRing H] (φ : MvPolynomial σ R ≃+* H) (T : Subring H)
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module H (V i)]
    (hC : ∀ r, ∃ h' ∈ T, ∀ i (v : V i), φ (MvPolynomial.C r) • v = h' • v)
    (hX : ∀ t, ∃ h' ∈ T, ∀ i (v : V i), φ (MvPolynomial.X t) • v = h' • v) (h : H) :
    ∃ h' ∈ T, ∀ i (v : V i), h • v = h' • v := by
  obtain ⟨P, rfl⟩ := φ.surjective h
  induction P using MvPolynomial.induction_on with
  | C r => exact hC r
  | add p p' hp hp' =>
    obtain ⟨h1, m1, e1⟩ := hp
    obtain ⟨h2, m2, e2⟩ := hp'
    exact ⟨h1 + h2, T.add_mem m1 m2, fun i v => by rw [map_add, add_smul, add_smul, e1, e2]⟩
  | mul_X p t hp =>
    obtain ⟨h1, m1, e1⟩ := hp
    obtain ⟨h2, m2, e2⟩ := hX t
    exact ⟨h1 * h2, T.mul_mem m1 m2, fun i v => by rw [map_mul, mul_smul, mul_smul, e2, e1]⟩

end ActionThroughSubring
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace ActionThroughSubring
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : NormFunctor.LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

set_option maxHeartbeats 1000000 in
theorem c_case (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (hOp : T.OpGen) (hEqv : Eqv (cStd (OE E) q Rank.r)) (n : ℕ)
    (T : Subring (𝔇.H n))
    (hT : ∀ x ∈ Subring.closure ((Set.range (𝒬.tW (maximalIdeal (PS E hA)) n ∘ MvPolynomial.C ∘
        Ideal.Quotient.mk (maximalIdeal (PS E hA) ^ Λ.κ n)) ∪
        Set.range (fun i => 𝒬.tW (maximalIdeal (PS E hA)) n (MvPolynomial.X i)) ∪
        {y | ∃ i k, k ≤ Rank.r ∧ 𝒬.IsElementarySymmetricInvariant (maximalIdeal (PS E hA)) n i k y}) ∪
        {y | ∃ x ∈ (Set.range (𝒬.tW (maximalIdeal (PS E hA)) n ∘ MvPolynomial.C ∘
        Ideal.Quotient.mk (maximalIdeal (PS E hA) ^ Λ.κ n)) ∪
        Set.range (fun i => 𝒬.tW (maximalIdeal (PS E hA)) n (MvPolynomial.X i)) ∪
        {y | ∃ i k, k ≤ Rank.r ∧ 𝒬.IsElementarySymmetricInvariant (maximalIdeal (PS E hA)) n i k y}), x * y = 1}), W.φ n (MvPolynomial.C x) ∈ T)
    (r : 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) :
    ∃ h' ∈ T, ∀ (i : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid × ℕ) (v : (𝔇.D n i.1).X i.2), W.φ n (MvPolynomial.C r) • v = h' • v := by
  obtain ⟨x', hx', hact⟩ := hOp Λ Rank.r 𝒬 (maximalIdeal (PS E hA)) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) W.η
    (cStd (OE E) q Rank.r) W.Pk n r hEqv
  refine ⟨W.φ n (MvPolynomial.C x'), hT x' hx', fun i v => ?_⟩
  obtain ⟨w, rfl⟩ := (W.ε n i.1 i.2).surjective v
  exact ((W.pat.lin n i.1 i.2 (MvPolynomial.C r) w).symm.trans (congrArg (W.ε n i.1 i.2)
    (smul_C_eq W.P (W.Pk.𝒟.F n) (restrictFiniteModule₂ W.e.toMonoidHom i.1) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp r x' (fun v => hact _ v) i.2 w))).trans
    (W.pat.lin n i.1 i.2 (MvPolynomial.C x') w)

end ActionThroughSubring
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight

set_option maxHeartbeats 1000000 in
theorem subring_generation_holds : ChangeOfWeight.T.ConcreteHeckeGeneration := by
  intro _ l _ E L _ _ q U Λ 𝒬 ix J hA _ O' LB 𝔇 W Q Dn thn nY tY hOp hEqv _ hG hinj hix hH hE hut n h S
  let T := Subring.closure (Set.range (𝔇.s n) ∪ S ∪ {y | ∃ x ∈ S, x * y = 1})
  have hmap : Subring.closure (Set.range (W.Pk.𝒟.s n) ∪ {x | ∃ γ ∈ Dn n, ∃ e < Rank.r, x = thn n γ e} ∪
      {y | ∃ x ∈ {x | ∃ γ ∈ Dn n, ∃ e < Rank.r, x = thn n γ e}, x * y = 1}) ≤ T.comap ((W.φ n).toRingHom.comp MvPolynomial.C) := by
    rw [Subring.closure_le]
    rintro y ((⟨a, rfl⟩ | ⟨γ, hγ, e, he, rfl⟩) | ⟨x, ⟨γ, hγ, e, he, rfl⟩, hxy⟩)
    · show W.φ n (MvPolynomial.C (W.Pk.𝒟.s n a)) ∈ T
      rw [← W.pat.s]
      exact Subring.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))
    · exact Subring.subset_closure (Or.inl (Or.inr (Or.inl ⟨γ, hγ, e, he, rfl⟩)))
    · refine Subring.subset_closure (Or.inr ⟨W.φ n (MvPolynomial.C (thn n γ e)), Or.inl ⟨γ, hγ, e, he, rfl⟩, ?_⟩)
      show W.φ n (MvPolynomial.C (thn n γ e)) * W.φ n (MvPolynomial.C y) = 1
      rw [← map_mul, ← map_mul, hxy, map_one, map_one]
  have hg := ActionThroughSubring.gen_rw W ix Q Dn thn n hG (hinj n) (hix n) (hH n) (hE n)
  have hX : ∀ t, ∃ h' ∈ T, ∀ (i : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid × ℕ) (v : (𝔇.D n i.1).X i.2),
      W.φ n (MvPolynomial.X t) • v = h' • v := by
    intro t
    obtain ⟨e, he⟩ := hut t
    refine ⟨∏ i, 𝔇.ut n (tY i) ^ e i,
      T.prod_mem fun i _ => T.pow_mem (Subring.subset_closure (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩)))) _, fun i v => ?_⟩
    rw [← W.pat.ut]
    exact he n i.1 i.2 v
  have hC := ActionThroughSubring.c_case W hOp hEqv n T (fun x hx => hmap (hg hx))
  obtain ⟨h', hm, e⟩ := ActionThroughSubring.act_ind (ι := FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid × ℕ) (V := fun p => (𝔇.D n p.1).X p.2)
    (W.φ n) T hC hX h
  exact ⟨h', hm, fun a _ j v => e (a, j) v⟩

end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial

noncomputable section
namespace ChangeOfWeight
namespace SubringAction

theorem exists_isIntegralElem_mk_pow_mul {S T : Type} [CommRing S] [CommRing T] (s : S →+* T) (I P : Ideal T) (l : ℕ) (hIP : I ≤ P)
    (hi : QuotientIntegralAwayFrom s I l) (t : T) :
    ∃ N : ℕ, ((Ideal.Quotient.mk P).comp s).IsIntegralElem (Ideal.Quotient.mk P ((l : T) ^ N * t)) := by
  obtain ⟨N, pol, hmon, hev⟩ := hi t
  refine ⟨N, pol, hmon, ?_⟩
  have h := congrArg (Ideal.Quotient.factor hIP) hev
  rw [map_zero, hom_eval₂] at h
  have e : (Ideal.Quotient.factor hIP).comp ((Ideal.Quotient.mk I).comp s) = (Ideal.Quotient.mk P).comp s :=
    RingHom.ext fun a => Ideal.Quotient.factor_mk hIP (s a)
  rw [e, Ideal.Quotient.factor_mk] at h
  exact h

end SubringAction

theorem densLHolds : ChangeOfWeight.T.LinearPointsDense := by
  intro l _ E S T _ s I P f fd hP hIP hl hi hf
  let D := T ⧸ P
  let φ : S.R →+* D := (Ideal.Quotient.mk P).comp s
  have hlP : ((l : ℕ) : T) ∉ P := fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hl)
  have hkerφ : ∀ a, φ a = 0 ↔ a ∈ P.comap s := fun a => Ideal.Quotient.eq_zero_iff_mem
  have hq : (P.comap s).IsPrime := Ideal.comap_isPrime s P
  have hlq : ((l : ℕ) : S.R) ∉ P.comap s := by
    rw [Ideal.mem_comap, map_natCast]; exact hlP
  obtain ⟨N, pol, hmon, hev⟩ := SubringAction.exists_isIntegralElem_mk_pow_mul s I P l hIP hi f
  set g := Ideal.Quotient.mk P (((l : ℕ) : T) ^ N * f) with hg
  have hg0 : g ≠ 0 := fun h => by
    rw [hg, Ideal.Quotient.eq_zero_iff_mem] at h
    rcases hP.mem_or_mem h with h | h
    · exact hlP (hP.mem_of_pow_mem _ h)
    · exact hf h
  let pb := pol.map φ
  have hpb : pb ≠ 0 := (hmon.map φ).ne_zero
  set k := pb.natTrailingDegree
  have hck : pb.coeff k ≠ 0 := by
    change pb.trailingCoeff ≠ 0
    exact mt trailingCoeff_eq_zero.1 hpb
  obtain ⟨q, hq'⟩ : X ^ k ∣ pb := X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have hq0 : q.coeff 0 = pb.coeff k := by
    rw [hq', coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have hqg : q.eval g = 0 := by
    have h1 : pb.eval g = 0 := by rw [eval_map]; exact hev
    rw [hq', eval_mul, eval_pow, eval_X] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hg0)
  have ha₀ : pol.coeff k ∉ P.comap s := by
    rw [← hkerφ]; rw [coeff_map] at hck; exact hck
  obtain ⟨x, hxq, hxa⟩ := LocalLiftingRing.A.dens_a fd S (P.comap s) hq hlq (pol.coeff k) ha₀
  have hu : IsUnit (φ ((l : ℕ) : S.R)) := by
    rw [map_natCast]; simpa using hl.map (Ideal.Quotient.mk P)
  have hxu : (x : S.R →+* Ql l) ((l : ℕ) : S.R) ≠ 0 := by
    rw [map_natCast]; exact Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hk : RingHom.ker φ ≤ RingHom.ker (x : S.R →+* Ql l) := fun a ha =>
    hxq ((hkerφ a).1 (RingHom.mem_ker.1 ha))
  have hint : ∀ t : D, ∃ N : ℕ, φ.IsIntegralElem (φ ((l : ℕ) : S.R) ^ N * t) := fun t => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨N, h⟩ := SubringAction.exists_isIntegralElem_mk_pow_mul s I P l hIP hi t
    refine ⟨N, ?_⟩
    rw [map_natCast]; simpa using h
  obtain ⟨zb, hzb⟩ := SubringAction.extHom φ (x : S.R →+* Ql l) _ hu hxu hk hint
  refine ⟨zb.comp (Ideal.Quotient.mk P), fun a ha => ?_, fun h0 => ?_, fun o => ?_⟩
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  · have hzg : zb g = 0 := by
      simp only [hg, map_mul, map_pow, map_natCast]
      rw [show zb (Ideal.Quotient.mk P f) = 0 from h0, mul_zero]
    have h2 := congrArg zb hqg
    rw [map_zero, ← eval₂_at_apply, hzg, eval₂_at_zero, hq0, coeff_map] at h2
    have h3 : zb (φ (pol.coeff k)) = x (pol.coeff k) := by rw [← RingHom.comp_apply, hzb]; rfl
    exact hxa (h3 ▸ h2)
  · have h3 : zb (φ (algebraMap (OE E) S.R o)) = x (algebraMap (OE E) S.R o) := by
      rw [← RingHom.comp_apply, hzb]; rfl
    change zb (φ (algebraMap (OE E) S.R o)) = _
    rw [h3, AlgHom.commutes]; rfl

end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace PatchedNakayamaKilling

theorem ext_z {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] (z₀ : R →+* Ql p) :
    ∃ z : Localization.Away ((p : ℕ) : R) →+* Ql p, ∀ f, z (algebraMap R _ f) = z₀ f := by
  have hu : IsUnit (z₀ ((p : ℕ) : R)) := by
    rw [map_natCast]; exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  exact ⟨IsLocalization.Away.lift ((p : ℕ) : R) hu, fun f => IsLocalization.lift_eq _ f⟩

theorem finKill {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (P : Ideal T) [P.IsPrime]
    (hM : Module.Finite T M) (h : FiniteLengthDegreeBounds.VanishesElementwiseAt P M) : ∃ t ∉ P, ∀ v : M, t • v = 0 := by
  classical
  obtain ⟨S, hS⟩ := hM.fg_top
  choose s hs hsv using h
  refine ⟨∏ v ∈ S, s v, fun hm => ?_, fun v => ?_⟩
  · obtain ⟨v, -, hv⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).1 hm
    exact hs v hv
  · have hv : v ∈ Submodule.span T (S : Set M) := hS ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx => rw [← Finset.mul_prod_erase S s (Finset.mem_coe.1 hx), mul_comm, mul_smul, hsv, smul_zero]
    | zero => exact smul_zero _
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_comm, hx, smul_zero]

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem mem_support_of_annihilator_le_ker (p : ℕ) [Fact p.Prime] (𝔇 : PatchedFunctor A Δ Tp U) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ)
    (z₀ : (∀ n, 𝔇.H n) →+* Ql p) (z : 𝔇.Tr p →+* Ql p) (hz : ∀ f, z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f) = z₀ f)
    (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (hAdm : AdmissibleTransitionMaps.Adm 𝔇 V)
    (hfg : ∀ j, ∃ s : Finset (Pk.PlainCohomologyLimit 𝔇 V j), ∀ x : Pk.PlainCohomologyLimit 𝔇 V j, ∃ coef : Pk.PlainCohomologyLimit 𝔇 V j → A,
      x = ∑ y ∈ s, (RingHom.pi fun n => 𝔇.s n) (coef y) • y)
    (hfin : ∀ j, Module.Finite (𝔇.Tr p) (𝒦.K j V)) (hann : 𝔇.PatchedCohomologyAnnihilator₂ V ≤ RingHom.ker z₀) :
    𝒦.Sup (RingHom.ker z) V := by
  classical
  have hp0 : ∀ k : ℕ, z₀ (((p : ℕ) : ∀ n, 𝔇.H n) ^ k) ≠ 0 := fun k => by
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  by_contra hns
  have hv : ∀ j, ∃ t ∉ RingHom.ker z, ∀ v : 𝒦.K j V, t • v = 0 := fun j =>
    finKill _ (hfin j) ((FiniteLengthDegreeBounds.localLength_eq_zero_iff_vanishesElementwiseAt _ _).1 (by
      by_contra h
      exact hns ⟨j, h⟩))
  choose t ht hkt using hv
  have hT : ∏ j ∈ Finset.range (𝒦.D + 1), t j ∉ RingHom.ker z := fun hm => by
    obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (p := RingHom.ker z)).1 hm
    exact ht j hj
  have hTk : ∀ j (v : 𝒦.K j V), (∏ j ∈ Finset.range (𝒦.D + 1), t j) • v = 0 := by
    intro j v
    by_cases hj : j ≤ 𝒦.D
    · rw [← Finset.mul_prod_erase _ t (Finset.mem_range.2 (Nat.lt_succ_of_le hj)), mul_comm, mul_smul, hkt,
        smul_zero]
    · exact (𝒦.top j V (by omega)).elim _ _
  obtain ⟨⟨f, _, k, rfl⟩, hfT⟩ := IsLocalization.mk'_surjective (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n))
    (∏ j ∈ Finset.range (𝒦.D + 1), t j)
  have hspec := IsLocalization.mk'_spec (𝔇.Tr p) f
    (⟨((p : ℕ) : ∀ n, 𝔇.H n) ^ k, k, rfl⟩ : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n))
  have hfT' : IsLocalization.mk' (𝔇.Tr p) f
      (⟨((p : ℕ) : ∀ n, 𝔇.H n) ^ k, k, rfl⟩ : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) =
      ∏ j ∈ Finset.range (𝒦.D + 1), t j := hfT
  rw [hfT'] at hspec
  have hf : ∀ j (v : 𝒦.K j V), algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0 := by
    intro j v
    rw [← hspec, mul_comm, mul_smul, hTk, smul_zero]
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_patched_annihilator 𝔇 p 𝒦 V hA hAdm hfg f hf
  have h0 : z₀ f = 0 := by
    have := hann hN
    rw [RingHom.mem_ker, map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (hp0 N)
  apply hT
  rw [RingHom.mem_ker]
  have h1 := congrArg z hspec
  rw [map_mul, hz, hz, h0] at h1
  exact (mul_eq_zero.1 h1).resolve_right (hp0 k)
end
end PatchedNakayamaKilling
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace KillingAfterLocalization

section
variable {R M K : Type} [CommRing R] [AddCommMonoid M] [Module R M] (x : R) [AddCommGroup K]
  [Module (Localization.Away x) K] (e : K ≃ₗ[Localization.Away x] LocalizedModule (Submonoid.powers x) M)
include e

theorem killLoc (f : R) (hf : ∀ y : M, f • y = 0) (v : K) : algebraMap R (Localization.Away x) f • v = 0 := by
  apply e.injective
  rw [map_smul, map_zero, algebraMap_smul]
  induction e v using LocalizedModule.induction_on with
  | h y s => rw [LocalizedModule.smul'_mk, hf, LocalizedModule.zero_mk]

theorem killOfLoc (f : R) (hf : ∀ v : K, algebraMap R (Localization.Away x) f • v = 0) (s : Finset M)
    (hs : ∀ y : M, ∃ c : M → R, y = ∑ z ∈ s, c z • z) : ∃ N : ℕ, ∀ y : M, (x ^ N * f) • y = 0 := by
  have h1 : ∀ z : M, ∃ N : ℕ, (x ^ N * f) • z = 0 := by
    intro z
    have h := congrArg e (hf (e.symm (LocalizedModule.mk z 1)))
    rw [map_smul, map_zero, algebraMap_smul, e.apply_symm_apply, LocalizedModule.smul'_mk,
      ← LocalizedModule.zero_mk (1 : Submonoid.powers x), LocalizedModule.mk_eq] at h
    obtain ⟨⟨_, N, rfl⟩, hu⟩ := h
    refine ⟨N, ?_⟩
    simpa [Submonoid.smul_def, mul_smul] using hu
  choose N hN using h1
  refine ⟨s.sup N, fun y => ?_⟩
  obtain ⟨c, rfl⟩ := hs y
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun z hz => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := N) hz)
  rw [smul_comm, hk, add_comm, pow_add, mul_assoc, mul_smul, hN, smul_zero, smul_zero]
end

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ)
  (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (V : ProfiniteCoefficientModule A Δ) (j : ℕ)
  {PP R : ℕ → Type} [∀ n, CommRing (PP n)] [∀ n, CommRing (R n)] (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n)
  (β : ∀ n, PP n →+* R n) (b : ∀ n, PP n)

theorem annIff {R' M : Type} [CommRing R'] [AddCommMonoid M] [Module R' M] (N : Submodule R' M) (f : R') :
    f ∈ N.annihilator ↔ ∀ y : N, f • y = 0 :=
  Submodule.mem_annihilator.trans ⟨fun h y => Subtype.ext (h y.1 y.2), fun h y hy => congrArg Subtype.val (h ⟨y, hy⟩)⟩

theorem upP_eq : upP 𝔇 p φ β b = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => φ n (C (β n (b n)))) := rfl

include hA

theorem annKill0 (f : ∀ n, 𝔇.H n) (h : f ∈ (Pk.klSub0 𝔇 V j).annihilator) (v : 𝒦.K j V) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0 := by
  obtain ⟨e⟩ := hA V j
  exact killLoc (M := Pk.PlainCohomologyLimit 𝔇 V j) ((p : ℕ) : ∀ n, 𝔇.H n) e f ((annIff _ f).1 h) v

theorem annOfKill0 (hs : ∃ s : Finset (Pk.PlainCohomologyLimit 𝔇 V j), ∀ x : Pk.PlainCohomologyLimit 𝔇 V j, ∃ coef : Pk.PlainCohomologyLimit 𝔇 V j → A,
      x = ∑ y ∈ s, (RingHom.pi fun n => 𝔇.s n) (coef y) • y) (f : ∀ n, 𝔇.H n)
    (h : ∀ v : 𝒦.K j V, algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0) :
    ∃ k : ℕ, ((p : ℕ) : ∀ n, 𝔇.H n) ^ k * f ∈ (Pk.klSub0 𝔇 V j).annihilator := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨e⟩ := hA V j
  obtain ⟨k, hk⟩ := killOfLoc (M := Pk.PlainCohomologyLimit 𝔇 V j) ((p : ℕ) : ∀ n, 𝔇.H n) e f h s (fun y => by
    obtain ⟨c, hc⟩ := hs y
    exact ⟨fun z => (RingHom.pi fun n => 𝔇.s n) (c z), hc⟩)
  exact ⟨k, (annIff _ _).2 hk⟩

theorem annKill (h : (fun n => φ n (C (β n (b n)))) ∈ (Pk.klSub0 𝔇 V j).annihilator) (v : 𝒦.K j V) :
    upP 𝔇 p φ β b • v = 0 := by
  rw [upP_eq]
  exact annKill0 𝔇 p 𝒦 hA V j _ h v

theorem annOfKill (hs : ∃ s : Finset (Pk.PlainCohomologyLimit 𝔇 V j), ∀ x : Pk.PlainCohomologyLimit 𝔇 V j, ∃ coef : Pk.PlainCohomologyLimit 𝔇 V j → A,
      x = ∑ y ∈ s, (RingHom.pi fun n => 𝔇.s n) (coef y) • y) (h : ∀ v : 𝒦.K j V, upP 𝔇 p φ β b • v = 0) :
    ∃ k : ℕ, (fun n => φ n (C (β n ((p : PP n) ^ k * b n)))) ∈ (Pk.klSub0 𝔇 V j).annihilator := by
  rw [upP_eq] at h
  obtain ⟨k, hk⟩ := annOfKill0 𝔇 p 𝒦 hA V j hs _ h
  have e : (fun n => φ n (C (β n ((p : PP n) ^ k * b n)))) =
      ((p : ℕ) : ∀ n, 𝔇.H n) ^ k * fun n => φ n (C (β n (b n))) := by
    funext n
    simp only [map_mul, map_pow, map_natCast, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
  exact ⟨k, e ▸ hk⟩
end


end KillingAfterLocalization
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace KillingAfterLocalization

theorem cmpOfHolds : ChangeOfWeight.T.CmpOf := by
  intro hO hQ l _ E L _ _ m q d hA _ _ U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp _ _ _ jp P e 𝔇 φ ε W f V eV a₀ β dn 𝒦 fd hm hU hg hGL hAt
    hP hsys hfin hη hlin hF hact hβ hres hcpl hanch
  obtain ⟨h1, ⟨N, h2⟩, h3, -⟩ := hO l E L m q d hA U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp jp P e 𝔇 φ ε W f V eV a₀ β dn fd hm hU hg hGL
    hAt hP hsys hfin hη hlin hF hact hβ
  have hV : Module.Finite (PS E hA) V.X := by
    refine ⟨(Submodule.fg_def).2 ⟨Set.range fun i : Fin d => eV.symm (Pi.single i 1), Set.finite_range _, ?_⟩⟩
    refine eq_top_iff.2 fun v _ => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun i => algebraMap (OE E) _ (eV v i), eV.injective ?_⟩
    rw [map_sum]
    simp only [hlin, AlgHom.commutes, AddEquiv.apply_symm_apply]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun c n => rename_C _ _, fun c j v => ?_, fun j b hb v => ?_, fun j b hb => ?_⟩
  · have hc : upP 𝔇 l φ β (piConstPolynomial (OE E) (fun n => 𝒬.I n ⊕ Fin q × Fin m) c) = 𝔇.alg l (algebraMap (OE E) (PS E hA) c) := by
      refine congrArg (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)) (funext fun n => ?_)
      show φ n (C (β n (C c))) = 𝔇.s n _
      rw [hP.s]
      refine congrArg (fun r => φ n (C r)) (Subtype.ext ?_)
      have h := Pk.hD.hs n (algebraMap (OE E) (PS E hA) c)
      rw [Pk.hE.s, Pk.hC.s] at h
      exact ((hβ n).1 c).trans h.symm
    rw [hc, RingHom.comp_apply, sub_self]
    exact _root_.zero_smul (𝔇.Tr l) v
  · have h := h1 j b hb
    rw [h3 j] at h
    exact annKill 𝔇 l 𝒦 hanch V j φ β b h v
  · obtain ⟨k, hk⟩ := annOfKill 𝔇 l 𝒦 hanch V j φ β b (hQ (PS E hA) Δ Tp U 𝔇 hres hcpl V hV j) hb
    rw [← h3 j] at hk
    have h := h2 j (fun n => ((l : ℕ) : MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E)) ^ k * b n) hk
    refine ⟨N + k, fun r => (h r).mono fun n hn => ?_⟩
    rw [map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add] at hn
    exact hn


end KillingAfterLocalization
end ChangeOfWeight

end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
def cfn {R : Type} [Zero R] [One R] {m : ℕ} (y : Fin m → R) (e : ℕ) : R :=
  if h : e < m then y ⟨m - (e + 1), by omega⟩ else if e = m then 1 else 0
theorem monicCoeff_spec {R : Type} [Zero R] [One R] {m : ℕ} (y : Fin m → R) :
    (∀ k : Fin m, cfn y (m - (k.val + 1)) = y k) ∧ cfn y m = 1 ∧ ∀ e > m, cfn y e = 0 := by
  refine ⟨fun k => ?_, by simp [cfn], fun e he => ?_⟩
  · have := k.2
    rw [cfn, dif_pos (by omega)]
    congr 1; ext; simp only; omega
  · rw [cfn, dif_neg (by omega), if_neg (by omega)]

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {hA : ℕ} [IsLocalRing (PS E hA)]

theorem exists_isElementarySymmetric (n : ℕ) (i : Fin q) (k : ℕ) : ∃ x, 𝒬.IsElementarySymmetricInvariant (maximalIdeal (PS E hA)) n i k x := by
  refine ⟨⟨elementarySymmetricValue (fun a => (𝒬.t (maximalIdeal (PS E hA)) n (i, a)).val) k, fun w => ?_⟩, rfl⟩
  have h : ∀ a, w • (𝒬.t (maximalIdeal (PS E hA)) n (i, a)).val = (𝒬.t (maximalIdeal (PS E hA)) n (i, w i a)).val :=
    fun a => NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q Rank.r) w (i, a)
  refine Eq.trans ?_ (NormFunctor.DiamondLaurentRing.esymm_comp_perm₂ _ (w i) k)
  simp only [elementarySymmetricValue, Finset.smul_sum, Finset.smul_prod', h]

theorem exists_stage_operators (hF : ∀ w : AdelicSymplecticBasics.Pl L, {γ | FrI w γ}.Infinite) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
    (n : ℕ) (hφ : Function.Injective (Q n).φ)
    (hfull : ∀ a (k : Fin Rank.r), ∃ a', ix n a' = ((ix n a).1, k.val + 1, true))
    {κ : Type} [Finite κ] (wp : κ → AdelicSymplecticBasics.Pl L) (N : κ → Set G) (hN : ∀ i, {γ | FrI (wp i) γ ∧ γ ∈ N i}.Infinite)
    (hw : ∀ i, ∃ a, (ix n a).1 = wp i) :
    ∃ (th : G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (g : κ → G),
      (∀ i, (∀ k : Fin Rank.r, 𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * th ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1)))) ∧
        th ((Q n).φ i)⁻¹ Rank.r = 1 ∧ ∀ e > Rank.r, th ((Q n).φ i)⁻¹ e = 0) ∧
      (∀ γ ∈ DnW ix Q n, (∃ i, γ = ((Q n).φ i)⁻¹) ∨ ∃ a, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (th γ)) ∧
      (∀ a, ∃ γ, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (th γ)) ∧
      ∀ i, FrI (wp i) (g i) ∧ g i ∈ N i ∧ HkP ix n (wp i) (th (g i)) := by
  have hne : Nonempty (AdelicSymplecticBasics.Pl L) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 L)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField L)⟩⟩
  have : Countable (AdelicSymplecticBasics.Pl L) := SymplecticTransfer.countPl
  obtain ⟨g, pl, h1, h2, h3⟩ := exists_place_choice_frobenius (Pl := AdelicSymplecticBasics.Pl L) FrI hF {w | ∃ a, (ix n a).1 = w}
    (Set.range fun i => ((Q n).φ i)⁻¹) (Set.finite_range _) wp N hN hw
  choose xE hxE using fun i (k : Fin Rank.r) => exists_isElementarySymmetric (𝒬 := 𝒬) (E := E) (hA := hA) n i (k.val + 1)
  have hk : ∀ w, ∃ x, (∃ a, (ix n a).1 = w) → HkP (E := E) (hA := hA) ix n w x := fun w => by
    by_cases h : ∃ a, (ix n a).1 = w
    · obtain ⟨a, rfl⟩ := h
      choose a' ha' using hfull a
      exact ⟨cfn fun k : Fin Rank.r => (-1) ^ (k.val + 1) *
        (Ideal.absNorm (ix n a).1.asIdeal : 𝒬.WeylInvariantLevelRing _ n) ^ ((k.val + 1) * k.val / 2) * 𝒬.tW _ n (X (a' k)),
        fun _ => ⟨a', ha', monicCoeff_spec _⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose xH hxH using hk
  let th : G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n := fun γ =>
    if h : ∃ i, ((Q n).φ i)⁻¹ = γ then cfn fun k : Fin Rank.r => (-1) ^ (k.val + 1) * xE h.choose k else xH (pl γ)
  have hH : ∀ γ, γ ∉ Set.range (fun i => ((Q n).φ i)⁻¹) → th γ = xH (pl γ) := fun γ h => dif_neg h
  refine ⟨th, g, fun i => ?_, fun γ hγ => ?_, fun a => ?_, fun i => ?_⟩
  · have h : ∃ i', ((Q n).φ i')⁻¹ = ((Q n).φ i)⁻¹ := ⟨i, rfl⟩
    have e : th ((Q n).φ i)⁻¹ = cfn fun k : Fin Rank.r => (-1) ^ (k.val + 1) * xE i k := by
      simp only [th, dif_pos h, hφ (inv_injective h.choose_spec)]
    rw [e]
    refine ⟨fun k => ?_, (monicCoeff_spec _).2⟩
    rw [(monicCoeff_spec _).1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    exact hxE i k
  · by_cases h : γ ∈ Set.range (fun i => ((Q n).φ i)⁻¹)
    · obtain ⟨i, hi⟩ := h
      exact Or.inl ⟨i, hi.symm⟩
    · rcases hγ with ⟨i, hi⟩ | ⟨a, ha⟩
      · exact Or.inl ⟨i, hi⟩
      · obtain ⟨⟨a', ha'⟩, hf⟩ := h2 γ ⟨_, ⟨a, rfl⟩, ha⟩
        refine Or.inr ⟨a', ha' ▸ hf, ?_⟩
        rw [hH γ h, ha']; exact hxH _ ⟨a', ha'⟩
  · obtain ⟨γ, hf, hn, hp⟩ := h3 _ ⟨a, rfl⟩
    refine ⟨γ, hf, ?_⟩
    rw [hH γ hn, hp]; exact hxH _ ⟨a, rfl⟩
  · obtain ⟨hf, hn, hn', hp⟩ := h1 i
    refine ⟨hf, hn, ?_⟩
    rw [hH _ hn', hp]; exact hxH _ (hw i)
end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
