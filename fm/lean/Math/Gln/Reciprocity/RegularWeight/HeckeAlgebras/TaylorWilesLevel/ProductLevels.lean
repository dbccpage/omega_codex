import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.IntegralEigenvalues
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.Integrality
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.LocalSphericalOperators
section loc
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cmp_loc_self (w : Pl K) (z : GL ι (Fv K w)) : localComponentGL w (localToAdelicGL w z) = z := by
  ext a b
  simp [ArithmeticGroupCohomology.localComponentGL, ArithmeticGroupCohomology.localToAdelicGL, AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_self]

theorem cmp_loc_ne {w w' : Pl K} (h : w' ≠ w) (z : GL ι (Fv K w)) : localComponentGL w' (localToAdelicGL w z) = 1 := by
  ext a b
  simp [ArithmeticGroupCohomology.localComponentGL, ArithmeticGroupCohomology.localToAdelicGL, AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_ne h, Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]

theorem loc_mem_prod (J : ∀ w : Pl K, Subgroup (GL ι (Fv K w))) (w : Pl K) (z : GL ι (Fv K w)) :
    localToAdelicGL w z ∈ prodGL J ↔ z ∈ J w := by
  constructor
  · intro h
    have := (Subgroup.mem_iInf.1 h) w
    rwa [Subgroup.mem_comap, cmp_loc_self] at this
  · intro h
    refine Subgroup.mem_iInf.2 fun w' => ?_
    rw [Subgroup.mem_comap]
    by_cases e : w' = w
    · subst e; rwa [cmp_loc_self]
    · rw [cmp_loc_ne e]; exact (J w').one_mem
end loc

theorem dbl_map {H 𝒢 : Type} [Group H] [Group 𝒢] (j : H →* 𝒢) (K : Subgroup H) (t : H) (hf : (UnitaryTraceComparison.dc K t).Finite) :
    ArithmeticGroupCohomology.dbl ℂ j K t = MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) K t) := by
  unfold ArithmeticGroupCohomology.dbl
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.orbit_quotient_eq_doubleCoset, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  show _ = MonoidAlgebra.mapDomainRingHom (R := ℂ) j _
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  show _ = MonoidAlgebra.mapDomain j _
  rw [MonoidAlgebra.mapDomain_single]
  rfl

section sph
variable {E : Fld} [NumberField E] {m : ℕ}

theorem heckeDoubleCoset_finite (w : Pl E) (k : ℕ) : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k)).Finite :=
  (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E w _ (UnitaryTraceFormula.tk w _ k)).1

theorem sph_ev (Pi : Cusp E (Fin m)) (hm : 0 < m) (w : Pl E) (y : (Pi.loc w).Y) (hy0 : y ≠ 0)
    (hy : ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m), (Pi.loc w).π z y = y) (k : ℕ) (hk : k ≤ m) :
    (Pi.loc w).π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k)) y =
      UnitaryTraceFormula.ev w m k (AutomorphicTensorProduct.sat (Pi.loc w)) • y := by
  have sph : (Pi.loc w).Sph := ⟨y, hy0, hy⟩
  have Lc := (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E m w hm (Pi.loc w) (LocalHarmonicAnalysis.locAll.1 E _ Pi w).1.1).2.2.2.2.2.2.2 sph
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ (heckeDoubleCoset_finite w k)]
  exact Lc.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) k hk

theorem sph_card (Pi : Cusp E (Fin m)) (hm : 0 < m) (w : Pl E) (sph : (Pi.loc w).Sph) :
    (AutomorphicTensorProduct.sat (Pi.loc w)).card = m :=
  ((UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E m w hm (Pi.loc w) (LocalHarmonicAnalysis.locAll.1 E _ Pi w).1.1).2.2.2.2.2.2.2 sph).1

theorem spherical_operator_sub_local_mem_ideal {J : ∀ w : Pl E, Subgroup (GL (Fin m) (Fv E w))} {T : Type} [CommRing T] [Algebra ℂ T]
    (a : (Level.triv ℂ (prodGL J)).Act T) (w : Pl E) (k : ℕ) (t : T) (h : AutomorphicCohomology.ActsAsSphericalHeckeOperator a w k t) :
    a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k)) ∈
      (Level.triv ℂ (prodGL J)).ideal := by
  rw [← dbl_map _ _ _ (heckeDoubleCoset_finite w k)]; exact h
end sph
end NormFunctor.LocalSphericalOperators
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing NumberField Polynomial
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.TrivialLevelPlacesOver
open NormFunctor.LocalSphericalOperators

theorem qw_eq_absNorm₂ {K : Type} [Field K] [NumberField K] (w : Pl K) : UnitarySimilitudeShimura.qw w = Ideal.absNorm w.asIdeal := by
  simp [UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem liesOver_of_over {L : Fld} [NumberField L] {w : Pl L} (v : UnitarySimilitudeShimura.Over L w) : TameTaylorWilesSystems.Ov w v.P :=
  ⟨v.max, v.ov.symm⟩

variable {L : Fld} [NumberField L] {m l : ℕ} [Fact l.Prime]

theorem charpoly_coeff_mem_subring (R : Subring (Ql l)) (M : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, M i j ∈ R) (n : ℕ) :
    M.charpoly.coeff n ∈ R := by
  let M' : Matrix (Fin m) (Fin m) R := fun i j => ⟨M i j, h i j⟩
  have e : M = M'.map R.subtype := by ext i j; rfl
  rw [e, Matrix.charpoly_map, Polynomial.coeff_map]
  exact (M'.charpoly.coeff n).2

theorem coeff_HP (ι : Ql l ≃+* ℂ) (R : Rep m (Ol l)) (w : Pl L) [IsCMField L] {s : Multiset ℂ} (hs : s.card = m)
    {P : Ideal Zb} {φ : G} (F : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R (UnitaryTraceFormula.NormalizedHeckePolynomial m w s)) (hφ : IsFrob L P φ) {k : ℕ} (hk : k ≤ m) :
    ι ((gen R φ⁻¹).val.charpoly.coeff (m - k)) =
      (-1) ^ k * ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ (k * (k - 1) / 2) * UnitaryTraceFormula.ev w m k s := by
  have e := F.2 φ hφ
  rw [UnitaryTraceFormula.HeckePolynomialLimits.HP_eq w hs (t := fun i => UnitaryTraceFormula.ev w m i s) (fun i _ => rfl)] at e
  have e2 := congrArg (fun P : ℂ[X] => P.coeff (m - k)) e
  simp only [Polynomial.coeff_map, UnitarySimilitudeShimura.Cg.hpoly_coeff _ _ _ hk] at e2
  rw [← qw_eq_absNorm₂]; exact e2

variable [IsCMField L]

theorem inv_natCast_mem_coeffIntegers {E : Cf l} {q : ℕ} (hq : IsUnit ((q : ℕ) : Ol l)) : ((q : Ql l))⁻¹ ∈ OE E := by
  refine Subring.mem_inf.2 ⟨?_, ?_⟩
  · show ((q : Ql l))⁻¹ ∈ E
    exact inv_mem (natCast_mem E q)
  · obtain ⟨u, hu⟩ := hq
    have e : ((q : Ql l))⁻¹ = ((u⁻¹ : (Ol l)ˣ) : Ol l) := by
      symm; apply eq_inv_of_mul_eq_one_left
      have := congrArg (fun x : Ol l => (x : Ql l)) (u.inv_mul)
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [← this, hu]; simp
    rw [e]; exact (((u⁻¹ : (Ol l)ˣ) : Ol l)).2

theorem seed_val {ι : Ql l ≃+* ℂ} {wt : (L →+* ℂ) → Fin m → ℤ} {π' : Cusp L (Fin m)} {J : NormFunctor.LvJ L m}
    {S : Finset (Pl L)} {R' : Rep m (Ol l)} {E : Cf l}
    (hm : 0 < m) (hs : NormFunctor.SeedAt ι wt π' J S R') (hE : ∀ g ∈ Gal L, ∀ i j, (gen R' g).val i j ∈ OE E)
    (w : Pl L) (hw : w ∉ S) (sph : (π'.loc w).Sph) (k : ℕ) (hk : k ≤ m) :
    ∃ o : OE E, ι (o : Ql l) = UnitaryTraceFormula.ev w m k (AutomorphicTensorProduct.sat (π'.loc w)) ∧ NormFunctor.IsHeckeEigenvalueOfRep R' w k (o : Ql l) := by
  have hc := sph_card π' hm w sph
  have hwl : w ∉ UnitaryTraceFormula.ovP L l := fun h => hw (hs.good.ell w h)
  set o := ι.symm (UnitaryTraceFormula.ev w m k (AutomorphicTensorProduct.sat (π'.loc w))) with ho
  have hT : NormFunctor.IsHeckeEigenvalueOfRep R' w k o := by
    intro P φ hP hφ
    apply ι.injective
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_neg, map_one,
      coeff_HP ι R' w hc (hs.mat w hw P hP) hφ hk, ho, ι.apply_symm_apply,
      ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  obtain ⟨v⟩ := UnitaryTraceFormula.HeckePolynomialLimits.ex_v (k := L) w
  have := v.max
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L v.P
  have e := hT v.P φ (liesOver_of_over v) hφ
  have hq : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : Ol l) := by rw [← qw_eq_absNorm₂]; exact AutomorphicCohomology.HeckeEigenvalueIntegrality.isUnit_qw_of_not_mem_ovP hwl
  have hq0 : ((Ideal.absNorm w.asIdeal : ℕ) : Ql l) ≠ 0 := by
    intro h0; apply hq.ne_zero; apply Subtype.ext; simpa using h0
  have e' : o = (((Ideal.absNorm w.asIdeal : ℕ) : Ql l))⁻¹ ^ (k * (k - 1) / 2) *
      ((-1) ^ k * (gen R' φ⁻¹).val.charpoly.coeff (m - k)) := by
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hq0)]; exact e
  have hφE : ∀ i j, (gen R' φ⁻¹).val i j ∈ OE E := hE _ ((Gal L).inv_mem hφ.1)
  refine ⟨⟨o, ?_⟩, ho ▸ ι.apply_symm_apply _, hT⟩
  rw [e']
  exact Subring.mul_mem _ (Subring.pow_mem _ (inv_natCast_mem_coeffIntegers hq) _)
    (Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _) (charpoly_coeff_mem_subring _ _ hφE _))

theorem lev_triv {J : NormFunctor.LvJ L m} {S : Finset (Pl L)} (h : NormFunctor.IsHyperspecialOutsideLevel l J S) : AutomorphicCohomology.IsProductLevelGL (Level.triv ℂ (prodGL J)) S :=
  ⟨⟨J, h.lev, rfl, h.off⟩, ⟨J, h.lev, h.off, fun x _ => rfl⟩⟩


theorem seedG_of : NormFunctor.C.EigenclassOfCuspForm := by
  intro hA L _ _ m l _ ι hm wt π' J S R' E V _ _ ρC aC hs hwt hsph hE
  choose y hy0 hyJ using hs.fix
  have hyK : ∀ w ∉ S, ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m), (π'.loc w).π z (y w) = y w := fun w hw z hz =>
    hyJ w z (by rw [hs.good.off w hw]; exact hz)
  obtain ⟨k, x, -, -, hx0, hxe⟩ := hA L m wt V ρC (Level.triv ℂ (prodGL J)) S _ aC hm hwt (lev_triv hs.good) π' y hs.wt
    fun w => ⟨hy0 w, fun z h => by
      rw [hyJ w z ((loc_mem_prod J w z).1 h)]
      show y w = ((1 : ℂˣ) : ℂ) • y w
      rw [Units.val_one, one_smul]⟩
  have key : ∀ i : NormFunctor.IxS m S, ∃ o : OE E, ι (o : Ql l) = UnitaryTraceFormula.ev i.1.1 m (i.2.val + 1) (AutomorphicTensorProduct.sat (π'.loc i.1.1)) ∧
      NormFunctor.IsHeckeEigenvalueOfRep R' i.1.1 (i.2.val + 1) (o : Ql l) := fun i =>
    seed_val hm hs hE i.1.1 i.1.2 ⟨y i.1.1, hy0 _, hyK _ i.1.2⟩ _ i.2.2
  choose θ' hθ hT using key
  refine ⟨θ', hT, k, x, hx0, fun i => ?_⟩
  have := hxe (MvPolynomial.X i) i.1.1 _ _ (spherical_operator_sub_local_mem_ideal aC i.1.1 (i.2.val + 1) _ (hsph i))
    (sph_ev π' hm i.1.1 (y i.1.1) (hy0 _) (hyK _ i.1.2) (i.2.val + 1) i.2.2)
  rw [this, hθ]; rfl
end NormFunctor.TrivialLevelPlacesOver
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.StableSubspaceSemisimple
section inv
variable {K : Type} [Field K] {n : ℕ}

def IsStableSubmodule₄ (H : Subgroup G) (T : G → Matrix (Fin n) (Fin n) K) (V : Submodule K (Fin n → K)) : Prop :=
  ∀ g ∈ H, ∀ v ∈ V, T g *ᵥ v ∈ V

variable {H : Subgroup G} {T : G → Matrix (Fin n) (Fin n) K}

theorem isStableSubmodule_sup {A B : Submodule K (Fin n → K)} (ha : IsStableSubmodule₄ H T A) (hb : IsStableSubmodule₄ H T B) : IsStableSubmodule₄ H T (A ⊔ B) := by
  intro g hg v hv
  obtain ⟨a, ha', b, hb', rfl⟩ := Submodule.mem_sup.1 hv
  rw [Matrix.mulVec_add]; exact Submodule.add_mem_sup (ha g hg a ha') (hb g hg b hb')

theorem isStableSubmodule_inf {A B : Submodule K (Fin n → K)} (ha : IsStableSubmodule₄ H T A) (hb : IsStableSubmodule₄ H T B) : IsStableSubmodule₄ H T (A ⊓ B) :=
  fun g hg v hv => ⟨ha g hg v hv.1, hb g hg v hv.2⟩

def IsRelativelySemisimple (H : Subgroup G) (T : G → Matrix (Fin n) (Fin n) K) (U : Submodule K (Fin n → K)) : Prop :=
  ∀ W ≤ U, IsStableSubmodule₄ H T W → ∃ C ≤ U, IsStableSubmodule₄ H T C ∧ W ⊓ C = ⊥ ∧ W ⊔ C = U

theorem semi_of_rel {U₁ U₂ : Submodule K (Fin n → K)} (hc : IsCompl U₁ U₂) (h1 : IsStableSubmodule₄ H T U₁) (h2 : IsStableSubmodule₄ H T U₂)
    (s1 : IsRelativelySemisimple H T U₁) (s2 : IsRelativelySemisimple H T U₂) (W : Submodule K (Fin n → K)) (hW : IsStableSubmodule₄ H T W) :
    ∃ C, IsStableSubmodule₄ H T C ∧ IsCompl W C := by
  obtain ⟨C₁, hC₁U, iC₁, d₁, e₁⟩ := s1 (W ⊓ U₁) inf_le_right (isStableSubmodule_inf hW h1)
  obtain ⟨C₂, hC₂U, iC₂, d₂, e₂⟩ := s2 ((W ⊔ U₁) ⊓ U₂) inf_le_right (isStableSubmodule_inf (isStableSubmodule_sup hW h1) h2)
  refine ⟨C₁ ⊔ C₂, isStableSubmodule_sup iC₁ iC₂, ⟨?_, ?_⟩⟩
  · rw [Submodule.disjoint_def]
    intro x hxW hxC
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Submodule.mem_sup.1 hxC
    have hc2W : c₂ ∈ (W ⊔ U₁) ⊓ U₂ := by
      refine Submodule.mem_inf.2 ⟨?_, hC₂U hc₂⟩
      have e : c₂ = (c₁ + c₂) + (-c₁) := by abel
      rw [e]; exact Submodule.add_mem_sup hxW (neg_mem (hC₁U hc₁))
    have z2 : c₂ = 0 := by
      have h := Submodule.mem_inf.2 ⟨hc2W, hc₂⟩
      rw [d₂] at h; exact (Submodule.mem_bot K).1 h
    subst z2
    rw [add_zero] at hxW ⊢
    have h := Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hxW, hC₁U hc₁⟩, hc₁⟩
    rw [d₁] at h; exact (Submodule.mem_bot K).1 h
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x ∈ U₁ ⊔ U₂ := by rw [hc.sup_eq_top]; trivial
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hx
    rw [← e₂] at hu₂
    obtain ⟨v, hv, c₂, hc₂, rfl⟩ := Submodule.mem_sup.1 hu₂
    obtain ⟨w, hw, u₁', hu₁', rfl⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 hv).1
    have hs : u₁ + u₁' ∈ U₁ := add_mem hu₁ hu₁'
    rw [← e₁] at hs
    obtain ⟨x₁, hx₁, c₁, hc₁, he⟩ := Submodule.mem_sup.1 hs
    have e : u₁ = x₁ + c₁ - u₁' := eq_sub_of_add_eq he.symm
    have e' : u₁ + (w + u₁' + c₂) = (w + x₁) + (c₁ + c₂) := by rw [e]; abel
    rw [e']
    exact Submodule.add_mem_sup (add_mem hw (Submodule.mem_inf.1 hx₁).1) (Submodule.add_mem_sup hc₁ hc₂)

theorem rel_of_map {a : ℕ} {R : G → Matrix (Fin a) (Fin a) K} (j : (Fin a → K) →ₗ[K] (Fin n → K))
    (hint : ∀ g ∈ H, ∀ v, T g *ᵥ j v = j (R g *ᵥ v))
    (hs : ∀ V : Submodule K (Fin a → K), (∀ g ∈ H, ∀ v ∈ V, R g *ᵥ v ∈ V) →
      ∃ V', (∀ g ∈ H, ∀ v ∈ V', R g *ᵥ v ∈ V') ∧ IsCompl V V') :
    IsRelativelySemisimple H T (LinearMap.range j) ∧ IsStableSubmodule₄ H T (LinearMap.range j) := by
  refine ⟨fun W hWU hW => ?_, fun g hg x hx => ?_⟩
  · obtain ⟨V', iV', hcV⟩ := hs (W.comap j) fun g hg v hv => by
      show j (R g *ᵥ v) ∈ W
      rw [← hint g hg]; exact hW g hg _ hv
    refine ⟨V'.map j, LinearMap.map_le_range, ?_, ?_, ?_⟩
    · intro g hg x hx
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
      rw [hint g hg]; exact Submodule.mem_map_of_mem (iV' g hg c hc)
    · rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxW, hxC⟩ := Submodule.mem_inf.1 hx
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hxC
      have h : c ∈ W.comap j ⊓ V' := Submodule.mem_inf.2 ⟨hxW, hc⟩
      rw [hcV.inf_eq_bot] at h
      rw [(Submodule.mem_bot K).1 h, map_zero]; exact Submodule.zero_mem _
    · refine le_antisymm (sup_le hWU LinearMap.map_le_range) ?_
      rintro x ⟨v, rfl⟩
      have hv : v ∈ W.comap j ⊔ V' := by rw [hcV.sup_eq_top]; trivial
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]; exact Submodule.add_mem_sup hp (Submodule.mem_map_of_mem hq)
  · obtain ⟨v, rfl⟩ := hx
    rw [hint g hg]; exact LinearMap.mem_range_self _ _
end inv

end NormFunctor.StableSubspaceSemisimple
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.BlockSumSubspaces
open NormFunctor.StableSubspaceSemisimple

section mat
variable {a b : ℕ}

def finBlockDiagonal {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 N)

theorem finBlockDiagonal_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (M : Matrix (Fin a) (Fin a) R)
    (N : Matrix (Fin b) (Fin b) R) : (finBlockDiagonal M N).map f = finBlockDiagonal (M.map f) (N.map f) := by
  ext i j
  simp only [finBlockDiagonal, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  generalize finSumFinEquiv.symm i = s
  generalize finSumFinEquiv.symm j = t
  cases s <;> cases t <;> simp

theorem finBlockDiagonal_trace {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) :
    (finBlockDiagonal M N).trace = M.trace + N.trace := by
  simp only [finBlockDiagonal, Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp

def leftInclusionFin (K : Type) [Field K] (a b : ℕ) : (Fin a → K) →ₗ[K] (Fin (a + b) → K) where
  toFun u i := Sum.elim u (0 : Fin b → K) (finSumFinEquiv.symm i)
  map_add' u v := funext fun i => by
    simp only [Pi.add_apply]; generalize finSumFinEquiv.symm i = s; cases s <;> simp
  map_smul' c u := funext fun i => by
    simp only [Pi.smul_apply, RingHom.id_apply]; generalize finSumFinEquiv.symm i = s; cases s <;> simp
def jR (K : Type) [Field K] (a b : ℕ) : (Fin b → K) →ₗ[K] (Fin (a + b) → K) where
  toFun u i := Sum.elim (0 : Fin a → K) u (finSumFinEquiv.symm i)
  map_add' u v := funext fun i => by
    simp only [Pi.add_apply]; generalize finSumFinEquiv.symm i = s; cases s <;> simp
  map_smul' c u := funext fun i => by
    simp only [Pi.smul_apply, RingHom.id_apply]; generalize finSumFinEquiv.symm i = s; cases s <;> simp
variable {K : Type} [Field K]

theorem finInclLeft_apply (u : Fin a → K) (i : Fin (a + b)) : leftInclusionFin K a b u i = Sum.elim u (0 : Fin b → K) (finSumFinEquiv.symm i) := rfl
theorem finInclRight_apply (u : Fin b → K) (i : Fin (a + b)) : jR K a b u i = Sum.elim (0 : Fin a → K) u (finSumFinEquiv.symm i) := rfl

theorem finBlockDiagonal_mulVec_inl (M : Matrix (Fin a) (Fin a) K) (N : Matrix (Fin b) (Fin b) K) (u : Fin a → K) :
    finBlockDiagonal M N *ᵥ leftInclusionFin K a b u = leftInclusionFin K a b (M *ᵥ u) := by
  have e : (leftInclusionFin K a b u) ∘ finSumFinEquiv = Sum.elim u (0 : Fin b → K) := funext fun s => by simp [finInclLeft_apply]
  rw [finBlockDiagonal, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, e, Matrix.fromBlocks_mulVec]
  funext i
  simp only [Function.comp_apply, finInclLeft_apply]
  generalize finSumFinEquiv.symm i = s
  cases s <;> simp [Function.comp_def, Matrix.mulVec, dotProduct]

theorem finBlockDiagonal_mulVec_inr (M : Matrix (Fin a) (Fin a) K) (N : Matrix (Fin b) (Fin b) K) (u : Fin b → K) :
    finBlockDiagonal M N *ᵥ jR K a b u = jR K a b (N *ᵥ u) := by
  have e : (jR K a b u) ∘ finSumFinEquiv = Sum.elim (0 : Fin a → K) u := funext fun s => by simp [finInclRight_apply]
  rw [finBlockDiagonal, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, e, Matrix.fromBlocks_mulVec]
  funext i
  simp only [Function.comp_apply, finInclRight_apply]
  generalize finSumFinEquiv.symm i = s
  cases s <;> simp [Function.comp_def, Matrix.mulVec, dotProduct]

theorem compl_LR : IsCompl (LinearMap.range (leftInclusionFin K a b)) (LinearMap.range (jR K a b)) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨u, rfl⟩ ⟨v, hv⟩
    have hu : u = 0 := funext fun k => by
      have := congrFun hv (finSumFinEquiv (Sum.inl k))
      simp only [finInclLeft_apply, finInclRight_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply] at this
      exact this.symm
    rw [hu, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have e : x = leftInclusionFin K a b (fun k => x (finSumFinEquiv (Sum.inl k))) + jR K a b (fun k => x (finSumFinEquiv (Sum.inr k))) := by
      funext i
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
      cases s <;> simp [finInclLeft_apply, finInclRight_apply]
    rw [e]; exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

theorem range_jL_ne_bot (ha : 0 < a) : LinearMap.range (leftInclusionFin K a b) ≠ ⊥ := by
  intro h
  have : leftInclusionFin K a b (fun _ => 1) ∈ LinearMap.range (leftInclusionFin K a b) := LinearMap.mem_range_self _ _
  rw [h, Submodule.mem_bot] at this
  have := congrFun this (finSumFinEquiv (Sum.inl ⟨0, ha⟩))
  simp only [finInclLeft_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply] at this
  exact one_ne_zero this

theorem range_jL_ne_top (hb : 0 < b) : LinearMap.range (leftInclusionFin K a b) ≠ ⊤ := by
  intro h
  have : jR K a b (fun _ => 1) ∈ LinearMap.range (leftInclusionFin K a b) := by rw [h]; trivial
  obtain ⟨u, hu⟩ := this
  have := congrFun hu (finSumFinEquiv (Sum.inr ⟨0, hb⟩))
  simp only [finInclLeft_apply, finInclRight_apply, Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply] at this
  exact zero_ne_one this
end mat

end NormFunctor.BlockSumSubspaces
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.DirectSumSemisimple
open NormFunctor.StableSubspaceSemisimple NormFunctor.BlockSumSubspaces

section iso
variable {m : ℕ} {A : Type} [Field A] {H : Subgroup G}

theorem iso_symm {r r' : Rep m A} (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

theorem irr_of_iso {r r' : Rep m A} (h : Iso H r r') (h' : Irr H r') : Irr H r := by
  intro V hV
  obtain ⟨X, hX⟩ := h
  have inj : ∀ u v : Fin m → A, X.val *ᵥ u = X.val *ᵥ v → u = v := fun u v e => by
    have := congrArg (fun x => (X⁻¹).val *ᵥ x) e
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using this
  have hs : ∀ g ∈ H, ∀ v ∈ V.map (Matrix.mulVecLin X.val), (r' g).val *ᵥ v ∈ V.map (Matrix.mulVecLin X.val) := by
    rintro g hg _ ⟨u, hu, rfl⟩
    refine ⟨(r g).val *ᵥ u, hV g hg u hu, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, Units.inv_mul,
      mul_one, ← Matrix.mulVec_mulVec]
  rcases h' _ hs with h0 | h1
  · left
    rw [eq_bot_iff]
    intro v hv
    have : X.val *ᵥ v ∈ V.map (Matrix.mulVecLin X.val) := ⟨v, hv, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact inj v 0 (by rw [this, Matrix.mulVec_zero])
  · right
    rw [eq_top_iff]
    intro v _
    have : X.val *ᵥ v ∈ V.map (Matrix.mulVecLin X.val) := by rw [h1]; trivial
    obtain ⟨u, hu, e⟩ := this
    rwa [← inj u v e]
end iso

variable {l : ℕ} [Fact l.Prime] {a b : ℕ}

def directSumRep (r : Rep a (Ol l)) (s : Rep b (Ol l)) : Rep (a + b) (Ol l) := fun g => AutomorphicCohomology.blockDiagonalGL a b (r g, s g)

theorem val_directSumRep (r : Rep a (Ol l)) (s : Rep b (Ol l)) (g : G) :
    (directSumRep r s g).val = finBlockDiagonal (r g).val (s g).val := rfl

theorem gen_directSumRep (r : Rep a (Ol l)) (s : Rep b (Ol l)) (g : G) :
    (gen (directSumRep r s) g).val = finBlockDiagonal (gen r g).val (gen s g).val := by
  show (directSumRep r s g).val.map _ = _
  rw [val_directSumRep, finBlockDiagonal_map]; rfl

theorem trace_directSumRep (r : Rep a (Ol l)) (s : Rep b (Ol l)) (g : G) :
    (gen (directSumRep r s) g).val.trace = (gen r g).val.trace + (gen s g).val.trace := by
  rw [gen_directSumRep, finBlockDiagonal_trace]

theorem continuous_finBlockDiagonal : Continuous fun x : Matrix (Fin a) (Fin a) (Ql l) × Matrix (Fin b) (Fin b) (Ql l) => finBlockDiagonal x.1 x.2 := by
  simp only [finBlockDiagonal, Matrix.reindex_apply]
  refine Continuous.matrix_submatrix ?_ _ _
  exact Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const continuous_snd

theorem rep_directSumRep {H : Subgroup G} {r : Rep a (Ol l)} {s : Rep b (Ol l)} (hr : IsRep H r) (hs : IsRep H s) :
    IsRep H (directSumRep r s) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · show AutomorphicCohomology.blockDiagonalGL a b (r (x * y), s (x * y)) = AutomorphicCohomology.blockDiagonalGL a b (r x, s x) * AutomorphicCohomology.blockDiagonalGL a b (r y, s y)
    rw [← map_mul, hr.1 x hx y hy, hs.1 x hx y hy]; rfl
  · simp only [gen_directSumRep]
    exact continuous_finBlockDiagonal.comp_continuousOn (hr.2.prodMk hs.2)

theorem semi_directSumRep {H : Subgroup G} {r : Rep a (Ol l)} {s : Rep b (Ol l)} (hr : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r))
    (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen s)) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen (directSumRep r s)) := by
  intro V hV
  have hL := rel_of_map (T := fun g => (gen (directSumRep r s) g).val) (R := fun g => (gen r g).val) (leftInclusionFin _ a b)
    (fun g hg u => by rw [gen_directSumRep]; exact finBlockDiagonal_mulVec_inl _ _ u) hr
  have hR := rel_of_map (T := fun g => (gen (directSumRep r s) g).val) (R := fun g => (gen s g).val) (jR _ a b)
    (fun g hg u => by rw [gen_directSumRep]; exact finBlockDiagonal_mulVec_inr _ _ u) hs
  exact semi_of_rel compl_LR hL.2 hR.2 hL.1 hR.1 V hV

theorem not_irr {H : Subgroup G} (r : Rep a (Ol l)) (s : Rep b (Ol l)) (ha : 0 < a) (hb : 0 < b) :
    ¬ Irr H (gen (directSumRep r s)) := by
  intro h
  rcases h (LinearMap.range (leftInclusionFin _ a b)) (by
    rintro g hg _ ⟨u, rfl⟩
    rw [gen_directSumRep, finBlockDiagonal_mulVec_inl]; exact LinearMap.mem_range_self _ _) with h0 | h1
  · exact range_jL_ne_bot ha h0
  · exact range_jL_ne_top hb h1

end NormFunctor.DirectSumSemisimple
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.BadPlacesFrobenius
open NormFunctor.LocalSphericalOperators NormFunctor.TrivialLevelPlacesOver

section pl
variable {L : Fld} [NumberField L]

theorem pt_v {w : Pl L} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) (hP : P.IsMaximal) : (PolarisedDeformation.pt L P hP).v = w :=
  IsDedekindDomain.HeightOneSpectrum.ext h.2

theorem residueCard_eq_absNorm₈ {w : Pl L} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) : GaloisComparison.qq L P = Ideal.absNorm w.asIdeal := by
  rw [← qw_eq_absNorm₂]; unfold GaloisComparison.qq UnitarySimilitudeShimura.qw; rw [h.2]

theorem nat_mem {w : Pl L} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) {p : ℕ} (hp : (p : Zb) ∈ P) : (p : 𝓞 L) ∈ w.asIdeal := by
  rw [← h.2]; show algebraMap (𝓞 L) Zb (p : 𝓞 L) ∈ P; rwa [map_natCast]

theorem natCast_notMem_of_not_over {l : ℕ} {w : Pl L} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) (hw : w ∉ UnitaryTraceFormula.ovP L l) : (l : Zb) ∉ P :=
  fun hl => hw (nat_mem h hl)

def placesOverPrimes (L : Fld) [NumberField L] (B : Finset ℕ) : Set (Pl L) := {w | ∃ p ∈ B, (p : 𝓞 L) ∈ w.asIdeal ∧ p ≠ 0}

theorem placesOverPrimes_finite (B : Finset ℕ) : (placesOverPrimes L B).Finite := by
  have hf : ∀ p ∈ B.filter (· ≠ 0), {w : Pl L | w.asIdeal ∣ Ideal.span {(p : 𝓞 L)}}.Finite := fun p hp =>
    Ideal.finite_factors (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast (Finset.mem_filter.1 hp).2)
  refine Set.Finite.subset (Set.Finite.biUnion (B.filter (· ≠ 0)).finite_toSet hf) ?_
  rintro w ⟨p, hpB, hpw, hp0⟩
  refine Set.mem_biUnion (x := p) (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hpB, hp0⟩)) ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hpw

theorem off_of_frob {l : ℕ} [Fact l.Prime] {B : Finset ℕ} {w w' : Pl L} {P P' : Ideal Zb} {φ : G}
    (h : TameTaylorWilesSystems.Ov w P) (h' : TameTaylorWilesSystems.Ov w' P') (hl : (l : Zb) ∉ P) (hl' : (l : Zb) ∉ P') (hφ : IsFrob L P φ)
    (hφ' : IsFrob L P' φ) (hw : w ∉ placesOverPrimes L B) : Off B P' := by
  intro p hpB hp hpP
  have e1 := LocalLiftingRing.B.eps_frob h.1 hl hφ
  have e2 := LocalLiftingRing.B.eps_frob h'.1 hl' hφ'
  have e : GaloisComparison.qq L P = GaloisComparison.qq L P' := by exact_mod_cast e1.symm.trans e2
  rw [residueCard_eq_absNorm₈ h, residueCard_eq_absNorm₈ h'] at e
  have hpw' := nat_mem h' hpP
  have hd : Ideal.absNorm w'.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 L) := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hpw')
    rwa [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap,
      Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 hd
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact w'.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 (by simpa using hi))
  apply hw
  refine ⟨p, hpB, ?_, hp.ne_zero⟩
  have := Ideal.absNorm_mem w.asIdeal
  rw [e, hi, Nat.cast_pow] at this
  exact w.isPrime.mem_of_pow_mem _ this
end pl

end NormFunctor.BadPlacesFrobenius
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace NormFunctor.HeckePolynomialTraces
open NormFunctor.LocalSphericalOperators NormFunctor.TrivialLevelPlacesOver NormFunctor.DirectSumSemisimple NormFunctor.BadPlacesFrobenius

variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime]

theorem qv_cast_eq_absNorm (w : Pl L) : (SymplecticTransfer.qv w : ℂ) = ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) := by
  simp [SymplecticTransfer.qv]

theorem qv_cast_ne_zero₂ (w : Pl L) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'

theorem tr_hp (ι : Ql l ≃+* ℂ) {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) (Ql l)) (s : Multiset ℂ) (hs : s.card = n)
    (c : ℂ) (e : M.charpoly.map ι.toRingHom = (s.map fun α => X - C (c * α)).prod) :
    ι M.trace = c * s.sum := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have e2 : ι (M.charpoly.coeff (n - 1)) = ((s.map (c * ·)).map fun a => X - C a).prod.coeff (n - 1) := by
    rw [Multiset.map_map]
    have := congrArg (fun P : ℂ[X] => P.coeff (n - 1)) e
    simp only [Polynomial.coeff_map] at this
    exact this
  have hc : 0 < (s.map (c * ·)).card := by rw [Multiset.card_map, hs]; exact hn
  rw [show n - 1 = (s.map (c * ·)).card - 1 by rw [Multiset.card_map, hs],
    Polynomial.multiset_prod_X_sub_C_coeff_card_pred _ hc, Multiset.card_map, hs] at e2
  rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, map_neg, e2, neg_neg, Multiset.sum_map_mul_left,
    Multiset.map_id']

theorem one_form (hG : NormFunctor.GalAe) (ι : Ql l ≃+* ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (π : Cusp L (Fin n))
    (hra : (π.twAbs (((m : ℂ) - n) / 2)).IsRegularAlgebraic) :
    ∃ (r : Rep n (Ol l)) (B : Finset ℕ), IsRep (Gal L) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r) ∧
      ∀ (w : Pl L) (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → Off B P → (π.loc w).Sph → IsFrob L P φ →
        ι ((gen r φ⁻¹).val.trace) = (SymplecticTransfer.qv w : ℂ) ^ (((m - 1 : ℕ) : ℂ) / 2) * (AutomorphicTensorProduct.sat (π.loc w)).sum := by
  set z : ℂ := ((m : ℂ) - n) / 2 + ((-((m : ℤ) - n) : ℤ) : ℂ) with hz
  have hra2 : (π.twAbs z).IsRegularAlgebraic := by
    have := AutomorphicCohomology.SatakeIntegralityIsobaric.regularAlgebraic_twAbs_int _ hn (-((m : ℤ) - n)) hra
    rwa [AutomorphicRepresentationsGL.twAbs_add] at this
  obtain ⟨r, hs, hrep, B, hB⟩ := hG L n l ι hn _ hra2
  refine ⟨r, B, hrep, hs, fun w P φ hOv hoff sph hφ => ?_⟩
  obtain ⟨-, F⟩ := hB P hOv.1 hoff
  have e := F.2 φ hφ
  have sph2 : ((π.twAbs z).loc w).Sph := AutomorphicTensorProduct.Sl.sph_abs z sph
  have hc : (AutomorphicTensorProduct.sat ((π.twAbs z).loc w)).card = n := sph_card _ hn w sph2
  unfold AutomorphyLifting.E.hp at e
  rw [pt_v hOv hOv.1] at e
  rw [tr_hp ι hn _ _ hc _ e, TwistedTraceFormula.S.twSat L n π z w hn sph, Multiset.sum_map_mul_right, residueCard_eq_absNorm₈ hOv, ← qv_cast_eq_absNorm,
    Multiset.map_id', mul_comm (Multiset.sum _) _, ← mul_assoc, ← Complex.cpow_add _ _ (qv_cast_ne_zero₂ w)]
  congr 2
  rw [hz]
  have e1 : ((n - 1 : ℕ) : ℂ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have e2 : ((m - 1 : ℕ) : ℂ) = m - 1 := by rw [Nat.cast_sub hm]; simp
  simp only [AutomorphyLifting.E.hf, Int.cast_natCast, e1, e2]
  push_cast; ring

end NormFunctor.HeckePolynomialTraces
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace NormFunctor.IsobaricSumRepresentation
open NormFunctor.LocalSphericalOperators NormFunctor.TrivialLevelPlacesOver NormFunctor.DirectSumSemisimple NormFunctor.BadPlacesFrobenius NormFunctor.HeckePolynomialTraces

variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime]

def IsoRep (ι : Ql l ≃+* ℂ) (m : ℕ) (B : AutomorphicTensorProduct.Isob L) (n : ℕ) : Prop :=
  ∃ (A : Rep n (Ol l)) (Bad : Finset ℕ), IsRep (Gal L) A ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen A) ∧
    ∀ (w : Pl L) (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → Off Bad P → AutomorphicTensorProduct.SphI B w → IsFrob L P φ →
      ι ((gen A φ⁻¹).val.trace) = (SymplecticTransfer.qv w : ℂ) ^ (((m - 1 : ℕ) : ℂ) / 2) * (AutomorphicTensorProduct.satI B w).sum

theorem off_union {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B P ∧ Off B' P :=
  ⟨fun p hp => h p (Finset.mem_union_left _ hp), fun p hp => h p (Finset.mem_union_right _ hp)⟩

theorem iso_zero (ι : Ql l ≃+* ℂ) (m : ℕ) : IsoRep (L := L) ι m 0 0 := by
  refine ⟨fun _ => 1, ∅, ⟨fun a _ b _ => (mul_one _).symm, continuousOn_const⟩, fun V hV => ?_, fun w P φ _ _ _ _ => ?_⟩
  · refine ⟨⊥, fun g _ v _ => by rw [Subsingleton.elim (_ *ᵥ v) 0]; exact zero_mem _, ?_⟩
    rw [Subsingleton.elim V ⊤]; exact isCompl_top_bot
  · simp [AutomorphicTensorProduct.satI, Matrix.trace]

theorem iso_rep (hG : NormFunctor.GalAe) (ι : Ql l ≃+* ℂ) {m : ℕ} (hm : 0 < m) (B : AutomorphicTensorProduct.Isob L)
    (hB : ∀ π ∈ B, (π.f.twAbs (((m : ℂ) - π.rk) / 2)).IsRegularAlgebraic) : IsoRep ι m B (AutomorphicTensorProduct.rank B) := by
  induction B using Multiset.induction_on with
  | empty => simpa [AutomorphicTensorProduct.rank] using iso_zero ι m
  | cons π B ih =>
    obtain ⟨A, Bad, hA, hAs, hAt⟩ := ih fun π' h => hB π' (Multiset.mem_cons_of_mem h)
    obtain ⟨r, Br, hr, hrs, hrt⟩ := one_form hG ι hm π.2 π.f (hB π (Multiset.mem_cons_self _ _))
    have e : AutomorphicTensorProduct.rank (π ::ₘ B) = π.rk + AutomorphicTensorProduct.rank B := by simp [AutomorphicTensorProduct.rank]
    rw [e]
    refine ⟨directSumRep r A, Br ∪ Bad, rep_directSumRep hr hA, semi_directSumRep hrs hAs, fun w P φ hOv hoff hsph hφ => ?_⟩
    have hs1 : (π.f.loc w).Sph := hsph π (Multiset.mem_cons_self _ _)
    have hs2 : AutomorphicTensorProduct.SphI B w := fun π' h => hsph π' (Multiset.mem_cons_of_mem h)
    rw [trace_directSumRep, map_add, hrt w P φ hOv (off_union hoff).1 hs1 hφ, hAt w P φ hOv (off_union hoff).2 hs2 hφ,
      ← mul_add]
    congr 1
    simp only [AutomorphicTensorProduct.satI, Multiset.cons_bind, Multiset.sum_add]

theorem ev_one (w : Pl L) (m : ℕ) (s : Multiset ℂ) :
    UnitaryTraceFormula.ev w m 1 s = (SymplecticTransfer.qv w : ℂ) ^ (((m - 1 : ℕ) : ℂ) / 2) * s.sum := by
  simp [UnitaryTraceFormula.ev, Multiset.esymm, Multiset.powersetCard_one]

theorem rank_pos {B : AutomorphicTensorProduct.Isob L} {π : AutomorphicTensorProduct.CF L} (h : π ∈ B) : 0 < AutomorphicTensorProduct.rank B :=
  lt_of_lt_of_le π.2 (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem AutomorphicTensorProduct.CF.rk h))

theorem not_isoS_of_frobenius_traces (hG : NormFunctor.GalAe) {ι : Ql l ≃+* ℂ} {m : ℕ} (hm : 0 < m) {S : Finset (Pl L)}
    (hS : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S) {R₀ : Rep m (Ol l)} {c : ℕ} {E₀ L₁ : Fld} (hψ : NormFunctor.IsCyclotomicCongruenceField l m c L E₀ L₁)
    (hR : IsRep (Gal L) R₀) (hI : Irr (Gal L) (gen R₀)) (cf : Pl L → ℕ → ℂ)
    (htr : ∀ w ∈ NormFunctor.heckeComparisonPlaces₂ l c E₀ L, w ∉ S → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
      ∃ (w' : Pl L) (P' : Ideal Zb), w' ∉ S ∧ TameTaylorWilesSystems.Ov w' P' ∧ IsFrob L P' φ ∧ ι ((gen R₀ φ⁻¹).val.trace) = cf w' 1) :
    ¬ AutomorphicCohomology.IsIsobaricEigensystem m 2 S cf := by
  rintro ⟨B, hcard, hrank, hra, hsph⟩
  obtain ⟨π, hπ⟩ := Multiset.card_pos_iff_exists_mem.1 (lt_of_lt_of_le two_pos hcard)
  obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hπ
  have hB' : 0 < Multiset.card B' := by rw [Multiset.card_cons] at hcard; omega
  obtain ⟨π', hπ'⟩ := Multiset.card_pos_iff_exists_mem.1 hB'
  have e : π.rk + AutomorphicTensorProduct.rank B' = m := by rw [← hrank]; simp [AutomorphicTensorProduct.rank]
  obtain ⟨r, Br, hr, hrs, hrt⟩ := one_form hG ι hm π.2 π.f (hra π (Multiset.mem_cons_self _ _))
  obtain ⟨A, Bad, hA, hAs, hAt⟩ := iso_rep hG ι hm B' fun x h => hra x (Multiset.mem_cons_of_mem h)
  subst e
  have hiso := hψ.div (directSumRep r A) R₀ (rep_directSumRep hr hA) hR (semi_directSumRep hrs hAs) (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ hI) ?_
  · exact not_irr r A π.2 (rank_pos hπ') (irr_of_iso hiso hI)
  · refine ((S.finite_toSet.union (placesOverPrimes_finite (Br ∪ Bad))).eventually_cofinite_notMem).mono
      fun w hw hcmp P φ hOv hφ => ?_
    have hwS : w ∉ S := fun h => hw (Or.inl h)
    have hwB : w ∉ placesOverPrimes L (Br ∪ Bad) := fun h => hw (Or.inr h)
    obtain ⟨w', P', hw'S, hOv', hφ', htr'⟩ := htr w hcmp hwS P φ hOv hφ
    have hoff := off_of_frob hOv hOv' (natCast_notMem_of_not_over hOv fun h => hwS (hS w h)) (natCast_notMem_of_not_over hOv' fun h => hw'S (hS w' h))
      hφ hφ' hwB
    obtain ⟨hsp, hcf⟩ := hsph w' hw'S
    apply ι.injective
    rw [htr', hcf 1 (Finset.mem_Icc.2 ⟨le_refl _, hm⟩), ev_one, trace_directSumRep, map_add,
      hrt w' P' φ hOv' (off_union hoff).1 (hsp π (Multiset.mem_cons_self _ _)) hφ',
      hAt w' P' φ hOv' (off_union hoff).2 (fun x h => hsp x (Multiset.mem_cons_of_mem h)) hφ', ← mul_add]
    congr 1
    simp only [AutomorphicTensorProduct.satI, Multiset.cons_bind, Multiset.sum_add]

end NormFunctor.IsobaricSumRepresentation
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.EigensystemConclusion
open NormFunctor.LocalSphericalOperators NormFunctor.TrivialLevelPlacesOver NormFunctor.DirectSumSemisimple NormFunctor.BadPlacesFrobenius NormFunctor.HeckePolynomialTraces NormFunctor.IsobaricSumRepresentation

theorem endG_of : NormFunctor.C.IrreducibleEigenclassIsCuspidal := by
  intro hA2o hG L _ _ m l _ ι hm wt J S R₀ E₀ L₁ c V _ _ ρC aC θ j x hgood hwt hsph hψ hR hI hx0 hxe htr
  set θh : MvPolynomial (NormFunctor.IxS m S) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval fun i => ι (θ i) with hθh
  have hX : ∀ i, θh (MvPolynomial.X i) = ι (θ i) := fun i => by rw [hθh, MvPolynomial.aeval_X]
  have hall : ∀ t : MvPolynomial (NormFunctor.IxS m S) ℂ, t • x = algebraMap ℂ (MvPolynomial (NormFunctor.IxS m S) ℂ) (θh t) • x := by
    intro t
    induction t using MvPolynomial.induction_on with
    | C a => simp [hθh, MvPolynomial.algebraMap_eq]
    | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add, add_smul]
    | mul_X p i hp =>
      rw [mul_comm p, mul_smul, hp, ← mul_smul, mul_comm (MvPolynomial.X i), mul_smul, hxe i, ← mul_smul, map_mul,
        map_mul, hX, MvPolynomial.algebraMap_eq, mul_comm]
  let sf : Pl L → ℕ → MvPolynomial (NormFunctor.IxS m S) ℂ := fun v k =>
    if h : v ∉ S ∧ 1 ≤ k ∧ k ≤ m then MvPolynomial.X (⟨v, h.1⟩, ⟨k - 1, by omega⟩) else 0
  have hsf : ∀ v ∉ S, ∀ k ∈ Finset.Icc 1 m, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC v k (sf v k) := by
    intro v hv k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    have := hsph (⟨v, hv⟩, ⟨k - 1, by omega⟩)
    simp only [sf, dif_pos (⟨hv, h1, h2⟩ : v ∉ S ∧ 1 ≤ k ∧ k ≤ m)]
    convert this using 2; simp; omega
  have hsf1 : ∀ i : NormFunctor.IxS m S, i.2.val = 0 → θh (sf i.1.1 1) = ι (θ i) := by
    intro i hi
    simp only [sf, dif_pos (⟨i.1.2, le_refl 1, hm⟩ : i.1.1 ∉ S ∧ 1 ≤ 1 ∧ 1 ≤ m), hX]
    congr 2
    exact Prod.ext rfl (Fin.ext (by simp [hi]))
  have hnot := not_isoS_of_frobenius_traces hG hm hgood.ell hψ hR hI (fun v k => θh (sf v k)) fun w hcmp hwS P φ hOv hφ => by
    obtain ⟨i, P', hi0, hOv', hφ', htr'⟩ := htr w hcmp hwS P φ hOv hφ
    exact ⟨i.1.1, P', i.1.2, hOv', hφ', by rw [htr', hsf1 i hi0]⟩
  obtain ⟨hrg, Pi, hWt, hLoc⟩ := hA2o L m wt V ρC (Level.triv ℂ (prodGL J)) S _ aC hm hwt (lev_triv hgood) θh sf j x
    hsf hx0 hall hnot
  have hfix : NormFunctor.HasLocalFixedVectors Pi J := fun w => by
    obtain ⟨y, hy0, hy1, -⟩ := hLoc w
    exact ⟨y, hy0, fun z hz => by
      rw [hy1 z ((loc_mem_prod J w z).2 hz)]
      show ((1 : ℂˣ) : ℂ) • y = y
      rw [Units.val_one, one_smul]⟩
  have hev : ∀ i : NormFunctor.IxS m S, (Pi.loc i.1.1).Sph ∧
      UnitaryTraceFormula.ev i.1.1 m (i.2.val + 1) (AutomorphicTensorProduct.sat (Pi.loc i.1.1)) = ι (θ i) := by
    intro i
    obtain ⟨y, hy0, hy1, hy2⟩ := hLoc i.1.1
    have hyK : ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin m), (Pi.loc i.1.1).π z y = y := fun z hz => by
      rw [hy1 z ((loc_mem_prod J _ z).2 (by rw [hgood.off _ i.1.2]; exact hz))]
      show ((1 : ℂˣ) : ℂ) • y = y
      rw [Units.val_one, one_smul]
    refine ⟨⟨y, hy0, hyK⟩, ?_⟩
    have := hy2 (MvPolynomial.X i) _ (spherical_operator_sub_local_mem_ideal aC i.1.1 (i.2.val + 1) _ (hsph i))
    rw [sph_ev Pi hm i.1.1 y hy0 hyK _ i.2.2, hX] at this
    exact smul_left_injective ℂ hy0 this
  obtain ⟨r, hrs, hrep, Bad, hB⟩ := hG L m l ι hm Pi ⟨wt, hWt⟩
  have hiso := hψ.div r R₀ hrep hR hrs (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ hI) ?_
  · exact ⟨hrg, Pi, hWt, hfix, hR, Bad, fun P hP hoff =>
      ⟨(hB P hP hoff).1, UnitaryTraceFormula.HeckePolynomialLimits.frob_iso ι (iso_symm hiso) (hB P hP hoff).2⟩⟩
  · refine ((S.finite_toSet.union (placesOverPrimes_finite Bad)).eventually_cofinite_notMem).mono
      fun w hw hcmp P φ hOv hφ => ?_
    have hwS : w ∉ S := fun h => hw (Or.inl h)
    have hwB : w ∉ placesOverPrimes L Bad := fun h => hw (Or.inr h)
    obtain ⟨i, P', hi0, hOv', hφ', htr'⟩ := htr w hcmp hwS P φ hOv hφ
    have hoff := off_of_frob hOv hOv' (natCast_notMem_of_not_over hOv fun h => hwS (hgood.ell w h))
      (natCast_notMem_of_not_over hOv' fun h => i.1.2 (hgood.ell _ h)) hφ hφ' hwB
    obtain ⟨-, F⟩ := hB P' hOv'.1 hoff
    have e := F.2 φ hφ'
    unfold AutomorphyLifting.E.hp at e
    rw [pt_v hOv' hOv'.1] at e
    obtain ⟨sph, hev'⟩ := hev i
    apply ι.injective
    rw [htr', ← hev', tr_hp ι hm _ _ (sph_card Pi hm _ sph) _ e, residueCard_eq_absNorm₈ hOv', ← qv_cast_eq_absNorm, hi0, zero_add, ev_one]
    simp only [AutomorphyLifting.E.hf, Int.cast_natCast]

end NormFunctor.EigensystemConclusion
end
end
section

namespace NormFunctor.C

theorem seedG_holds : NormFunctor.C.EigenclassOfCuspForm := NormFunctor.TrivialLevelPlacesOver.seedG_of

theorem endG_holds₂ : NormFunctor.C.IrreducibleEigenclassIsCuspidal := NormFunctor.EigensystemConclusion.endG_of

end NormFunctor.C
end
