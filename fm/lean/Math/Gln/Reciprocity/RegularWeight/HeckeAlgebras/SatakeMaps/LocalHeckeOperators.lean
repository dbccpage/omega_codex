import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LocalEmbeddings
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviImageOfLevel
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalHeckeOperators
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem cmp_loc (w : Pl E) (x : GL (Fin N) (Fv E w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin N) (Fv E w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : GLa E N} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin N) (Fv E w) => x.val a b) (h w))
theorem comm_of {w : Pl E} {y : GLa E N} (hy : localComponentGL w y = 1) (h : GL (Fin N) (Fv E w)) : Commute y (localToAdelicGL w h) := by
  refine gl_ext fun u => ?_
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e; rw [hy, one_mul, mul_one]
  · rw [cmp_loc_ne e, one_mul, mul_one]
theorem loc_comm {w u : Pl E} (h : u ≠ w) (a : GL (Fin N) (Fv E w)) (b : GL (Fin N) (Fv E u)) :
    Commute (localToAdelicGL w a) (localToAdelicGL u b) := comm_of (cmp_loc_ne h a) b
theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {g : GLa E N} : g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]
theorem loc_mem {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {w : Pl E} {x : GL (Fin N) (Fv E w)} (h : x ∈ J w) :
    localToAdelicGL w x ∈ prodGL J := mem_prod.2 fun u => by
  by_cases e : u = w
  · subst e; rwa [cmp_loc]
  · rw [cmp_loc_ne e]; exact one_mem _
theorem fac {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (w : Pl E) : ∀ x ∈ prodGL J, ∃ k, localToAdelicGL w k ∈ prodGL J ∧
    ∀ h, Commute (x * (localToAdelicGL w k)⁻¹) (localToAdelicGL w h) := fun x hx =>
  ⟨localComponentGL w x, loc_mem (mem_prod.1 hx w), fun h => comm_of (by rw [map_mul, map_inv, cmp_loc, mul_inv_cancel]) h⟩
theorem ideal_hecke {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) {t} (h : t ∈ L.ideal) : t ∈ L.hecke :=
  fun x _ => L.ideal.mul_mem_left x h
theorem comm_congr {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) {h h' d d' : MonoidAlgebra S 𝒢} (m : h ∈ L.hecke)
    (m' : h' ∈ L.hecke) (c : h * h' - h' * h ∈ L.ideal) (e : h - d ∈ L.ideal) (e' : h' - d' ∈ L.ideal) :
    d * d' - d' * d ∈ L.ideal := by
  have key : d * d' - d' * d = (h * h' - h' * h) - h * (h' - d') - (h - d) * h' + (h - d) * (h' - d') + h' * (h - d) +
      (h' - d') * h - (h' - d') * (h - d) := by noncomm_ring
  rw [key]
  exact sub_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem c (L.ideal.mul_mem_left _ e')) (m' _ e))
    (L.ideal.mul_mem_left _ e')) (L.ideal.mul_mem_left _ e)) (m _ e')) (L.ideal.mul_mem_left _ e)
theorem level_eq {S 𝒢 : Type} [CommRing S] [Group 𝒢] (R : Level S 𝒢) (K : Subgroup 𝒢) (hK : R.K = K) (hχ : ∀ k, R.χ k = 1) :
    R = Level.triv S K := by
  obtain ⟨K', χ⟩ := R
  obtain rfl : K' = K := hK
  show _ = Level.mk _ 1
  congr 1
  exact MonoidHom.ext hχ
theorem dbl_map {R G H : Type} [CommRing R] [Group G] [Group H] (j : H →* G) (K : Subgroup H) (δ : H)
    (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    dbl R j K δ = MonoidAlgebra.mapDomain j (dbl R (MonoidHom.id H) K δ) := by
  rw [dbl, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  have := map_sum (MonoidAlgebra.mapDomainRingHom R j) (fun h : H ⧸ K => MonoidAlgebra.single ((MonoidHom.id H) h.out) (1 : R)) hf.toFinset
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun h _ => ?_
  show _ = MonoidAlgebra.mapDomain j _
  simp [MonoidAlgebra.mapDomain_single]
theorem orb_fin (v : Pl E) (δ : GL (Fin N) (Fv E v)) (hd : ∀ i j, i ≠ j → δ.val i j = 0) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (δ : GL (Fin N) (Fv E v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin N))).Finite := by
  have hl : ArithmeticGroupCohomology.IsLocLev (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ArithmeticGroupCohomology.IsDom (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) δ := ⟨hd, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, -⟩ := ArithmeticGroupCohomology.locComm E v N ℂ _ _ hl δ δ dm dm
  obtain ⟨X, hX⟩ := ArithmeticGroupCohomology.LevelIdealQuotient.reps_ex _ δ f1
  exact ArithmeticGroupCohomology.LevelIdealQuotient.orbit_fin (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) hX
end LocalHeckeOperators
end WeightedShifting
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PlaceHeckeIdeal
open LocalHeckeOperators
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem place_ideal {R 𝒢 : Type} [CommRing R] [Group 𝒢] (L : Level R 𝒢) (v : Pl E) (j : GL (Fin N) (Fv E v) →* 𝒢)
    (hf : ∀ x ∈ L.K, ∃ k, j k ∈ L.K ∧ ∀ h, Commute (x * (j k)⁻¹) (j h))
    (hres : L.res j = Level.triv R (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) :
    ∀ t ∈ (Level.triv R (SymplecticTransfer.IntegralGLSubgroup v (Fin N))).ideal, MonoidAlgebra.mapDomain j t ∈ L.ideal := by
  obtain ⟨g1, -, -⟩ := ArithmeticGroupCohomology.locGlob R _ _ L j hf
  rw [hres] at g1
  exact g1
theorem place {R 𝒢 : Type} [CommRing R] [Group 𝒢] (L : Level R 𝒢) (v : Pl E) (j : GL (Fin N) (Fv E v) →* 𝒢)
    (hf : ∀ x ∈ L.K, ∃ k, j k ∈ L.K ∧ ∀ h, Commute (x * (j k)⁻¹) (j h))
    (hres : L.res j = Level.triv R (SymplecticTransfer.IntegralGLSubgroup v (Fin N))) (δ δ' : GL (Fin N) (Fv E v))
    (hd : ∀ i j, i ≠ j → δ.val i j = 0) (hd' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    dbl R j (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ L.hecke ∧
    dbl R j (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ * dbl R j (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ' -
      dbl R j (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ' * dbl R j (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ L.ideal := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob R _ _ L j hf
  rw [hres] at g1 g2
  set Lk : Level R (GL (Fin N) (Fv E v)) := Level.triv R (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) with hLk
  have hl : ArithmeticGroupCohomology.IsLocLev Lk (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ∀ t : GL (Fin N) (Fv E v), (∀ i j, i ≠ j → t.val i j = 0) → ArithmeticGroupCohomology.IsDom Lk t := fun t ht =>
    ⟨ht, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, m1, c1, -, -, k1⟩ := ArithmeticGroupCohomology.locComm E v N R Lk _ hl δ δ' (dm _ hd) (dm _ hd')
  obtain ⟨f2, m2, -, -, -, k2⟩ := ArithmeticGroupCohomology.locComm E v N R Lk _ hl δ' δ (dm _ hd') (dm _ hd)
  have e1 := k1 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have e2 := k2 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have o1 := orb_fin (N := N) v δ hd
  have o2 := orb_fin (N := N) v δ' hd'
  rw [dbl_map _ _ _ o1, dbl_map _ _ _ o2]
  have md : dbl R (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) δ ∈ Lk.hecke := by
    have := sub_mem m1 (ideal_hecke Lk e1)
    rwa [sub_sub_cancel] at this
  refine ⟨g2 _ md, ?_⟩
  have c := comm_congr Lk m1 m2 c1 e1 e2
  have : MonoidAlgebra.mapDomainRingHom R j _ ∈ L.ideal := g1 _ c
  rw [map_sub, map_mul, map_mul] at this
  exact this
theorem mapDomain_mul_mapDomain_comm₂ {S 𝒢 H H' : Type} [CommRing S] [Group 𝒢] [Group H] [Group H'] (j : H →* 𝒢) (j' : H' →* 𝒢)
    (hc : ∀ h h', Commute (j h) (j' h')) (t : MonoidAlgebra S H) (t' : MonoidAlgebra S H') :
    MonoidAlgebra.mapDomain j t * MonoidAlgebra.mapDomain j' t' = MonoidAlgebra.mapDomain j' t' * MonoidAlgebra.mapDomain j t := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
  | single h c =>
    induction t' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
    | single h' c' =>
      simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, (hc h h').eq, mul_comm c]
theorem minusculeDiagonal_apply_of_ne (v : Pl E) (k : ℕ) : ∀ i j, i ≠ j → (UnitaryTraceFormula.tk v N k).val i j = 0 := fun i j h => by
  show Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ h
theorem tk_inv_apply_eq_zero_of_ne (v : Pl E) (k : ℕ) : ∀ i j, i ≠ j → ((UnitaryTraceFormula.tk v N k)⁻¹).val i j = 0 := fun i j h => by
  show Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ h
def tb (v : Pl E) (N k : ℕ) (b : Bool) : GL (Fin N) (Fv E v) := if b then UnitaryTraceFormula.tk v N k else (UnitaryTraceFormula.tk v N k)⁻¹
theorem signedMinusculeDiagonal_apply_of_ne (v : Pl E) (k : ℕ) (b : Bool) : ∀ i j, i ≠ j → (tb v N k b).val i j = 0 := by
  cases b
  · exact tk_inv_apply_eq_zero_of_ne v k
  · exact minusculeDiagonal_apply_of_ne v k
end PlaceHeckeIdeal
end WeightedShifting
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GLHeckeAction
open LocalHeckeOperators PlaceHeckeIdeal
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem res_gl (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl E)) (v : Pl E) (hv : v ∉ S) :
    (hyperspecialAwayLevel p n S).res (localToAdelicGL v) = Level.triv (Ol p) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) := by
  refine level_eq _ _ (Subgroup.ext fun x => ?_) fun k => rfl
  show localToAdelicGL v x ∈ prodGL (fun w => if w ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin n)) ↔ _
  constructor
  · intro h
    have := mem_prod.1 h v
    simpa [cmp_loc, hv] using this
  · intro h
    exact loc_mem (J := fun w => if w ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (by simpa [hv] using h)
theorem act_g (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl E)) :
    ∃ a : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S), IsSphG p a := by
  let o : IxG n S → MonoidAlgebra (Ol p) (GLa E n) := fun x =>
    dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) (tb x.1.1 n (x.2.1 : ℕ) x.2.2)
  have pl : ∀ (v : Spl S) (δ δ' : GL (Fin n) (Fv E v.1)), (∀ i j, i ≠ j → δ.val i j = 0) →
      (∀ i j, i ≠ j → δ'.val i j = 0) → _ := fun v δ δ' hd hd' =>
    PlaceHeckeIdeal.place (hyperspecialAwayLevel p n S) v.1 (localToAdelicGL v.1) (fun x hx => fac v.1 x hx) (res_gl p n S v.1 v.2.1) δ δ' hd hd'
  have mem : ∀ x, o x ∈ (hyperspecialAwayLevel p n S).hecke := fun x =>
    (pl x.1 (tb x.1.1 n (x.2.1 : ℕ) x.2.2) (tb x.1.1 n (x.2.1 : ℕ) x.2.2) (signedMinusculeDiagonal_apply_of_ne x.1.1 _ x.2.2) (signedMinusculeDiagonal_apply_of_ne x.1.1 _ x.2.2)).1
  have comm : ∀ x y, o x * o y - o y * o x ∈ (hyperspecialAwayLevel p n S).ideal := fun x y => by
    obtain ⟨v, i, b⟩ := x
    obtain ⟨v', i', b'⟩ := y
    by_cases e : v = v'
    · subst e
      exact (pl v (tb v.1 n (i : ℕ) b) (tb v.1 n (i' : ℕ) b') (signedMinusculeDiagonal_apply_of_ne v.1 _ b) (signedMinusculeDiagonal_apply_of_ne v.1 _ b')).2
    · have e' : v.1 ≠ v'.1 := fun h => e (Subtype.ext h)
      show dbl (Ol p) (localToAdelicGL v.1) _ _ * dbl (Ol p) (localToAdelicGL v'.1) _ _ -
        dbl (Ol p) (localToAdelicGL v'.1) _ _ * dbl (Ol p) (localToAdelicGL v.1) _ _ ∈ _
      rw [dbl_map _ _ _ (orb_fin v.1 _ (signedMinusculeDiagonal_apply_of_ne v.1 _ b)), dbl_map _ _ _ (orb_fin v'.1 _ (signedMinusculeDiagonal_apply_of_ne v'.1 _ b')),
        mapDomain_mul_mapDomain_comm₂ _ _ (fun a c => loc_comm (Ne.symm e') a c), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk (Ol p) (GLa E n) _ (hyperspecialAwayLevel p n S)).1 o mem comm
  refine ⟨a, fun x => ?_⟩
  show a.op (X x) - o x ∈ _
  rw [ha x, sub_self]
  exact zero_mem _
end GLHeckeAction
end WeightedShifting
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DoubleCosetTransport
open LocalHeckeOperators LocalUnitaryEmbedding
theorem tr {R H H' : Type} [CommRing R] [Group H] [Group H'] (e : H →* H') (K : Subgroup H) (K' : Subgroup H')
    (hK : ∀ h, e h ∈ K' ↔ h ∈ K) (hs : ∀ k' ∈ K', ∃ k ∈ K, e k = k') (t : H)
    (hf : (MulAction.orbit K (t : H ⧸ K)).Finite) :
    MonoidAlgebra.mapDomain e (dbl R (MonoidHom.id H) K t) - dbl R (MonoidHom.id H') K' (e t) ∈
      (Level.triv R K').ideal := by
  let q : H ⧸ K → H' ⧸ K' := Quotient.map' e (fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]
    exact (hK _).2 hab)
  have hq : ∀ a : H, q (a : H ⧸ K) = (e a : H' ⧸ K') := fun a => rfl
  have inj : Function.Injective q := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    rw [hq, hq, QuotientGroup.eq, ← map_inv, ← map_mul] at hxy
    exact QuotientGroup.eq.2 ((hK _).1 hxy)
  have himg : MulAction.orbit K' ((e t : H') : H' ⧸ K') = q '' MulAction.orbit K (t : H ⧸ K) := by
    ext c
    constructor
    · rintro ⟨k', rfl⟩
      obtain ⟨k, hk, hk'⟩ := hs k'.1 k'.2
      refine ⟨((k * t : H) : H ⧸ K), ⟨⟨k, hk⟩, rfl⟩, ?_⟩
      show ((e (k * t) : H') : H' ⧸ K') = ((k'.1 * e t : H') : H' ⧸ K')
      rw [map_mul, hk']
    · rintro ⟨c, ⟨k, rfl⟩, rfl⟩
      refine ⟨⟨e k.1, (hK _).2 k.2⟩, ?_⟩
      show ((e k.1 * e t : H') : H' ⧸ K') = ((e (k.1 * t) : H') : H' ⧸ K')
      rw [map_mul]
  rw [dbl, dbl, himg, finsum_mem_image inj.injOn, finsum_mem_eq_finite_toFinset_sum _ hf,
    finsum_mem_eq_finite_toFinset_sum _ hf]
  have hm : MonoidAlgebra.mapDomain e (∑ c ∈ hf.toFinset, MonoidAlgebra.single ((MonoidHom.id H) c.out) (1 : R)) =
      ∑ c ∈ hf.toFinset, MonoidAlgebra.single (e c.out) (1 : R) := by
    rw [← MonoidAlgebra.mapDomainRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    rfl
  rw [hm, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun c _ => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K' (e c.out)
  have hqc : q c = ((e c.out : H') : H' ⧸ K') := by rw [← hq, QuotientGroup.out_eq']
  rw [MonoidHom.id_apply, hqc, hk]
  have key : MonoidAlgebra.single (e c.out) (1 : R) - MonoidAlgebra.single (e c.out * k) 1 =
      -(MonoidAlgebra.single (e c.out) 1 * (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 (((1 : K' →* Rˣ) k : Rˣ) : R))) := by
    simp [mul_sub, MonoidAlgebra.single_mul_single]
  rw [key]
  exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
end DoubleCosetTransport
end WeightedShifting
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnitaryDistantCommutation
open LocalHeckeOperators PlaceHeckeIdeal LocalUnitaryEmbedding DoubleCosetTransport
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
abbrev LocalIntegralGLSubgroup (w : Pl E) : Subgroup (GL (Fin (2 * Rank.r)) (Fv E w)) := SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
theorem mem_prodUnitary_iff {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} {g : IwahoriModel.VH.UUa E} :
    g ∈ IwahoriModel.VH.unitaryProductLevel₂ J ↔ ∀ w, IwahoriModel.VH.unitaryLocalComponent w g ∈ J w := by
  simp [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf]
theorem same_c (w : Pl E) {x y : IwahoriModel.VH.UUa E} (h : IwahoriModel.VH.unitaryLocalComponent w x = IwahoriModel.VH.unitaryLocalComponent w y) :
    IwahoriModel.VH.unitaryLocalComponent (UnitaryLift.cP w) x = IwahoriModel.VH.unitaryLocalComponent (UnitaryLift.cP w) y := by
  have h1 : IwahoriModel.VH.unitaryLocalComponent w (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  have := one_c w _ h1
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this
theorem same_c' (w : Pl E) {x y : IwahoriModel.VH.UUa E} (h : IwahoriModel.VH.unitaryLocalComponent (UnitaryLift.cP w) x = IwahoriModel.VH.unitaryLocalComponent (UnitaryLift.cP w) y) :
    IwahoriModel.VH.unitaryLocalComponent w x = IwahoriModel.VH.unitaryLocalComponent w y := by
  have := same_c (UnitaryLift.cP w) h
  rwa [LocalUnitaryEmbedding.cc] at this
theorem fac_u (J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))) (w : Pl E)
    (j : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j) :
    ∀ x ∈ IwahoriModel.VH.unitaryProductLevel₂ J, ∃ k, j k ∈ IwahoriModel.VH.unitaryProductLevel₂ J ∧ ∀ h, Commute (x * (j k)⁻¹) (j h) := by
  intro x hx
  have hy : IwahoriModel.VH.unitaryLocalComponent w (x * (j (IwahoriModel.VH.unitaryLocalComponent w x))⁻¹) = 1 := by rw [map_mul, map_inv, hj.self, mul_inv_cancel]
  have hy' := one_c w _ hy
  refine ⟨IwahoriModel.VH.unitaryLocalComponent w x, mem_prodUnitary_iff.2 fun u => ?_, fun h => ?_⟩
  · by_cases h1 : u = w
    · subst h1; rw [hj.self]; exact mem_prodUnitary_iff.1 hx u
    by_cases h2 : u = UnitaryLift.cP w
    · subst h2
      have e2 := same_c w (x := j (IwahoriModel.VH.unitaryLocalComponent w x)) (y := x) (by rw [hj.self])
      rw [e2]; exact mem_prodUnitary_iff.1 hx _
    · rw [hj.other _ u h1 h2]; exact one_mem _
  · generalize x * (j (IwahoriModel.VH.unitaryLocalComponent w x))⁻¹ = y at hy hy' ⊢
    show _ * _ = _ * _
    refine unitaryAdelic_ext fun u => ?_
    rw [map_mul, map_mul]
    by_cases h1 : u = w
    · subst h1; rw [hy, one_mul, mul_one]
    by_cases h2 : u = UnitaryLift.cP w
    · subst h2; rw [hy', one_mul, mul_one]
    · rw [hj.other h u h1 h2, one_mul, mul_one]
theorem res_u (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)) (w : Pl E) (hwS : w ∉ S) (hcS : UnitaryLift.cP w ∉ S)
    (j : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j) :
    (hyperspecialUnitaryLevel p S).res j = Level.triv (Ol p) (LocalIntegralGLSubgroup w) := by
  refine level_eq _ _ (Subgroup.ext fun k => ?_) fun _ => rfl
  show j k ∈ IwahoriModel.VH.unitaryProductLevel₂ (fun u => if u ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r))) ↔ _
  constructor
  · intro h
    have := mem_prodUnitary_iff.1 h w
    rw [hj.self] at this
    simpa [hwS] using this
  · intro hk
    refine mem_prodUnitary_iff.2 fun u => ?_
    by_cases h1 : u = w
    · subst h1; rw [hj.self]; simpa [hwS] using hk
    by_cases h2 : u = UnitaryLift.cP w
    · subst h2; simpa [hcS] using int_gen w (UnitaryLift.cP w) (AutomorphyLiftingStatement.cPl_cPl w) j hj k hk
    · rw [hj.other k u h1 h2]; exact one_mem _
theorem comm_far (w w' : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E)
    (j' : GL (Fin (2 * Rank.r)) (Fv E w') →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j) (hj' : IwahoriModel.VH.IsLocalUnitaryEmbedding w' j')
    (h1 : w' ≠ w) (h2 : w' ≠ UnitaryLift.cP w) (a b) : Commute (j a) (j' b) := by
  show _ * _ = _ * _
  refine unitaryAdelic_ext fun u => ?_
  rw [map_mul, map_mul]
  by_cases e1 : u = w
  · subst e1
    rw [hj'.other b u (Ne.symm h1) (fun e => h2 (by rw [e, LocalUnitaryEmbedding.cc])), one_mul, mul_one]
  by_cases e2 : u = UnitaryLift.cP w
  · subst e2
    have h3 : UnitaryLift.cP w ≠ UnitaryLift.cP w' := fun e => h1 (by
      have := congrArg UnitaryLift.cP e
      rw [LocalUnitaryEmbedding.cc, LocalUnitaryEmbedding.cc] at this
      exact this.symm)
    rw [hj'.other b _ (fun e => h2 e.symm) h3, one_mul, mul_one]
  · rw [hj.other a u e1 e2, one_mul, mul_one]
theorem phi_eq (w : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E)
    (j' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j)
    (hj' : IwahoriModel.VH.IsLocalUnitaryEmbedding (UnitaryLift.cP w) j') (g) : j (IwahoriModel.VH.unitaryLocalComponent w (j' g)) = j' g :=
  unitaryAdelic_ext fun u => by
    by_cases h1 : u = w
    · subst h1; rw [hj.self]
    by_cases h2 : u = UnitaryLift.cP w
    · subst h2; exact same_c w (by rw [hj.self])
    · have h3 : u ≠ UnitaryLift.cP (UnitaryLift.cP w) := by rw [LocalUnitaryEmbedding.cc]; exact h1
      rw [hj.other _ u h1 h2, hj'.other g u h2 h3]
end UnitaryDistantCommutation
end WeightedShifting
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnitaryConjugatePair
open LocalHeckeOperators PlaceHeckeIdeal LocalUnitaryEmbedding DoubleCosetTransport UnitaryDistantCommutation
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem map_comp {R H H' 𝒢 : Type} [CommRing R] [Group H] [Group H'] [Group 𝒢] (f : H' →* 𝒢) (g : H →* H')
    (x : MonoidAlgebra R H) :
    MonoidAlgebra.mapDomain (f.comp g) x = MonoidAlgebra.mapDomain f (MonoidAlgebra.mapDomain g x) := by
  rw [← MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomainRingHom_comp]
  rfl
theorem pair (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)) (w : Pl E) (hw : w ∉ S) (hcw : UnitaryLift.cP w ∉ S)
    (j : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E) (j' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* IwahoriModel.VH.UUa E)
    (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j) (hj' : IwahoriModel.VH.IsLocalUnitaryEmbedding (UnitaryLift.cP w) j') (t : GL (Fin (2 * Rank.r)) (Fv E w))
    (t' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w))) (ht : ∀ a b, a ≠ b → t.val a b = 0)
    (ht' : ∀ a b, a ≠ b → (t'⁻¹).val a b = 0) (ht'' : ∀ a b, a ≠ b → t'.val a b = 0) :
    dbl (Ol p) j (LocalIntegralGLSubgroup w) t * dbl (Ol p) j' (LocalIntegralGLSubgroup (UnitaryLift.cP w)) t' - dbl (Ol p) j' (LocalIntegralGLSubgroup (UnitaryLift.cP w)) t' * dbl (Ol p) j (LocalIntegralGLSubgroup w) t ∈
      (hyperspecialUnitaryLevel p S).ideal := by
  let φ := (IwahoriModel.VH.unitaryLocalComponent w).comp j'
  have hφ : ∀ g, φ g = IwahoriModel.VH.unitaryLocalComponent w (j' g) := fun g => rfl
  have hd : ∀ a b, a ≠ b → (φ t').val a b = 0 := diag_ent w j' hj' t' ht'
  have fc := fac_u (fun u => if u ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r))) w j hj
  have rs := res_u p S w hw hcw j hj
  have p1 := PlaceHeckeIdeal.place (hyperspecialUnitaryLevel p S) w j fc rs t (φ t') ht hd
  have p2 := PlaceHeckeIdeal.place (hyperspecialUnitaryLevel p S) w j fc rs (φ t') t hd ht
  have hjc : j' = j.comp φ := MonoidHom.ext fun g => (phi_eq w j j' hj hj' g).symm
  have hK : ∀ h, φ h ∈ LocalIntegralGLSubgroup w ↔ h ∈ LocalIntegralGLSubgroup (UnitaryLift.cP w) := fun h => ⟨fun hh => by
    have := int_gen w (UnitaryLift.cP w) (AutomorphyLiftingStatement.cPl_cPl w) j hj (φ h) hh
    rwa [hφ, phi_eq w j j' hj hj', hj'.self] at this, fun hh => int_aux w j' hj' h hh⟩
  have hs : ∀ k' ∈ LocalIntegralGLSubgroup w, ∃ k ∈ LocalIntegralGLSubgroup (UnitaryLift.cP w), φ k = k' := fun k' hk' =>
    ⟨IwahoriModel.VH.unitaryLocalComponent (UnitaryLift.cP w) (j k'), int_gen w (UnitaryLift.cP w) (AutomorphyLiftingStatement.cPl_cPl w) j hj k' hk', by
      rw [hφ, same_c' w (x := j' _) (y := j k') (by rw [hj'.self]), hj.self]⟩
  have o' := orb_fin (UnitaryLift.cP w) t' ht''
  have hT := tr (R := Ol p) φ (LocalIntegralGLSubgroup (UnitaryLift.cP w)) (LocalIntegralGLSubgroup w) hK hs t' o'
  have e' : dbl (Ol p) j (LocalIntegralGLSubgroup w) (φ t') - dbl (Ol p) j' (LocalIntegralGLSubgroup (UnitaryLift.cP w)) t' ∈ (hyperspecialUnitaryLevel p S).ideal := by
    rw [dbl_map _ _ _ (orb_fin w _ hd), dbl_map _ _ _ o', hjc, map_comp]
    have := place_ideal (hyperspecialUnitaryLevel p S) w j fc rs _ (neg_mem hT)
    rw [neg_sub] at this
    have h2 := map_sub (MonoidAlgebra.mapDomainRingHom (Ol p) j) (dbl (Ol p) (MonoidHom.id _) (LocalIntegralGLSubgroup w) (φ t'))
      (MonoidAlgebra.mapDomain φ (dbl (Ol p) (MonoidHom.id _) (LocalIntegralGLSubgroup (UnitaryLift.cP w)) t'))
    simp only [MonoidAlgebra.mapDomainRingHom_apply] at h2
    rwa [h2] at this
  have e : dbl (Ol p) j (LocalIntegralGLSubgroup w) t - dbl (Ol p) j (LocalIntegralGLSubgroup w) t ∈ (hyperspecialUnitaryLevel p S).ideal := by rw [sub_self]; exact zero_mem _
  exact comm_congr _ p1.1 p2.1 p1.2 e e'
end UnitaryConjugatePair
end WeightedShifting
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnitaryHeckeAction
open LocalHeckeOperators PlaceHeckeIdeal LocalUnitaryEmbedding DoubleCosetTransport UnitaryDistantCommutation UnitaryConjugatePair
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem act_u (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)) (hS : ∀ w ∈ S, UnitaryLift.cP w ∈ S) :
    ∃ a : (hyperspecialUnitaryLevel p S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S), IsSphU p a := by
  have ex : ∀ v : {w : Pl E // w ∉ S ∧ UnitaryLift.cP w ≠ w}, ∃ j, IwahoriModel.VH.IsLocalUnitaryEmbedding v.1 j := fun v =>
    (IwahoriModel.VC.localUnitaryEmbedding_exists E v.1 v.2.2).exists
  choose jj hjj using ex
  have hc : ∀ v : {w : Pl E // w ∉ S ∧ UnitaryLift.cP w ≠ w}, UnitaryLift.cP v.1 ∉ S := fun v h =>
    v.2.1 (by simpa [LocalUnitaryEmbedding.cc] using hS _ h)
  let o : UnitaryTraceFormula.Ix (2 * Rank.r) S → MonoidAlgebra (Ol p) (IwahoriModel.VH.UUa E) := fun x =>
    dbl (Ol p) (jj x.1) (LocalIntegralGLSubgroup x.1.1) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)
  have pl : ∀ (v : {w : Pl E // w ∉ S ∧ UnitaryLift.cP w ≠ w}) (δ δ' : GL (Fin (2 * Rank.r)) (Fv E v.1)),
      (∀ i j, i ≠ j → δ.val i j = 0) → (∀ i j, i ≠ j → δ'.val i j = 0) → _ := fun v δ δ' hd hd' =>
    PlaceHeckeIdeal.place (hyperspecialUnitaryLevel p S) v.1 (jj v) (fac_u _ v.1 (jj v) (hjj v)) (res_u p S v.1 v.2.1 (hc v) (jj v) (hjj v))
      δ δ' hd hd'
  have mem : ∀ x, o x ∈ (hyperspecialUnitaryLevel p S).hecke := fun x =>
    (pl x.1 (UnitaryTraceFormula.tk x.1.1 _ x.2) (UnitaryTraceFormula.tk x.1.1 _ x.2) (minusculeDiagonal_apply_of_ne _ _) (minusculeDiagonal_apply_of_ne _ _)).1
  have key : ∀ x y : UnitaryTraceFormula.Ix (2 * Rank.r) S, y.1.1 = UnitaryLift.cP x.1.1 → o x * o y - o y * o x ∈ (hyperspecialUnitaryLevel p S).ideal := by
    rintro ⟨⟨w, hw⟩, i⟩ ⟨⟨w', hw'⟩, k⟩ h
    simp only at h
    subst h
    have := pair p S w hw.1 hw'.1 (jj ⟨w, hw⟩) (jj ⟨UnitaryLift.cP w, hw'⟩) (hjj ⟨w, hw⟩) (hjj ⟨UnitaryLift.cP w, hw'⟩) (UnitaryTraceFormula.tk w (2 * Rank.r) (i : ℕ))
      (UnitaryTraceFormula.tk (UnitaryLift.cP w) (2 * Rank.r) (k : ℕ)) (minusculeDiagonal_apply_of_ne w (i : ℕ)) (tk_inv_apply_eq_zero_of_ne (UnitaryLift.cP w) (k : ℕ)) (minusculeDiagonal_apply_of_ne (UnitaryLift.cP w) (k : ℕ))
    exact this
  have comm : ∀ x y, o x * o y - o y * o x ∈ (hyperspecialUnitaryLevel p S).ideal := fun x y => by
    by_cases e : x.1 = y.1
    · obtain ⟨v, i⟩ := x
      obtain ⟨v', k⟩ := y
      simp only at e
      subst e
      exact (pl v (UnitaryTraceFormula.tk v.1 _ i) (UnitaryTraceFormula.tk v.1 _ k) (minusculeDiagonal_apply_of_ne _ _) (minusculeDiagonal_apply_of_ne _ _)).2
    by_cases e2 : y.1.1 = UnitaryLift.cP x.1.1
    · exact key x y e2
    by_cases e3 : x.1.1 = UnitaryLift.cP y.1.1
    · have := neg_mem (key y x e3)
      rwa [neg_sub] at this
    · have e1 : y.1.1 ≠ x.1.1 := fun h => e (Subtype.ext h.symm)
      show dbl (Ol p) (jj x.1) _ _ * dbl (Ol p) (jj y.1) _ _ - dbl (Ol p) (jj y.1) _ _ * dbl (Ol p) (jj x.1) _ _ ∈ _
      rw [dbl_map _ _ _ (orb_fin x.1.1 _ (minusculeDiagonal_apply_of_ne _ _)), dbl_map _ _ _ (orb_fin y.1.1 _ (minusculeDiagonal_apply_of_ne _ _)),
        PlaceHeckeIdeal.mapDomain_mul_mapDomain_comm₂ _ _ (fun a b => comm_far x.1.1 y.1.1 (jj x.1) (jj y.1) (hjj _) (hjj _) e1 e2 a b), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk (Ol p) (IwahoriModel.VH.UUa E) _ (hyperspecialUnitaryLevel p S)).1 o mem comm
  refine ⟨a, fun x => ⟨jj x.1, hjj x.1, ?_⟩⟩
  show a.op (X x) - o x ∈ _
  rw [ha x, sub_self]
  exact zero_mem _
end UnitaryHeckeAction
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl)
open IwahoriModel (Rank)
noncomputable section
namespace WeightedShifting
theorem actG_holds : SphericalOperatorsAct := fun F _ _ p _ n S => GLHeckeAction.act_g p n S
theorem actExU_holds : ActExU := by
  intro _ F _ _ p _ S hS
  exact UnitaryHeckeAction.act_u p S hS
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
abbrev faceCongruenceSubgroup {F : Fld} [NumberField F] (a b : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (σ : Finset ℕ) : Subgroup (GLq F (a + b)) :=
  cong (a + b) S m ⊓ AutomorphicCohomology.standardParabolic F (a + b) (insert a (σ.image (a + ·)))
def DeepLevelUnipotentCoordinateHom : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b k : ℕ) (S : Finset (Pl F))
  (m : Pl F → ℕ) (σ : Finset ℕ) (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b), 0 < a → 0 < b → 0 < k →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj →
  ∃ (R : ℕ) (ιP : ↥(faceCongruenceSubgroup a b S m σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a)
    (π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)) (y : ↥(faceCongruenceSubgroup a b S m σ) → Fin R → ZMod (p ^ k)),
    R = a * b * Module.finrank ℚ F ∧ (∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (a + b) γ.1) ∧
    (∀ γ, ((π γ).1.1.val = fun i j => γ.1.val (Fin.castAdd b i) (Fin.castAdd b j)) ∧
      (π γ).2.1.val = fun i j => γ.1.val (Fin.natAdd a i) (Fin.natAdd a j)) ∧
    (∀ g h, y (g * h) = y g + y h) ∧
    ParabolicLeviDatum ιP (((rationalToAdelicGL₅ F a).comp (cong a S m).subtype).prodMap ((rationalToAdelicGL₅ F b).comp (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ).subtype)) π pj
      ((hyperspecialAwayLevel p (a + b) S).K.comap (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype) p y
end WeightedShifting
end
end
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParabolicSatakeGenerator
section act
variable {R G T : Type} [CommRing R] [Group G] [CommRing T] [Algebra R T] {L : Level R G} (B : L.Act T)
theorem act_one : B.op 1 - 1 ∈ L.ideal := by simpa [MonoidAlgebra.one_def] using B.alg 1
theorem act_zero : B.op 0 ∈ L.ideal := by simpa using B.alg 0
theorem act_mul {u w : T} {U W : MonoidAlgebra R G} (hu : B.op u - U ∈ L.ideal) (hw : B.op w - W ∈ L.ideal) :
    B.op (u * w) - U * W ∈ L.ideal := by
  have := add_mem (B.mul u w) (CongruenceExtension.cong_mul L hu hw (B.mem w))
  simpa using this
theorem act_smul (c : R) {t : T} {U : MonoidAlgebra R G} (hu : B.op t - U ∈ L.ideal) :
    B.op (algebraMap R T c * t) - c • U ∈ L.ideal := by
  have := act_mul B (B.alg c) hu
  simpa [Algebra.smul_def] using this
theorem act_sum {ι : Type} (s : Finset ι) (f : ι → T) (F : ι → MonoidAlgebra R G)
    (h : ∀ i ∈ s, B.op (f i) - F i ∈ L.ideal) : B.op (∑ i ∈ s, f i) - ∑ i ∈ s, F i ∈ L.ideal := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using act_zero B
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have := add_mem (B.add (f i) (∑ j ∈ s, f j))
      (add_mem (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
    have e : B.op (f i + ∑ j ∈ s, f j) - (F i + ∑ j ∈ s, F j) = B.op (f i + ∑ j ∈ s, f j) - (B.op (f i) + B.op (∑ j ∈ s, f j)) +
      ((B.op (f i) - F i) + (B.op (∑ j ∈ s, f j) - ∑ j ∈ s, F j)) := by abel
    rw [e]; exact this
theorem mapDomain_monoidHom_comp_apply {M N O : Type} [Monoid M] [Monoid N] [Monoid O] (f : N →* O) (g : M →* N) (x : MonoidAlgebra R M) :
    MonoidAlgebra.mapDomain (f.comp g) x = MonoidAlgebra.mapDomain f (MonoidAlgebra.mapDomain g x) :=
  congrArg (fun φ => φ x) (MonoidAlgebra.mapDomainRingHom_comp (R := R) f g)
end act
section dbl1
variable {R Q G : Type} [CommRing R] [Group Q] [Group G]
theorem single_sub_single_mem_triv_ideal₂ (K : Subgroup G) {g g' : G} (h : g'⁻¹ * g ∈ K) :
    MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single g' 1 ∈ (Level.triv R K).ideal := by
  have e : MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single g' 1 =
      MonoidAlgebra.single g' 1 * (MonoidAlgebra.single (g'⁻¹ * g) (1 : R) - MonoidAlgebra.single 1 1) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    simp
  rw [e]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨_, h⟩, ?_⟩)
  simp [Level.triv]
  rfl
theorem dbl_one (j : Q →* G) (K : Subgroup Q) (K' : Subgroup G) (hj : ∀ k ∈ K, j k ∈ K') {δ : Q} (hδ : δ ∈ K) :
    dbl R j K δ - 1 ∈ (Level.triv R K').ideal := by
  classical
  unfold ArithmeticGroupCohomology.dbl
  have h1 : ((δ : Q) : Q ⧸ K) = ((1 : Q) : Q ⧸ K) := QuotientGroup.eq.2 (by simpa using K.inv_mem hδ)
  have ho : MulAction.orbit K ((δ : Q) : Q ⧸ K) = {((1 : Q) : Q ⧸ K)} := by
    rw [h1]; ext c; simp only [Set.mem_singleton_iff]; constructor
    · rintro ⟨k, rfl⟩
      show (((k : Q) * 1 : Q) : Q ⧸ K) = _
      exact QuotientGroup.eq.2 (by simpa using K.inv_mem k.2)
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [ho, finsum_mem_singleton]
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K (1 : Q)
  rw [MonoidAlgebra.one_def]
  refine single_sub_single_mem_triv_ideal₂ K' ?_
  rw [hc, inv_one, one_mul, one_mul]
  exact hj _ c.2
end dbl1
section gl
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {a b : ℕ} {S : Finset (Pl F)}
theorem minusculeDiagonal_zero₂ (w : Pl F) (n : ℕ) : UnitaryTraceFormula.tk w n 0 = 1 := by
  unfold UnitaryTraceFormula.tk
  convert SymplecticTransfer.tμ_zero (n := n) (v := w) using 2
  funext i; simp
theorem satakeGenerator_zero (w : Pl F) (n : ℕ) (β : Bool) : SatakeGeneratorStatements.dT w n 0 β = 1 := by
  cases β <;> simp [SatakeGeneratorStatements.dT, minusculeDiagonal_zero₂]
variable (B : (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).Act (LeviHeckeRing p a b S))
theorem rA (hl : ∀ x : IxG a S, B.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin a)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 a x.2.1 else (UnitaryTraceFormula.tk x.1.1 a x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal)
    (w : Pl F) (hwS : w ∉ S) (hwc : UnitaryLift.cP w ≠ w) (β : Bool) (i : ℕ) (hi : i ≤ a) :
    B.op (rename Sum.inl (tv p a S w i β)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa F b))
      (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (SatakeGeneratorStatements.dT w a i β)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal := by
  by_cases h0 : i = 0
  · subst h0
    rw [tv, if_pos rfl, map_one, LocalParabolicEmbedding.map_dbl, satakeGenerator_zero]
    have := sub_mem (act_one B) (dbl_one ((MonoidHom.inl _ (GLa F b)).comp (localToAdelicGL w)) (SymplecticTransfer.IntegralGLSubgroup w (Fin a))
      ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K) (fun k hk => Subgroup.mem_prod.2 ⟨LocalParabolicEmbedding.loc_mem hwS hk, one_mem _⟩) (one_mem _))
    simpa using this
  · have hc : w ∉ S ∧ UnitaryLift.cP w ≠ w ∧ i ≤ a := ⟨hwS, hwc, hi⟩
    rw [tv, if_neg h0, dif_pos hc, rename_X]
    exact hl (⟨w, hwS, hwc⟩, ⟨i, by omega⟩, β)
theorem rB (hr : ∀ x : IxG b S, B.op (X (Sum.inr x)) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin b)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 b x.2.1 else (UnitaryTraceFormula.tk x.1.1 b x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal)
    (w : Pl F) (hwS : w ∉ S) (hwc : UnitaryLift.cP w ≠ w) (β : Bool) (i : ℕ) (hi : i ≤ b) :
    B.op (rename Sum.inr (tv p b S w i β)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa F a) _)
      (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (SatakeGeneratorStatements.dT w b i β)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal := by
  by_cases h0 : i = 0
  · subst h0
    rw [tv, if_pos rfl, map_one, LocalParabolicEmbedding.map_dbl, satakeGenerator_zero]
    have := sub_mem (act_one B) (dbl_one ((MonoidHom.inr (GLa F a) _).comp (localToAdelicGL w)) (SymplecticTransfer.IntegralGLSubgroup w (Fin b))
      ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K) (fun k hk => Subgroup.mem_prod.2 ⟨one_mem _, LocalParabolicEmbedding.loc_mem hwS hk⟩) (one_mem _))
    simpa using this
  · have hc : w ∉ S ∧ UnitaryLift.cP w ≠ w ∧ i ≤ b := ⟨hwS, hwc, hi⟩
    rw [tv, if_neg h0, dif_pos hc, rename_X]
    exact hr (⟨w, hwS, hwc⟩, ⟨i, by omega⟩, β)
theorem satSum (hl : ∀ x : IxG a S, B.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin a)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 a x.2.1 else (UnitaryTraceFormula.tk x.1.1 a x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal)
    (hr : ∀ x : IxG b S, B.op (X (Sum.inr x)) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (dbl (Ol p) (localToAdelicGL x.1.1)
    (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin b)) (if x.2.2 then UnitaryTraceFormula.tk x.1.1 b x.2.1 else (UnitaryTraceFormula.tk x.1.1 b x.2.1)⁻¹)) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal)
    (hS : UnitaryTraceFormula.ovP F p ⊆ S) (w : Pl F) (hwS : w ∉ S) (hwc : UnitaryLift.cP w ≠ w) (k : ℕ) (hk : k < a + b + 1) (β : Bool) :
    B.op (parabolicSatake p a b S (X (⟨w, hwS, hwc⟩, ⟨k, hk⟩, β))) -
      ∑ q ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 = k),
        ((Ideal.absNorm w.asIdeal : Ol p) ^ (if β then q.1 * (b - q.2) else (a - q.1) * q.2)) •
          (MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa F b)) (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (SatakeGeneratorStatements.dT w a q.1 β)) *
            MonoidAlgebra.mapDomain (MonoidHom.inr (GLa F a) _) (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (SatakeGeneratorStatements.dT w b q.2 β))) ∈
      (Level.triv (Ol p) ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)).ideal := by
  have hq : ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := ResidueCardCoefficient.val_normUnit_eq_absNorm w (fun h => hwS (hS h))
  rw [parabolicSatake, aeval_X, Finset.sum_filter, Finset.sum_product]
  refine act_sum B _ _ _ fun i hi => act_sum B _ _ _ fun j hj => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hj' : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  dsimp only
  by_cases hij : i + j = k
  · rw [if_pos hij, if_pos hij, hq, ← MvPolynomial.algebraMap_eq, mul_assoc]
    exact act_smul B _ (act_mul B (rA B hl w hwS hwc β i hi') (rB B hr w hwS hwc β j hj'))
  · rw [if_neg hij, if_neg hij, sub_zero]; exact act_zero B
end gl
section main
theorem lgGen (hL : SatakeGeneratorStatements.LocSatB) : SatakeGeneratorStatements.SatakeParabolicGenerator := by
  intro F _ _ p _ a b S A B pj hS hpj hA hl hr x
  obtain ⟨⟨w, hwS, hwc⟩, ⟨k, hk⟩, β⟩ := x
  obtain ⟨pw, hpw⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv F w) a b
  obtain ⟨o, h1, h2⟩ := hL F w (Ol p) a b k β pw hpw (by omega)
  have sub_eq : MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (MonoidAlgebra.mapDomain (LocalParabolicEmbedding.localParabolicToAdelic w) o) =
      MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL w) (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype o) := by
    show _ = MonoidAlgebra.mapDomain _ _
    rw [← mapDomain_monoidHom_comp_apply, ← mapDomain_monoidHom_comp_apply]
    rfl
  have pj_eq : MonoidAlgebra.mapDomain pj (MonoidAlgebra.mapDomain (LocalParabolicEmbedding.localParabolicToAdelic w) o) =
      MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) ((localToAdelicGL w).prodMap (localToAdelicGL w)) (MonoidAlgebra.mapDomain pw o) := by
    show _ = MonoidAlgebra.mapDomain _ _
    rw [← mapDomain_monoidHom_comp_apply, ← mapDomain_monoidHom_comp_apply]
    exact congrArg (fun f => MonoidAlgebra.mapDomain f o) (congrArg DFunLike.coe (LocalParabolicEmbedding.comp_localParabolicToAdelic_eq w pj hpj pw hpw))
  refine ⟨MonoidAlgebra.mapDomain (LocalParabolicEmbedding.localParabolicToAdelic w) o, ?_, ?_⟩
  · have hA' := hA (⟨w, hwS, hwc⟩, ⟨k, hk⟩, β)
    have hm := LocalParabolicEmbedding.mapDomain_mem_trivialLevel_ideal (R := Ol p) (localToAdelicGL w) _ (hyperspecialAwayLevel p (a + b) S).K (fun k hk => LocalParabolicEmbedding.loc_mem hwS hk) h1
    have e2 : dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))) (SatakeGeneratorStatements.dT w (a + b) k β) =
        MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL w)
          (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))) (SatakeGeneratorStatements.dT w (a + b) k β)) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [LocalParabolicEmbedding.map_dbl, MonoidHom.comp_id]
    have key : A.op (X (⟨w, hwS, hwc⟩, ⟨k, hk⟩, β)) - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype
        (MonoidAlgebra.mapDomain (LocalParabolicEmbedding.localParabolicToAdelic w) o) = (A.op (X (⟨w, hwS, hwc⟩, ⟨k, hk⟩, β)) -
          dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))) (SatakeGeneratorStatements.dT w (a + b) k β)) +
        MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL w)
          (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))) (SatakeGeneratorStatements.dT w (a + b) k β) -
            MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype o) := by
      rw [sub_eq, e2, map_sub]; abel
    rw [key]
    exact add_mem hA' hm
  · have hm2 := LocalParabolicEmbedding.mapDomain_mem_trivialLevel_ideal (R := Ol p) ((localToAdelicGL w).prodMap (localToAdelicGL w)) _ ((hyperspecialAwayLevel p a S).K.prod (hyperspecialAwayLevel p b S).K)
      (fun k hk => Subgroup.mem_prod.2 ⟨LocalParabolicEmbedding.loc_mem hwS (Subgroup.mem_prod.1 hk).1,
        LocalParabolicEmbedding.loc_mem hwS (Subgroup.mem_prod.1 hk).2⟩) h2
    have hs := satSum B hl hr hS w hwS hwc k hk β
    have cl : ∀ δ, MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) ((localToAdelicGL w).prodMap (localToAdelicGL w))
        (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) δ)) =
        MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa F b)) (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) δ) := by
      intro δ
      show MonoidAlgebra.mapDomain _ _ = _
      rw [LocalParabolicEmbedding.map_dbl, LocalParabolicEmbedding.map_dbl, LocalParabolicEmbedding.map_dbl]
      congr 1
      exact MonoidHom.ext fun x => Prod.ext rfl (show localToAdelicGL w 1 = 1 from map_one _)
    have cr : ∀ δ, MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) ((localToAdelicGL w).prodMap (localToAdelicGL w))
        (MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) δ)) =
        MonoidAlgebra.mapDomain (MonoidHom.inr (GLa F a) _) (dbl (Ol p) (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) δ) := by
      intro δ
      show MonoidAlgebra.mapDomain _ _ = _
      rw [LocalParabolicEmbedding.map_dbl, LocalParabolicEmbedding.map_dbl, LocalParabolicEmbedding.map_dbl]
      congr 1
      exact MonoidHom.ext fun x => Prod.ext (show localToAdelicGL w 1 = 1 from map_one _) rfl
    replace hm2 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) ((localToAdelicGL w).prodMap (localToAdelicGL w)) _ ∈ _ := hm2
    rw [map_sub, map_sum] at hm2
    simp only [map_smul, map_mul, cl, cr] at hm2
    rw [pj_eq]
    have := sub_mem hs hm2
    convert this using 1
    abel
end main
end ParabolicSatakeGenerator
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalHeckeDoubleCosetCentral
section gen
variable {R G : Type} [CommRing R] [Group G] (K : Subgroup G)
theorem fs_cong {α β : Type} {O : Set α} {O' : Set β} (φ : α → β) (hφ : Set.BijOn φ O O') (e : α → G) (e' : β → G)
    (h : ∀ c ∈ O, (e' (φ c))⁻¹ * e c ∈ K) :
    (∑ᶠ c ∈ O, MonoidAlgebra.single (e c) (1 : R)) - ∑ᶠ c ∈ O', MonoidAlgebra.single (e' c) (1 : R) ∈
      (Level.triv R K).ideal := by
  classical
  rw [← finsum_mem_eq_of_bijOn (f := fun c => MonoidAlgebra.single (e' (φ c)) (1 : R)) φ hφ (fun c _ => rfl)]
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (_ - _) 0]; exact zero_mem _
  by_cases hs : O.Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs, ← Finset.sum_sub_distrib]
    exact sum_mem fun c hc => ParabolicSatakeGenerator.single_sub_single_mem_triv_ideal₂ K (h c ((Set.Finite.mem_toFinset hs).1 hc))
  · have hi : ∀ f : α → G, (O ∩ Function.support fun c => MonoidAlgebra.single (f c) (1 : R)).Infinite := by
      intro f
      have : Function.support (fun c => MonoidAlgebra.single (f c) (1 : R)) = Set.univ :=
        Set.eq_univ_of_forall fun c => by simp
      rw [this, Set.inter_univ]; exact hs
    rw [finsum_mem_eq_zero_of_infinite (hi e), finsum_mem_eq_zero_of_infinite (hi (fun c => e' (φ c))), sub_zero]
    exact zero_mem _
theorem out_mem (g : G) : ((g : G ⧸ K).out)⁻¹ * g ∈ K := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [hh, mul_inv_rev, inv_mul_cancel_right]
  exact K.inv_mem h.2
theorem single_mul_fs {α : Type} (O : Set α) (z : G) (e : α → G) :
    MonoidAlgebra.single z (1 : R) * ∑ᶠ c ∈ O, MonoidAlgebra.single (e c) (1 : R) =
      ∑ᶠ c ∈ O, MonoidAlgebra.single (z * e c) (1 : R) := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  by_cases hs : O.Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [MonoidAlgebra.single_mul_single, one_mul]
  · have hi : ∀ f : α → G, (O ∩ Function.support fun c => MonoidAlgebra.single (f c) (1 : R)).Infinite := by
      intro f
      have : Function.support (fun c => MonoidAlgebra.single (f c) (1 : R)) = Set.univ :=
        Set.eq_univ_of_forall fun c => by simp
      rw [this, Set.inter_univ]; exact hs
    rw [finsum_mem_eq_zero_of_infinite (hi e), finsum_mem_eq_zero_of_infinite (hi (fun c => z * e c)), mul_zero]
theorem dbl_central (z δ : G) (hz : ∀ g, z * g = g * z) :
    MonoidAlgebra.single z (1 : R) * dbl R (MonoidHom.id G) K δ - dbl R (MonoidHom.id G) K (z * δ) ∈
      (Level.triv R K).ideal := by
  unfold ArithmeticGroupCohomology.dbl
  rw [single_mul_fs]
  refine fs_cong K (fun c : G ⧸ K => z • c) ⟨?_, ?_, ?_⟩ _ _ ?_
  · rintro _ ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    show (k : G) • ((z * δ : G) : G ⧸ K) = z • ((k : G) • ((δ : G) : G ⧸ K))
    rw [smul_smul, hz (k : G), mul_smul]
    rfl
  · intro c₁ _ c₂ _ h
    exact smul_left_cancel z h
  · rintro _ ⟨k, rfl⟩
    refine ⟨(k : G) • ((δ : G) : G ⧸ K), ⟨k, rfl⟩, ?_⟩
    show z • ((k : G) • ((δ : G) : G ⧸ K)) = (k : G) • ((z * δ : G) : G ⧸ K)
    rw [smul_smul, hz (k : G), mul_smul]
    rfl
  · intro c _
    have e : z • c = ((z * c.out : G) : G ⧸ K) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    simp only [MonoidHom.id_apply]
    rw [e]
    exact out_mem K _
end gen
end LocalHeckeDoubleCosetCentral
end WeightedShifting
end
end
section
open scoped Matrix
open Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace HeckeGeneratorInverse
section gen
variable {R Q G : Type} [CommRing R] [Group Q] [Group G]
theorem doubleCoset_mul_mul_of_mem (j : Q →* G) (K : Subgroup Q) (δ : Q) {k₁ k₂ : Q} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K) :
    dbl R j K (k₁ * δ * k₂) = dbl R j K δ := by
  unfold ArithmeticGroupCohomology.dbl
  have e : ((k₁ * δ * k₂ : Q) : Q ⧸ K) = (⟨k₁, h₁⟩ : K) • ((δ : Q) : Q ⧸ K) := by
    show ((k₁ * δ * k₂ : Q) : Q ⧸ K) = ((k₁ * δ : Q) : Q ⧸ K)
    refine QuotientGroup.eq.2 ?_
    have : (k₁ * δ * k₂)⁻¹ * (k₁ * δ) = k₂⁻¹ := by group
    rw [this]; exact K.inv_mem h₂
  rw [e, MulAction.orbit_smul]
theorem inl_inr_comm {A B : Type} [Group A] [Group B] (x : MonoidAlgebra R A) (y : MonoidAlgebra R B) :
    MonoidAlgebra.mapDomain (MonoidHom.inl A B) x * MonoidAlgebra.mapDomain (MonoidHom.inr A B) y =
      MonoidAlgebra.mapDomain (MonoidHom.inr A B) y * MonoidAlgebra.mapDomain (MonoidHom.inl A B) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add x x' hx hx' => rw [MonoidAlgebra.mapDomain_add, add_mul, mul_add, hx, hx']
  | single a r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add y y' hy hy' => rw [MonoidAlgebra.mapDomain_add, mul_add, add_mul, hy, hy']
    | single b s =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_comm r s]
      congr 1
      ext <;> simp
end gen
section loc
variable {F : Type} [Field F] [NumberField F] (w : Pl F)
def centralInvUniformizer (n : ℕ) : GL (Fin n) (Fv F w) := SymplecticTransfer.tμ n w (fun _ => -1)
theorem zS_val_eq_ite (n : ℕ) (i j : Fin n) : (centralInvUniformizer w n).val i j = if i = j then ((SymplecticTransfer.unif w)⁻¹ : (Fv F w)ˣ).val else 0 := by
  simp [centralInvUniformizer, SymplecticTransfer.tμ, SymplecticTransfer.dg, diagonal_apply]
theorem zS_mul_comm (n : ℕ) (g : GL (Fin n) (Fv F w)) : centralInvUniformizer w n * g = g * centralInvUniformizer w n := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [Units.val_mul, mul_apply, zS_val_eq_ite]
  simp [mul_comm]
def rv (n : ℕ) : GL (Fin n) (Fv F w) := SymplecticTransfer.permGL (Fv F w) Fin.revPerm
theorem reversal_mem_integralGL (n : ℕ) : rv w n ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := SymplecticTransfer.permGL_mem _
theorem conj_rev (n : ℕ) (μ : Fin n → ℤ) : (rv w n)⁻¹ * SymplecticTransfer.tμ n w μ * rv w n = SymplecticTransfer.tμ n w (fun i => μ i.rev) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [rv, SymplecticTransfer.mul_permGL, SymplecticTransfer.permGL_inv_mul]
  simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, diagonal_apply]
theorem minusculeDiagonal_inv_eq (n k : ℕ) (hk : k ≤ n) :
    (UnitaryTraceFormula.tk w n k)⁻¹ = centralInvUniformizer w n * ((rv w n)⁻¹ * UnitaryTraceFormula.tk w n (n - k) * rv w n) := by
  rw [UnitaryTraceFormula.tk, UnitaryTraceFormula.tk, conj_rev, centralInvUniformizer, ← SymplecticTransfer.tμ_add, ← SymplecticTransfer.tμ_neg]
  congr 1
  funext i
  simp only [Pi.neg_apply, Pi.add_apply, Fin.val_rev]
  split_ifs <;> omega
theorem central_mul_minusculeDiagonal (a i : ℕ) (hi : i ≤ a) :
    centralInvUniformizer w a * UnitaryTraceFormula.tk w a i = (rv w a)⁻¹ * (UnitaryTraceFormula.tk w a (a - i))⁻¹ * rv w a := by
  rw [UnitaryTraceFormula.tk, UnitaryTraceFormula.tk, ← SymplecticTransfer.tμ_neg, conj_rev, centralInvUniformizer, ← SymplecticTransfer.tμ_add]
  congr 1
  funext j
  simp only [Pi.neg_apply, Pi.add_apply, Fin.val_rev]
  split_ifs <;> omega
end loc
end HeckeGeneratorInverse
end WeightedShifting
end
end
section
open scoped Matrix
open Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalSatakeInverseTerms
open HeckeGeneratorInverse
section loc
variable {F : Type} [Field F] [NumberField F] (w : Pl F)
theorem zS_inv_apply_eq_zero_of_ne (n : ℕ) (i j : Fin n) (h : i ≠ j) : ((centralInvUniformizer w n)⁻¹).val i j = 0 := by
  rw [centralInvUniformizer, ← SymplecticTransfer.tμ_neg]; simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, diagonal_apply, h]
theorem zS_mem_parabolic (a b : ℕ) : centralInvUniformizer w (a + b) ∈ AutomorphicCohomology.parJ (Fv F w) (a + b) a := by
  have key : ∀ (M : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F w)), (∀ i j, i ≠ j → M i j = 0) →
      M.BlockTriangular fun x : Fin (a + b) => decide (a ≤ (x : ℕ)) := by
    intro M hM i j hij; exact hM i j (fun h => by subst h; exact lt_irrefl _ hij)
  exact ⟨key _ fun i j h => by rw [zS_val_eq_ite, if_neg h], key _ fun i j h => zS_inv_apply_eq_zero_of_ne w _ i j h⟩
def centralInvUniformizerParabolic (a b : ℕ) : AutomorphicCohomology.parJ (Fv F w) (a + b) a := ⟨centralInvUniformizer w (a + b), zS_mem_parabolic w a b⟩
theorem leviProjection_central {a b : ℕ} (p : AutomorphicCohomology.parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w))
    (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p) : p (centralInvUniformizerParabolic w a b) = (centralInvUniformizer w a, centralInvUniformizer w b) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · rw [(hp _).1]; show (centralInvUniformizer w (a + b)).val _ _ = _
    rw [zS_val_eq_ite, zS_val_eq_ite]; by_cases h : i = j <;> simp [h, Fin.ext_iff] <;> exact fun e => h (Fin.ext e)
  · rw [(hp _).2]; show (centralInvUniformizer w (a + b)).val _ _ = _
    rw [zS_val_eq_ite, zS_val_eq_ite]; by_cases h : i = j <;> simp [h, Fin.ext_iff] <;> exact fun e => h (Fin.ext e)
end loc
section alg
variable {S A B : Type} [CommRing S] [Group A] [Group B] (KA : Subgroup A) (KB : Subgroup B)
theorem tens_cong {X X' : MonoidAlgebra S A} {Y Y' : MonoidAlgebra S B} (hX : X - X' ∈ (Level.triv S KA).ideal)
    (hY : Y - Y' ∈ (Level.triv S KB).ideal) :
    MonoidAlgebra.mapDomain (MonoidHom.inl A B) X * MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y -
      MonoidAlgebra.mapDomain (MonoidHom.inl A B) X' * MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y' ∈
      (Level.triv S (KA.prod KB)).ideal := by
  have h1 := LocalParabolicEmbedding.mapDomain_mem_trivialLevel_ideal (MonoidHom.inl A B) KA (KA.prod KB) (fun k hk => Subgroup.mem_prod.2 ⟨hk, one_mem _⟩) hX
  have h2 := LocalParabolicEmbedding.mapDomain_mem_trivialLevel_ideal (MonoidHom.inr A B) KB (KA.prod KB) (fun k hk => Subgroup.mem_prod.2 ⟨one_mem _, hk⟩) hY
  have e : MonoidAlgebra.mapDomain (MonoidHom.inl A B) X * MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y -
      MonoidAlgebra.mapDomain (MonoidHom.inl A B) X' * MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y' =
      MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y * MonoidAlgebra.mapDomain (MonoidHom.inl A B) (X - X') +
      MonoidAlgebra.mapDomain (MonoidHom.inl A B) X' * MonoidAlgebra.mapDomain (MonoidHom.inr A B) (Y - Y') := by
    have s1 : MonoidAlgebra.mapDomain (MonoidHom.inl A B) (X - X') =
        MonoidAlgebra.mapDomain (MonoidHom.inl A B) X - MonoidAlgebra.mapDomain (MonoidHom.inl A B) X' :=
      map_sub (MonoidAlgebra.mapDomainAlgHom S S (MonoidHom.inl A B)) X X'
    have s2 : MonoidAlgebra.mapDomain (MonoidHom.inr A B) (Y - Y') =
        MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y - MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y' :=
      map_sub (MonoidAlgebra.mapDomainAlgHom S S (MonoidHom.inr A B)) Y Y'
    rw [s1, s2, mul_sub, mul_sub, inl_inr_comm X Y, inl_inr_comm X' Y]
    abel
  rw [e]
  exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
theorem single_tens (x : A) (y : B) (X : MonoidAlgebra S A) (Y : MonoidAlgebra S B) :
    MonoidAlgebra.single ((x, y) : A × B) (1 : S) *
      (MonoidAlgebra.mapDomain (MonoidHom.inl A B) X * MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y) =
    MonoidAlgebra.mapDomain (MonoidHom.inl A B) (MonoidAlgebra.single x 1 * X) *
      MonoidAlgebra.mapDomain (MonoidHom.inr A B) (MonoidAlgebra.single y 1 * Y) := by
  have e : MonoidAlgebra.single ((x, y) : A × B) (1 : S) = MonoidAlgebra.mapDomain (MonoidHom.inl A B) (MonoidAlgebra.single x 1) *
      MonoidAlgebra.mapDomain (MonoidHom.inr A B) (MonoidAlgebra.single y 1) := by
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext <;> simp
  rw [e, MonoidAlgebra.mapDomain_mul, MonoidAlgebra.mapDomain_mul]
  have c := inl_inr_comm X (MonoidAlgebra.single y (1 : S))
  calc _ = MonoidAlgebra.mapDomain (MonoidHom.inl A B) (MonoidAlgebra.single x 1) *
        ((MonoidAlgebra.mapDomain (MonoidHom.inr A B) (MonoidAlgebra.single y 1) * MonoidAlgebra.mapDomain (MonoidHom.inl A B) X) *
          MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y) := by simp only [mul_assoc]
    _ = MonoidAlgebra.mapDomain (MonoidHom.inl A B) (MonoidAlgebra.single x 1) *
        ((MonoidAlgebra.mapDomain (MonoidHom.inl A B) X * MonoidAlgebra.mapDomain (MonoidHom.inr A B) (MonoidAlgebra.single y 1)) *
          MonoidAlgebra.mapDomain (MonoidHom.inr A B) Y) := by rw [c]
    _ = _ := by simp only [mul_assoc]
end alg
section main
variable {F : Type} [Field F] [NumberField F] (w : Pl F)
theorem doubleCoset_term_mem_trivial_level_ideal {S : Type} [CommRing S] (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    MonoidAlgebra.single ((centralInvUniformizer w a, centralInvUniformizer w b)) (1 : S) * heckeDoubleCosetTensor S w a b i j -
      MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (UnitaryTraceFormula.tk w a (a - i))⁻¹) *
        MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (UnitaryTraceFormula.tk w b (b - j))⁻¹) ∈
      (Level.triv S ((SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b)))).ideal := by
  rw [heckeDoubleCosetTensor, single_tens]
  refine tens_cong _ _ ?_ ?_
  · have hc := LocalHeckeDoubleCosetCentral.dbl_central (R := S) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (centralInvUniformizer w a) (UnitaryTraceFormula.tk w a i) (zS_mul_comm w a)
    rwa [central_mul_minusculeDiagonal w a i hi, doubleCoset_mul_mul_of_mem _ _ _ (inv_mem (reversal_mem_integralGL w a)) (reversal_mem_integralGL w a)] at hc
  · have hc := LocalHeckeDoubleCosetCentral.dbl_central (R := S) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (centralInvUniformizer w b) (UnitaryTraceFormula.tk w b j) (zS_mul_comm w b)
    rwa [central_mul_minusculeDiagonal w b j hj, doubleCoset_mul_mul_of_mem _ _ _ (inv_mem (reversal_mem_integralGL w b)) (reversal_mem_integralGL w b)] at hc
end main
theorem locSatInv_of (hN : LocSatN) : SatakeGeneratorStatements.LocSatInv := by
  intro F _ _ w S _ a b k p hp hk
  obtain ⟨o, h1, h2⟩ := hN F w S a b (a + b - k) p hp (Nat.sub_le _ _)
  refine ⟨MonoidAlgebra.single (centralInvUniformizerParabolic w a b) 1 * o, ?_, ?_⟩
  · have hc := LocalHeckeDoubleCosetCentral.dbl_central (R := S) (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b))) (centralInvUniformizer w (a + b))
      ((rv w (a + b))⁻¹ * UnitaryTraceFormula.tk w (a + b) (a + b - k) * rv w (a + b)) (zS_mul_comm w _)
    rw [← minusculeDiagonal_inv_eq w _ _ hk, doubleCoset_mul_mul_of_mem _ _ _ (inv_mem (reversal_mem_integralGL w _)) (reversal_mem_integralGL w _)] at hc
    have e : MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype (MonoidAlgebra.single (centralInvUniformizerParabolic w a b) 1 * o) =
        MonoidAlgebra.single (centralInvUniformizer w (a + b)) 1 * MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (a + b) a).subtype o := by
      rw [MonoidAlgebra.mapDomain_mul, MonoidAlgebra.mapDomain_single]; rfl
    rw [e]
    have h3 := (Level.triv S (SymplecticTransfer.IntegralGLSubgroup w (Fin (a + b)))).ideal.mul_mem_left (MonoidAlgebra.single (centralInvUniformizer w (a + b)) 1) h1
    have := sub_mem h3 hc
    convert this using 1
    rw [mul_sub]; abel
  · have e : MonoidAlgebra.mapDomain p (MonoidAlgebra.single (centralInvUniformizerParabolic w a b) 1 * o) =
        MonoidAlgebra.single (centralInvUniformizer w a, centralInvUniformizer w b) 1 * MonoidAlgebra.mapDomain p o := by
      rw [MonoidAlgebra.mapDomain_mul, MonoidAlgebra.mapDomain_single, leviProjection_central w p hp]
    rw [e]
    have h3 := (Level.triv S ((SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b)))).ideal.mul_mem_left
      (MonoidAlgebra.single (centralInvUniformizer w a, centralInvUniformizer w b) 1) h2
    rw [mul_sub, Finset.mul_sum] at h3
    have r := Finset.sum_nbij' (s := (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 = a + b - k))
      (t := (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 = k))
      (f := fun q => ((Ideal.absNorm w.asIdeal : S) ^ ((a - (a - q.1)) * (b - q.2))) •
        (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (UnitaryTraceFormula.tk w a (a - q.1))⁻¹) *
          MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (UnitaryTraceFormula.tk w b (b - q.2))⁻¹)))
      (g := fun q => ((Ideal.absNorm w.asIdeal : S) ^ ((a - q.1) * q.2)) •
        (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (UnitaryTraceFormula.tk w a q.1)⁻¹) *
          MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (UnitaryTraceFormula.tk w b q.2)⁻¹)))
      (fun q => (a - q.1, b - q.2)) (fun q => (a - q.1, b - q.2))
      (fun q hq => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢; omega)
      (fun q hq => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢; omega)
      (fun q hq => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq; ext <;> simp <;> omega)
      (fun q hq => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq; ext <;> simp <;> omega)
      (fun q hq => rfl)
    rw [← r]
    have hsum : ∑ q ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun q => q.1 + q.2 = a + b - k),
      (MonoidAlgebra.single (centralInvUniformizer w a, centralInvUniformizer w b) 1 * (((Ideal.absNorm w.asIdeal : S) ^ (q.1 * (b - q.2))) • heckeDoubleCosetTensor S w a b q.1 q.2) -
        ((Ideal.absNorm w.asIdeal : S) ^ ((a - (a - q.1)) * (b - q.2))) •
        (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) (UnitaryTraceFormula.tk w a (a - q.1))⁻¹) *
          MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin b)) (UnitaryTraceFormula.tk w b (b - q.2))⁻¹))) ∈
        (Level.triv S ((SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b)))).ideal := Ideal.sum_mem _ (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        rw [Nat.sub_sub_self (by omega : q.1 ≤ a), mul_smul_comm, ← smul_sub, Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (doubleCoset_term_mem_trivial_level_ideal w a b q.1 q.2 (by omega) (by omega)))
    rw [Finset.sum_sub_distrib] at hsum
    have := add_mem h3 hsum
    rwa [sub_add_sub_cancel] at this
end LocalSatakeInverseTerms
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
theorem siegelProjectionExists_holds : SiegelProjectionExists := SiegelProjection.siegelProjectionExists_proof
theorem satLg_holds (hN : LocSatN) (hIw : LocalIwasawaDecomposition₂) : GlobalSatakeParabolic :=
  GlobalSatakeAssembly.satLg_of hIw (ParabolicSatakeGenerator.lgGen (LocalSatakeBlock.locSatB_of hN (LocalSatakeInverseTerms.locSatInv_of hN)))
theorem satUg_holds (hG : SatakeGeneratorStatements.SatakeSiegelGenerator) : GlobalSatakeSiegel := GlobalSatakeAssembly.satUg_of UnitaryLevelLeviImage.ugK hG
end WeightedShifting
end
end
