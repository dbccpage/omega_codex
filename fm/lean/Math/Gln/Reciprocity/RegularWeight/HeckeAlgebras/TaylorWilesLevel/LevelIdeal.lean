import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TaylorWilesPrimes
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
section

open scoped Classical
open ArithmeticGroupCohomology (Level transl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace LevelIdealCriterion
variable {𝒢 : Type} [Group 𝒢] {A : Type} [CommRing A]

abbrev LevelIdealQuotient₂ (A : Type) [CommRing A] (K : Subgroup 𝒢) : Type :=
  MonoidAlgebra A 𝒢 ⧸ ((Level.triv A K).ideal : Submodule (MonoidAlgebra A 𝒢) (MonoidAlgebra A 𝒢))

def universalInvariantFunction (A : Type) [CommRing A] (K : Subgroup 𝒢) : 𝒢 → LevelIdealQuotient₂ A K :=
  fun g => Submodule.Quotient.mk (MonoidAlgebra.single g (1 : A))

theorem triv_chi (K : Subgroup 𝒢) (k : (Level.triv A K).K) : ((Level.triv A K).χ k).val = 1 := rfl

theorem gen_mem {K : Subgroup 𝒢} {k : 𝒢} (hk : k ∈ K) :
    MonoidAlgebra.single k (1 : A) - 1 ∈ (Level.triv A K).ideal := by
  have h : MonoidAlgebra.single k (1 : A) - MonoidAlgebra.single 1 ((Level.triv A K).χ ⟨k, hk⟩).val ∈
      (Level.triv A K).ideal := Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
  rwa [triv_chi, ← MonoidAlgebra.one_def] at h

theorem universalInvariantFunction_mem (K : Subgroup 𝒢) : universalInvariantFunction A K ∈ (Level.triv A K).sub (LevelIdealQuotient₂ A K) := by
  intro k g
  rw [triv_chi, one_smul]
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  have e : MonoidAlgebra.single (g * k.1) (1 : A) - MonoidAlgebra.single g 1 =
      MonoidAlgebra.single g 1 * (MonoidAlgebra.single k.1 1 - 1) := by
    simp only [mul_sub, MonoidAlgebra.single_mul_single, mul_one]
  rw [e]
  exact Ideal.mul_mem_left _ _ (gen_mem k.2)

theorem transl_universalInvariantFunction (K : Subgroup 𝒢) (x : MonoidAlgebra A 𝒢) (g : 𝒢) :
    transl (LevelIdealQuotient₂ A K) x (universalInvariantFunction A K) g = Submodule.Quotient.mk (MonoidAlgebra.single g 1 * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, mul_add]; rfl
  | single h c =>
    rw [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.single_mul_single, one_mul, universalInvariantFunction]
    rw [← Submodule.Quotient.mk_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem mem_ideal_of {K : Subgroup 𝒢} {x : MonoidAlgebra A 𝒢} (h : transl (LevelIdealQuotient₂ A K) x (universalInvariantFunction A K) = 0) :
    x ∈ (Level.triv A K).ideal := by
  have := congrFun h 1
  rw [transl_universalInvariantFunction, ← MonoidAlgebra.one_def, one_mul] at this
  exact (Submodule.Quotient.mk_eq_zero _).1 this

theorem mem_ideal_iff {K : Subgroup 𝒢} {x : MonoidAlgebra A 𝒢} : x ∈ (Level.triv A K).ideal ↔
    ∀ (N : Type) [AddCommGroup N] [Module A N] (f : 𝒢 → N), f ∈ (Level.triv A K).sub N → transl N x f = 0 :=
  ⟨fun hx N _ _ f hf => (Level.triv A K).mem_sub.1 hf x hx, fun h => mem_ideal_of (h _ _ (universalInvariantFunction_mem K))⟩

theorem hecke_of {K : Subgroup 𝒢} {t : MonoidAlgebra A 𝒢}
    (h : transl (LevelIdealQuotient₂ A K) t (universalInvariantFunction A K) ∈ (Level.triv A K).sub (LevelIdealQuotient₂ A K)) : t ∈ (Level.triv A K).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h1 := h k 1
    rw [triv_chi, one_smul, transl_universalInvariantFunction, transl_universalInvariantFunction, one_mul, Submodule.Quotient.eq] at h1
    show (MonoidAlgebra.single k.1 (1 : A) - MonoidAlgebra.single 1 ((Level.triv A K).χ k).val) * t ∈ _
    rw [triv_chi, ← MonoidAlgebra.one_def, sub_mul, one_mul]
    rwa [← MonoidAlgebra.one_def, one_mul] at h1

theorem mem_hecke_iff {K : Subgroup 𝒢} {t : MonoidAlgebra A 𝒢} : t ∈ (Level.triv A K).hecke ↔
    ∀ (N : Type) [AddCommGroup N] [Module A N] (f : 𝒢 → N), f ∈ (Level.triv A K).sub N →
      transl N t f ∈ (Level.triv A K).sub N :=
  ⟨fun ht N _ _ f hf => (Level.triv A K).transl_mem ht hf, fun h => hecke_of (h _ _ (universalInvariantFunction_mem K))⟩

theorem sysOf_mem {K : Subgroup 𝒢} {I : Type} (X : I → Multiset 𝒢)
    (hm : ∀ i, opS A (X i) ∈ (Level.triv A K).hecke)
    (hc : ∀ i j, opS A (X i) * opS A (X j) - opS A (X j) * opS A (X i) ∈ (Level.triv A K).ideal) :
    ∃ a : (Level.triv A K).Act (MvPolynomial I A), IsSys a X := by
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk A 𝒢 I (Level.triv A K)).1 (fun i => opS A (X i)) hm hc
  refine ⟨a, fun i => ?_⟩
  rw [ha i, sub_self]
  exact zero_mem _

theorem sysOf {K : Subgroup 𝒢} {I : Type} (X : I → Multiset 𝒢)
    (hp : ∀ (N : Type) [AddCommGroup N] [Module A N] (i : I) (f : 𝒢 → N), f ∈ (Level.triv A K).sub N →
      transl N (opS A (X i)) f ∈ (Level.triv A K).sub N)
    (hc : ∀ (N : Type) [AddCommGroup N] [Module A N] (i j : I) (f : 𝒢 → N), f ∈ (Level.triv A K).sub N →
      transl N (opS A (X i)) (transl N (opS A (X j)) f) = transl N (opS A (X j)) (transl N (opS A (X i)) f)) :
    ∃ a : (Level.triv A K).Act (MvPolynomial I A), IsSys a X := by
  refine sysOf_mem X (fun i => hecke_of (hp _ i _ (universalInvariantFunction_mem K))) fun i j => mem_ideal_of ?_
  have := hc (LevelIdealQuotient₂ A K) i j _ (universalInvariantFunction_mem K)
  rw [map_sub, LinearMap.sub_apply, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, this, sub_self]

end LevelIdealCriterion
end NormFunctor
end
end
section

open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl transl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace LocalComponentCommutation
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m : ℕ}

theorem cmp_loc (w : Pl L) (x : GL (Fin m) (Fv L w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl L} (h : w' ≠ w) (x : GL (Fin m) (Fv L w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : GLa L m} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin m) (Fv L w) => x.val a b) (h w))
theorem comm_of {w : Pl L} {y : GLa L m} (hy : localComponentGL w y = 1) (h : GL (Fin m) (Fv L w)) : Commute y (localToAdelicGL w h) := by
  refine gl_ext fun u => ?_
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e; rw [hy, one_mul, mul_one]
  · rw [cmp_loc_ne e, one_mul, mul_one]
theorem loc_comm {w u : Pl L} (h : u ≠ w) (a : GL (Fin m) (Fv L w)) (b : GL (Fin m) (Fv L u)) :
    Commute (localToAdelicGL w a) (localToAdelicGL u b) := comm_of (cmp_loc_ne h a) b
theorem mem_prod {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} {g : GLa L m} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]
theorem loc_mem {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} {w : Pl L} {x : GL (Fin m) (Fv L w)} (h : x ∈ J w) :
    localToAdelicGL w x ∈ prodGL J := mem_prod.2 fun u => by
  by_cases e : u = w
  · subst e; rwa [cmp_loc]
  · rw [cmp_loc_ne e]; exact one_mem _
theorem fac {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} (w : Pl L) : ∀ x ∈ prodGL J, ∃ k, localToAdelicGL w k ∈ prodGL J ∧
    ∀ h, Commute (x * (localToAdelicGL w k)⁻¹) (localToAdelicGL w h) := fun x hx =>
  ⟨localComponentGL w x, loc_mem (mem_prod.1 hx w), fun h => comm_of (by rw [map_mul, map_inv, cmp_loc, mul_inv_cancel]) h⟩

theorem integralGL_eq_Kx (w : Pl L) (m : ℕ) : SymplecticTransfer.IntegralGLSubgroup w (Fin m) = TameTaylorWilesSystems.Kx w m := ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm

theorem tk_apply_eq_zero_of_ne (w : Pl L) (k : ℕ) : ∀ i j, i ≠ j → (UnitaryTraceFormula.tk w m k).val i j = 0 := fun i j h => by
  show Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ h

theorem orb_fin (w : Pl L) (δ : GL (Fin m) (Fv L w)) (hd : ∀ i j, i ≠ j → δ.val i j = 0) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (δ : GL (Fin m) (Fv L w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m))).Finite := by
  have hl : ArithmeticGroupCohomology.IsLocLev (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup w (Fin m))) (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ArithmeticGroupCohomology.IsDom (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup w (Fin m))) δ := ⟨hd, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, -⟩ := ArithmeticGroupCohomology.locComm L w m ℂ _ _ hl δ δ dm dm
  obtain ⟨X, hX⟩ := ArithmeticGroupCohomology.LevelIdealQuotient.reps_ex _ δ f1
  exact ArithmeticGroupCohomology.LevelIdealQuotient.orbit_fin (Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup w (Fin m))) hX

theorem finite_orbit_integralGL_tk (w : Pl L) (k : ℕ) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k : GL (Fin m) (Fv L w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m))).Finite :=
  orb_fin w _ (tk_apply_eq_zero_of_ne w k)

theorem opS_sphX_eq_dbl (A : Type) [CommRing A] (w : Pl L) (k : ℕ) :
    opS A (sphX m w k) = dbl A (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k) := by
  have hf := finite_orbit_integralGL_tk (m := m) w k
  rw [sphX, dif_pos hf, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, opS, Multiset.map_map]
  rfl

end LocalComponentCommutation
end NormFunctor
end
end
section

open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl transl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace HeckeLevelIdeal
open LocalComponentCommutation
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m : ℕ}

theorem ideal_hecke {S 𝒢 : Type} [CommRing S] [Group 𝒢] (R : Level S 𝒢) {t} (h : t ∈ R.ideal) : t ∈ R.hecke :=
  fun x _ => R.ideal.mul_mem_left x h

theorem comm_congr {S 𝒢 : Type} [CommRing S] [Group 𝒢] (R : Level S 𝒢) {h h' d d' : MonoidAlgebra S 𝒢}
    (m : h ∈ R.hecke) (m' : h' ∈ R.hecke) (c : h * h' - h' * h ∈ R.ideal) (e : h - d ∈ R.ideal)
    (e' : h' - d' ∈ R.ideal) : d * d' - d' * d ∈ R.ideal := by
  have key : d * d' - d' * d = (h * h' - h' * h) - h * (h' - d') - (h - d) * h' + (h - d) * (h' - d') + h' * (h - d) +
      (h' - d') * h - (h' - d') * (h - d) := by noncomm_ring
  rw [key]
  exact sub_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem c (R.ideal.mul_mem_left _ e')) (m' _ e))
    (R.ideal.mul_mem_left _ e')) (R.ideal.mul_mem_left _ e)) (m _ e')) (R.ideal.mul_mem_left _ e)

theorem level_eq {S 𝒢 : Type} [CommRing S] [Group 𝒢] (R : Level S 𝒢) (K : Subgroup 𝒢) (hK : R.K = K)
    (hχ : ∀ k, R.χ k = 1) : R = Level.triv S K := by
  obtain ⟨K', χ⟩ := R
  obtain rfl : K' = K := hK
  show _ = Level.mk _ 1
  congr 1
  exact MonoidHom.ext hχ

theorem dbl_map (A : Type) [CommRing A] {G H : Type} [Group G] [Group H] (j : H →* G) (K : Subgroup H) (δ : H)
    (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    dbl A j K δ = MonoidAlgebra.mapDomain j (dbl A (MonoidHom.id H) K δ) := by
  rw [dbl, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  have := map_sum (MonoidAlgebra.mapDomainRingHom A j)
    (fun h : H ⧸ K => MonoidAlgebra.single ((MonoidHom.id H) h.out) (1 : A)) hf.toFinset
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun h _ => ?_
  show _ = MonoidAlgebra.mapDomain j _
  simp [MonoidAlgebra.mapDomain_single]

theorem mapDomain_mul_mapDomain_comm {S 𝒢 H H' : Type} [CommRing S] [Group 𝒢] [Group H] [Group H'] (j : H →* 𝒢) (j' : H' →* 𝒢)
    (hc : ∀ h h', Commute (j h) (j' h')) (t : MonoidAlgebra S H) (t' : MonoidAlgebra S H') :
    MonoidAlgebra.mapDomain j t * MonoidAlgebra.mapDomain j' t' =
      MonoidAlgebra.mapDomain j' t' * MonoidAlgebra.mapDomain j t := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
  | single h c =>
    induction t' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
    | single h' c' =>
      simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, (hc h h').eq, mul_comm c]

theorem res_triv (A : Type) [CommRing A] {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} {w : Pl L}
    (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) :
    (Level.triv A (prodGL J)).res (localToAdelicGL w) = Level.triv A (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) := by
  refine level_eq _ _ (Subgroup.ext fun x => ?_) fun k => rfl
  show localToAdelicGL w x ∈ prodGL J ↔ _
  constructor
  · intro h
    have := mem_prod.1 h w
    rwa [cmp_loc, hJ] at this
  · intro h
    exact loc_mem (hJ ▸ h)

theorem place (A : Type) [CommRing A] {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} (v : Pl L)
    (hJ : J v = SymplecticTransfer.IntegralGLSubgroup v (Fin m)) (δ δ' : GL (Fin m) (Fv L v))
    (hd : ∀ i j, i ≠ j → δ.val i j = 0) (hd' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    dbl A (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) δ ∈ (Level.triv A (prodGL J)).hecke ∧
    dbl A (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) δ * dbl A (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) δ' -
      dbl A (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) δ' * dbl A (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) δ ∈ (Level.triv A (prodGL J)).ideal := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob A _ _ (Level.triv A (prodGL J)) (localToAdelicGL v) (fac v)
  rw [res_triv A hJ] at g1 g2
  set Lk : Level A (GL (Fin m) (Fv L v)) := Level.triv A (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) with hLk
  have hl : ArithmeticGroupCohomology.IsLocLev Lk (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ∀ t : GL (Fin m) (Fv L v), (∀ i j, i ≠ j → t.val i j = 0) → ArithmeticGroupCohomology.IsDom Lk t := fun t ht =>
    ⟨ht, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨f1, m1, c1, -, -, k1⟩ := ArithmeticGroupCohomology.locComm L v m A Lk _ hl δ δ' (dm _ hd) (dm _ hd')
  obtain ⟨f2, m2, -, -, -, k2⟩ := ArithmeticGroupCohomology.locComm L v m A Lk _ hl δ' δ (dm _ hd') (dm _ hd)
  have e1 := k1 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have e2 := k2 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have o1 := orb_fin (m := m) v δ hd
  have o2 := orb_fin (m := m) v δ' hd'
  rw [dbl_map A _ _ _ o1, dbl_map A _ _ _ o2]
  have md : dbl A (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) δ ∈ Lk.hecke := by
    have := sub_mem m1 (ideal_hecke Lk e1)
    rwa [sub_sub_cancel] at this
  refine ⟨g2 _ md, ?_⟩
  have c := comm_congr Lk m1 m2 c1 e1 e2
  have : MonoidAlgebra.mapDomain (localToAdelicGL v) _ ∈ (Level.triv A (prodGL J)).ideal := g1 _ c
  rw [← MonoidAlgebra.mapDomainRingHom_apply, map_sub, map_mul, map_mul] at this
  exact this

theorem sph_place (A : Type) [CommRing A] {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} (w : Pl L)
    (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (k k' : ℕ) :
    opS A (sphX m w k) ∈ (Level.triv A (prodGL J)).hecke ∧
    opS A (sphX m w k) * opS A (sphX m w k') - opS A (sphX m w k') * opS A (sphX m w k) ∈
      (Level.triv A (prodGL J)).ideal := by
  rw [opS_sphX_eq_dbl, opS_sphX_eq_dbl]
  exact place A w hJ _ _ (tk_apply_eq_zero_of_ne w k) (tk_apply_eq_zero_of_ne w k')

theorem sph_ne (A : Type) [CommRing A] {w w' : Pl L} (h : w ≠ w') (k k' : ℕ) :
    opS A (sphX m w k) * opS A (sphX m w' k') = opS A (sphX m w' k') * opS A (sphX m w k) := by
  rw [opS_sphX_eq_dbl, opS_sphX_eq_dbl, dbl_map A _ _ _ (finite_orbit_integralGL_tk w k), dbl_map A _ _ _ (finite_orbit_integralGL_tk w' k'),
    mapDomain_mul_mapDomain_comm _ _ (fun a b => loc_comm (Ne.symm h) a b)]

theorem sph_comm_loc (A : Type) [CommRing A] {w u : Pl L} (h : u ≠ w) (k : ℕ) (t : MonoidAlgebra A (GL (Fin m) (Fv L u))) :
    opS A (sphX m w k) * MonoidAlgebra.mapDomain (localToAdelicGL u) t = MonoidAlgebra.mapDomain (localToAdelicGL u) t * opS A (sphX m w k) := by
  rw [opS_sphX_eq_dbl, dbl_map A _ _ _ (finite_orbit_integralGL_tk w k), mapDomain_mul_mapDomain_comm _ _ (fun a b => loc_comm h a b)]

theorem sph_comm_fun (A : Type) [CommRing A] {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} (w w' : Pl L)
    (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (k k' : ℕ) (N : Type) [AddCommGroup N] [Module A N] (f : GLa L m → N)
    (hf : f ∈ (Level.triv A (prodGL J)).sub N) :
    transl N (opS A (sphX m w k)) (transl N (opS A (sphX m w' k')) f) =
      transl N (opS A (sphX m w' k')) (transl N (opS A (sphX m w k)) f) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  by_cases e : w = w'
  · subst e
    have := (Level.triv A (prodGL J)).mem_sub.1 hf _ (sph_place A w hJ k k').2
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
  · rw [sph_ne A e]

theorem exists_isSys_prodGL (A : Type) [CommRing A] (J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))) (S : Finset (Pl L))
    (hJ : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) :
    ∃ a : (Level.triv A (prodGL J)).Act (MvPolynomial (IxS m S) A), IsSys a (sphericalHeckeMultiset m S) := by
  refine LevelIdealCriterion.sysOf_mem _ (fun x => (sph_place A x.1.1 (hJ _ x.1.2) _ 0).1) fun x y => ?_
  show opS A (sphX m x.1.1 _) * opS A (sphX m y.1.1 _) - opS A (sphX m y.1.1 _) * opS A (sphX m x.1.1 _) ∈ _
  by_cases e : x.1.1 = y.1.1
  · rw [← e]
    exact (sph_place A x.1.1 (hJ _ x.1.2) _ _).2
  · rw [sph_ne A e, sub_self]
    exact zero_mem _

end HeckeLevelIdeal
end NormFunctor
end
end
section

open scoped Classical
open ArithmeticGroupCohomology (Level prodGL)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace C

theorem sysExM : NormFunctor.C.SysEx := by
  intro L _ _ m l _ ι hm J S hJ
  have off : ∀ w ∉ S, (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w) = SymplecticTransfer.IntegralGLSubgroup w (Fin m) := fun w hw => by
    rw [if_neg (fun h => hw (hJ.ell w h)), hJ.off w hw]
  refine ⟨fun A _ => HeckeLevelIdeal.exists_isSys_prodGL A _ S off, ?_⟩
  obtain ⟨a, ha⟩ := HeckeLevelIdeal.exists_isSys_prodGL ℂ J S hJ.off
  refine ⟨a, ha, fun x => ?_⟩
  have := ha x
  rw [sphericalHeckeMultiset, LocalComponentCommutation.opS_sphX_eq_dbl] at this
  exact this

end C
end NormFunctor
end
end
section

open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL prodGL)

noncomputable section
namespace NormFunctor
namespace LocalProductEmbedding
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m q : ℕ} (w : Fin q → Pl L)

theorem noncommProd_eq_one_of_forall_eq_one {ι β : Type} [Monoid β] (s : Finset ι) (f : ι → β) (comm) (h1 : ∀ k ∈ s, f k = 1) :
    s.noncommProd f comm = 1 := by
  rw [Finset.noncommProd_eq_pow_card s f comm 1 h1, one_pow]

set_option backward.isDefEq.respectTransparency false in
theorem noncommProd_eq_single {ι β : Type} [Monoid β] (s : Finset ι) (f : ι → β)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute f)) {i : ι} (hi : i ∈ s)
    (h1 : ∀ k ∈ s, k ≠ i → f k = 1) : s.noncommProd f comm = f i := by
  rw [← Finset.noncommProd_erase_mul s hi f comm, noncommProd_eq_one_of_forall_eq_one _ _ _ (fun k hk => h1 k (Finset.mem_of_mem_erase hk)
    (Finset.ne_of_mem_erase hk)), one_mul]

variable {w}

theorem hcomm (hw : Function.Injective w) : Pairwise fun i j => ∀ (x : TameTaylorWilesSystems.Gv (w i) m) (y : TameTaylorWilesSystems.Gv (w j) m), Commute (localToAdelicGL (w i) x) (localToAdelicGL (w j) y) :=
  fun _ _ hij _ _ => LocalComponentCommutation.loc_comm (hw.ne hij).symm _ _

def localProductEmbeddingGL (hw : Function.Injective w) : GQ w m →* GLa L m := MonoidHom.noncommPiCoprod (fun i => localToAdelicGL (w i)) (hcomm hw)

def localProductProjection : GLa L m →* GQ w m := MonoidHom.pi fun i => localComponentGL (w i)

theorem localProductEmbedding_mulSingle (hw : Function.Injective w) (i : Fin q) (x : TameTaylorWilesSystems.Gv (w i) m) : localProductEmbeddingGL hw (Pi.mulSingle i x) = localToAdelicGL (w i) x :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem cmpGL_localProductEmbedding (hw : Function.Injective w) (i : Fin q) (h : GQ w m) : localComponentGL (w i) (localProductEmbeddingGL hw h) = h i := by
  rw [localProductEmbeddingGL, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd]
  refine (noncommProd_eq_single _ _ _ (Finset.mem_univ i) fun k _ hk => LocalComponentCommutation.cmp_loc_ne (hw.ne hk).symm _).trans ?_
  exact LocalComponentCommutation.cmp_loc _ _

set_option backward.isDefEq.respectTransparency false in
theorem cmpGL_localProductEmbedding_of_ne (hw : Function.Injective w) {u : Pl L} (hu : ∀ i, u ≠ w i) (h : GQ w m) : localComponentGL u (localProductEmbeddingGL hw h) = 1 := by
  rw [localProductEmbeddingGL, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd]
  exact noncommProd_eq_one_of_forall_eq_one _ _ _ fun k _ => LocalComponentCommutation.cmp_loc_ne (hu k) _

theorem localProductProjection_apply (g : GLa L m) (i : Fin q) : localProductProjection (w := w) (m := m) g i = localComponentGL (w i) g := rfl

def productLevelFactors (hw : Function.Injective w) (J : ∀ u : Pl L, Subgroup (GL (Fin m) (Fv L u))) (hJ : ∀ i, J (w i) = TameTaylorWilesSystems.Kx (w i) m) :
    HyperspecialFactorData w m (GLa L m) (prodGL J) where
  j := localProductEmbeddingGL hw
  p := localProductProjection
  pj h := funext fun i => cmpGL_localProductEmbedding hw i h
  cm g h hg := LocalComponentCommutation.gl_ext fun u => by
    rw [map_mul, map_mul]
    by_cases e : ∃ i, u = w i
    · obtain ⟨i, rfl⟩ := e
      have : localComponentGL (w i) g = 1 := congrFun hg i
      rw [this, one_mul, mul_one]
    · simp only [not_exists] at e
      rw [cmpGL_localProductEmbedding_of_ne hw e, one_mul, mul_one]
  pK u hu := (Subgroup.mem_pi _).2 fun i _ => by
    rw [localProductProjection_apply, ← hJ i]; exact LocalComponentCommutation.mem_prod.1 hu (w i)
  jK h hh := LocalComponentCommutation.mem_prod.2 fun u => by
    by_cases e : ∃ i, u = w i
    · obtain ⟨i, rfl⟩ := e
      rw [cmpGL_localProductEmbedding, hJ i]; exact (Subgroup.mem_pi _).1 hh i (Set.mem_univ _)
    · simp only [not_exists] at e
      rw [cmpGL_localProductEmbedding_of_ne hw e]; exact one_mem _

end LocalProductEmbedding
end NormFunctor

end
end
section

open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL prodGL)

noncomputable section
namespace NormFunctor
namespace SphericalDoubleCosets₂
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m : ℕ}

theorem dia_eq_dg_zpow {w : Pl L} (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (n : Fin m → ℤ) : TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n = SymplecticTransfer.dg (fun i => ϖ ^ n i) :=
  Units.ext rfl

theorem coset {w : Pl L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (k : ℕ) :
    (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k))⁻¹ * UnitaryTraceFormula.tk w m k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  have e : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k))⁻¹ * UnitaryTraceFormula.tk w m k =
      SymplecticTransfer.dg (fun i => (ϖ ^ (if (i : ℕ) < k then (1 : ℤ) else 0))⁻¹ * SymplecticTransfer.unif w ^ (if (i : ℕ) < k then (1 : ℤ) else 0)) := by
    rw [TameTaylorWilesSystems.diagonalPowerOnSet, dia_eq_dg_zpow, UnitaryTraceFormula.tk, SymplecticTransfer.tμ, ← SymplecticTransfer.diagonalGL_inv₃, ← SymplecticTransfer.diagonalGL_mul₂]
    congr 1
    funext i
    simp [TameTaylorWilesSystems.firstS]
  rw [e, SymplecticTransfer.diagonal_mem_integralGL_iff]
  intro i
  have hn : ‖(ϖ : TameTaylorWilesSystems.Fv w)‖ = SymplecticTransfer.qv w ^ (-1 : ℤ) := SymplecticTransfer.norm_of_val w hϖ
  split_ifs
  · rw [zpow_one, zpow_one, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hn, SymplecticTransfer.norm_unif,
      zpow_neg_one, inv_mul_cancel₀ (inv_ne_zero (ne_of_gt (SymplecticTransfer.residueCard_pos₃ w)))]
  · simp

variable {q : ℕ} {w : Fin q → Pl L} (hw : Function.Injective w)
  (J : ∀ u : Pl L, Subgroup (GL (Fin m) (Fv L u))) (hJ : ∀ i, J (w i) = TameTaylorWilesSystems.Kx (w i) m)

theorem spherical_operator_doubleCoset {ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (i : Fin q) (hϖ : TameTaylorWilesSystems.Unif (ϖ i)) (k : ℕ) :
    (LocalProductEmbedding.productLevelFactors hw J hJ).IsDoubleCosetList (MaximalCompactAtQ w m) (piQ ϖ i (TameTaylorWilesSystems.firstS m k)) (sphX m (w i) k) := by
  have hf := LocalComponentCommutation.finite_orbit_integralGL_tk (m := m) (w i) k
  have kq : ∀ x : GQ w m, x ∈ MaximalCompactAtQ w m ↔ ∀ i', x i' ∈ SymplecticTransfer.IntegralGLSubgroup (w i') (Fin m) := fun x => by
    rw [NormFunctor.AntitoneHeckeRelation.pi_mem]; simp only [LocalComponentCommutation.integralGL_eq_Kx]
  set K := SymplecticTransfer.IntegralGLSubgroup (w i) (Fin m)
  set gi := TameTaylorWilesSystems.diagonalPowerOnSet (ϖ i) (TameTaylorWilesSystems.firstS m k)
  set tk := UnitaryTraceFormula.tk (w i) m k
  have hc : gi⁻¹ * tk ∈ K := coset hϖ k
  have inj : Function.Injective fun c : GL (Fin m) (Fv L (w i)) ⧸ K => (Pi.mulSingle i c.out : GQ w m) :=
    fun a b h => by
      have h' : a.out = b.out := Pi.mulSingle_injective i h
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, h']
  refine ⟨hf.toFinset.map ⟨_, inj⟩, ?_, ?_, ?_⟩
  · rw [sphX, dif_pos hf, Finset.map_val, Multiset.map_map]
    congr 1
    funext c
    exact (LocalProductEmbedding.localProductEmbedding_mulSingle hw i c.out).symm
  · intro z hz
    obtain ⟨o, ho, rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨κ, hκ⟩ := hf.mem_toFinset.1 ho
    have e1 : (QuotientGroup.mk ((κ : GL (Fin m) (Fv L (w i))) * tk) : GL (Fin m) (Fv L (w i)) ⧸ K) = o := by
      rw [← hκ]; rfl
    have e2 : ((κ : GL (Fin m) (Fv L (w i))) * tk)⁻¹ * o.out ∈ K := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', e1]
    refine ⟨Pi.mulSingle i (κ : GL (Fin m) (Fv L (w i))), (kq _).2 fun i' => ?_,
      Pi.mulSingle i (gi⁻¹ * tk * (((κ : GL (Fin m) (Fv L (w i))) * tk)⁻¹ * o.out)), (kq _).2 fun i' => ?_, ?_⟩
    · by_cases h : i' = i
      · subst h; rw [Pi.mulSingle_eq_same]; exact κ.2
      · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _
    · by_cases h : i' = i
      · subst h; rw [Pi.mulSingle_eq_same]; exact mul_mem hc e2
      · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _
    · show (Pi.mulSingle i o.out : GQ w m) = (Pi.mulSingle i (κ : GL (Fin m) (Fv L (w i))) : GQ w m) *
        (Pi.mulSingle i gi : GQ w m) * _
      rw [← Pi.mulSingle_mul, ← Pi.mulSingle_mul]
      congr 1
      group
  · intro c hcK
    have hci : c i ∈ K := (kq c).1 hcK i
    set o : GL (Fin m) (Fv L (w i)) ⧸ K := QuotientGroup.mk (c i * gi)
    have ho : o ∈ MulAction.orbit K (tk : GL (Fin m) (Fv L (w i)) ⧸ K) := by
      refine ⟨⟨c i, hci⟩, ?_⟩
      show (QuotientGroup.mk (c i * tk) : GL (Fin m) (Fv L (w i)) ⧸ K) = QuotientGroup.mk (c i * gi)
      rw [QuotientGroup.eq]
      have : (c i * tk)⁻¹ * (c i * gi) = (gi⁻¹ * tk)⁻¹ := by group
      rw [this]; exact inv_mem hc
    have hout : o.out⁻¹ * (c i * gi) ∈ K := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    refine ⟨Pi.mulSingle i o.out, ⟨Finset.mem_map.2 ⟨o, hf.mem_toFinset.2 ho, rfl⟩, (kq _).2 fun i' => ?_⟩, ?_⟩
    · by_cases h : i' = i
      · subst h
        simp only [piQ, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same]
        exact hout
      · simp only [piQ, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne h, inv_one, one_mul, mul_one]
        exact (kq c).1 hcK i'
    · rintro z ⟨hz, hz'⟩
      obtain ⟨o', -, rfl⟩ := Finset.mem_map.1 hz
      have h1 := (kq _).1 hz' i
      have h1' : o'.out⁻¹ * (c i * gi) ∈ K := by simpa [piQ, Pi.mulSingle_eq_same] using h1
      have h2 : o' = o := by rw [← QuotientGroup.out_eq' o']; exact QuotientGroup.eq.2 h1'
      show (Pi.mulSingle i o'.out : GQ w m) = (Pi.mulSingle i o.out : GQ w m)
      rw [h2]

theorem mem_cap {Γ : Type} [Group Γ] {J J' : Subgroup Γ} {g : Γ} {x : J} :
    x ∈ TameTaylorWilesSystems.cap J J' g ↔ ∃ y ∈ J', g * y * g⁻¹ = x := by
  unfold TameTaylorWilesSystems.cap
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

theorem exists_doubleCoset_reps_of_finite {F : Type} [Field F] [NumberField F] {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
    {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (D : HyperspecialFactorData w m 𝒢 K) (J : Subgroup (GQ w m)) (g : GQ w m)
    (hfin : Finite (J ⧸ TameTaylorWilesSystems.cap J J g)) : ∃ X, D.IsDoubleCosetList J g X := by
  haveI := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J g)
  refine ⟨(Finset.univ.image fun c : J ⧸ TameTaylorWilesSystems.cap J J g => ((c.out : J) : GQ w m) * g).val.map D.j, _, rfl, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨_, (c.out : J).2, 1, one_mem _, by rw [mul_one]⟩
  · intro c hc
    set o : J ⧸ TameTaylorWilesSystems.cap J J g := QuotientGroup.mk ⟨c, hc⟩
    have h1 : (o.out : J)⁻¹ * ⟨c, hc⟩ ∈ TameTaylorWilesSystems.cap J J g := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    obtain ⟨y, hy, ey⟩ := mem_cap.1 h1
    refine ⟨((o.out : J) : GQ w m) * g, ⟨Finset.mem_image.2 ⟨o, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have e : (((o.out : J) : GQ w m) * g)⁻¹ * (c * g) = y := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv] at ey
        rw [show c = (o.out : J) * (g * y * g⁻¹) by rw [ey, mul_inv_cancel_left]]
        group
      rw [e]; exact hy
    · rintro z ⟨hz, hz'⟩
      obtain ⟨o', -, rfl⟩ := Finset.mem_image.1 hz
      have h2 := NormFunctor.HeckeOperatorValueSum.cap_of (J := J) (o1 := o'.out) (o2 := ⟨c, hc⟩) (by rw [inv_mul_cancel]; exact one_mem _) hz'
      have h3 : o' = o := by rw [← QuotientGroup.out_eq' o']; exact QuotientGroup.eq.2 h2
      rw [h3]

end SphericalDoubleCosets₂
end NormFunctor

end
end
section

open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL transl)

noncomputable section
namespace NormFunctor
namespace BottomLevelSystem
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m q : ℕ} {w : Fin q → Pl L} (hw : Function.Injective w)
  (J : ∀ u : Pl L, Subgroup (GL (Fin m) (Fv L u))) (hJ : ∀ i, J (w i) = TameTaylorWilesSystems.Kx (w i) m)

def jBot (J : ∀ u : Pl L, Subgroup (GL (Fin m) (Fv L u))) (w : Fin q → Pl L) (u : Pl L) :
    Subgroup (GL (Fin m) (Fv L u)) := if u ∈ Set.range w then ⊥ else J u

theorem lev_bot : (LocalProductEmbedding.productLevelFactors hw J hJ).lev ⊥ = prodGL (jBot J w) := by
  ext g
  simp only [HyperspecialFactorData.lev, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_bot, LocalComponentCommutation.mem_prod, jBot]
  constructor
  · rintro ⟨h1, h2⟩ u
    split_ifs with h
    · obtain ⟨i, rfl⟩ := h
      exact Subgroup.mem_bot.2 (congrFun h2 i)
    · exact h1 u
  · intro h
    refine ⟨fun u => ?_, funext fun i => ?_⟩
    · by_cases e : u ∈ Set.range w
      · obtain ⟨i, rfl⟩ := e
        have := h (w i); rw [if_pos ⟨i, rfl⟩, Subgroup.mem_bot] at this
        rw [this]; exact one_mem _
      · have := h u; rwa [if_neg e] at this
    · have := h (w i); rw [if_pos ⟨i, rfl⟩, Subgroup.mem_bot] at this
      exact this

theorem sysBot {S : Finset (Pl L)} (hS : ∀ u ∉ S, J u = SymplecticTransfer.IntegralGLSubgroup u (Fin m)) {I : Type} (inj : I → IxS m S)
    (hI : ∀ x i, (inj x).1.1 ≠ w i) (A : Type) [CommRing A] :
    ∃ a : (Level.triv A ((LocalProductEmbedding.productLevelFactors hw J hJ).lev ⊥)).Act (MvPolynomial I A), IsSys a (sphericalHeckeMultiset m S ∘ inj) := by
  rw [lev_bot]
  have hK : ∀ x : I, jBot J w (inj x).1.1 = SymplecticTransfer.IntegralGLSubgroup (inj x).1.1 (Fin m) := fun x => by
    rw [jBot, if_neg (by rintro ⟨i, e⟩; exact hI x i e.symm)]
    exact hS _ (inj x).1.2
  refine LevelIdealCriterion.sysOf_mem _ (fun x => (HeckeLevelIdeal.sph_place A _ (hK x) _ 0).1) fun x y => ?_
  show opS A (sphX m (inj x).1.1 _) * opS A (sphX m (inj y).1.1 _) -
    opS A (sphX m (inj y).1.1 _) * opS A (sphX m (inj x).1.1 _) ∈ _
  by_cases e : (inj x).1.1 = (inj y).1.1
  · rw [← e]
    exact (HeckeLevelIdeal.sph_place A _ (hK x) _ _).2
  · rw [HeckeLevelIdeal.sph_ne A e, sub_self]
    exact zero_mem _

end BottomLevelSystem
end NormFunctor

end
end
section

open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL transl Fn)

noncomputable section
namespace NormFunctor
namespace DiamondCommutation₃
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m q : ℕ} {w : Fin q → Pl L}

theorem diagonalElement_commute {v : Pl L} (x y : (TameTaylorWilesSystems.Fv v)ˣ) (a b : Fin m → ℤ) : Commute (TameTaylorWilesSystems.uniformiserDiagonal₂ x a) (TameTaylorWilesSystems.uniformiserDiagonal₂ y b) := by
  rw [SphericalDoubleCosets₂.dia_eq_dg_zpow, SphericalDoubleCosets₂.dia_eq_dg_zpow]; exact SymplecticTransfer.diagonalGL_comm₂ _ _

theorem single_comm (i i' : Fin q) (x : (TameTaylorWilesSystems.Fv (w i))ˣ) (y : (TameTaylorWilesSystems.Fv (w i'))ˣ) (a b : Fin m → ℤ) :
    Commute (Pi.mulSingle i (TameTaylorWilesSystems.uniformiserDiagonal₂ x a) : GQ w m) (Pi.mulSingle i' (TameTaylorWilesSystems.uniformiserDiagonal₂ y b)) := by
  by_cases h : i = i'
  · subst h
    show _ * _ = _ * _
    rw [← Pi.mulSingle_mul, ← Pi.mulSingle_mul, (diagonalElement_commute x y a b).eq]
  · exact Pi.mulSingle_commute h _ _

theorem diamondElementPi_eq_mulSingle (u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (z : Fin q × Fin m) :
    diamondElementPi u z = Pi.mulSingle z.1 (TameTaylorWilesSystems.uniformiserDiagonal₂ (u z.1) fun j => if j ∈ ({z.2} : Finset (Fin m)) then 1 else 0) := rfl

theorem piQ_eq_mulSingle (ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (i : Fin q) (k : ℕ) :
    piQ ϖ i (TameTaylorWilesSystems.firstS m k) = Pi.mulSingle i (TameTaylorWilesSystems.uniformiserDiagonal₂ (ϖ i) fun j => if j ∈ TameTaylorWilesSystems.firstS m k then 1 else 0) := rfl

def initialIndicatorExponent (i : Fin q) (k : ℕ) (i' : Fin q) (j : Fin m) : ℤ := if i' = i ∧ (j : ℕ) < k then 1 else 0

theorem ind_anti (i : Fin q) (k : ℕ) (i' : Fin q) : Antitone (initialIndicatorExponent (m := m) i k i') := by
  intro j j' hj
  simp only [initialIndicatorExponent]
  have : (j : ℕ) ≤ j' := hj
  split_ifs <;> omega

theorem piQ_eq_dia_initialIndicatorExponent (ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (i : Fin q) (k : ℕ) :
    piQ ϖ i (TameTaylorWilesSystems.firstS m k) = fun i' => TameTaylorWilesSystems.uniformiserDiagonal₂ (ϖ i') (initialIndicatorExponent i k i') := by
  funext i'
  by_cases h : i' = i
  · subst h
    simp only [piQ, Pi.mulSingle_eq_same, TameTaylorWilesSystems.diagonalPowerOnSet, true_and, TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ]
    congr 1
    funext j
    simp [initialIndicatorExponent]
  · rw [piQ, Pi.mulSingle_eq_of_ne h]
    refine Units.ext ?_
    simp [TameTaylorWilesSystems.uniformiserDiagonal₂, initialIndicatorExponent, h]

theorem commute_diamondElementPi (u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (z z' : Fin q × Fin m) : Commute (diamondElementPi u z) (diamondElementPi u z') := by
  rw [diamondElementPi_eq_mulSingle, diamondElementPi_eq_mulSingle]; exact single_comm _ _ _ _ _ _

theorem commute_diamondElementPi_piQ (u ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (z : Fin q × Fin m) (i : Fin q) (k : ℕ) :
    Commute (diamondElementPi u z) (piQ ϖ i (TameTaylorWilesSystems.firstS m k)) := by
  rw [diamondElementPi_eq_mulSingle, piQ_eq_mulSingle]; exact single_comm _ _ _ _ _ _

theorem exists_eq_locGL_of_mem_sphX₂ {u : Pl L} {k : ℕ} {y : GLa L m} (hy : y ∈ sphX m u k) : ∃ c, y = localToAdelicGL u c := by
  unfold sphX at hy
  split_ifs at hy with h
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hy; exact ⟨_, rfl⟩
  · simp at hy

variable (hw : Function.Injective w) (J : ∀ u : Pl L, Subgroup (GL (Fin m) (Fv L u)))
  (hJ : ∀ i, J (w i) = TameTaylorWilesSystems.Kx (w i) m)

theorem away {S : Finset (Pl L)} {I : Type} (inj : I → IxS m S) (hI : ∀ x i, (inj x).1.1 ≠ w i) :
    ∀ x, ∀ y ∈ (sphericalHeckeMultiset m S ∘ inj) x, (LocalProductEmbedding.productLevelFactors hw J hJ).p y = 1 := fun x y hy => by
  obtain ⟨c, rfl⟩ := exists_eq_locGL_of_mem_sphX₂ hy
  funext i
  exact LocalComponentCommutation.cmp_loc_ne (hI x i).symm c

theorem mem_maximalCompactAtQ_of_mem_iwahoriPowerSubgroupPi {M : ℕ} {x : GQ w m} (h : x ∈ IwahoriPowerSubgroupPi w m M) : x ∈ MaximalCompactAtQ w m :=
  NormFunctor.AntitoneHeckeRelation.pi_mem.2 fun i => HeckeFixedSubmoduleBasics.iwahori_le_maximalCompact₃ (HeckeFixedSubmoduleBasics.iwahoriPowerSubgroup_le_iwahori₂ (NormFunctor.AntitoneHeckeRelation.pi_mem.1 h i))

theorem sysOne {S : Finset (Pl L)} (hS : ∀ u ∉ S, J u = SymplecticTransfer.IntegralGLSubgroup u (Fin m)) {I : Type} (inj : I → IxS m S)
    (hI : ∀ x i, (inj x).1.1 ≠ w i) (A : Type) [CommRing A] {M : ℕ} {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ}
    (htw : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) (hm : 0 < m) (XU : Fin q × Fin m → Multiset (GLa L m))
    (hU : ∀ z, (LocalProductEmbedding.productLevelFactors hw J hJ).IsDoubleCosetList (IwahoriPowerSubgroupPi w m M) (piQ ϖ z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (XU z)) :
    ∃ a₁ : (Level.triv A ((LocalProductEmbedding.productLevelFactors hw J hJ).lev (IwahoriPowerSubgroupPi w m M))).Act
        (MvPolynomial (I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) A),
      IsSys a₁ (Sum.elim (sphericalHeckeMultiset m S ∘ inj) (Sum.elim (fun z => {(LocalProductEmbedding.productLevelFactors hw J hJ).j (diamondElementPi u z)}) XU)) := by
  set D := LocalProductEmbedding.productLevelFactors hw J hJ
  obtain ⟨a, hs⟩ := BottomLevelSystem.sysBot hw J hJ hS inj hI A
  have hX := away hw J hJ inj hI
  set X₁ : I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Multiset (GLa L m) :=
    Sum.elim (sphericalHeckeMultiset m S ∘ inj) (Sum.elim (fun z => {D.j (diamondElementPi u z)}) XU)
  have main : ∀ (N : Type) [AddCommGroup N] [Module A N] (f : GLa L m → N),
      f ∈ (Level.triv A (D.lev (IwahoriPowerSubgroupPi w m M))).sub N → ∀ x y,
      transl N (opS A (X₁ x)) f ∈ (Level.triv A (D.lev (IwahoriPowerSubgroupPi w m M))).sub N ∧
      transl N (opS A (X₁ x)) (transl N (opS A (X₁ y)) f) = transl N (opS A (X₁ y)) (transl N (opS A (X₁ x)) f) := by
    intro N _ _ f hf
    let ρ := TaylorWilesProductRep.rightTranslationRep₂ D a hs hX N
    obtain ⟨h1, -, h3⟩ := NormFunctor.C.hExactM _ q w m M ϖ u _ _ ρ htw hm
    have kmem : IwahoriPowerSubgroupPi w m M ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _) := NormFunctor.AntitoneHeckeRelation.iwahoriPowerSubgroupPi_mem_levels
    have fixK : ∀ G : Fn a N, G ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) → ∀ g,
        hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g G ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) :=
      fun G hG g => (h1 _ kmem _ kmem g).2 G hG
    have back : ∀ G : Fn a N, G ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) → G.val ∈ (Level.triv A (D.lev (IwahoriPowerSubgroupPi w m M))).sub N := by
      intro G hG
      refine TaylorWilesProductRep.mem_triv.2 fun k hk g => ?_
      have hk' := Subgroup.mem_inf.1 hk
      exact (FixedFunctionCosets.fK D G.2 hk'.1 g).trans ((FixedFunctionCosets.mem_fix D a hs hX (IwahoriPowerSubgroupPi w m M) G).1 hG _ (Subgroup.mem_comap.1 hk'.2) g)
    have fsub : f ∈ (Level.triv A (D.lev ⊥)).sub N := by
      refine TaylorWilesProductRep.mem_triv.2 fun k hk g => TaylorWilesProductRep.mem_triv.1 hf k ?_ g
      exact inf_le_inf_left _ (Subgroup.comap_mono bot_le) hk
    let F : Fn a N := ⟨f, fsub⟩
    have hF : F ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) := by
      refine (FixedFunctionCosets.mem_fix D a hs hX (IwahoriPowerSubgroupPi w m M) F).2 fun v hv x => TaylorWilesProductRep.mem_triv.1 hf _ ?_ x
      refine Subgroup.mem_inf.2 ⟨D.jK v (mem_maximalCompactAtQ_of_mem_iwahoriPowerSubgroupPi hv), Subgroup.mem_comap.2 ?_⟩
      rw [D.pj]; exact hv
    let Φ : I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) → Module.End (MvPolynomial I A) (Fn a N) :=
      Sum.elim (fun x => (MvPolynomial.X x : MvPolynomial I A) • LinearMap.id)
        (Sum.elim (fun z => ρ (diamondElementPi u z)) fun z => hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (piQ ϖ z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))))
    have k1 : ∀ x, ∀ G : Fn a N, G ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) →
        transl N (opS A (X₁ x)) G.val = (Φ x G).val ∧ Φ x G ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) := by
      intro x G hG
      rcases x with x | z | z
      · refine ⟨?_, ?_⟩
        · show transl N (opS A (sphericalHeckeMultiset m S (inj x))) G.val = (((MvPolynomial.X x : MvPolynomial I A) • LinearMap.id :
            Module.End (MvPolynomial I A) (Fn a N)) G).val
          rw [LinearMap.smul_apply, LinearMap.id_apply, ArithmeticGroupCohomology.Fn.smul_val]
          exact (ArithmeticGroupCohomology.Level.Act.congr N (hs x) G.2).symm
        · show ((MvPolynomial.X x : MvPolynomial I A) • LinearMap.id : Module.End (MvPolynomial I A) (Fn a N)) G ∈ _
          rw [LinearMap.smul_apply, LinearMap.id_apply]
          exact Submodule.smul_mem _ _ hG
      · refine ⟨?_, ?_⟩
        · funext g
          show transl N (opS A {D.j (diamondElementPi u z)}) G.val g = G.val (g * D.j (diamondElementPi u z))
          simp [opS, ArithmeticGroupCohomology.transl_single]
        · show ρ (diamondElementPi u z) G ∈ _
          rw [← (h3 G hG).2.1 z]; exact fixK G hG _
      · exact ⟨(NormFunctor.HeckeOperatorValueSum.hk_eq D a hs hX (IwahoriPowerSubgroupPi w m M) _ (XU z) (hU z) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _) G hG).symm, fixK G hG _⟩
    have k2 : ∀ x y, ∀ G : Fn a N, G ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) → Φ x (Φ y G) = Φ y (Φ x G) := by
      intro x y G hG
      have hd := (h3 G hG).2.2.1
      have hu := (h3 G hG).2.2.2
      rcases x with x | z | z <;> rcases y with y | z' | z' <;>
        simp only [Φ, Sum.elim_inl, Sum.elim_inr, LinearMap.smul_apply, LinearMap.id_apply]
      · rw [smul_smul, smul_smul, mul_comm]
      · rw [map_smul]
      · rw [map_smul]
      · rw [map_smul]
      · rw [← Module.End.mul_apply, ← map_mul, (commute_diamondElementPi u z z').eq, map_mul, Module.End.mul_apply]
      · rw [(hd _ z).1, (hd _ z).2, (commute_diamondElementPi_piQ u ϖ z _ _).eq]
      · rw [map_smul]
      · rw [(hd _ z').1, (hd _ z').2, (commute_diamondElementPi_piQ u ϖ z' _ _).eq]
      · rw [piQ_eq_dia_initialIndicatorExponent, piQ_eq_dia_initialIndicatorExponent, hu _ _ (fun i => ind_anti _ _ i) (fun i => ind_anti _ _ i),
          hu _ _ (fun i => ind_anti _ _ i) (fun i => ind_anti _ _ i)]
        simp only [add_comm]
    intro x y
    obtain ⟨e1, m1⟩ := k1 x F hF
    obtain ⟨e2, m2⟩ := k1 y F hF
    refine ⟨?_, ?_⟩
    · show transl N (opS A (X₁ x)) F.val ∈ _
      rw [e1]; exact back _ m1
    · show transl N (opS A (X₁ x)) (transl N (opS A (X₁ y)) F.val) =
        transl N (opS A (X₁ y)) (transl N (opS A (X₁ x)) F.val)
      rw [e2, e1, (k1 x _ m2).1, (k1 y _ m1).1, k2 x y F hF]
  exact LevelIdealCriterion.sysOf X₁ (fun N _ _ x f hf => (main N f hf x x).1) (fun N _ _ x y f hf => (main N f hf x y).2)

end DiamondCommutation₃
end NormFunctor

end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace FullLevelAbovePrime
variable {L : Fld} [NumberField L] [IsCMField L] {m q n l : ℕ} [Fact l.Prime]

def levelTopAbove (l : ℕ) (J : LvJ L m) : ∀ u : TameTaylorWilesSystems.Pl L, Subgroup (GL (Fin m) (Fv L u)) :=
  fun u => if u ∈ UnitaryTraceFormula.ovP L l then ⊤ else J u

theorem levP_eq_prodGL_levelTopAbove (J : LvJ L m) : levelAwayFromPrime l J = prodGL (levelTopAbove l J) := rfl

variable {J : LvJ L m} {S : Finset (TameTaylorWilesSystems.Pl L)} (hG : IsHyperspecialOutsideLevel l J S) {w : Fin q → TameTaylorWilesSystems.Pl L}
  (hw : Function.Injective w) (hwS : ∀ i, w i ∉ S)

include hG hwS in
theorem levelTopAbove_eq_Kx (i : Fin q) : levelTopAbove l J (w i) = TameTaylorWilesSystems.Kx (w i) m := by
  simp only [levelTopAbove, if_neg (fun h => hwS i (hG.ell _ h))]; rw [hG.off _ (hwS i), LocalComponentCommutation.integralGL_eq_Kx]

include hG in
theorem levelTopAbove_eq_integralGL_of_notMem : ∀ u ∉ S, levelTopAbove l J u = SymplecticTransfer.IntegralGLSubgroup u (Fin m) := fun u hu => by
  simp only [levelTopAbove, if_neg (fun h => hu (hG.ell _ h))]; exact hG.off u hu

abbrev IndexAwayFromPlaces (S : Finset (TameTaylorWilesSystems.Pl L)) (Iw : Set (TameTaylorWilesSystems.Pl L)) (w : Fin q → TameTaylorWilesSystems.Pl L) (m : ℕ) : Type :=
  {x : IxS m S // x.1.1 ∈ Iw ∧ ∀ i, x.1.1 ≠ w i}

theorem indexAwayFromPlaces_place_ne {Iw : Set (TameTaylorWilesSystems.Pl L)} (x : IndexAwayFromPlaces S Iw w m) (i : Fin q) : (x.1).1.1 ≠ w i := x.2.2 i

def levelTopAboveFactors : HyperspecialFactorData w m (GLa L m) (levelAwayFromPrime l J) := LocalProductEmbedding.productLevelFactors hw (levelTopAbove l J) (levelTopAbove_eq_Kx hG hwS)

variable (E : LocalLiftingRing.Cf l) (Iw : Set (TameTaylorWilesSystems.Pl L)) {ϖ uu : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (htw : ∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖ i) (uu i))
  (hm : 0 < m)

theorem exists_uOperator_representatives (n : ℕ) (ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) : ∀ z : Fin q × Fin m, ∃ X, (levelTopAboveFactors hG hw hwS).IsDoubleCosetList (IwahoriPowerSubgroupPi w m (l ^ n)) (piQ ϖ z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) X :=
  fun z => SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite _ _ _ (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)

def uOperatorsIwahoriPowerLevel (n : ℕ) (ϖ : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) : Fin q × Fin m → Multiset (GLa L m) := fun z => (exists_uOperator_representatives hG hw hwS n ϖ z).choose

theorem hxU (z : Fin q × Fin m) :
    (levelTopAboveFactors hG hw hwS).IsDoubleCosetList (IwahoriPowerSubgroupPi w m (l ^ n)) (piQ ϖ z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (uOperatorsIwahoriPowerLevel hG hw hwS n ϖ z) :=
  (exists_uOperator_representatives hG hw hwS n ϖ z).choose_spec

include htw hm in
theorem exAct :
    ∃ a₁ : (Level.triv (LocalLiftingRing.OE E) ((levelTopAboveFactors hG hw hwS).lev (IwahoriPowerSubgroupPi w m (l ^ n)))).Act
        (MvPolynomial (IndexAwayFromPlaces S Iw w m ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) (LocalLiftingRing.OE E)),
      IsSys a₁ (Sum.elim (sphericalHeckeMultiset m S ∘ Subtype.val)
        (Sum.elim (fun z => {(levelTopAboveFactors hG hw hwS).j (diamondElementPi uu z)}) (uOperatorsIwahoriPowerLevel hG hw hwS n ϖ))) :=
  DiamondCommutation₃.sysOne hw (levelTopAbove l J) (levelTopAbove_eq_Kx hG hwS) (levelTopAbove_eq_integralGL_of_notMem hG) Subtype.val indexAwayFromPlaces_place_ne (LocalLiftingRing.OE E) htw hm _ (hxU hG hw hwS (n := n) (ϖ := ϖ))

def mkLev : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S) where
  w := w
  ϖ := ϖ
  u := uu
  tw := htw
  D := levelTopAboveFactors hG hw hwS
  I := IndexAwayFromPlaces S Iw w m
  inj := Subtype.val
  sph z := (⟨w z.1, hwS z.1⟩, z.2)
  away := DiamondCommutation₃.away hw (levelTopAbove l J) (levelTopAbove_eq_Kx hG hwS) Subtype.val indexAwayFromPlaces_place_ne
  hsph z := SphericalDoubleCosets₂.spherical_operator_doubleCoset hw (levelTopAbove l J) (levelTopAbove_eq_Kx hG hwS) z.1 (htw z.1).unif (z.2.val + 1)
  sys A _ := BottomLevelSystem.sysBot hw (levelTopAbove l J) (levelTopAbove_eq_Kx hG hwS) (levelTopAbove_eq_integralGL_of_notMem hG) Subtype.val indexAwayFromPlaces_place_ne A
  XU := uOperatorsIwahoriPowerLevel hG hw hwS n ϖ
  hU := hxU hG hw hwS
  a₁ := (exAct hG hw hwS E Iw htw hm).choose
  sys₁ := (exAct hG hw hwS E Iw htw hm).choose_spec

theorem twOf (Q : FramedDeformation.TaylorWilesPrimes q) (hO : ∀ i, TameTaylorWilesSystems.Ov (w i) (Q.P i))
    (huni : ∀ i, (ϖ i : TameTaylorWilesSystems.Fv (w i)) = TameTaylorWilesSystems.rc (w i) (Q.P i) (Q.φ i)⁻¹)
    (hdia : ∀ i, (uu i : TameTaylorWilesSystems.Fv (w i)) = TameTaylorWilesSystems.rc (w i) (Q.P i) (Q.τ i)) :
    TwOf (mkLev hG hw hwS E Iw htw hm) Q Iw where
  ov := hO
  uni := huni
  dia := hdia
  proj _ _ := rfl
  emb g _ h := LocalProductEmbedding.cmpGL_localProductEmbedding_of_ne hw h g
  inj := Subtype.val_injective
  rng x := ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  sph _ := ⟨rfl, rfl⟩

def iwahoriLevelAt (J : LvJ L m) (w : Fin q → TameTaylorWilesSystems.Pl L) : LvJ L m := fun u => if u ∈ Set.range w then TameTaylorWilesSystems.IwahoriSubgroup₃ u m else J u

theorem exists_level_le_iwahori_level : ∃ J', IsLev J' ∧ levelAwayFromPrime l J' ≤ (mkLev hG hw hwS E Iw htw hm).D.lev (IwQ (mkLev hG hw hwS E Iw htw hm).w m) := by
  refine ⟨iwahoriLevelAt J w, ⟨fun u => ?_, ?_⟩, fun g hg => ?_⟩
  · by_cases h : u ∈ Set.range w
    · simp only [iwahoriLevelAt, if_pos h]
      exact ⟨TameTaylorWilesSystems.A2.par_open _, fun x hx => by rw [LocalComponentCommutation.integralGL_eq_Kx]; exact HeckeFixedSubmoduleBasics.iwahori_le_maximalCompact₃ hx⟩
    · simp only [iwahoriLevelAt, if_neg h]
      exact hG.lev.1 u
  · refine (hG.lev.2.union (Set.finite_range w)).subset fun u hu => ?_
    by_cases h : u ∈ Set.range w
    · exact Or.inr h
    · left; intro e; apply hu; simp only [iwahoriLevelAt]; rw [if_neg h]; exact e
  · have hg' := LocalComponentCommutation.mem_prod.1 hg
    refine Subgroup.mem_inf.2 ⟨LocalComponentCommutation.mem_prod.2 fun u => ?_, Subgroup.mem_comap.2 (NormFunctor.AntitoneHeckeRelation.pi_mem.2 fun i => ?_)⟩
    · have := hg' u
      by_cases hl : u ∈ UnitaryTraceFormula.ovP L l
      · rw [if_pos hl]; exact Subgroup.mem_top _
      · rw [if_neg hl]
        rw [if_neg hl] at this
        by_cases hr : u ∈ Set.range w
        · obtain ⟨i, rfl⟩ := hr
          simp only [iwahoriLevelAt] at this; rw [if_pos ⟨i, rfl⟩] at this
          rw [hG.off _ (hwS i), LocalComponentCommutation.integralGL_eq_Kx]; exact HeckeFixedSubmoduleBasics.iwahori_le_maximalCompact₃ this
        · simp only [iwahoriLevelAt] at this; rwa [if_neg hr] at this
    · have := hg' (w i)
      rw [if_neg (fun h => hwS i (hG.ell _ h))] at this
      simp only [iwahoriLevelAt] at this; rw [if_pos ⟨i, rfl⟩] at this
      exact this

end FullLevelAbovePrime
end NormFunctor

end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace C

theorem tLevExM : NormFunctor.C.TLevEx := by
  intro L _ _ m l _ ι hm J S E q n Q T Iw hFd hG hQ hS
  let w : Fin q → TameTaylorWilesSystems.Pl L := fun i => TaylorWilesPrimePlace.placeUnder (Q.P i) (hQ.max i)
  have hO : ∀ i, TameTaylorWilesSystems.Ov (w i) (Q.P i) := fun i => TaylorWilesPrimePlace.ov_placeUnder _ _
  have hwS : ∀ i, w i ∉ S := fun i => (hS _ _ (hO i)).1 (hQ.out i)
  have hwl : ∀ i, w i ∉ UnitaryTraceFormula.ovP L l := fun i h => hwS i (hG.ell _ h)
  have hlP : ∀ i, (l : Zb) ∉ Q.P i := fun i => TaylorWilesPrimePlace.nat_notMem (hQ.max i) (hwl i)
  have hT : ∀ i, IsFrob L (Q.P i) (Q.φ i) ∧ l ^ n ∣ Ideal.absNorm (w i).asIdeal - 1 := fun i =>
    TaylorWilesPrimePlace.twPrime (hQ.max i) (hQ.frob i) (hQ.split i) (hlP i)
  have hw : Function.Injective w := by
    intro i j h
    refine hQ.inj i j ?_
    obtain ⟨g, hg, e⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver (hO i) (h ▸ hO j)
    exact ⟨g, Gal_anti TaylorWilesPrimePlace.totallyRealSubfield_le₂ hg, e⟩
  have hd : ∀ i, Dec (Q.P i) ⊓ Gal (PolarisedDeformation.kp L) ≤ Gal L := fun i g hg => (hQ.split i hg).1
  have htw : ∀ i, TaylorWilesLocalData₂ (l ^ n) (TaylorWilesLocalData.unitOf (TameTaylorWilesSystems.rc (w i) (Q.P i) (Q.φ i)⁻¹)) (TaylorWilesLocalData.unitOf (TameTaylorWilesSystems.rc (w i) (Q.P i) (Q.τ i))) :=
    fun i => TaylorWilesLocalData.twLoc (hO i) TaylorWilesPrimePlace.totallyRealSubfield_le₂ (hd i) l n (hT i).1 (hQ.tame i) (hT i).2
  have hτL : ∀ i, Q.τ i ∈ Ine (Q.P i) ⊓ Gal L := fun i =>
    ⟨(hQ.tame i).1.1, hd i ⟨Ine_le_Dec _ (hQ.tame i).1.1, (hQ.tame i).1.2⟩⟩
  exact ⟨FullLevelAbovePrime.mkLev hG hw hwS E Iw htw hm,
    FullLevelAbovePrime.twOf hG hw hwS E Iw htw hm Q hO (fun i => TaylorWilesLocalData.coe_unitOf₃ (TaylorWilesLocalData.rc_ne' (hO i) (hT i).1))
      (fun i => TaylorWilesLocalData.coe_unitOf₃ (TaylorWilesLocalData.rc_ne (hO i) (hτL i))),
    FullLevelAbovePrime.exists_level_le_iwahori_level hG hw hwS E Iw htw hm, fun i => ⟨(hT i).2, (hT i).1, TaylorWilesPrimePlace.absNorm_cP₂ (w i)⟩⟩

end C
end NormFunctor

end
end
