import Gln.Reciprocity.RegularWeight.Families.Classicality.SupportPoints
import Gln.Reciprocity.RegularWeight.Families.Classicality.UnipotentSubgroups
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LadderDataStatements
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
structure TowerLadderData (T : ComplexTower₂ R) (Gh : ℕ → ComplexTower₂ R) : Type 1 where
  Z : ℕ → ComplexTower₂ R
  J : ℕ → ComplexTower₂ R
  A : ℕ → ComplexTower₂ R
  C : ℕ → ComplexTower₂ R
  Bp : ℕ → ComplexTower₂ R
  zj : ∀ b, StrictTowerHom (Z b) (J b)
  jz : ∀ b, StrictTowerHom (J b) (Z (b + 1))
  ac : ∀ b, StrictTowerHom (A b) (C b)
  cb : ∀ b, StrictTowerHom (C b) (Bp b)
  ba : ∀ b, StrictTowerHom (Bp b) (A (b + 1))
  ah : ∀ b, StrictTowerHom (A (b + 1)) (Gh (b + 1))
  ia : ∀ b, StrictTowerHom (A b) (Z b)
  ic : ∀ b, StrictTowerHom (C b) (J b)
  t0 : StrictTowerHom T (Z 0)
  t0' : StrictTowerHom (Z 0) T
  g0 : StrictTowerHom (Gh 0) (A 0)
  sJ : ∀ b, StrictShortExact U (zj b) (jz b)
  sC : ∀ b, StrictShortExact U (ac b) (cb b)
  sA : ∀ b n i j, Function.Injective (((ba b).f n i).f j) ∧ Function.Surjective (((ah b).f n i).f j) ∧
    LinearMap.range (((ba b).f n i).f j) = LinearMap.ker (((ah b).f n i).f j)
  cA : ∀ b n i j v, ((zj b).f n i).f j (((ia b).f n i).f j v) = ((ic b).f n i).f j (((ac b).f n i).f j v)
  cB : ∀ b n i j v, ((jz b).f n i).f j (((ic b).f n i).f j v) =
    ((ia (b + 1)).f n i).f j (((ba b).f n i).f j (((cb b).f n i).f j v))
  injA : ∀ b i, ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Injective (((ia b).f n i).f j)
  injC : ∀ b i, ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Injective (((ic b).f n i).f j)
  t0l : ∀ n i j v, (t0'.f n i).f j ((t0.f n i).f j v) = v
  t0r : ∀ n i j v, (t0.f n i).f j ((t0'.f n i).f j v) = v
  g0b : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Bijective ((g0.f n i).f j)
  rel : ∀ b i j, ∀ᶠ n in (U : Filter ℕ), ∀ v : ((J b).X n i).X j,
    ((J b).X n i).d j v ∈ LinearMap.range (((ic b).f n i).f (j + 1)) →
      ∃ c, v - ((ic b).f n i).f j c ∈ ((J b).X n i).B j
end
namespace T
def FormalLadder : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T : ComplexTower₂ R) (Gh : ℕ → ComplexTower₂ R), LadderDataStatements.TowerLadderData U T Gh →
  ∃ Q Q' Ac : ℕ → ComplexTower₂ R, HasStrictShortExact U (Gh 0) T (Q 0) ∧ (∀ b, HasStrictShortExact U (Q b) (Ac b) (Q' b)) ∧
    (∀ b, HasStrictShortExact U (Gh (b + 1)) (Q' b) (Q (b + 1))) ∧ ∀ b, Acyc U (Ac b)
def TowerLadderDataExists : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (Γ Γ' Y Y' : Type) [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y]
  (π : Γ →* Γ') (s : Γ' →* Γ) (𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (𝒩 : RepTower R Γ), Infl π s 𝒜' ℬ' 𝒜 ℬ →
  Nonempty (LadderDataStatements.TowerLadderData U (𝒩.cy 𝒜' ℬ') fun b => (𝒩.uH π s b).cy 𝒜 ℬ)
end T
theorem ladderExists_of (hF : T.FormalLadder) (hD : T.TowerLadderDataExists) : DegreewiseTowerProperties.T.LadderExists := by
  intro R _ U Γ Γ' Y Y' _ _ _ _ π s 𝒜' ℬ' 𝒜 ℬ 𝒩 hI
  obtain ⟨D⟩ := hD R U Γ Γ' Y Y' π s 𝒜' ℬ' 𝒜 ℬ 𝒩 hI
  exact hF R U _ (fun b => (𝒩.uH π s b).cy 𝒜 ℬ) D
end LadderDataStatements
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace QuotientTowerComplex
section cpx
variable {S : Type} [CommRing S]
theorem rng_d {C' C : NonnegCochainComplex S} (f : NonnegCochainMap C' C) (j : ℕ) :
    LinearMap.range (f.f j) ≤ (LinearMap.range (f.f (j + 1))).comap (C.d j) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨C'.d j v, f.comm j v⟩
def qC {C' C : NonnegCochainComplex S} (f : NonnegCochainMap C' C) : NonnegCochainComplex S where
  X j := C.X j ⧸ LinearMap.range (f.f j)
  d j := (LinearMap.range (f.f j)).mapQ _ (C.d j) (rng_d f j)
  dd j v := by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (C.dd j v)
theorem quotientComplex_d_mk {C' C : NonnegCochainComplex S} (f : NonnegCochainMap C' C) (j : ℕ) (v : C.X j) :
    (qC f).d j (Submodule.Quotient.mk v) = Submodule.Quotient.mk (C.d j v) := rfl
end cpx
section tw
variable {R : ℕ → Type} [∀ n, CommRing (R n)]
def scomp {T₁ T₂ T₃ : ComplexTower₂ R} (g : StrictTowerHom T₂ T₃) (f : StrictTowerHom T₁ T₂) : StrictTowerHom T₁ T₃ where
  f n i := ⟨fun j => (g.f n i).f j ∘ₗ (f.f n i).f j, fun j v => by
    show (g.f n i).f (j + 1) ((f.f n i).f (j + 1) _) = _
    rw [(f.f n i).comm, (g.f n i).comm]; rfl⟩
  comm n i i' h j v := by
    show (g.f n i).f j ((f.f n i).f j _) = _
    rw [f.comm, g.comm]; rfl
theorem scomp_f {T₁ T₂ T₃ : ComplexTower₂ R} (g : StrictTowerHom T₂ T₃) (f : StrictTowerHom T₁ T₂) (n i j v) :
    ((scomp g f).f n i).f j v = (g.f n i).f j ((f.f n i).f j v) := rfl
def qT {T' T : ComplexTower₂ R} (f : StrictTowerHom T' T) : ComplexTower₂ R where
  X n i := qC (f.f n i)
  tr n i i' h := ⟨fun j => (LinearMap.range ((f.f n i').f j)).mapQ _ ((T.tr n h).f j) (by
      rintro _ ⟨v, rfl⟩
      exact ⟨(T'.tr n h).f j v, f.comm n h j v⟩),
    fun j v => by
      induction v using Submodule.Quotient.induction_on with
      | H v => exact congrArg Submodule.Quotient.mk ((T.tr n h).comm j v)⟩
  tr_id n i j v := by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (T.tr_id n i j v)
  tr_tr n i i' i'' h h' j v := by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (T.tr_tr n h h' j v)
def towerQuotientProjection {T' T : ComplexTower₂ R} (f : StrictTowerHom T' T) : StrictTowerHom T (qT f) where
  f n i := ⟨fun j => (LinearMap.range ((f.f n i).f j)).mkQ, fun j v => rfl⟩
  comm n i i' h j v := rfl
theorem qP_f_apply_eq_quotient_mk {T' T : ComplexTower₂ R} (f : StrictTowerHom T' T) (n i j v) :
    ((towerQuotientProjection f).f n i).f j v = Submodule.Quotient.mk v := rfl
def towerQuotientMap {S₁ T₁ S₂ T₂ : ComplexTower₂ R} (g : StrictTowerHom T₁ T₂) (f₁ : StrictTowerHom S₁ T₁) (f₂ : StrictTowerHom S₂ T₂)
    (h : ∀ n i j v, ∃ w, ((f₂.f n i).f j) w = (g.f n i).f j ((f₁.f n i).f j v)) : StrictTowerHom (qT f₁) (qT f₂) where
  f n i := ⟨fun j => (LinearMap.range ((f₁.f n i).f j)).mapQ _ ((g.f n i).f j) (by
      rintro _ ⟨v, rfl⟩
      exact h n i j v),
    fun j v => by
      induction v using Submodule.Quotient.induction_on with
      | H v => exact congrArg Submodule.Quotient.mk ((g.f n i).comm j v)⟩
  comm n i i' hi j v := by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (g.comm n hi j v)
theorem qM_f_apply_quotient_mk {S₁ T₁ S₂ T₂ : ComplexTower₂ R} (g : StrictTowerHom T₁ T₂) (f₁ : StrictTowerHom S₁ T₁) (f₂ : StrictTowerHom S₂ T₂) (h) (n i j) (v : (T₁.X n i).X j) :
    ((towerQuotientMap g f₁ f₂ h).f n i).f j (Submodule.Quotient.mk v) = Submodule.Quotient.mk ((g.f n i).f j v) := rfl
def strictTowerHomId (T : ComplexTower₂ R) : StrictTowerHom T T where
  f n i := ⟨fun j => LinearMap.id, fun j v => rfl⟩
  comm n i i' h j v := rfl
end tw
end QuotientTowerComplex
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FormalLadderFirstSequence
open LadderDataStatements QuotientTowerComplex
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {T : ComplexTower₂ R} {Gh : ℕ → ComplexTower₂ R} (D : TowerLadderData U T Gh)
def m0 : StrictTowerHom (Gh 0) T := scomp D.t0' (scomp (D.ia 0) D.g0)
def p0 : StrictTowerHom T (qT (D.ia 0)) := scomp (towerQuotientProjection (D.ia 0)) D.t0
theorem strictShortExact_initial : StrictShortExact U (m0 D) (p0 D) := by
  intro i
  filter_upwards [D.injA 0 i, D.g0b i] with n hA hG j
  refine ⟨fun x y hxy => ?_, fun y => ?_, ?_⟩
  · have := congrArg ((D.t0.f n i).f j) hxy
    simp only [m0, scomp_f, D.t0r] at this
    exact (hG j).1 (hA j this)
  · induction y using Submodule.Quotient.induction_on with
    | H z => exact ⟨(D.t0'.f n i).f j z, by simp only [p0, scomp_f, D.t0r, qP_f_apply_eq_quotient_mk]; rfl⟩
  · ext x
    rw [LinearMap.mem_ker, p0, scomp_f, qP_f_apply_eq_quotient_mk]
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero (LinearMap.range (((D.ia 0).f n i).f j))).symm
    simp only [LinearMap.mem_range, m0, scomp_f]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(D.g0.f n i).f j y, by rw [D.t0r]⟩
    · rintro ⟨a, ha⟩
      obtain ⟨y, rfl⟩ := (hG j).2 a
      exact ⟨y, by rw [ha, D.t0l]⟩
def iB (b : ℕ) : StrictTowerHom (D.Bp b) (D.Z (b + 1)) := scomp (D.ia (b + 1)) (D.ba b)
def m1 (b : ℕ) : StrictTowerHom (qT (D.ia b)) (qT (D.ic b)) :=
  towerQuotientMap (D.zj b) (D.ia b) (D.ic b) fun n i j v => ⟨((D.ac b).f n i).f j v, (D.cA b n i j v).symm⟩
def p1 (b : ℕ) : StrictTowerHom (qT (D.ic b)) (qT (iB D b)) :=
  towerQuotientMap (D.jz b) (D.ic b) (iB D b) fun n i j v => ⟨((D.cb b).f n i).f j v, (D.cB b n i j v).symm⟩
theorem strictShortExact_first (b : ℕ) : StrictShortExact U (m1 D b) (p1 D b) := by
  intro i
  filter_upwards [D.sJ b i, D.sC b i, D.injA (b + 1) i] with n hJ hC hA j
  obtain ⟨jI, jS, jE⟩ := hJ j
  obtain ⟨cI, cS, cE⟩ := hC j
  have bI := (D.sA b n i j).1
  have h0 : ∀ z, ((D.jz b).f n i).f j (((D.zj b).f n i).f j z) = 0 := fun z => by
    have : ((D.zj b).f n i).f j z ∈ LinearMap.ker (((D.jz b).f n i).f j) := jE ▸ ⟨z, rfl⟩
    exact this
  refine ⟨?_, fun y => ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using Submodule.Quotient.induction_on with | H z => ?_
    rw [m1, qM_f_apply_quotient_mk] at hx
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    have h1 : ((D.cb b).f n i).f j c = 0 := bI (hA j (by rw [map_zero, map_zero, ← D.cB, hc, h0]))
    have : c ∈ LinearMap.range (((D.ac b).f n i).f j) := cE ▸ h1
    obtain ⟨a, ha⟩ := this
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, jI (by rw [D.cA, ha, hc])⟩
  · induction y using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨v, rfl⟩ := jS z
      exact ⟨Submodule.Quotient.mk v, rfl⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      induction y using Submodule.Quotient.induction_on with | H z => ?_
      show ((p1 D b).f n i).f j (((m1 D b).f n i).f j (Submodule.Quotient.mk z)) = 0
      rw [m1, qM_f_apply_quotient_mk, p1, qM_f_apply_quotient_mk]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨0, by rw [map_zero, h0 z]⟩
    · intro hv
      induction x using Submodule.Quotient.induction_on with | H v => ?_
      change ((p1 D b).f n i).f j (Submodule.Quotient.mk v) = 0 at hv
      rw [p1, qM_f_apply_quotient_mk] at hv
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hv
      rw [iB, scomp_f] at hx
      obtain ⟨c, rfl⟩ := cS x
      have : v - ((D.ic b).f n i).f j c ∈ LinearMap.ker (((D.jz b).f n i).f j) := by
        rw [LinearMap.mem_ker, map_sub, D.cB]
        exact sub_eq_zero.2 hx.symm
      rw [← jE] at this
      obtain ⟨z, hz⟩ := this
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      show ((m1 D b).f n i).f j (Submodule.Quotient.mk z) = Submodule.Quotient.mk v
      rw [m1, qM_f_apply_quotient_mk, hz]
      exact (Submodule.Quotient.eq _).2 ⟨-c, by rw [map_neg]; abel⟩
theorem acyc (b : ℕ) : Acyc U (qT (D.ic b)) := by
  intro i j
  filter_upwards [D.rel b i j] with n hn
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : ComplexCohomology ((qT (D.ic b)).X n i) j, x = 0 by rw [h x, h y]
  intro x
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  obtain ⟨x, hx⟩ := x
  induction x using Submodule.Quotient.induction_on with | H v => ?_
  have hx' : (Submodule.Quotient.mk (((D.J b).X n i).d j v) :
      _ ⧸ LinearMap.range (((D.ic b).f n i).f (j + 1))) = 0 := hx
  obtain ⟨c, hc⟩ := hn v ((Submodule.Quotient.mk_eq_zero _).1 hx')
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  cases j with
  | zero =>
    change _ ∈ (⊥ : Submodule (R n) _) at hc
    change (Submodule.Quotient.mk v : _ ⧸ LinearMap.range (((D.ic b).f n i).f 0)) ∈ (⊥ : Submodule (R n) _)
    rw [Submodule.mem_bot] at hc ⊢
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c, (sub_eq_zero.1 hc).symm⟩
  | succ j =>
    change _ ∈ LinearMap.range (((D.J b).X n i).d j) at hc
    obtain ⟨w, hw⟩ := hc
    change (Submodule.Quotient.mk v : _ ⧸ LinearMap.range (((D.ic b).f n i).f (j + 1))) ∈
      LinearMap.range (((qT (D.ic b)).X n i).d j)
    exact ⟨Submodule.Quotient.mk w, (Submodule.Quotient.eq _).2 ⟨-c, by rw [map_neg, hw]; abel⟩⟩
end FormalLadderFirstSequence
end Classicality
end
end
section

open ChangeOfWeight Filter
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FormalLadderSecondSequence
open LadderDataStatements QuotientTowerComplex FormalLadderFirstSequence
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {T : ComplexTower₂ R} {Gh : ℕ → ComplexTower₂ R} (D : TowerLadderData U T Gh)
def eL (b n i j : ℕ) : ((Gh (b + 1)).X n i).X j →ₗ[R n] ((qT (iB D b)).X n i).X j :=
  (LinearMap.range (((D.ba b).f n i).f j)).mapQ (LinearMap.range (((iB D b).f n i).f j)) (((D.ia (b + 1)).f n i).f j)
      (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩) ∘ₗ
    ((Submodule.quotEquivOfEq _ _ (D.sA b n i j).2.2.symm).toLinearMap ∘ₗ
      ((((D.ah b).f n i).f j).quotKerEquivOfSurjective (D.sA b n i j).2.1).symm.toLinearMap)
theorem eL_apply_ah_eq_mk_ia (b n i j : ℕ) (a : ((D.A (b + 1)).X n i).X j) :
    eL D b n i j (((D.ah b).f n i).f j a) = Submodule.Quotient.mk (((D.ia (b + 1)).f n i).f j a) := by
  have : ((((D.ah b).f n i).f j).quotKerEquivOfSurjective (D.sA b n i j).2.1).symm (((D.ah b).f n i).f j a) =
      Submodule.Quotient.mk a := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  unfold eL
  erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
  rfl
def m2 (b : ℕ) : StrictTowerHom (Gh (b + 1)) (qT (iB D b)) where
  f n i := ⟨fun j => eL D b n i j, fun j v => by
    obtain ⟨a, rfl⟩ := (D.sA b n i j).2.1 v
    rw [← ((D.ah b).f n i).comm, eL_apply_ah_eq_mk_ia, eL_apply_ah_eq_mk_ia]
    exact congrArg Submodule.Quotient.mk (((D.ia (b + 1)).f n i).comm j a)⟩
  comm n i i' h j v := by
    obtain ⟨a, rfl⟩ := (D.sA b n i' j).2.1 v
    show eL D b n i j _ = _
    rw [← (D.ah b).comm, eL_apply_ah_eq_mk_ia, eL_apply_ah_eq_mk_ia]
    exact congrArg Submodule.Quotient.mk ((D.ia (b + 1)).comm n h j a)
def p2 (b : ℕ) : StrictTowerHom (qT (iB D b)) (qT (D.ia (b + 1))) :=
  towerQuotientMap (strictTowerHomId _) (iB D b) (D.ia (b + 1)) fun n i j v => ⟨((D.ba b).f n i).f j v, rfl⟩
theorem strictShortExact_second (b : ℕ) : StrictShortExact U (m2 D b) (p2 D b) := by
  intro i
  filter_upwards [D.injA (b + 1) i] with n hA j
  obtain ⟨bI, hS, hE⟩ := D.sA b n i j
  refine ⟨?_, fun y => ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := hS x
    change eL D b n i j _ = 0 at hx
    rw [eL_apply_ah_eq_mk_ia] at hx
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    have : a ∈ LinearMap.range (((D.ba b).f n i).f j) := ⟨c, hA j hc⟩
    rw [hE] at this
    exact this
  · induction y using Submodule.Quotient.induction_on with
    | H z => exact ⟨Submodule.Quotient.mk z, rfl⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := hS y
      show ((p2 D b).f n i).f j (eL D b n i j _) = 0
      rw [eL_apply_ah_eq_mk_ia, p2, qM_f_apply_quotient_mk]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
    · intro hx
      induction x using Submodule.Quotient.induction_on with | H z => ?_
      change ((p2 D b).f n i).f j (Submodule.Quotient.mk z) = 0 at hx
      rw [p2, qM_f_apply_quotient_mk] at hx
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      refine ⟨((D.ah b).f n i).f j a, ?_⟩
      show eL D b n i j _ = _
      rw [eL_apply_ah_eq_mk_ia]
      exact congrArg Submodule.Quotient.mk ha
theorem formalLadder_holds : LadderDataStatements.T.FormalLadder := fun R _ U T Gh D =>
  ⟨fun b => qT (D.ia b), fun b => qT (iB D b), fun b => qT (D.ic b), ⟨m0 D, p0 D, strictShortExact_initial D⟩,
    fun b => ⟨m1 D b, p1 D b, strictShortExact_first D b⟩, fun b => ⟨m2 D b, p2 D b, strictShortExact_second D b⟩, acyc D⟩
end FormalLadderSecondSequence
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CochainShortExactLift
variable {S Γ Y : Type} [CommRing S] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
theorem rho_mul (M : Rep.{0} S Γ) (a b : Γ) (x : M.V) : M.ρ (a * b) x = M.ρ a (M.ρ b x) := by
  rw [map_mul]; rfl
theorem rho_inv (M : Rep.{0} S Γ) (a : Γ) (x : M.V) : M.ρ a (M.ρ a⁻¹ x) = x := by
  rw [← rho_mul, mul_inv_cancel, map_one]; rfl
theorem coefficientChangeMap_val₂ {M M' : Rep.{0} S Γ} (u : M ⟶ M') (j : ℕ) (w : (cyC 𝒜 ℬ M).X j) (y) :
    ((coefficientChangeMap 𝒜 ℬ u).f j w).1 y = u.hom (w.1 y) := by
  show (if 𝒜.fr.mem (Set.range y) then u.hom (w.1 fun i => y i) else 0) = _
  split_ifs with h
  · rfl
  · rw [w.2.2 y (Or.inl h), map_zero]
variable {M₁ M₂ M₃ : Rep.{0} S Γ} (u : M₁ ⟶ M₂) (v : M₂ ⟶ M₃)
theorem coefficientChangeMap_f_injective (hu : Function.Injective u.hom) (j : ℕ) : Function.Injective ((coefficientChangeMap 𝒜 ℬ u).f j) :=
  fun w w' h => Subtype.ext (funext fun y => hu (by rw [← coefficientChangeMap_val₂, ← coefficientChangeMap_val₂, h]))
def cochainLiftOfInjective (hu : Function.Injective u.hom) (j : ℕ) (w : (cyC 𝒜 ℬ M₂).X j)
    (hw : ∀ y, w.1 y ∈ Set.range u.hom) : (cyC 𝒜 ℬ M₁).X j :=
  ⟨fun y => Function.invFun u.hom (w.1 y), fun γ y => hu (by
      rw [Function.invFun_eq (hw _), Rep.hom_comm_apply, Function.invFun_eq (hw _), w.2.1]),
    fun y h => hu (by rw [Function.invFun_eq (hw _), w.2.2 y h, map_zero])⟩
theorem cochainLiftOfInjective_val (hu : Function.Injective u.hom) (j : ℕ) (w : (cyC 𝒜 ℬ M₂).X j) (hw) (y) :
    u.hom ((cochainLiftOfInjective 𝒜 ℬ u hu j w hw).1 y) = w.1 y := Function.invFun_eq (hw y)
def cochainLiftOfSurjective (hv : Function.Surjective v.hom) (j : ℕ) (w : (cyC 𝒜 ℬ M₃).X j) : (cyC 𝒜 ℬ M₂).X j :=
  ⟨fun y => if 𝒜.fr.mem (Set.range y) ∧ ¬ ℬ.fr.mem (Set.range y) then
      M₂.ρ (y 0).1 (Function.surjInv hv (M₃.ρ (y 0).1⁻¹ (w.1 y))) else 0, fun γ y => by
    simp only [𝒜.fr.smul_iff, ℬ.fr.smul_iff]
    split_ifs
    · show M₂.ρ (γ * (y 0).1) (Function.surjInv hv (M₃.ρ (γ * (y 0).1)⁻¹ (w.1 (γ • y)))) =
        M₂.ρ γ (M₂.ρ (y 0).1 (Function.surjInv hv (M₃.ρ (y 0).1⁻¹ (w.1 y))))
      rw [w.2.1, mul_inv_rev, rho_mul M₃ (y 0).1⁻¹, ← rho_mul M₃ γ⁻¹ γ, inv_mul_cancel, map_one,
        Module.End.one_apply, rho_mul]
    · rw [map_zero],
    fun y h => by
      refine if_neg ?_
      rintro ⟨h1, h2⟩
      rcases h with h | h
      · exact h h1
      · exact h2 h⟩
theorem cochainLiftOfSurjective_val (hv : Function.Surjective v.hom) (j : ℕ) (w : (cyC 𝒜 ℬ M₃).X j) (y) :
    v.hom ((cochainLiftOfSurjective 𝒜 ℬ v hv j w).1 y) = w.1 y := by
  show v.hom (if _ then _ else 0) = _
  split_ifs with h
  · rw [Rep.hom_comm_apply, Function.surjInv_eq hv, rho_inv]
  · rw [map_zero, w.2.2 y (not_and_or.1 h |>.imp id not_not.1)]
theorem coefficientChangeMap_shortExact (hu : Function.Injective u.hom) (hv : Function.Surjective v.hom)
    (he : ∀ x, v.hom x = 0 ↔ x ∈ Set.range u.hom) (j : ℕ) :
    Function.Injective ((coefficientChangeMap 𝒜 ℬ u).f j) ∧ Function.Surjective ((coefficientChangeMap 𝒜 ℬ v).f j) ∧
      LinearMap.range ((coefficientChangeMap 𝒜 ℬ u).f j) = LinearMap.ker ((coefficientChangeMap 𝒜 ℬ v).f j) := by
  refine ⟨coefficientChangeMap_f_injective 𝒜 ℬ u hu j, fun w => ⟨cochainLiftOfSurjective 𝒜 ℬ v hv j w, Subtype.ext (funext fun y => by
    rw [coefficientChangeMap_val₂, cochainLiftOfSurjective_val])⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨w', rfl⟩
    refine LinearMap.mem_ker.2 (Subtype.ext (funext fun y => ?_))
    rw [coefficientChangeMap_val₂, coefficientChangeMap_val₂]
    exact (he _).2 ⟨_, rfl⟩
  · intro hw
    have hw' : ∀ y, w.1 y ∈ Set.range u.hom := fun y => (he _).1 (by
      rw [← coefficientChangeMap_val₂]
      exact congrArg (fun z => z.1 y) (LinearMap.mem_ker.1 hw))
    exact ⟨cochainLiftOfInjective 𝒜 ℬ u hu j w hw', Subtype.ext (funext fun y => by rw [coefficientChangeMap_val₂, cochainLiftOfInjective_val])⟩
end CochainShortExactLift
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CochainTowerShortExact
open CochainShortExactLift
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
def cyT {𝒱 𝒲 : RepTower R Γ} (u : ∀ n i, 𝒱.N n i ⟶ 𝒲.N n i)
    (hu : ∀ n i i' (h : i ≤ i') x, (u n i).hom ((𝒱.tr n h).hom x) = (𝒲.tr n h).hom ((u n i').hom x)) :
    StrictTowerHom (𝒱.cy 𝒜 ℬ) (𝒲.cy 𝒜 ℬ) where
  f n i := coefficientChangeMap 𝒜 ℬ (u n i)
  comm n i i' h j v := Subtype.ext (funext fun y => by
    show ((coefficientChangeMap 𝒜 ℬ (u n i)).f j ((coefficientChangeMap 𝒜 ℬ (𝒱.tr n h)).f j v)).1 y =
      ((coefficientChangeMap 𝒜 ℬ (𝒲.tr n h)).f j ((coefficientChangeMap 𝒜 ℬ (u n i')).f j v)).1 y
    simp only [coefficientChangeMap_val₂]
    exact (congrArg (u n i).hom (coefficientChangeMap_val₂ 𝒜 ℬ (𝒱.tr n h) j v y)).trans ((hu n i i' h (v.1 y)).trans
      (congrArg (𝒲.tr n h).hom (coefficientChangeMap_val₂ 𝒜 ℬ (u n i') j v y).symm)))
theorem towerCoefficientChange_val {𝒱 𝒲 : RepTower R Γ} (u : ∀ n i, 𝒱.N n i ⟶ 𝒲.N n i) (hu) (n i j v y) :
    (((cyT 𝒜 ℬ u hu).f n i).f j v).1 y = (u n i).hom (v.1 y) := coefficientChangeMap_val₂ 𝒜 ℬ _ j v y
theorem cyT_strict_exact_of_exact {𝒱₁ 𝒱₂ 𝒱₃ : RepTower R Γ} (u : ∀ n i, 𝒱₁.N n i ⟶ 𝒱₂.N n i)
    (v : ∀ n i, 𝒱₂.N n i ⟶ 𝒱₃.N n i) (hu hv) (hi : ∀ n i, Function.Injective (u n i).hom)
    (hs : ∀ n i, Function.Surjective (v n i).hom) (he : ∀ n i x, (v n i).hom x = 0 ↔ x ∈ Set.range (u n i).hom) :
    ∀ n i j, Function.Injective (((cyT 𝒜 ℬ u hu).f n i).f j) ∧ Function.Surjective (((cyT 𝒜 ℬ v hv).f n i).f j) ∧
      LinearMap.range (((cyT 𝒜 ℬ u hu).f n i).f j) = LinearMap.ker (((cyT 𝒜 ℬ v hv).f n i).f j) :=
  fun n i j => coefficientChangeMap_shortExact 𝒜 ℬ (u n i) (v n i) (hi n i) (hs n i) (he n i) j
theorem towerCoefficientChange_strictShortExact {U : Ultrafilter ℕ} {𝒱₁ 𝒱₂ 𝒱₃ : RepTower R Γ} (u : ∀ n i, 𝒱₁.N n i ⟶ 𝒱₂.N n i)
    (v : ∀ n i, 𝒱₂.N n i ⟶ 𝒱₃.N n i) (hu hv) (hi : ∀ n i, Function.Injective (u n i).hom)
    (hs : ∀ n i, Function.Surjective (v n i).hom) (he : ∀ n i x, (v n i).hom x = 0 ↔ x ∈ Set.range (u n i).hom) :
    StrictShortExact U (cyT 𝒜 ℬ u hu) (cyT 𝒜 ℬ v hv) :=
  fun i => Filter.Eventually.of_forall fun n j => cyT_strict_exact_of_exact 𝒜 ℬ u v hu hv hi hs he n i j
end
end CochainTowerShortExact
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InflationTowerInjection
open CochainShortExactLift
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ Γ' Y Y' : Type} [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y]
  {π : Γ →* Γ'} {s : Γ' →* Γ} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ)
def iPsi : Y' ≃ Y := Classical.choose hI.ex
theorem iPsi_eqv (γ : Γ) (y : Y') : iPsi hI (γ • y) = π γ • iPsi hI y := (Classical.choose_spec hI.ex).1 γ y
theorem iPsi_A (A : Set Y') : 𝒜'.mem A ↔ 𝒜.mem (iPsi hI '' A) := (Classical.choose_spec hI.ex).2.1 A
theorem iPsi_B (A : Set Y') : ℬ'.mem A ↔ ℬ.mem (iPsi hI '' A) := (Classical.choose_spec hI.ex).2.2 A
def iMor : IntegralDuality.Mor 𝒜' ℬ' 𝒜 ℬ :=
  ⟨π, iPsi hI, iPsi_eqv hI, fun A h => (iPsi_A hI A).1 h, fun A _ h => (iPsi_B hI A).1 h⟩
def iT {𝒱 : RepTower R Γ'} {𝒲 : RepTower R Γ} (u : ∀ n i, Rep.res π (𝒱.N n i) ⟶ 𝒲.N n i)
    (hu : ∀ n i i' (h : i ≤ i') x, (u n i).hom ((𝒱.tr n h).hom x) = (𝒲.tr n h).hom ((u n i').hom x)) :
    StrictTowerHom (𝒱.cy 𝒜 ℬ) (𝒲.cy 𝒜' ℬ') where
  f n i := cyM (iMor hI) (u n i)
  comm n i i' h j v := Subtype.ext (funext fun y => by
    show (if 𝒜'.fr.mem (Set.range y) then (u n i).hom (((coefficientChangeMap 𝒜 ℬ (𝒱.tr n h)).f j v).1
        fun k => (π (y k).1, iPsi hI (y k).2)) else 0) =
      (if 𝒜'.fr.mem (Set.range y) then (𝒲.tr n h).hom (if 𝒜'.fr.mem (Set.range y) then
        (u n i').hom (v.1 fun k => (π (y k).1, iPsi hI (y k).2)) else 0) else 0)
    split_ifs with hy
    · exact (congrArg (u n i).hom (coefficientChangeMap_val₂ 𝒜 ℬ (𝒱.tr n h) j v _)).trans (hu n i i' h _)
    · rfl)
theorem iT_f_apply_coe {𝒱 : RepTower R Γ'} {𝒲 : RepTower R Γ} (u : ∀ n i, Rep.res π (𝒱.N n i) ⟶ 𝒲.N n i) (hu) (n i j v y) :
    (((iT hI u hu).f n i).f j v).1 y =
      if 𝒜'.fr.mem (Set.range y) then (u n i).hom (v.1 fun k => (π (y k).1, iPsi hI (y k).2)) else 0 := rfl
theorem towerInflation_injective {𝒱 : RepTower R Γ'} {𝒲 : RepTower R Γ} (u : ∀ n i, Rep.res π (𝒱.N n i) ⟶ 𝒲.N n i) (hu) (n i j : ℕ)
    (hi : Function.Injective (u n i).hom) : Function.Injective (((iT hI u hu).f n i).f j) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext (funext fun z => ?_)
  obtain ⟨y, hz⟩ : ∃ y : Fin (j + 1) → Γ × Y', (fun k => (π (y k).1, iPsi hI (y k).2)) = z :=
    ⟨fun k => (s (z k).1, (iPsi hI).symm (z k).2),
      funext fun k => Prod.ext (hI.sec _) ((iPsi hI).apply_symm_apply _)⟩
  have h0 : (((iT hI u hu).f n i).f j w).1 y = 0 := congrArg (fun x => x.1 y) hw
  rw [iT_f_apply_coe] at h0
  by_cases ha : 𝒜.fr.mem (Set.range z)
  · have hset : iPsi hI '' (Prod.snd '' Set.range y) = Prod.snd '' Set.range z := by
      rw [← hz, Set.image_image, ← Set.range_comp, ← Set.range_comp]
      rfl
    have hy : 𝒜'.fr.mem (Set.range y) := (iPsi_A hI _).2 (hset ▸ ha)
    rw [if_pos hy, hz] at h0
    exact hi (h0.trans (map_zero _).symm)
  · exact w.2.2 z (Or.inl ha)
end InflationTowerInjection
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ResolutionRestrictionMap
open KernelRepresentationMaps InflationTowerInjection
variable {S Γ Γ' Y Y' : Type} [CommRing S] [Group Γ] [Group Γ'] [MulAction Γ Y'] [MulAction Γ' Y] {π : Γ →* Γ'}
  {s : Γ' →* Γ} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} (hI : Infl π s 𝒜' ℬ' 𝒜 ℬ)
def sig (w : Γ' × Y) : Γ × Y' := (s w.1, (iPsi hI).symm w.2)
include hI in
theorem kY (k : π.ker) (y : Y') : (k : Γ) • y = y :=
  (iPsi hI).injective (by rw [iPsi_eqv, MonoidHom.mem_ker.1 k.2, one_smul])
theorem sig_smul (g : Γ') (w : Γ' × Y) : sig hI (g • w) = s g • sig hI w :=
  Prod.ext (map_mul s g w.1) ((iPsi hI).symm_apply_eq.2 (by
    show g • w.2 = iPsi hI (s g • (iPsi hI).symm w.2)
    rw [iPsi_eqv, hI.sec, Equiv.apply_symm_apply]))
theorem frA {m : ℕ} (y : Fin m → Γ × Y') (z : Fin m → Γ' × Y) (h : ∀ i, iPsi hI (y i).2 = (z i).2) :
    (𝒜'.fr.mem (Set.range y) ↔ 𝒜.fr.mem (Set.range z)) ∧ (ℬ'.fr.mem (Set.range y) ↔ ℬ.fr.mem (Set.range z)) := by
  have e : iPsi hI '' (Prod.snd '' Set.range y) = Prod.snd '' Set.range z := by
    simp only [← Set.range_comp]; congr 1; funext i; exact h i
  refine ⟨?_, ?_⟩
  · show 𝒜'.mem (Prod.snd '' Set.range y) ↔ 𝒜.mem (Prod.snd '' Set.range z)
    rw [iPsi_A hI, e]
  · show ℬ'.mem (Prod.snd '' Set.range y) ↔ ℬ.mem (Prod.snd '' Set.range z)
    rw [iPsi_B hI, e]
omit hI in
theorem frT {m : ℕ} (y y' : Fin m → Γ × Y') (h : ∀ i, (y i).2 = (y' i).2) :
    (𝒜'.fr.mem (Set.range y) ↔ 𝒜'.fr.mem (Set.range y')) ∧ (ℬ'.fr.mem (Set.range y) ↔ ℬ'.fr.mem (Set.range y')) := by
  have e : Prod.snd '' Set.range y = Prod.snd '' Set.range y' := by
    simp only [← Set.range_comp]; congr 1; funext i; exact h i
  exact ⟨by show 𝒜'.mem _ ↔ 𝒜'.mem _; rw [e], by show ℬ'.mem _ ↔ ℬ'.mem _; rw [e]⟩
section rmap
variable (N : Rep.{0} S Γ) (b : ℕ)
def rF {j : ℕ} (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X j) (z : Fin (j + 1) → Γ' × Y) : (uC π N).X b :=
  ⟨fun x => N.ρ (x 0) ((v.1 (fun k => sig hI (z k)) : (Fin (b + 1) → π.ker) → N.V) fun i => (x 0)⁻¹ * x i),
    fun k x => by
      show N.ρ ((k * x 0 : π.ker) : Γ) ((v.1 _ : (Fin (b + 1) → π.ker) → N.V) fun i => (k * x 0)⁻¹ * (k * x i)) =
        N.ρ k (N.ρ (x 0) ((v.1 _ : (Fin (b + 1) → π.ker) → N.V) fun i => (x 0)⁻¹ * x i))
      have e : (fun i => (k * x 0)⁻¹ * (k * x i)) = fun i => (x 0)⁻¹ * x i := funext fun i => by group
      rw [e, Subgroup.coe_mul, map_mul, Module.End.mul_apply],
    fun x h => absurd h (by simp [IntegralDuality.InvariantDownwardFamily.all, IntegralDuality.InvariantDownwardFamily.emp])⟩
theorem rF_coe_apply {j : ℕ} (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X j) (z : Fin (j + 1) → Γ' × Y) (x) :
    (rF hI N b v z).1 x = N.ρ (x 0) ((v.1 (fun k => sig hI (z k)) : (Fin (b + 1) → π.ker) → N.V) fun i => (x 0)⁻¹ * x i) :=
  rfl
end rmap
section rlin
variable (N : Rep.{0} S Γ) (b : ℕ)
def rL (j : ℕ) : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X j →ₗ[S] (cyC 𝒜 ℬ (cRep π s N b)).X j where
  toFun v := ⟨fun z => rF hI N b v z, fun g z => Subtype.ext (funext fun x => by
      refine (rF_coe_apply hI N b v _ x).trans (Eq.trans ?_ (conjugationCochainMap_val π (𝟙 N) (s g) b (rF hI N b v z) x).symm)
      have e1 : (fun k => sig hI ((g • z) k)) = s g • fun k => sig hI (z k) := funext fun k => sig_smul hI g (z k)
      rw [e1, v.2.1]
      show N.ρ (x 0) (N.ρ (s g) ((v.1 _ : (Fin (b + 1) → π.ker) → N.V) fun i => kAct hI.sec (s g)⁻¹ ((x 0)⁻¹ * x i))) =
        N.ρ (s g) (N.ρ (cjK π (s g) (x 0)) ((v.1 _ : (Fin (b + 1) → π.ker) → N.V)
          fun i => (cjK π (s g) (x 0))⁻¹ * cjK π (s g) (x i)))
      have e2 : (fun i => kAct hI.sec (s g)⁻¹ ((x 0)⁻¹ * x i)) = fun i => (cjK π (s g) (x 0))⁻¹ * cjK π (s g) (x i) :=
        funext fun i => Subtype.ext (by simp [kAct_val, cjK, hI.sec, mul_assoc])
      rw [e2, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply (N.ρ (s g)), ← map_mul]
      congr 2
      simp [cjK, mul_assoc]),
    fun z h => by
      have hf := frA hI (fun k => sig hI (z k)) z (fun k => Equiv.apply_symm_apply _ _)
      have hv : v.1 (fun k => sig hI (z k)) = 0 := v.2.2 _ (by
        rcases h with h | h
        · exact Or.inl (fun h' => h (hf.1.1 h'))
        · exact Or.inr (hf.2.2 h))
      refine Subtype.ext (funext fun x => ?_)
      show N.ρ (x 0) ((v.1 _ : (Fin (b + 1) → π.ker) → N.V) _) = 0
      rw [hv]
      exact map_zero _⟩
  map_add' v w := Subtype.ext (funext fun z => Subtype.ext (funext fun x => by
    show N.ρ (x 0) (((v + w).1 _ : (Fin (b + 1) → π.ker) → N.V) _) =
      N.ρ (x 0) ((v.1 _ : (Fin (b + 1) → π.ker) → N.V) _) + N.ρ (x 0) ((w.1 _ : (Fin (b + 1) → π.ker) → N.V) _)
    rw [← map_add]; rfl))
  map_smul' c v := Subtype.ext (funext fun z => Subtype.ext (funext fun x => by
    show N.ρ (x 0) (((c • v).1 _ : (Fin (b + 1) → π.ker) → N.V) _) = c • N.ρ (x 0) ((v.1 _ : (Fin (b + 1) → π.ker) → N.V) _)
    rw [← map_smul]; rfl))
theorem inflationRetraction_val (j : ℕ) (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X j) (z) : (rL hI N b j v).1 z = rF hI N b v z := rfl
end rlin
section rprop
variable (N : Rep.{0} S Γ) (b : ℕ)
variable (s) in
def tx (x : Fin (b + 1) → π.ker) (w : Γ × Y') : Γ × Y' := ((x 0 : Γ) * s (π w.1), w.2)
theorem inflationRetraction_inflation (j : ℕ) (c : (cyC 𝒜 ℬ (cRep π s N b)).X j) :
    rL hI N b j ((cyM (iMor hI) (icC hI.sec N b)).f j c) = c := by
  refine Subtype.ext (funext fun z => Subtype.ext (funext fun x => ?_))
  have hz : (fun k => (π (sig hI (z k)).1, iPsi hI (sig hI (z k)).2)) = z :=
    funext fun k => Prod.ext (hI.sec _) (Equiv.apply_symm_apply _ _)
  have hf := frA hI (fun k => sig hI (z k)) z (fun k => Equiv.apply_symm_apply _ _)
  have hv : ((cyM (iMor hI) (icC hI.sec N b)).f j c).1 (fun k => sig hI (z k)) =
      if 𝒜'.fr.mem (Set.range fun k => sig hI (z k)) then
        (icC hI.sec N b).hom (c.1 fun k => (π (sig hI (z k)).1, iPsi hI (sig hI (z k)).2)) else 0 := rfl
  refine (rF_coe_apply hI N b _ z x).trans ?_
  rw [hv]
  by_cases ha : 𝒜.fr.mem (Set.range z)
  · rw [if_pos (hf.1.2 ha), hz]
    have h1 := (c.1 z).2.1 (x 0)⁻¹ x
    show N.ρ (x 0) ((c.1 z).1 ((x 0)⁻¹ • x)) = _
    rw [h1]
    show N.ρ (x 0) (N.ρ ((x 0)⁻¹ : π.ker) _) = _
    rw [← Module.End.mul_apply, ← map_mul]
    simp
  · rw [if_neg (mt hf.1.1 ha), c.2.2 z (Or.inl ha)]
    exact map_zero _
theorem inflation_inflationRetraction_apply (j : ℕ) (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X j) (y : Fin (j + 1) → Γ × Y') (x : Fin (b + 1) → π.ker) :
    ((((cyM (iMor hI) (icC hI.sec N b)).f j (rL hI N b j v)).1 y : (Fin (b + 1) → π.ker) → N.V) x) =
      (v.1 (fun k => tx s b x (y k)) : (Fin (b + 1) → π.ker) → N.V) x := by
  have hv : ((cyM (iMor hI) (icC hI.sec N b)).f j (rL hI N b j v)).1 y = if 𝒜'.fr.mem (Set.range y) then
      (icC hI.sec N b).hom ((rL hI N b j v).1 (fun k => (π (y k).1, iPsi hI (y k).2))) else 0 := rfl
  have ht := frT (𝒜' := 𝒜') (ℬ' := ℬ') (fun k => tx s b x (y k)) y (fun k => rfl)
  rw [hv]
  split_ifs with hy
  · have e : (fun k => tx s b x (y k)) = (x 0 : Γ) • fun k => sig hI (π (y k).1, iPsi hI (y k).2) :=
      funext fun k => Prod.ext rfl (by
        show (y k).2 = (x 0 : Γ) • (iPsi hI).symm (iPsi hI (y k).2)
        rw [Equiv.symm_apply_apply, kY hI])
    rw [e, v.2.1]
    show N.ρ (x 0) ((v.1 _ : (Fin (b + 1) → π.ker) → N.V) fun i => (x 0)⁻¹ * x i) =
      N.ρ (x 0) ((v.1 _ : (Fin (b + 1) → π.ker) → N.V) fun i => kAct hI.sec (x 0 : Γ)⁻¹ (x i))
    have e3 : (fun i => (x 0)⁻¹ * x i) = fun i => kAct hI.sec (x 0 : Γ)⁻¹ (x i) :=
      funext fun i => Subtype.ext (by simp [kAct_val, MonoidHom.mem_ker.1 (x 0).2])
    rw [e3]
  · rw [v.2.2 _ (Or.inl (mt ht.1.1 hy))]
end rprop
section rd
variable (N : Rep.{0} S Γ) (b : ℕ)
theorem r_d (j : ℕ) (v : (cyC 𝒜' ℬ' (jRep hI.sec N b)).X j) :
    rL hI N b (j + 1) ((cyC 𝒜' ℬ' (jRep hI.sec N b)).d j v) = (cyC 𝒜 ℬ (cRep π s N b)).d j (rL hI N b j v) := by
  refine Subtype.ext (funext fun z => Subtype.ext (funext fun x => ?_))
  have hf := frA hI (fun k => sig hI (z k)) z (fun k => Equiv.apply_symm_apply _ _)
  show N.ρ (x 0) (((if 𝒜'.fr.mem (Set.range fun k => sig hI (z k)) then
      IntegralDuality.alternatingFaceSum (j + 1) v.1 (fun k => sig hI (z k)) else 0 : (jRep hI.sec N b).V) : (Fin (b + 1) → π.ker) → N.V)
        fun i => (x 0)⁻¹ * x i) =
    ((if 𝒜.fr.mem (Set.range z) then IntegralDuality.alternatingFaceSum (j + 1) (rL hI N b j v).1 z else 0 : (cRep π s N b).V) :
      (uC π N).X b).1 x
  by_cases ha : 𝒜.fr.mem (Set.range z)
  · rw [if_pos (hf.1.2 ha), if_pos ha]
    simp only [IntegralDuality.alternatingFaceSum]
    erw [Finset.sum_apply, map_sum, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [Pi.smul_apply, map_zsmul, Submodule.coe_smul_of_tower, Pi.smul_apply]
    rfl
  · rw [if_neg (mt hf.1.1 ha), if_neg ha]
    exact map_zero _
end rd
end ResolutionRestrictionMap
end Classicality
end
end
