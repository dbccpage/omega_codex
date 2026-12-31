import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.SemilinearMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
section

open MvPowerSeries

noncomputable section
namespace Classicality
namespace IteratedPowerSeriesIso
section
variable {O : Type} [CommRing O]

theorem coeff_rename_equiv {σ τ : Type} (e : σ ≃ τ) (p : MvPowerSeries σ O) (d : τ →₀ ℕ) :
    coeff d (rename e p) = coeff (Finsupp.equivMapDomain e.symm d) p := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext t
    obtain ⟨s, rfl⟩ := e.surjective t
    rw [show e s = e.toEmbedding s from rfl, Finsupp.embDomain_apply]
    simp
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename e.toEmbedding p _

def psi (O : Type) [CommRing O] (π : Equiv.Perm (Fin 3)) :
    PowerSeries (MvPowerSeries (Fin 2) O) ≃ₐ[O] MvPowerSeries (Fin 3) O :=
  (finSuccEquiv O 2).symm.trans (renameEquiv O π)

theorem psi_X (π : Equiv.Perm (Fin 3)) : psi O π PowerSeries.X = X (π 0) := by
  rw [psi, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).2 (finSuccEquiv_X_zero (R := O) (n := 2)).symm]
  exact rename_X _ _

theorem iteratedPowerSeriesIso_C_X (π : Equiv.Perm (Fin 3)) (j : Fin 2) : psi O π (PowerSeries.C (X j)) = X (π j.succ) := by
  rw [psi, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).2 (finSuccEquiv_X_succ (R := O) (n := 2) j).symm]
  exact rename_X _ _

theorem coeff_psi_symm (π : Equiv.Perm (Fin 3)) (g : MvPowerSeries (Fin 3) O) (x : Fin 2 →₀ ℕ) (k : ℕ) :
    coeff x (PowerSeries.coeff k ((psi O π).symm g)) = coeff (Finsupp.equivMapDomain π (Finsupp.cons k x)) g := by
  rw [psi, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, coeff_coeff_finSuccEquiv, renameEquiv_symm]
  erw [coeff_rename_equiv]
  rfl

theorem cc_psi (π : Equiv.Perm (Fin 3)) (g : MvPowerSeries (Fin 3) O) :
    constantCoeff (PowerSeries.constantCoeff ((psi O π).symm g)) = constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psi_symm,
    ← coeff_zero_eq_constantCoeff_apply]
  simp

theorem eq_single_zero_iff_fin_three (d : Fin 3 →₀ ℕ) : d = Finsupp.single 0 (d 0) ↔ d 1 = 0 ∧ d 2 = 0 := by
  constructor
  · intro h
    rw [h]
    simp
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;> simp [h1, h2]

theorem cond2 (x : Fin 2 →₀ ℕ) : x = Finsupp.single 0 (x 0) ↔ x 1 = 0 := by
  constructor
  · intro h
    rw [h]
    simp
  · intro h1
    ext i
    fin_cases i <;> simp [h1]
end
end IteratedPowerSeriesIso
end Classicality
end
end
section

open MvPowerSeries

noncomputable section
namespace Classicality
namespace KillVariableKernel
section
variable {O : Type} [CommRing O]

theorem key (π : Equiv.Perm (Fin 3)) (h0 : π.symm 0 = 1)
    (h12 : (π.symm 1 = 0 ∧ π.symm 2 = 2) ∨ (π.symm 1 = 2 ∧ π.symm 2 = 0))
    (F : PowerSeries O →+* MvPowerSeries (Fin 3) O) (hF : IsFirstVariableInclusion (h := 2) F)
    (f : PowerSeries O →+* MvPowerSeries (Fin 2) O) (hf : IsFirstVariableInclusion (h := 1) f) (p : PowerSeries O) :
    (IteratedPowerSeriesIso.psi O π).symm (F p) = PowerSeries.C (f p) := by
  refine PowerSeries.ext fun k => ?_
  ext x
  rw [IteratedPowerSeriesIso.coeff_psi_symm, hF, PowerSeries.coeff_C]
  have c0 : Finsupp.cons k x 0 = k := Finsupp.cons_zero k x
  have c1 : Finsupp.cons k x 1 = x 0 := Finsupp.cons_succ 0 k x
  have c2 : Finsupp.cons k x 2 = x 1 := Finsupp.cons_succ 1 k x
  have e0 : (Finsupp.equivMapDomain π (Finsupp.cons k x)) 0 = x 0 := by
    rw [Finsupp.equivMapDomain_apply, h0, c1]
  have e12 : ((Finsupp.equivMapDomain π (Finsupp.cons k x)) 1 = 0 ∧
      (Finsupp.equivMapDomain π (Finsupp.cons k x)) 2 = 0) ↔ (k = 0 ∧ x 1 = 0) := by
    simp only [Finsupp.equivMapDomain_apply]
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, c0, c2]
    · rw [h1, h2, c0, c2, and_comm]
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl, hf]
    by_cases hx : x 1 = 0
    · rw [if_pos ((IteratedPowerSeriesIso.eq_single_zero_iff_fin_three _).2 (e12.2 ⟨rfl, hx⟩)), if_pos ((IteratedPowerSeriesIso.cond2 x).2 hx), e0]
    · rw [if_neg (fun h => hx (e12.1 ((IteratedPowerSeriesIso.eq_single_zero_iff_fin_three _).1 h)).2), if_neg (fun h => hx ((IteratedPowerSeriesIso.cond2 x).1 h))]
  · rw [if_neg (fun h => hk (e12.1 ((IteratedPowerSeriesIso.eq_single_zero_iff_fin_three _).1 h)).1), if_neg hk, map_zero]

def cc0 (O R : Type) [CommRing O] [CommRing R] [Algebra O R] : PowerSeries R →ₐ[O] R :=
  { PowerSeries.constantCoeff (R := R) with
    commutes' := fun o => by
      change PowerSeries.constantCoeff (algebraMap O (PowerSeries R) o) = algebraMap O R o
      rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }

theorem constantCoeffAlgHom_apply {R : Type} [CommRing R] [Algebra O R] (f : PowerSeries R) :
    cc0 O R f = PowerSeries.constantCoeff f := rfl

theorem constantCoeffAlgHom_surjective {R : Type} [CommRing R] [Algebra O R] : Function.Surjective (cc0 O R) :=
  fun r => ⟨PowerSeries.C r, by rw [constantCoeffAlgHom_apply, PowerSeries.constantCoeff_C]⟩

theorem ker_constantCoeffAlgHom {R : Type} [CommRing R] [Algebra O R] :
    RingHom.ker (cc0 O R : PowerSeries R →+* R) = Ideal.span {PowerSeries.X} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  rfl

def kill {R S : Type} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (φ : PowerSeries R ≃ₐ[O] S) : S →ₐ[O] R :=
  (cc0 O R).comp (φ.symm : S →ₐ[O] PowerSeries R)

theorem kill_apply {R S : Type} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (φ : PowerSeries R ≃ₐ[O] S) (s : S) :
    kill φ s = PowerSeries.constantCoeff (φ.symm s) := rfl

theorem kill_surj {R S : Type} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (φ : PowerSeries R ≃ₐ[O] S) :
    Function.Surjective (kill φ) := fun r => by
  obtain ⟨f, hf⟩ := constantCoeffAlgHom_surjective (O := O) r
  exact ⟨φ f, by rw [kill_apply, AlgEquiv.symm_apply_apply]; exact hf⟩

theorem kill_ker {R S : Type} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (φ : PowerSeries R ≃ₐ[O] S) :
    RingHom.ker (kill φ : S →+* R) = Ideal.span {φ PowerSeries.X} := by
  ext s
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change PowerSeries.constantCoeff (φ.symm s) = 0 ↔ _
  rw [← PowerSeries.X_dvd_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨φ c, by rw [← map_mul, ← hc, AlgEquiv.apply_symm_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨φ.symm c, by rw [map_mul, AlgEquiv.symm_apply_apply]⟩

theorem kill_ker' {R S : Type} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (φ : PowerSeries R ≃ₐ[O] S) :
    RingHom.ker (kill φ) = Ideal.span {φ PowerSeries.X} := by
  ext s
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change PowerSeries.constantCoeff (φ.symm s) = 0 ↔ _
  rw [← PowerSeries.X_dvd_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨φ c, by rw [← map_mul, ← hc, AlgEquiv.apply_symm_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨φ.symm c, by rw [map_mul, AlgEquiv.symm_apply_apply]⟩

theorem kill_C {R S : Type} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (φ : PowerSeries R ≃ₐ[O] S) (r : R) :
    kill φ (φ (PowerSeries.C r)) = r := by
  rw [kill_apply, AlgEquiv.symm_apply_apply, PowerSeries.constantCoeff_C]
end
end KillVariableKernel
end Classicality
end
end
section

open MvPowerSeries

noncomputable section
namespace Classicality
namespace ThreeVariableEmbedding
section
variable {O : Type} [CommRing O]

def powerSeriesToFirstVar (O : Type) [CommRing O] : PowerSeries O →+* MvPowerSeries (Fin 3) O :=
  ((rename fun _ : Unit => (0 : Fin 3)) : MvPowerSeries Unit O →ₐ[O] MvPowerSeries (Fin 3) O).toRingHom

theorem powerSeriesToFirstVar_isX0 : IsFirstVariableInclusion (h := 2) (powerSeriesToFirstVar O) := by
  intro p d
  split_ifs with h
  · have hd : d = Finsupp.embDomain ⟨fun _ : Unit => (0 : Fin 3), fun _ _ _ => rfl⟩ (Finsupp.single () (d 0)) := by
      rw [Finsupp.embDomain_single]
      exact h
    conv_lhs => rw [hd]
    erw [coeff_embDomain_rename ⟨fun _ : Unit => (0 : Fin 3), fun _ _ _ => rfl⟩ p _]
    rfl
  · apply coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    apply h
    have hy' : y = Finsupp.single () (y ()) := by
      ext
      simp
    rw [← hy, hy', Finsupp.mapDomain_single, Finsupp.single_eq_same]

theorem powerSeriesToFirstVar_C (o : O) : powerSeriesToFirstVar O (PowerSeries.C o) = C o := by
  ext d
  rw [powerSeriesToFirstVar_isX0, coeff_C, PowerSeries.coeff_C]
  by_cases h : d = Finsupp.single 0 (d 0)
  · rw [if_pos h]
    by_cases h0 : d 0 = 0
    · rw [if_pos h0, if_pos (by rw [h, h0, Finsupp.single_zero])]
    · rw [if_neg h0, if_neg (fun e => h0 (by rw [e]; rfl))]
  · rw [if_neg h, if_neg (fun e => h (by rw [e]; simp))]

def mcc (σ O : Type) [CommRing O] : MvPowerSeries σ O →ₐ[O] O :=
  { constantCoeff (σ := σ) (R := O) with
    commutes' := fun o => by
      change constantCoeff (algebraMap O (MvPowerSeries σ O) o) = algebraMap O O o
      rw [MvPowerSeries.algebraMap_apply, constantCoeff_C] }

theorem mvConstantCoeffAlgHom_apply {σ : Type} (f : MvPowerSeries σ O) : mcc σ O f = constantCoeff f := rfl

theorem mvConstantCoeffAlgHom_surjective {σ : Type} : Function.Surjective (mcc σ O) :=
  fun o => ⟨C o, by rw [mvConstantCoeffAlgHom_apply, constantCoeff_C]⟩

theorem ker_mvConstantCoeffAlgHom_fin_one : RingHom.ker (mcc (Fin 1) O : MvPowerSeries (Fin 1) O →+* O) = Ideal.span {X 0} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]
  change constantCoeff f = 0 ↔ _
  rw [← coeff_zero_eq_constantCoeff_apply]
  constructor
  · intro h m hm
    have : m = 0 := Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact hm
    rw [this]
    exact h
  · intro h
    exact h 0 rfl
end
end ThreeVariableEmbedding
end Classicality
end
end
section

open MvPowerSeries

noncomputable section
namespace Classicality
namespace VariablePermutations
section
variable {O : Type} [CommRing O]

def permOne : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def permTwo : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)

def powerSeriesTwoVarEquiv (O : Type) [CommRing O] : PowerSeries (MvPowerSeries (Fin 1) O) ≃ₐ[O] MvPowerSeries (Fin 2) O :=
  (finSuccEquiv O 1).symm.trans (renameEquiv O (Equiv.swap 0 1))

theorem powerSeriesTwoVarEquiv_X : powerSeriesTwoVarEquiv O PowerSeries.X = X 1 := by
  rw [powerSeriesTwoVarEquiv, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).2 (finSuccEquiv_X_zero (R := O) (n := 1)).symm]
  exact rename_X _ _

theorem powerSeriesTwoVarEquiv_C_X : powerSeriesTwoVarEquiv O (PowerSeries.C (X 0)) = X 0 := by
  rw [powerSeriesTwoVarEquiv, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).2 (finSuccEquiv_X_succ (R := O) (n := 1) 0).symm]
  exact rename_X _ _

theorem coeff_powerSeriesTwoVarEquiv_symm (g : MvPowerSeries (Fin 2) O) (x : Fin 1 →₀ ℕ) (k : ℕ) :
    coeff x (PowerSeries.coeff k ((powerSeriesTwoVarEquiv O).symm g)) =
      coeff (Finsupp.equivMapDomain (Equiv.swap 0 1) (Finsupp.cons k x)) g := by
  rw [powerSeriesTwoVarEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, coeff_coeff_finSuccEquiv, renameEquiv_symm]
  erw [IteratedPowerSeriesIso.coeff_rename_equiv]
  rfl

theorem constantCoeff_powerSeriesTwoVarEquiv_symm (g : MvPowerSeries (Fin 2) O) :
    constantCoeff (PowerSeries.constantCoeff ((powerSeriesTwoVarEquiv O).symm g)) = constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powerSeriesTwoVarEquiv_symm,
    ← coeff_zero_eq_constantCoeff_apply]
  simp

theorem p1a : permOne 0 = 1 := by decide
theorem p1b : permOne 1 = 0 := by decide
theorem p1c : permOne 2 = 2 := by decide
theorem p2a : permTwo 0 = 2 := by decide
theorem p2b : permTwo 1 = 0 := by decide
theorem p2c : permTwo 2 = 1 := by decide

theorem phiOne_X : IteratedPowerSeriesIso.psi O permOne PowerSeries.X = X 1 := by rw [IteratedPowerSeriesIso.psi_X, p1a]
theorem phiTwo_X : IteratedPowerSeriesIso.psi O permTwo PowerSeries.X = X 2 := by rw [IteratedPowerSeriesIso.psi_X, p2a]
theorem phiOne_C0 : IteratedPowerSeriesIso.psi O permOne (PowerSeries.C (X 0)) = X 0 := by
  rw [IteratedPowerSeriesIso.iteratedPowerSeriesIso_C_X]
  exact congrArg X p1b
theorem phiOne_C1 : IteratedPowerSeriesIso.psi O permOne (PowerSeries.C (X 1)) = X 2 := by
  rw [IteratedPowerSeriesIso.iteratedPowerSeriesIso_C_X]
  exact congrArg X p1c
theorem phiTwo_C0 : IteratedPowerSeriesIso.psi O permTwo (PowerSeries.C (X 0)) = X 0 := by
  rw [IteratedPowerSeriesIso.iteratedPowerSeriesIso_C_X]
  exact congrArg X p2b
theorem phiTwo_C1 : IteratedPowerSeriesIso.psi O permTwo (PowerSeries.C (X 1)) = X 1 := by
  rw [IteratedPowerSeriesIso.iteratedPowerSeriesIso_C_X]
  exact congrArg X p2c

theorem keyOne (F : PowerSeries O →+* MvPowerSeries (Fin 3) O) (hF : IsFirstVariableInclusion (h := 2) F)
    (f : PowerSeries O →+* MvPowerSeries (Fin 2) O) (hf : IsFirstVariableInclusion (h := 1) f) (p : PowerSeries O) :
    (IteratedPowerSeriesIso.psi O permOne).symm (F p) = PowerSeries.C (f p) :=
  KillVariableKernel.key permOne (by decide) (Or.inl ⟨by decide, by decide⟩) F hF f hf p

theorem keyTwo (F : PowerSeries O →+* MvPowerSeries (Fin 3) O) (hF : IsFirstVariableInclusion (h := 2) F)
    (f : PowerSeries O →+* MvPowerSeries (Fin 2) O) (hf : IsFirstVariableInclusion (h := 1) f) (p : PowerSeries O) :
    (IteratedPowerSeriesIso.psi O permTwo).symm (F p) = PowerSeries.C (f p) :=
  KillVariableKernel.key permTwo (by decide) (Or.inr ⟨by decide, by decide⟩) F hF f hf p
end
end VariablePermutations
end Classicality
end
end
section

open MvPowerSeries

noncomputable section
namespace Classicality
namespace ThreeVariableKernels
section
variable {O : Type} [CommRing O]

theorem ker_threeVar_eq_span_X_two : RingHom.ker (KillVariableKernel.kill (IteratedPowerSeriesIso.psi O VariablePermutations.permTwo)) = Ideal.span {X 2} := by
  rw [KillVariableKernel.kill_ker', VariablePermutations.phiTwo_X]
theorem kerGOne : RingHom.ker (KillVariableKernel.kill (IteratedPowerSeriesIso.psi O VariablePermutations.permOne)) = Ideal.span {X 1} := by
  rw [KillVariableKernel.kill_ker', VariablePermutations.phiOne_X]
theorem kerGTwo : RingHom.ker (KillVariableKernel.kill (VariablePermutations.powerSeriesTwoVarEquiv O)) = Ideal.span {X 1} := by
  rw [KillVariableKernel.kill_ker', VariablePermutations.powerSeriesTwoVarEquiv_X]

theorem gX1 : KillVariableKernel.kill (IteratedPowerSeriesIso.psi O VariablePermutations.permTwo) (X 1) = X 1 := by
  rw [← VariablePermutations.phiTwo_C1, KillVariableKernel.kill_C]
theorem gOneX2 : KillVariableKernel.kill (IteratedPowerSeriesIso.psi O VariablePermutations.permOne) (X 2) = X 1 := by
  rw [← VariablePermutations.phiOne_C1, KillVariableKernel.kill_C]
theorem gTwoX0 : KillVariableKernel.kill (VariablePermutations.powerSeriesTwoVarEquiv O) (KillVariableKernel.kill (IteratedPowerSeriesIso.psi O VariablePermutations.permOne) (X 0)) = X 0 := by
  rw [← VariablePermutations.phiOne_C0, KillVariableKernel.kill_C, ← VariablePermutations.powerSeriesTwoVarEquiv_C_X, KillVariableKernel.kill_C]

theorem ccg (x : MvPowerSeries (Fin 3) O) :
    constantCoeff (KillVariableKernel.kill (IteratedPowerSeriesIso.psi O VariablePermutations.permTwo) x) = constantCoeff x :=
  IteratedPowerSeriesIso.cc_psi _ x

theorem eps (x : MvPowerSeries (Fin 3) O) :
    ThreeVariableEmbedding.mcc (Fin 1) O (KillVariableKernel.kill (VariablePermutations.powerSeriesTwoVarEquiv O) (KillVariableKernel.kill (IteratedPowerSeriesIso.psi O VariablePermutations.permOne) x)) =
      ThreeVariableEmbedding.mcc (Fin 3) O x := by
  rw [ThreeVariableEmbedding.mvConstantCoeffAlgHom_apply, ThreeVariableEmbedding.mvConstantCoeffAlgHom_apply, KillVariableKernel.kill_apply, VariablePermutations.constantCoeff_powerSeriesTwoVarEquiv_symm, KillVariableKernel.kill_apply, IteratedPowerSeriesIso.cc_psi]

theorem compF : (ThreeVariableEmbedding.mcc (Fin 1) O : MvPowerSeries (Fin 1) O →+* O).comp
    ((KillVariableKernel.kill (VariablePermutations.powerSeriesTwoVarEquiv O) : MvPowerSeries (Fin 2) O →+* MvPowerSeries (Fin 1) O).comp
      ((KillVariableKernel.kill (IteratedPowerSeriesIso.psi O VariablePermutations.permOne) : MvPowerSeries (Fin 3) O →+* MvPowerSeries (Fin 2) O).comp
        (ThreeVariableEmbedding.powerSeriesToFirstVar O))) = PowerSeries.constantCoeff := by
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, RingHom.coe_coe]
  rw [eps, ThreeVariableEmbedding.mvConstantCoeffAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply, ThreeVariableEmbedding.powerSeriesToFirstVar_isX0]
  simp

theorem facts (f : PowerSeries O →+* MvPowerSeries (Fin 2) O) (hf : IsFirstVariableInclusion (h := 1) f) :
    (KillVariableKernel.kill (IteratedPowerSeriesIso.psi O VariablePermutations.permTwo) : MvPowerSeries (Fin 3) O →+* MvPowerSeries (Fin 2) O).comp
      (ThreeVariableEmbedding.powerSeriesToFirstVar O) = f ∧
    (IteratedPowerSeriesIso.psi O VariablePermutations.permOne : PowerSeries (MvPowerSeries (Fin 2) O) →+* MvPowerSeries (Fin 3) O).comp
      (PowerSeries.C.comp f) = ThreeVariableEmbedding.powerSeriesToFirstVar O ∧
    (IteratedPowerSeriesIso.psi O VariablePermutations.permTwo : PowerSeries (MvPowerSeries (Fin 2) O) →+* MvPowerSeries (Fin 3) O).comp
      (PowerSeries.C.comp f) = ThreeVariableEmbedding.powerSeriesToFirstVar O := by
  refine ⟨RingHom.ext fun p => ?_, RingHom.ext fun p => ?_, RingHom.ext fun p => ?_⟩
  · simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [KillVariableKernel.kill_apply, VariablePermutations.keyTwo _ ThreeVariableEmbedding.powerSeriesToFirstVar_isX0 f hf, PowerSeries.constantCoeff_C]
  · simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [← VariablePermutations.keyOne _ ThreeVariableEmbedding.powerSeriesToFirstVar_isX0 f hf p, AlgEquiv.apply_symm_apply]
  · simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [← VariablePermutations.keyTwo _ ThreeVariableEmbedding.powerSeriesToFirstVar_isX0 f hf p, AlgEquiv.apply_symm_apply]
end
end ThreeVariableKernels
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality
namespace ThreeVariableHeightRegularity
def AugmentationHeightLeThree : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) [IsLocalRing (OE E)], FiniteDimensional ℚ_[l] E →
  (RingHom.ker (constantCoeff : PS E 3 →+* OE E)).height ≤ 3
def WeaklyRegularThreeVar : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) [IsLocalRing (OE E)], FiniteDimensional ℚ_[l] E →
  Irreducible ϖ →
  RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 1 : PS E 3), X 2] ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 1 : PS E 3), X 2, X 0] ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 1 : PS E 3), C ϖ] ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 2 : PS E 3), C ϖ] ∧
  RingTheory.Sequence.IsWeaklyRegular (PS E 3) [(X 1 : PS E 3), X 2, C ϖ]
def RegularModPowersThreeVar : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) [IsLocalRing (OE E)], FiniteDimensional ℚ_[l] E →
  Irreducible ϖ →
  T.RegularModuloPowers (C ϖ : PS E 3) [X 1, X 2] [X 0] ∧ T.RegularModuloPowers (C ϖ : PS E 3) [X 1] [X 0, X 2] ∧ T.RegularModuloPowers (C ϖ : PS E 3) [X 2] [X 0, X 1]
end ThreeVariableHeightRegularity
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality
namespace PowerSeriesRingFacts

theorem ringsOf (hH : ThreeVariableHeightRegularity.AugmentationHeightLeThree) (hR : ThreeVariableHeightRegularity.WeaklyRegularThreeVar) (hB : ThreeVariableHeightRegularity.RegularModPowersThreeVar) : HeckeConeTransportStatements.Rings := by
  intro l _ E ϖ _ fd hϖ
  have hn := noethO fd
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR l E ϖ fd hϖ
  obtain ⟨b1, b2, b3⟩ := hB l E ϖ fd hϖ
  obtain ⟨e, w, hl, he⟩ := UniformizerPowerSeriesLemmas.exists_natCast_eq_irreducible_pow_mul_unit fd hϖ
  exact ⟨ThreeVariableEmbedding.powerSeriesToFirstVar _, KillVariableKernel.kill (IteratedPowerSeriesIso.psi _ VariablePermutations.permTwo), KillVariableKernel.kill (IteratedPowerSeriesIso.psi _ VariablePermutations.permOne),
    KillVariableKernel.kill (VariablePermutations.powerSeriesTwoVarEquiv _), ThreeVariableEmbedding.mcc (Fin 1) _, ThreeVariableEmbedding.mcc (Fin 3) _, IteratedPowerSeriesIso.psi _ VariablePermutations.permOne,
    IteratedPowerSeriesIso.psi _ VariablePermutations.permTwo, inferInstance, UniformizerPowerSeriesLemmas.powerSeries_isAdicComplete fd 3, GoodPowerSeriesBase.goodB_powerSeries fd hϖ 3, GoodPowerSeriesBase.goodB_powerSeries fd hϖ 2,
    GoodPowerSeriesBase.goodB_powerSeries fd hϖ 1, GoodPowerSeriesBase.goodBase_integers_of_irreducible fd hϖ, ThreeVariableEmbedding.powerSeriesToFirstVar_C, ThreeVariableKernels.facts, ThreeVariableKernels.compF, KillVariableKernel.kill_surj _,
    ThreeVariableKernels.ker_threeVar_eq_span_X_two, KillVariableKernel.kill_surj _, ThreeVariableKernels.kerGOne, KillVariableKernel.kill_surj _, ThreeVariableKernels.kerGTwo, ThreeVariableEmbedding.mvConstantCoeffAlgHom_surjective,
    ThreeVariableEmbedding.ker_mvConstantCoeffAlgHom_fin_one, ThreeVariableKernels.gOneX2, ThreeVariableKernels.gTwoX0, ThreeVariableKernels.gX1, fun _ => rfl, ThreeVariableKernels.ccg, ThreeVariableKernels.eps,
    VariablePermutations.phiOne_X, VariablePermutations.phiTwo_X, VariablePermutations.phiOne_C1, VariablePermutations.phiTwo_C1, hH l E fd, r1, r2, r3, r4, r5, b1, b2, b3,
    ⟨e, w, he, hl⟩, GoodPowerSeriesBase.unif fd hϖ⟩
end PowerSeriesRingFacts
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality
namespace VariableIdealHeight
section
open scoped Classical
variable {O : Type} [CommRing O] [IsLocalRing O]

def vars (O : Type) [CommRing O] : Finset (MvPowerSeries (Fin 3) O) := Finset.univ.image fun i : Fin 3 => X i

theorem kerLe : RingHom.ker (constantCoeff : MvPowerSeries (Fin 3) O →+* O) ≤ Ideal.span (vars O : Set _) := by
  intro g hg
  have h := LocalLiftingRing.A.sub_constantCoeff_mem_variableIdeal g
  rw [RingHom.mem_ker] at hg
  rw [hg, map_zero, sub_zero] at h
  refine (Ideal.map_le_iff_le_comap.2 ?_) h
  rw [MvPolynomial.idealOfVars, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  refine Ideal.subset_span ?_
  rw [LocalLiftingRing.A.alg_eq, MvPolynomial.coe_X]
  unfold vars
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)

theorem ht [IsDomain O] [IsNoetherianRing O] :
    (RingHom.ker (constantCoeff : MvPowerSeries (Fin 3) O →+* O)).height ≤ 3 := by
  have hP : (RingHom.ker (constantCoeff : MvPowerSeries (Fin 3) O →+* O)).IsPrime := RingHom.ker_isPrime _
  have hs : Ideal.span (vars O : Set _) ≤ RingHom.ker (constantCoeff : MvPowerSeries (Fin 3) O →+* O) := by
    rw [Ideal.span_le]
    intro x hx
    unfold vars at hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (RingHom.mem_ker).2 (constantCoeff_X i)
  have hm : RingHom.ker (constantCoeff : MvPowerSeries (Fin 3) O →+* O) ∈ (Ideal.span (vars O : Set _)).minimalPrimes :=
    ⟨⟨hP, hs⟩, fun q hq _ => kerLe.trans hq.2⟩
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm).trans ?_
  have : (vars O).card ≤ 3 := by
    unfold vars
    exact Finset.card_image_le.trans (by simp)
  exact_mod_cast this
end
end VariableIdealHeight

theorem ht3_holds : ThreeVariableHeightRegularity.AugmentationHeightLeThree := by
  intro l _ E _ fd
  have := noethO fd
  exact VariableIdealHeight.ht
end Classicality
end
end
