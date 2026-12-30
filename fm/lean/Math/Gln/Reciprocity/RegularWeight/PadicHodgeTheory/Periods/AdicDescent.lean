import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.PositiveSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Periods.OpenSubgroupLemmas
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.Y
noncomputable section

namespace FixedVectorLimit
open PhiModuleTheory.T PhiModuleTheory.T.PeriodPartialSums PhiModuleTheory.T.PeriodExpansionFixed

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

def FxV (U : Subgroup (Γ p)) (P : ι → (Qp p)⟦X⟧) : Prop :=
  ∀ g ∈ U, ∀ i, PowerSeries.map (g : Qp p →+* Qp p) (P i) = P i

def twE (A : Matrix ι ι ℂ_[p]) (γ : Γ p) (j g : ℕ) (Y : ι → ℂ_[p]) : ι → ℂ_[p] :=
  fun i => cQ (epsL γ : Qp p) ^ j * (A *ᵥ fun k => σC γ (Y k)) i - cQ (epsL γ : Qp p) ^ g * Y i

structure Sv (e : (Qp p)⟦X⟧ →+* BdRPlus p) (H U₂ : Subgroup (Γ p)) (γ : Γ p) (V : Matrix ι ι (BdRPlus p))
    (Vs : Matrix ι ι (Qp p)⟦X⟧) (g N : ℕ) (Z : ι → BdRPlus p) : Prop where
  ev : IsEv p e
  op : IsOpen (U₂ : Set (Γ p))
  inf : CyclotomicKernelSubgroup₃ H ≤ U₂
  eps : ∀ h ∈ CyclotomicKernelSubgroup₃ H, epsL h = 1
  mem : γ ∈ U₂
  fixV : ∀ i, FxV U₂ (Vs i)
  powDvdSubApprox : ∀ i j, W.tD p ^ N ∣ V i j - e (Vs i j)
  fixZ : ∀ h ∈ CyclotomicKernelSubgroup₃ H, ∀ i, W.tD p ^ N ∣ σDp h (Z i) - Z i
  eq : ∀ i, W.tD p ^ N ∣ (V *ᵥ fun k => σDp γ (Z k)) i - G.fD p (epsL γ : Qp p) ^ g * Z i
  tw : ∀ (j : ℕ) (Y : ι → ℂ_[p]), (∀ i, ∀ h ∈ CyclotomicKernelSubgroup₃ H, σC h (Y i) = Y i) →
    (∀ i, ∀ g' ∈ U₂, σC g' (twE (Vs.map fun f => cQ (constantCoeff f)) γ j g Y i) =
      twE (Vs.map fun f => cQ (constantCoeff f)) γ j g Y i) → ∀ i, ∀ g' ∈ U₂, σC g' (Y i) = Y i

variable {e : (Qp p)⟦X⟧ →+* BdRPlus p} {H U₂ : Subgroup (Γ p)} {γ : Γ p} {V : Matrix ι ι (BdRPlus p)}
  {Vs : Matrix ι ι (Qp p)⟦X⟧} {g N : ℕ} {Z : ι → BdRPlus p}

theorem map_fix {U : Subgroup (Γ p)} {f : (Qp p)⟦X⟧}
    (h : ∀ z ∈ U, PowerSeries.map (z : Qp p →+* Qp p) f = f) {z : Γ p} (hz : z ∈ U) (k : ℕ) :
    z (coeff k f) = coeff k f := by
  have := congrArg (coeff k) (h z hz)
  rwa [coeff_map] at this

def dQ (Vs : Matrix ι ι (Qp p)⟦X⟧) (γ : Γ p) (g : ℕ) (P : ι → (Qp p)⟦X⟧) (i : ι) : (Qp p)⟦X⟧ :=
  ∑ k, Vs i k * rescale (epsL γ : Qp p) (P k) - PowerSeries.C ((epsL γ : Qp p) ^ g) * P i

theorem FxV_dQ (S : Sv e H U₂ γ V Vs g N Z) {P : ι → (Qp p)⟦X⟧} (hF : FxV U₂ P) :
    FxV U₂ (dQ Vs γ g P) := by
  intro z hz i
  have hc : PowerSeries.map (z : Qp p →+* Qp p) (PowerSeries.C ((epsL γ : Qp p) ^ g)) =
      PowerSeries.C ((epsL γ : Qp p) ^ g) := by
    rw [PowerSeries.map_C, map_pow]
    rw [show (z : Qp p →+* Qp p) (epsL γ : Qp p) = epsL γ from gal_eps z γ]
  simp only [dQ, map_sub, map_sum, map_mul, hc, powerSeries_map_rescale_of_fixed z _ (gal_eps z γ), S.fixV i z hz, hF z hz]

theorem key (S : Sv e H U₂ γ V Vs g N Z) {j : ℕ} {P : ι → (Qp p)⟦X⟧} (hF : FxV U₂ P) {D : ι → BdRPlus p}
    (hD : ∀ i, Z i = e (P i) + W.tD p ^ j * D i) (i : ι) :
    (V *ᵥ fun k => σDp γ (Z k)) i - G.fD p (epsL γ : Qp p) ^ g * Z i =
      e (dQ Vs γ g P i) + W.tD p ^ j * (G.fD p (epsL γ : Qp p) ^ j * (V *ᵥ fun k => σDp γ (D k)) i -
        G.fD p (epsL γ : Qp p) ^ g * D i) +
      ∑ k, (V i k - e (Vs i k)) * e (rescale (epsL γ : Qp p) (P k)) := by
  have he := S.ev
  have hσ : ∀ k, σDp γ (Z k) = e (rescale (epsL γ : Qp p) (P k)) +
      G.fD p (epsL γ : Qp p) ^ j * W.tD p ^ j * σDp γ (D k) := by
    intro k
    rw [hD k, map_add, map_mul, map_pow, W.galois_tBdRPlus, he.2.2.2, hF γ S.mem k, mul_pow]
  have h1 : (V *ᵥ fun k => σDp γ (Z k)) i = ∑ k, e (Vs i k) * e (rescale (epsL γ : Qp p) (P k)) +
      ∑ k, (V i k - e (Vs i k)) * e (rescale (epsL γ : Qp p) (P k)) +
      G.fD p (epsL γ : Qp p) ^ j * W.tD p ^ j * (V *ᵥ fun k => σDp γ (D k)) i := by
    simp only [mulVec, dotProduct, hσ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : e (dQ Vs γ g P i) = ∑ k, e (Vs i k) * e (rescale (epsL γ : Qp p) (P k)) -
      G.fD p (epsL γ : Qp p) ^ g * e (P i) := by
    simp only [dQ, map_sub, map_sum, map_mul, e_C he, map_pow]
  rw [h1, h2, hD i]
  ring

theorem step (S : Sv e H U₂ γ V Vs g N Z) {j : ℕ} (hj : j < N) {P : ι → (Qp p)⟦X⟧} (hF : FxV U₂ P)
    (hP : ∀ i, W.tD p ^ j ∣ Z i - e (P i)) :
    ∃ P' : ι → (Qp p)⟦X⟧, FxV U₂ P' ∧ ∀ i, W.tD p ^ (j + 1) ∣ Z i - e (P' i) := by
  have he := S.ev
  choose D hD using hP
  have hD' : ∀ i, Z i = e (P i) + W.tD p ^ j * D i := fun i => by linear_combination hD i
  obtain ⟨R, hR⟩ : ∃ R : ι → BdRPlus p, R = fun i => G.fD p (epsL γ : Qp p) ^ j *
      (V *ᵥ fun k => σDp γ (D k)) i - G.fD p (epsL γ : Qp p) ^ g * D i := ⟨_, rfl⟩
  have hN : ∀ i, W.tD p ^ N ∣ e (dQ Vs γ g P i) + W.tD p ^ j * R i := fun i => by
    have h1 := key S hF hD' i
    have h2 : W.tD p ^ N ∣ ∑ k, (V i k - e (Vs i k)) * e (rescale (epsL γ : Qp p) (P k)) :=
      Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (S.powDvdSubApprox i k) _
    have := dvd_sub (S.eq i) h2
    rw [h1, add_sub_cancel_right] at this
    rw [hR]; exact this
  have hjN : W.tD p ^ j ∣ W.tD p ^ N := pow_dvd_pow _ hj.le
  have hX : ∀ i, X ^ j ∣ dQ Vs γ g P i := fun i => e_dvd he (by
    have := dvd_sub (hjN.trans (hN i)) (dvd_mul_right (W.tD p ^ j) (R i))
    rwa [add_sub_cancel_right] at this)
  choose Gs hG using hX
  have hθ : ∀ i, thD p (e (Gs i) + R i) = 0 := fun i => by
    obtain ⟨w, hw⟩ := hN i
    rw [hG i, map_mul, map_pow, e_X he] at hw
    have h2 : W.tD p ^ j * (e (Gs i) + R i) = W.tD p ^ j * (W.tD p ^ (N - j) * w) := by
      rw [mul_add, hw, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj.le]
    rw [t_cancel h2, map_mul, map_pow, th_t, zero_pow (by omega), zero_mul]
  let Y : ι → ℂ_[p] := fun i => thD p (D i)
  have hV0 : ∀ i k, thD p (V i k) = cQ (constantCoeff (Vs i k)) := fun i k => by
    have h1 : W.tD p ∣ V i k - e (Vs i k) := (dvd_pow_self _ (by omega)).trans (S.powDvdSubApprox i k)
    rw [t_dvd, map_sub, sub_eq_zero, e_th he] at h1
    exact h1
  have hthR : ∀ i, thD p (R i) = twE (Vs.map fun f => cQ (constantCoeff f)) γ j g Y i := fun i => by
    simp only [hR, twE, map_sub, map_mul, map_pow, theta_algebraic_eq_algClosureToComplex, mulVec, dotProduct, map_sum, hV0,
      G.thetaBdR_galois, Matrix.map_apply, Y]
  have hthG : ∀ i, thD p (e (Gs i)) = cQ (coeff j (dQ Vs γ g P i)) := fun i => by
    rw [e_th he, hG i]
    congr 1
    simpa using (coeff_X_pow_mul (Gs i) j 0).symm
  have hE : ∀ i, twE (Vs.map fun f => cQ (constantCoeff f)) γ j g Y i =
      - cQ (coeff j (dQ Vs γ g P i)) := fun i => by
    have := hθ i
    rw [map_add, hthG, hthR] at this
    linear_combination this
  have hY0 : ∀ i, ∀ h ∈ CyclotomicKernelSubgroup₃ H, σC h (Y i) = Y i := fun i h hh => by
    have e1 : σDp h (e (P i)) = e (P i) := by
      rw [he.2.2.2, hF h (S.inf hh) i, S.eps h hh, Units.val_one, rescale_one, RingHom.id_apply]
    have e3 : σDp h (W.tD p) = W.tD p := by
      rw [W.galois_tBdRPlus, S.eps h hh, Units.val_one, map_one, one_mul]
    obtain ⟨w, hw⟩ := S.fixZ h hh i
    have e2 : W.tD p ^ j * (σDp h (D i) - D i) = W.tD p ^ j * (W.tD p ^ (N - j) * w) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj.le, ← hw, hD' i, map_add, map_mul, map_pow,
        e1, e3]
      ring
    have e4 := t_cancel e2
    have e5 : W.tD p ∣ σDp h (D i) - D i := by
      rw [e4]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rw [t_dvd, map_sub, sub_eq_zero, G.thetaBdR_galois] at e5
    exact e5
  have hYU := S.tw j Y hY0 fun i g' hg' => by
    rw [hE i, map_neg, galois_algClosureToComplex, map_fix (fun z hz => FxV_dQ S hF z hz i) hg']
  have hT := fun i => (tate U₂ S.op (Y i)).1 (fun g' hg' => hYU i g' hg')
  choose a ha hay using hT
  refine ⟨fun i => P i + X ^ j * PowerSeries.C (a i), ?_, ?_⟩
  · intro z hz i
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C]
    rw [hF z hz i]
    congr 3
    exact ha i z hz
  · intro i
    have h0 : W.tD p ∣ D i - G.fD p (a i) := by
      rw [t_dvd, map_sub, G.thetaBdR_algClosureToBdRPlus, sub_eq_zero]
      exact hay i
    obtain ⟨c, hc⟩ := h0
    refine ⟨c, ?_⟩
    simp only [map_add, map_mul, map_pow, e_X he, e_C he, pow_succ]
    linear_combination hD i + W.tD p ^ j * hc

theorem lim (S : Sv e H U₂ γ V Vs g N Z) :
    ∃ κ : ι → ℕ → Qp p, (∀ i k, ∀ z ∈ U₂, z (κ i k) = κ i k) ∧
      ∀ i, W.tD p ^ N ∣ Z i - ∑ k ∈ Finset.range N, G.fD p (κ i k) * W.tD p ^ k := by
  have h : ∀ j ≤ N, ∃ P : ι → (Qp p)⟦X⟧, FxV U₂ P ∧ ∀ i, W.tD p ^ j ∣ Z i - e (P i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, fun z _ i => by simp, fun i => by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨P, hF, hP⟩ := ih (by omega)
      exact step S (by omega) hF hP
  obtain ⟨P, hF, hP⟩ := h N le_rfl
  refine ⟨fun i k => coeff k (P i), fun i k z hz => map_fix (fun z hz => hF z hz i) hz k, fun i => ?_⟩
  have := dvd_add (hP i) (S.ev.1 (P i) N)
  rw [sub_add_sub_cancel] at this
  exact this

end FixedVectorLimit
end
end PhiModuleTheory.Y
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.Y
noncomputable section

namespace TwistedVector
open PhiModuleTheory.T PhiModuleTheory.T.PeriodPartialSums PhiModuleTheory.T.PeriodExpansionFixed PhiModuleTheory.T.PeriodAdicLimit PhiModuleTheory.T.TwistConstantNorm FixedVectorLimit

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem one_apply_eq_coe_one_apply (i k : ι) : (1 : Matrix ι ι ℂ_[p]) i k = cQ ((1 : Matrix ι ι (Qp p)) i k) := by
  by_cases h : i = k
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem tw_vec (ht : TwistPerturbation p) {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C c : ℝ} {R : ℂ_[p] → ℂ_[p]}
    {Vs : Matrix ι ι (Qp p)⟦X⟧} (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) (hC1 : 1 ≤ C) (hc0 : 0 ≤ c)
    (hcC : c * C < 1) (hm : (p : ℝ) ^ (-m : ℤ) ≤ c) (hV : ∀ i, FxV (Hmm H m) (Vs i))
    (hs : ∀ i k, ‖constantCoeff (Vs i k) - (1 : Matrix ι ι (Qp p)) i k‖ ≤ c)
    (j g : ℕ) (Y : ι → ℂ_[p]) (h1 : ∀ i, ∀ h ∈ CyclotomicKernelSubgroup₃ H, σC h (Y i) = Y i)
    (h2 : ∀ i, ∀ g' ∈ Hmm H m, σC g' (twE (Vs.map fun f => cQ (constantCoeff f)) γ j g Y i) =
      twE (Vs.map fun f => cQ (constantCoeff f)) γ j g Y i) :
    ∀ i, ∀ g' ∈ Hmm H m, σC g' (Y i) = Y i := by
  have hγ : γ ∈ CyclotomicLevelSubgroup₂ p m := hT.mem.2
  let q : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let u : (Qp p)ˣ := epsL γ
  let v : Qp p := ((u ^ (-(g : ℤ)) : (Qp p)ˣ) : Qp p)
  have hv : (u : Qp p) ^ g * v = 1 := by
    have e : u ^ (g : ℤ) * u ^ (-(g : ℤ)) = 1 := by rw [← _root_.zpow_add, add_neg_cancel, zpow_zero]
    have := congrArg Units.val e
    rwa [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one] at this
  have hw : ((u ^ ((j : ℤ) - g) : (Qp p)ˣ) : Qp p) = (u : Qp p) ^ j * v := by
    have e : u ^ ((j : ℤ) - g) = u ^ (j : ℤ) * u ^ (-(g : ℤ)) := by rw [sub_eq_add_neg, _root_.zpow_add]
    rw [e, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  let A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ_[p] :=
    fun r s => cQ (constantCoeff (Vs (q.symm r) (q.symm s)))
  let A' : Matrix (Fin 1) (Fin 1) ℂ_[p] := fun _ _ => cQ ((u ^ ((j : ℤ) - g) : (Qp p)ˣ) : Qp p)
  let Y' : Matrix (Fin (Fintype.card ι)) (Fin 1) ℂ_[p] := fun r _ => Y (q.symm r)
  have hA : ∀ r s, Fxd σC (Hmm H m) (A r s) := fun r s z hz => by
    simp only [A]
    rw [galois_algClosureToComplex, ← coeff_zero_eq_constantCoeff_apply, map_fix (fun z hz => hV _ z hz _) hz 0]
  have hA' : ∀ r s, Fxd σC (Hmm H m) (A' r s) := fun r s z hz => by
    simp only [A', u]
    rw [galois_algClosureToComplex, gal_zpow]
  have sA : EntriesNormLe₃ c (A - 1) := fun r s => by
    have e1 : (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ_[p]) r s =
        (1 : Matrix ι ι ℂ_[p]) (q.symm r) (q.symm s) := by
      by_cases h : r = s
      · subst h; simp
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h (q.symm.injective e))]
    rw [Matrix.sub_apply, e1, one_apply_eq_coe_one_apply, ← map_sub, norm_algClosureToComplex]
    exact hs _ _
  have sA' : EntriesNormLe₃ c (A' - 1) := fun r s => by
    rw [Subsingleton.elim r s, Matrix.sub_apply, Matrix.one_apply_eq]
    simp only [A', u]
    rw [← map_one cQ, ← map_sub, norm_algClosureToComplex]
    exact (eps_near hγ _).trans hm
  have hY1 : ∀ r s, Fxd σC (CyclotomicKernelSubgroup₃ H) (Y' r s) := fun r s z hz => h1 _ z hz
  have hrel : ∀ r s, (A * Y'.map (σC γ) * A' - Y') r s =
      cQ v * twE (Vs.map fun f => cQ (constantCoeff f)) γ j g Y (q.symm r) := fun r s => by
    have e1 : (A * Y'.map (σC γ)) r 0 = ((Vs.map fun f => cQ (constantCoeff f)) *ᵥ
        fun k => σC γ (Y k)) (q.symm r) := by
      simp only [mulVec, dotProduct, Matrix.map_apply, A, Y']
      exact Fintype.sum_equiv q.symm _ _ fun s => rfl
    have e2 := congrArg cQ hv
    rw [map_mul, map_pow, map_one] at e2
    rw [Subsingleton.elim s 0, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, e1]
    simp only [A', Y', twE, hw, map_mul, map_pow]
    linear_combination (Y (q.symm r)) * e2
  have hY2 : ∀ r s, Fxd σC (Hmm H m) ((A * Y'.map (σC γ) * A' - Y') r s) := fun r s z hz => by
    rw [hrel, map_mul, h2 _ z hz]
    simp only [v]
    rw [galois_algClosureToComplex, gal_zpow]
  have := (ht ℂ_[p] σC H m γ C c R _ 1 A A' (isSemilinearAction_padicComplex p) hT hC1 hc0 hcC hA hA' sA sA').1 Y' hY1 hY2
  intro i z hz
  have h3 := this (q i) 0 z hz
  simpa [Y'] using h3

end TwistedVector
end
end PhiModuleTheory.Y
end
section

open scoped Matrix
open PadicHodge Matrix

namespace PhiModuleTheory.Y
noncomputable section

namespace DeRhamCoordinates

variable {p : ℕ} [Fact p.Prime] {C : Type} [CommRing C] [Algebra ℤ_[p] C] {d : ℕ}
  {e : Module.Basis (Fin d) ℤ_[p] C} (hB : Function.Bijective (G.cD (p := p) (A := C) e))

def deRhamCoordinates₂ : BdRPlusWithCoefficients p C →+ (Fin d → BdRPlus p) := (AddEquiv.ofBijective (G.cD (p := p) (A := C) e) hB).symm.toAddMonoidHom

theorem cD_crd_eq_self (y : BdRPlusWithCoefficients p C) : G.cD e (deRhamCoordinates₂ hB y) = y :=
  (AddEquiv.ofBijective (G.cD (p := p) (A := C) e) hB).apply_symm_apply y

theorem crd_cD_eq_self (b : Fin d → BdRPlus p) : deRhamCoordinates₂ hB (G.cD e b) = b :=
  (AddEquiv.ofBijective (G.cD (p := p) (A := C) e) hB).symm_apply_apply b

theorem coordinates_eq_of_eq_combination {y : BdRPlusWithCoefficients p C} {b : Fin d → BdRPlus p} (h : y = G.cD e b) : deRhamCoordinates₂ hB y = b := by
  rw [h, crd_cD_eq_self]

theorem crd_jD_mul (x : BdRPlus p) (y : BdRPlusWithCoefficients p C) : deRhamCoordinates₂ hB (jD p C x * y) = x • deRhamCoordinates₂ hB y :=
  coordinates_eq_of_eq_combination hB (by rw [G.cD_smul_eq_jD_mul, cD_crd_eq_self])

omit hB in
theorem cD_apply_single (l : Fin d) : G.cD (p := p) e (Pi.single l 1) = coeffAinfToBdRPlus p C (aR p C (e l)) := by
  simp only [G.cD, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => (h (Finset.mem_univ l)).elim), Pi.single_eq_same, map_one, one_mul]

omit hB in
theorem gD_cD_equivariant (g : Γ p) (b : Fin d → BdRPlus p) :
    gD C g (G.cD e b) = G.cD e (fun i => σDp g (b i)) := by
  simp only [G.cD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_mul, G.jσ, gD_rD_eq_rD_galois, Mor.morphism_map_coeff]
  rfl

theorem crd_gD_equivariant (g : Γ p) (y : BdRPlusWithCoefficients p C) : deRhamCoordinates₂ hB (gD C g y) = fun i => σDp g (deRhamCoordinates₂ hB y i) :=
  coordinates_eq_of_eq_combination hB (by rw [← gD_cD_equivariant, cD_crd_eq_self])

def MultiplicationMatrix (u : BdRPlusWithCoefficients p C) : Matrix (Fin d) (Fin d) (BdRPlus p) := fun k l => deRhamCoordinates₂ hB (u * coeffAinfToBdRPlus p C (aR p C (e l))) k

theorem coordinates_mul₂ (u y : BdRPlusWithCoefficients p C) : deRhamCoordinates₂ hB (u * y) = MultiplicationMatrix hB u *ᵥ deRhamCoordinates₂ hB y := by
  conv_lhs => rw [← cD_crd_eq_self hB y]
  simp only [G.cD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mul_sum]
  rw [map_sum]
  ext k
  simp only [Finset.sum_apply, mulVec, dotProduct, MultiplicationMatrix]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm, crd_jD_mul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem Mt_map_add (u v : BdRPlusWithCoefficients p C) : MultiplicationMatrix hB (u + v) = MultiplicationMatrix hB u + MultiplicationMatrix hB v := by
  ext k l; simp [MultiplicationMatrix, add_mul]

theorem Mt_map_sub (u v : BdRPlusWithCoefficients p C) : MultiplicationMatrix hB (u - v) = MultiplicationMatrix hB u - MultiplicationMatrix hB v := by
  ext k l; simp [MultiplicationMatrix, sub_mul]

theorem Mt_map_sum {J : Type} (s : Finset J) (u : J → BdRPlusWithCoefficients p C) : MultiplicationMatrix hB (∑ j ∈ s, u j) = ∑ j ∈ s, MultiplicationMatrix hB (u j) := by
  ext k l; simp [MultiplicationMatrix, Finset.sum_mul, Matrix.sum_apply]

theorem Mt_jD_mul (x : BdRPlus p) (u : BdRPlusWithCoefficients p C) : MultiplicationMatrix hB (jD p C x * u) = x • MultiplicationMatrix hB u := by
  ext k l; simp only [MultiplicationMatrix, mul_assoc, crd_jD_mul, Pi.smul_apply, Matrix.smul_apply]

theorem Mt_map_one : MultiplicationMatrix hB (1 : BdRPlusWithCoefficients p C) = 1 := by
  ext k l
  simp only [MultiplicationMatrix, one_mul]
  rw [← cD_apply_single, crd_cD_eq_self]
  by_cases h : k = l
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Matrix.one_apply_ne h]

omit hB in
theorem rD_aR_algebraMap (z : ℤ_[p]) : coeffAinfToBdRPlus p C (aR p C (algebraMap ℤ_[p] C z)) = jD p C (G.fD p (algebraMap ℤ_[p] (Qp p) z)) := by
  rw [aR_alg, G.algClosureToBdRPlus_padicInt, jD_aD_eq_rD_iR]

theorem Mt_rD_aR_apply (a : C) (k l : Fin d) :
    MultiplicationMatrix hB (coeffAinfToBdRPlus p C (aR p C a)) k l = G.fD p (algebraMap ℤ_[p] (Qp p) (e.repr (a * e l) k)) := by
  have h : coeffAinfToBdRPlus p C (aR p C (a * e l)) = G.cD e (fun k => G.fD p (algebraMap ℤ_[p] (Qp p) (e.repr (a * e l) k))) := by
    conv_lhs => rw [← e.sum_repr (a * e l)]
    simp only [G.cD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, Algebra.smul_def, map_mul, rD_aR_algebraMap]
  simp only [MultiplicationMatrix, ← map_mul, h, crd_cD_eq_self]

theorem dvd_iff (N : ℕ) (y : BdRPlusWithCoefficients p C) : xiD p C ^ N ∣ y ↔ ∀ k, G.xiBdRPlus p ^ N ∣ deRhamCoordinates₂ hB y k := by
  constructor
  · rintro ⟨w, rfl⟩ k
    rw [← G.jD_xB_eq_xiD, ← (map_pow (jD p C) (G.xiBdRPlus p) N), crd_jD_mul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    choose b hb using h
    refine ⟨G.cD e b, ?_⟩
    rw [← G.jD_xB_eq_xiD, ← (map_pow (jD p C) (G.xiBdRPlus p) N), ← G.cD_smul_eq_jD_mul, ← cD_crd_eq_self hB y]
    congr 1
    ext k
    rw [Pi.smul_apply, smul_eq_mul, hb]

theorem crd_rD_of_isCoord {c : AinfWithCoefficients p C →+ Fin d → Ainf p} (hc : T.IsCoord p C e c) (r : AinfWithCoefficients p C) :
    deRhamCoordinates₂ hB (coeffAinfToBdRPlus p C r) = fun k => aD p (c r k) :=
  coordinates_eq_of_eq_combination hB (by rw [G.cD_aD_eq_rD_sum]; congr 1; simpa only [mul_comm] using G.coord_sum hc r)

theorem norm_theta_coordinates_le_one {c : AinfWithCoefficients p C →+ Fin d → Ainf p} (hc : T.IsCoord p C e c) (r : AinfWithCoefficients p C) (k : Fin d) :
    ‖thD p (deRhamCoordinates₂ hB (coeffAinfToBdRPlus p C r) k)‖ ≤ 1 := by
  rw [crd_rD_of_isCoord hB hc, G.thetaBdR_ainfToBdRPlus]
  exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p (c r k)).2

end DeRhamCoordinates
end
end PhiModuleTheory.Y
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

namespace PhiModuleTheory.Y
noncomputable section

namespace CoordinateMatrixSmallness
open PhiModuleTheory.T PhiModuleTheory.T.PeriodPartialSums PhiModuleTheory.T.PeriodExpansionFixed PhiModuleTheory.T.TwistConstantNorm FixedVectorLimit DeRhamCoordinates

variable {p : ℕ} [Fact p.Prime] {C : Type} [CommRing C] [Algebra ℤ_[p] C] {d : ℕ}
  {e : Module.Basis (Fin d) ℤ_[p] C} (hB : Function.Bijective (G.cD (p := p) (A := C) e))
  {ι : Type} [Fintype ι] [DecidableEq ι]

def BlockMultiplicationMatrix (U : Matrix ι ι (BdRPlusWithCoefficients p C)) : Matrix (ι × Fin d) (ι × Fin d) (BdRPlus p) :=
  fun a b => MultiplicationMatrix hB (U a.1 b.1) a.2 b.2

def VectorCoordinates (z : ι → BdRPlusWithCoefficients p C) : ι × Fin d → BdRPlus p := fun a => deRhamCoordinates₂ hB (z a.1) a.2

omit [DecidableEq ι] in
theorem coordinates_mulVec₂ (U : Matrix ι ι (BdRPlusWithCoefficients p C)) (y : ι → BdRPlusWithCoefficients p C) (i : ι) (k : Fin d) :
    deRhamCoordinates₂ hB ((U *ᵥ y) i) k = (BlockMultiplicationMatrix hB U *ᵥ VectorCoordinates hB y) (i, k) := by
  simp only [mulVec, dotProduct, map_sum, coordinates_mul₂, Finset.sum_apply, Fintype.sum_prod_type, BlockMultiplicationMatrix, VectorCoordinates]

theorem Mt_map_zero : MultiplicationMatrix hB (0 : BdRPlusWithCoefficients p C) = 0 := by
  ext k l; simp [MultiplicationMatrix]

omit [Fintype ι] in
theorem BV_map_sub_one (U : Matrix ι ι (BdRPlusWithCoefficients p C)) : BlockMultiplicationMatrix hB (U - 1) = BlockMultiplicationMatrix hB U - 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [BlockMultiplicationMatrix, Matrix.sub_apply, Mt_map_sub]
  congr 1
  by_cases h : a1 = b1
  · subst h
    rw [Matrix.one_apply_eq, Mt_map_one]
    by_cases h' : a2 = b2
    · subst h'; simp
    · rw [Matrix.one_apply_ne h', Matrix.one_apply_ne (fun e => h' (congrArg Prod.snd e))]
  · rw [Matrix.one_apply_ne h, Mt_map_zero, Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e))]
    rfl

theorem alg_mem (K : PadicCoeffField p) (z : ℤ_[p]) : algebraMap ℤ_[p] (Qp p) z ∈ K := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  exact K.algebraMap_mem _

theorem p_pow_eq_deRhamInclusion (c : ℕ) : (p : BdRPlusWithCoefficients p C) ^ c = jD p C (G.fD p ((p : Qp p) ^ c)) := by
  rw [map_pow, map_pow, map_natCast, map_natCast]

theorem exists_multiplicationMatrix_eq_of_rationalElement {K : PadicCoeffField p} {w : BdRPlusWithCoefficients p C} (h : PeriodModule.IsRationalOverField K w) :
    ∃ q : Matrix (Fin d) (Fin d) (Qp p), (∀ k l, q k l ∈ K) ∧ MultiplicationMatrix hB w = q.map (G.fD p) := by
  obtain ⟨d', c, κ, a, hκ, hw⟩ := h
  have hp : (p : Qp p) ^ c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun k l => ((p : Qp p) ^ c)⁻¹ * ∑ l', κ l' * algebraMap ℤ_[p] (Qp p) (e.repr (a l' * e l) k),
    fun k l => ?_, ?_⟩
  · refine mul_mem (inv_mem (pow_mem (natCast_mem K p) c)) (sum_mem fun l' _ => mul_mem (hκ l') (alg_mem K _))
  · have h1 := congrArg (MultiplicationMatrix hB) hw
    rw [p_pow_eq_deRhamInclusion, Mt_jD_mul, Mt_map_sum] at h1
    ext k l
    have h2 := congrFun (congrFun h1 k) l
    simp only [Matrix.smul_apply, Matrix.sum_apply, Mt_jD_mul, smul_eq_mul, Mt_rD_aR_apply] at h2
    show MultiplicationMatrix hB w k l = G.fD p (((p : Qp p) ^ c)⁻¹ *
      ∑ l', κ l' * algebraMap ℤ_[p] (Qp p) (e.repr (a l' * e l) k))
    simp only [map_mul, map_sum]
    have hu : G.fD p ((p : Qp p) ^ c)⁻¹ * G.fD p ((p : Qp p) ^ c) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hp, map_one]
    rw [← h2, ← mul_assoc, hu, one_mul]

theorem multiplicationMatrix_congr_series_of_rationalPolynomial {K : PadicCoeffField p} {eν : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p eν) {u : BdRPlusWithCoefficients p C} (h : PeriodModule.IsRationalSeriesInT K u)
    (N : ℕ) : ∃ f : Matrix (Fin d) (Fin d) (Qp p)⟦X⟧, (∀ k l n, coeff n (f k l) ∈ K) ∧
      ∀ k l, G.xiBdRPlus p ^ N ∣ MultiplicationMatrix hB u k l - eν (f k l) := by
  obtain ⟨w, hw, r, hr⟩ := h N
  choose q hq hqw using fun n => exists_multiplicationMatrix_eq_of_rationalElement hB (hw n)
  refine ⟨fun k l => ∑ n ∈ Finset.range N, X ^ n * PowerSeries.C (q n k l), fun k l n => ?_, fun k l => ?_⟩
  · rw [map_sum]
    refine sum_mem fun n' _ => ?_
    rw [coeff_X_pow_mul', coeff_C]
    split_ifs <;> first | exact hq _ _ _ | exact zero_mem K
  · have h1 := congrArg (MultiplicationMatrix hB) (sub_eq_iff_eq_add.1 hr)
    rw [Mt_map_add, Mt_map_sum, ← G.jD_xB_eq_xiD, ← map_pow, Mt_jD_mul] at h1
    have h2 := congrFun (congrFun h1 k) l
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h2
    refine ⟨MultiplicationMatrix hB r k l, ?_⟩
    rw [h2, map_sum]
    have h3 : ∀ n ∈ Finset.range N, MultiplicationMatrix hB (w n * jD p C (W.tD p) ^ n) k l =
        eν (X ^ n * PowerSeries.C (q n k l)) := fun n _ => by
      rw [mul_comm, ← map_pow, Mt_jD_mul, hqw n, map_mul, map_pow, e_X he, e_C he]
      simp
    rw [Finset.sum_congr rfl h3]
    ring

theorem norm_p_padicComplex_eq_inv₃ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (cQ (p := p)) p, norm_algClosureToComplex, ← map_natCast (algebraMap ℚ_[p] (Qp p)) p,
    PadicAlgCl.norm_extends, Padic.norm_p]

theorem norm_theta_multiplicationMatrix_le_of_small {c : AinfWithCoefficients p C →+ Fin d → Ainf p} (hc : T.IsCoord p C e c) {c₀ : ℕ} {u : BdRPlusWithCoefficients p C}
    (h : IsSmallInDeRham p C 1 c₀ u) (k l : Fin d) : ‖thD p (MultiplicationMatrix hB u k l)‖ ≤ (p : ℝ)⁻¹ ^ c₀ := by
  obtain ⟨r, y, rfl⟩ := h
  have e1 : (p : BdRPlusWithCoefficients p C) ^ c₀ * coeffAinfToBdRPlus p C r + xiD p C ^ 1 * y =
      jD p C ((p : BdRPlus p) ^ c₀) * coeffAinfToBdRPlus p C r + jD p C (G.xiBdRPlus p) * y := by
    rw [pow_one, G.jD_xB_eq_xiD, map_pow, map_natCast]
  rw [e1, Mt_map_add, Mt_jD_mul, Mt_jD_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, map_add, map_mul, map_mul, G.thetaBdR_xi, zero_mul, add_zero, map_pow, map_natCast, norm_mul,
    norm_pow, norm_p_padicComplex_eq_inv₃]
  refine mul_le_of_le_one_right (by positivity) ?_
  simp only [MultiplicationMatrix, ← map_mul]
  exact norm_theta_coordinates_le_one hB hc _ k

end CoordinateMatrixSmallness
end
end PhiModuleTheory.Y
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

namespace PhiModuleTheory.Y
noncomputable section

namespace InvariantVectorDescent
open PhiModuleTheory.T PhiModuleTheory.T.PeriodPartialSums PhiModuleTheory.T.PeriodExpansionFixed PhiModuleTheory.T.PeriodAdicLimit PhiModuleTheory.T.TwistConstantNorm FixedVectorLimit TwistedVector DeRhamCoordinates CoordinateMatrixSmallness

variable {p : ℕ} [Fact p.Prime]

theorem t_pow_dvd_iff_xi_pow_dvd (N : ℕ) (x : BdRPlus p) : W.tD p ^ N ∣ x ↔ G.xiBdRPlus p ^ N ∣ x :=
  (W.tBdRPlus_associated_xi.pow_pow (n := N)).dvd_iff_dvd_left

theorem deRham_cyclotomicCharacter_eq_inclusion {Cr : Type} [CommRing Cr] [Algebra ℤ_[p] Cr] (h : Γ p) :
    PeriodModule.chD Cr h = jD p Cr (G.fD p (epsL h : Qp p)) := by
  rw [PeriodModule.chD, rD_aR_algebraMap, cyclotomicCharacter_val_eq_algebraMap]

theorem main_N (ht : TwistPerturbation p) {C₀ : ℝ} (hC1 : 1 ≤ C₀) {c₀ : ℕ} (hcC : (p : ℝ)⁻¹ ^ c₀ * C₀ < 1)
    {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {R : ℂ_[p] → ℂ_[p]} (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C₀ R)
    (hm : c₀ ≤ m) {K : PadicCoeffField p} (hK : ∀ g ∈ H, ∀ a ∈ K, g a = a)
    {Cr : Type} [CommRing Cr] [Algebra ℤ_[p] Cr] {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Γ p → Matrix ι ι (BdRPlusWithCoefficients p Cr)} {g N : ℕ} {z : ι → BdRPlusWithCoefficients p Cr} (hN : 0 < N) (hFF : BreuilKisin.FF p Cr)
    (hrat : ∀ h ∈ H, ∀ i j, PeriodModule.IsRationalSeriesInT K (U h i j)) (hone : ∀ h ∈ H, chi h = 1 → U h = 1)
    (hsm : ∀ h ∈ H, ∀ i j, IsSmallInDeRham p Cr 1 c₀ ((U h - 1) i j))
    (heq : ∀ h ∈ H, ∀ i, xiD p Cr ^ N ∣ (U h *ᵥ fun l => gD Cr h (z l)) i - PeriodModule.chD Cr h ^ g * z i) :
    ∃ (c : ℕ) (w : ι → ℕ → BdRPlusWithCoefficients p Cr), (∀ i j, PeriodModule.IsRationalOverField (IntermediateField.fixedField (Hmm H m)) (w i j)) ∧
      ∀ i, xiD p Cr ^ N ∣ (p : BdRPlusWithCoefficients p Cr) ^ c * z i - ∑ j ∈ Finset.range N, w i j * jD p Cr (W.tD p) ^ j := by
  have : Module.Finite ℤ_[p] Cr := hFF.1
  have : Module.Free ℤ_[p] Cr := hFF.2
  let e := Module.finBasis ℤ_[p] Cr
  have hA := BreuilKisin.CoefficientPeriodRings.coef_of_isFiniteFlatAlgebra hFF
  obtain ⟨cc, hc⟩ := BreuilKisin.CoefficientPeriodRings.bas_coord e
  have hB : Function.Bijective (G.cD (p := p) (A := Cr) e) := ⟨G.cD_injective hc hA, G.deRhamCoord_surjective hc⟩
  obtain ⟨eν, he⟩ := evP (p := p)
  have hγH : γ ∈ H := hT.mem.1
  choose f hf hfd using fun a : ι × ι => multiplicationMatrix_congr_series_of_rationalPolynomial hB he (hrat γ hγH a.1 a.2) N
  let Vs : Matrix (ι × Fin (Module.finrank ℤ_[p] Cr)) (ι × Fin (Module.finrank ℤ_[p] Cr)) (Qp p)⟦X⟧ :=
    fun a b => f (a.1, b.1) a.2 b.2
  have fixV : ∀ a, FxV (Hmm H m) (Vs a) := fun a z hz b => by
    ext n
    rw [coeff_map]
    exact hK z (CyclotomicGenerator.Hmm_le H m hz) _ (hf _ _ _ _)
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (CyclotomicGenerator.one_lt_p (p := p)).le
  have hm' : (p : ℝ) ^ (-m : ℤ) ≤ (p : ℝ)⁻¹ ^ c₀ := by
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) hp1 hm
  have hs : ∀ a b, ‖constantCoeff (Vs a b) - (1 : Matrix (ι × Fin (Module.finrank ℤ_[p] Cr))
      (ι × Fin (Module.finrank ℤ_[p] Cr)) (Qp p)) a b‖ ≤ (p : ℝ)⁻¹ ^ c₀ := by
    intro a b
    have h1 : thD p (BlockMultiplicationMatrix hB (U γ) a b) = cQ (constantCoeff (Vs a b)) := by
      have h2 : W.tD p ∣ BlockMultiplicationMatrix hB (U γ) a b - eν (Vs a b) :=
        (dvd_pow_self _ hN.ne').trans ((t_pow_dvd_iff_xi_pow_dvd N _).2 (hfd (a.1, b.1) a.2 b.2))
      rw [t_dvd, map_sub, sub_eq_zero, e_th he] at h2
      exact h2
    have h3 : thD p ((1 : Matrix (ι × Fin (Module.finrank ℤ_[p] Cr))
        (ι × Fin (Module.finrank ℤ_[p] Cr)) (BdRPlus p)) a b) = cQ ((1 : Matrix _ _ (Qp p)) a b) := by
      by_cases h : a = b
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    have h4 := norm_theta_multiplicationMatrix_le_of_small hB hc (hsm γ hγH a.1 b.1) a.2 b.2
    rw [← norm_algClosureToComplex, map_sub, ← h1, ← h3, ← map_sub, ← Matrix.sub_apply, ← BV_map_sub_one]
    exact h4
  have S : Sv eν H (Hmm H m) γ (BlockMultiplicationMatrix hB (U γ)) Vs g N (VectorCoordinates hB z) :=
    { ev := he
      op := CyclotomicGenerator.Hmm_open hT.op m
      inf := CyclotomicGenerator.cyclotomicKernelSubgroup_le_level H m
      eps := fun h hh => eps_inf hh
      mem := hT.mem
      fixV := fixV
      powDvdSubApprox := fun a b => (t_pow_dvd_iff_xi_pow_dvd N _).2 (hfd (a.1, b.1) a.2 b.2)
      fixZ := fun h hh a => by
        have hH : h ∈ H := CyclotomicGenerator.Hmm_le H 0 (CyclotomicGenerator.cyclotomicKernelSubgroup_le_level H 0 hh)
        have hc1 := chi_inf hh
        have h1 := heq h hH a.1
        rw [hone h hH hc1, one_mulVec, deRham_cyclotomicCharacter_eq_inclusion, eps_inf hh, Units.val_one, map_one, map_one, one_pow,
          one_mul, dvd_iff hB] at h1
        have h2 := h1 a.2
        rw [map_sub, Pi.sub_apply, crd_gD_equivariant] at h2
        exact (t_pow_dvd_iff_xi_pow_dvd N _).2 h2
      eq := fun a => by
        have h1 := (dvd_iff hB N _).1 (heq γ hγH a.1) a.2
        rw [map_sub, Pi.sub_apply, coordinates_mulVec₂, deRham_cyclotomicCharacter_eq_inclusion, ← (map_pow (jD p Cr) _ g), crd_jD_mul, Pi.smul_apply,
          smul_eq_mul] at h1
        have h2 : VectorCoordinates hB (fun l => gD Cr γ (z l)) = fun b => σDp γ (VectorCoordinates hB z b) := by
          funext b; simp only [VectorCoordinates, crd_gD_equivariant]
        rw [h2] at h1
        exact (t_pow_dvd_iff_xi_pow_dvd N _).2 h1
      tw := fun j Y h1 h2 => tw_vec ht hT hC1 (by positivity) hcC hm' fixV hs j g Y h1 h2 }
  obtain ⟨κ, hκ, hZ⟩ := lim S
  refine ⟨0, fun i n => G.cD e (fun k => G.fD p (κ (i, k) n)), fun i n => ⟨_, 0, fun k => κ (i, k) n, e,
    fun k => (IntermediateField.mem_fixedField_iff _ _).2 fun z hz => hκ _ _ z hz, ?_⟩, fun i => ?_⟩
  · rw [pow_zero, one_mul]; rfl
  · rw [pow_zero, one_mul, dvd_iff hB]
    intro k
    have h1 : deRhamCoordinates₂ hB (z i - ∑ j ∈ Finset.range N, G.cD e (fun k => G.fD p (κ (i, k) j)) *
        jD p Cr (W.tD p) ^ j) k = VectorCoordinates hB z (i, k) - ∑ j ∈ Finset.range N, G.fD p (κ (i, k) j) * W.tD p ^ j := by
      rw [map_sub, map_sum]
      simp only [Pi.sub_apply, Finset.sum_apply, VectorCoordinates]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← map_pow, crd_jD_mul, crd_cD_eq_self, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h1]
    exact (t_pow_dvd_iff_xi_pow_dvd N _).1 (hZ (i, k))

end InvariantVectorDescent
end
end PhiModuleTheory.Y
end
section

open PadicHodge

namespace PhiModuleTheory.Y
noncomputable section

theorem approximateInvariants_rationalPolynomial (p : ℕ) [Fact p.Prime] (h1 : PhiModuleTheory.T.NormalisedTracesExist p) (h2 : PhiModuleTheory.T.TwistPerturbation p) (_h3 : PhiModuleTheory.T.TateSenCoordinatewise p) :
    PeriodModule.ApproximateInvariantsRational p := by
  obtain ⟨C₀, hC1, hC⟩ := h1
  have hp := PhiModuleTheory.T.CyclotomicGenerator.one_lt_p (p := p)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, (p : ℝ)⁻¹ ^ c₀ < 1 / C₀ :=
    exists_pow_lt_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)
  have hcC : (p : ℝ)⁻¹ ^ c₀ * C₀ < 1 := by
    rwa [lt_div_iff₀ (by linarith)] at hc₀
  refine ⟨c₀, fun K H _ hH hfix => ?_⟩
  obtain ⟨m₀, hm₀⟩ := hC H hH
  obtain ⟨γ, R, hT⟩ := hm₀ (max m₀ c₀) (le_max_left _ _)
  refine ⟨IntermediateField.fixedField (PhiModuleTheory.T.Hmm H (max m₀ c₀)),
    fin_fixed _ (PhiModuleTheory.T.CyclotomicGenerator.Hmm_open hH _), fun a ha => (IntermediateField.mem_fixedField_iff _ _).2
      fun g hg => hfix g (PhiModuleTheory.T.CyclotomicGenerator.Hmm_le H _ hg) a ha, ?_⟩
  intro Cr _ _ ι _ _ U g N z hFF _ hrat hone hsm heq
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, fun _ _ => 0, fun _ _ => ⟨0, 0, Fin.elim0, Fin.elim0, fun l => l.elim0, by simp⟩,
      fun _ => by simp⟩
  · exact InvariantVectorDescent.main_N h2 hC1 hcC hT (le_max_right _ _) hfix hN hFF hrat hone hsm heq

end
end PhiModuleTheory.Y
end
section

open scoped Topology
open PadicHodge PadicHodge.G Filter

namespace PhiModuleTheory.Y
noncomputable section

namespace ThetaNormBoundStep
open PhiModuleTheory.T PhiModuleTheory.T.GaloisActionContinuity PhiModuleTheory.T.CyclotomicGenerator PhiModuleTheory.T.SenRestriction PhiModuleTheory.T.BinomialEstimate TateTwistCocycles TateTwistVanishing DeRhamRingCocycles

variable {p : ℕ} [Fact p.Prime]

theorem deRham_t_ne_zero : W.tD p ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
  rw [h, zero_mul] at hu
  exact xB_ne_zero hu.symm

theorem theta_t_eq_zero : thD p (W.tD p) = 0 := by
  obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
  have e := congrArg (thD p) hu
  rw [map_mul, thetaBdR_xi] at e
  exact (mul_eq_zero.1 e).resolve_right (u.isUnit.map (thD p)).ne_zero

theorem wbound (k m : ℕ) (u : (BdRPlus p)ˣ) (hu : W.tD p * u = xiBdRPlus p) (x : BdRPlus p) (r : Ainf p) (e : BdRPlus p)
    (hx : W.tD p ^ k * x = (p : BdRPlus p) ^ m * aD p r + xiBdRPlus p ^ (k + 1) * e) :
    ‖thD p x‖ ≤ (p : ℝ) ^ (-m : ℤ) * ‖thD p u‖ ^ k := by
  obtain ⟨q, hq⟩ := exists_mul_prime_eq_one (p := p)
  have hqm : q ^ m * (p : BdRPlus p) ^ m = 1 := by rw [← mul_pow, hq, one_pow]
  have hk1 : (u : BdRPlus p) ^ k * (↑u⁻¹ : BdRPlus p) ^ k = 1 := by rw [← mul_pow, u.mul_inv, one_pow]
  rw [← hu] at hx
  have h1 : xiBdRPlus p ^ k ∣ aD p r := by
    refine ⟨(↑u⁻¹ : BdRPlus p) ^ k * q ^ m * (x - (u : BdRPlus p) ^ k * (W.tD p * u) * e), ?_⟩
    rw [← hu]
    linear_combination (-aD p r) * hqm - (W.tD p ^ k * q ^ m * x - W.tD p ^ (k + 1) * (u : BdRPlus p) ^ (k + 1) *
      q ^ m * e) * hk1 - q ^ m * hx
  obtain ⟨r', rfl⟩ := xi_pow_dvd_of_deRham_xi_pow_dvd k r h1
  have hx2 : x = (p : BdRPlus p) ^ m * (u : BdRPlus p) ^ k * aD p r' + W.tD p * (u : BdRPlus p) ^ (k + 1) * e := by
    apply mul_left_cancel₀ (pow_ne_zero k (deRham_t_ne_zero (p := p)))
    rw [hx, map_mul, map_pow, show aD p (xi p) = W.tD p * u from hu.symm]
    ring
  rw [hx2]
  simp only [map_add, map_mul, map_pow, map_natCast, theta_t_eq_zero, zero_mul, add_zero, norm_mul, norm_pow, norm_prime_padicComplex₁₇,
    thetaBdR_ainfToBdRPlus]
  have hθ : ‖((θ p r' : PadicComplexIntegers₃ p) : ℂ_[p])‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p r').2
  have hpm : ((p : ℝ)⁻¹) ^ m = (p : ℝ) ^ (-m : ℤ) := by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  rw [hpm]
  exact mul_le_of_le_one_right (by positivity) hθ

theorem step (k : ℕ) (hk : 1 ≤ k) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (c : Γ p → BdRPlus p)
    (hc : IsBdRPlusCocycle U c) (hct : IsBdRPlusContinuous U c) (hd : ∀ h ∈ U, xiBdRPlus p ^ k ∣ c h) :
    ∃ y, xiBdRPlus p ^ k ∣ y ∧ ∀ h ∈ U, xiBdRPlus p ^ (k + 1) ∣ c h - deRhamCoboundary y h := by
  classical
  obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
  have hass : Associated (W.tD p ^ k) (xiBdRPlus p ^ k) := W.tBdRPlus_associated_xi.pow_pow
  have ht : ∀ h ∈ U, W.tD p ^ k ∣ c h := fun h hh => hass.dvd.trans (hd h hh)
  let d : Γ p → BdRPlus p := fun h => if H : W.tD p ^ k ∣ c h then H.choose else 0
  have hdc : ∀ h ∈ U, c h = W.tD p ^ k * d h := fun h hh => by
    simp only [d, dif_pos (ht h hh)]; exact (ht h hh).choose_spec
  have hdcoc : ∀ g ∈ U, ∀ h ∈ U, d (g * h) = d g + fD p (epsL g) ^ k * σDp g (d h) := fun g hg h hh => by
    have e := hc g hg h hh
    rw [hdc _ (U.mul_mem hg hh), hdc g hg, hdc h hh, map_mul, map_pow, W.galois_tBdRPlus] at e
    apply mul_left_cancel₀ (pow_ne_zero k (deRham_t_ne_zero (p := p)))
    linear_combination e
  have hw : IsTateTwistCocycle k U (fun h => thD p (d h)) := fun g hg h hh => by
    simp only [hdcoc g hg h hh, map_add, map_mul, map_pow, thetaBdR_galois, thetaBdR_algClosureToBdRPlus]
    rfl
  have hK : 0 < ‖thD p u‖ ^ k := pow_pos (norm_pos_iff.2 (u.isUnit.map (thD p)).ne_zero) k
  have hcont : ContinuousOn (fun h => thD p (d h)) U := cont_of hw hK fun m => by
    obtain ⟨V, hV, hb⟩ := hct (k + 1) m
    refine ⟨V, hV, fun h hh hv => ?_⟩
    obtain ⟨r, e, he⟩ := hb h hh hv
    exact wbound k m u hu (d h) r e ((hdc h hh).symm.trans he)
  obtain ⟨b, hb⟩ := h1_tateTwist_eq_zero k hk U hU _ (hcont.mono fun h hh => Hmm_le U 0 (cyclotomicKernelSubgroup_le_level U 0 hh)) hw
  obtain ⟨β, rfl⟩ := thetaBdR_surjective (p := p) b
  refine ⟨W.tD p ^ k * β, hass.symm.dvd.trans (dvd_mul_right _ _), fun h hh => ?_⟩
  have hz : xiBdRPlus p ∣ d h - fD p (epsL h) ^ k * σDp h β + β := by
    rw [← thetaBdR_eq_zero_iff_xi_dvd]
    have e := hb h hh
    simp only [cobd] at e
    simp only [map_add, map_sub, map_mul, map_pow, thetaBdR_galois, thetaBdR_algClosureToBdRPlus]
    rw [e]; simp only [chC, G.eC]; ring
  have e : c h - deRhamCoboundary (W.tD p ^ k * β) h = W.tD p ^ k * (d h - fD p (epsL h) ^ k * σDp h β + β) := by
    rw [hdc h hh, deRhamCoboundary, map_mul, map_pow, W.galois_tBdRPlus]; ring
  rw [e, pow_succ]
  exact mul_dvd_mul hass.symm.dvd hz

end ThetaNormBoundStep
end
end PhiModuleTheory.Y
end
section

open PadicHodge PadicHodge.G

namespace PhiModuleTheory.Y
noncomputable section

namespace CoboundarySequenceLimit
open DeRhamRingCocycles ThetaNormBoundStep

variable {p : ℕ} [Fact p.Prime]

theorem xi_pow_dvd_deRhamCoboundary (j : ℕ) (z : BdRPlus p) (hz : xiBdRPlus p ^ j ∣ z) (h : Γ p) : xiBdRPlus p ^ j ∣ deRhamCoboundary z h := by
  obtain ⟨w, rfl⟩ := hz
  obtain ⟨s, hs⟩ := σDp_xi (p := p) h
  refine ⟨s ^ j * σDp h w - w, ?_⟩
  simp only [deRhamCoboundary, map_mul, map_pow, hs]; ring

theorem deRhamCoboundary_add (y z : BdRPlus p) (h : Γ p) : deRhamCoboundary (y + z) h = deRhamCoboundary y h + deRhamCoboundary z h := by
  simp only [deRhamCoboundary, map_add]; ring

theorem deRhamCoboundary_zero (h : Γ p) : deRhamCoboundary (0 : BdRPlus p) h = 0 := by simp [deRhamCoboundary]

section iter
variable (U : Subgroup (Γ p)) (n : ℕ) (c : Γ p → BdRPlus p)

def Invt (j : ℕ) (s : BdRPlus p) : Prop := xiBdRPlus p ^ n ∣ s ∧ ∀ h ∈ U, xiBdRPlus p ^ (n + j) ∣ c h - deRhamCoboundary s h

open Classical in
def invariantPartialSums : ℕ → BdRPlus p
  | 0 => 0
  | j + 1 => invariantPartialSums j + (if H : ∃ y, xiBdRPlus p ^ (n + j) ∣ y ∧ Invt U n c (j + 1) (invariantPartialSums j + y) then H.choose else 0)

variable {U n c}

theorem advance (hU : IsOpen (U : Set (Γ p))) (hn : 1 ≤ n) (hc : IsBdRPlusCocycle U c) (hct : IsBdRPlusContinuous U c) (j : ℕ) (s : BdRPlus p)
    (hs : Invt U n c j s) : ∃ y, xiBdRPlus p ^ (n + j) ∣ y ∧ Invt U n c (j + 1) (s + y) := by
  obtain ⟨y, hy, hy2⟩ := step (n + j) (by omega) U hU (c - deRhamCoboundary s) (isDeRhamCocycle_sub hc (isDeRhamCocycle_cobB U s))
    (isDeRhamContinuous_sub hct (isDeRhamContinuous_deRhamCoboundary U s)) (fun h hh => hs.2 h hh)
  refine ⟨y, hy, dvd_add hs.1 ((pow_dvd_pow _ (by omega)).trans hy), fun h hh => ?_⟩
  have e := hy2 h hh
  rw [Pi.sub_apply] at e
  rw [deRhamCoboundary_add, show n + (j + 1) = n + j + 1 by ring,
    show c h - (deRhamCoboundary s h + deRhamCoboundary y h) = c h - deRhamCoboundary s h - deRhamCoboundary y h by ring]
  exact e

theorem seqn_Invt_and_pow_dvd_sub (hU : IsOpen (U : Set (Γ p))) (hn : 1 ≤ n) (hc : IsBdRPlusCocycle U c) (hct : IsBdRPlusContinuous U c)
    (hd : ∀ h ∈ U, xiBdRPlus p ^ n ∣ c h) :
    ∀ j, Invt U n c j (invariantPartialSums U n c j) ∧ xiBdRPlus p ^ (n + j) ∣ invariantPartialSums U n c (j + 1) - invariantPartialSums U n c j := by
  have key : ∀ j, Invt U n c j (invariantPartialSums U n c j) → Invt U n c (j + 1) (invariantPartialSums U n c (j + 1)) ∧
      xiBdRPlus p ^ (n + j) ∣ invariantPartialSums U n c (j + 1) - invariantPartialSums U n c j := fun j hj => by
    have H := advance hU hn hc hct j _ hj
    simp only [invariantPartialSums, dif_pos H, add_sub_cancel_left]
    exact ⟨H.choose_spec.2, H.choose_spec.1⟩
  have hI : ∀ j, Invt U n c j (invariantPartialSums U n c j) := fun j => by
    induction j with
    | zero => exact ⟨dvd_zero _, fun h hh => by simpa [invariantPartialSums, deRhamCoboundary_zero] using hd h hh⟩
    | succ j ih => exact (key j ih).1
  exact fun j => ⟨hI j, (key j (hI j)).2⟩

theorem limit (hU : IsOpen (U : Set (Γ p))) (hn : 1 ≤ n) (hc : IsBdRPlusCocycle U c) (hct : IsBdRPlusContinuous U c)
    (hd : ∀ h ∈ U, xiBdRPlus p ^ n ∣ c h) : ∃ y : BdRPlus p, xiBdRPlus p ^ n ∣ y ∧ ∀ h ∈ U, c h = deRhamCoboundary y h := by
  have hs := seqn_Invt_and_pow_dvd_sub hU hn hc hct hd
  obtain ⟨L, hL⟩ := prec_dvd (xiBdRPlus p) (invariantPartialSums U n c) fun j =>
    (pow_dvd_pow _ (Nat.le_add_left j n)).trans (hs j).2
  refine ⟨L, ?_, fun h hh => ?_⟩
  · rw [← sub_add_cancel L (invariantPartialSums U n c n)]
    exact dvd_add (hL n) (hs n).1.1
  · rw [← sub_eq_zero]
    refine haus_dvd (xiBdRPlus p) fun j => ?_
    have e : c h - deRhamCoboundary L h = (c h - deRhamCoboundary (invariantPartialSums U n c j) h) - deRhamCoboundary (L - invariantPartialSums U n c j) h := by
      simp only [deRhamCoboundary, map_sub]; ring
    rw [e]
    exact dvd_sub ((pow_dvd_pow _ (Nat.le_add_left j n)).trans ((hs j).1.2 h hh)) (xi_pow_dvd_deRhamCoboundary j _ (hL j) h)

end iter

end CoboundarySequenceLimit
end
end PhiModuleTheory.Y
end
