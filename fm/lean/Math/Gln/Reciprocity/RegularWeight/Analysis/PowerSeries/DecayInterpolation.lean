import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.BinomialSeries
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.MonomialExpansion
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.LeadingMinors
import Gln.Reciprocity.RegularWeight.Families.Distributions.ConcretePoints
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.DecayStatements
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.IdentityTheorem
section

noncomputable section
namespace PhiModuleTheory.PowerSeriesDivisionCancellation
open ChangeOfWeight ChangeOfWeight.BinomialWeightLine Finset

section
variable {O : Type} [CommRing O]

theorem psDvd {a : O} {f : PowerSeries O} (h : ∀ n, a ∣ PowerSeries.coeff n f) : PowerSeries.C a ∣ f := by
  classical
  refine ⟨PowerSeries.mk fun n => (h n).choose, ?_⟩
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact (h n).choose_spec

theorem evConst (ev : PowerSeries O →ₐ[O] O) (a : O) : ev (PowerSeries.C a) = a := by
  have := ev.commutes a
  rwa [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this

theorem evApprox (ev : PowerSeries O →ₐ[O] O) (f : PowerSeries O) (N : ℕ) :
    ev PowerSeries.X ^ N ∣ ev f - ∑ n ∈ range N, PowerSeries.coeff n f * ev PowerSeries.X ^ n := by
  classical
  set P : PowerSeries O := ∑ n ∈ range N, PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n with hPdef
  have hP : ev P = ∑ n ∈ range N, PowerSeries.coeff n f * ev PowerSeries.X ^ n := by
    simp only [hPdef, map_sum, map_mul, map_pow, evConst]
  have hd : PowerSeries.X ^ N ∣ f - P := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
    rw [map_sub, hPdef, map_sum]
    simp [Finset.sum_ite_eq, hm]
  obtain ⟨g, hg⟩ := hd
  rw [← hP, ← map_sub, hg, map_mul, map_pow]
  exact dvd_mul_right _ _

theorem evEq {ϖ : O} (hC : AdicCompl ϖ) (ev : PowerSeries O →ₐ[O] O) (y : O) (hy : ev PowerSeries.X = ϖ * y)
    (f : PowerSeries O) : ev f = evalAt ϖ f y := by
  refine sub_eq_zero.1 (hC.2 _ fun N => ?_)
  have h1 := evApprox ev f N
  rw [hy, mul_pow] at h1
  have h2 := evalAt_spec ϖ hC f y N
  have h3 := dvd_add ((dvd_mul_right _ _).trans h1) h2
  rwa [sub_add_sub_cancel] at h3
end

section
variable {O : Type} [CommRing O] [IsDomain O] {ϖ : O}

omit [IsDomain O] in
theorem factFac {p e : ℕ} (hp : p.Prime) {u : O} (hpu : (p : O) = ϖ ^ e * u) (hu : IsUnit u)
    (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : O)) (k : ℕ) :
    ∃ s : ℕ, s ≤ k ∧ ∃ v : O, IsUnit v ∧ (k.factorial : O) * (p : O) ^ k = ϖ ^ (e * (s + k)) * v := by
  set s := k.factorial.factorization p
  set m := k.factorial / p ^ s
  have hfac : p ^ s * m = k.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hmp : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (Nat.factorial_ne_zero k)
  have hs : s ≤ k := by
    have h1 := legendre_bound p hp k
    have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
    nlinarith
  refine ⟨s, hs, u ^ (s + k) * (m : O), (hu.pow _).mul (hunit m hmp), ?_⟩
  rw [← hfac]; push_cast; rw [hpu]; ring

theorem cancelDvd (hϖ : ϖ ≠ 0) {E s : ℕ} {v b X : O} (hv : IsUnit v) (hb : ϖ ^ E * v * b = X)
    (hX : ϖ ^ (E + s) ∣ X) : ϖ ^ s ∣ b := by
  obtain ⟨t, ht⟩ := hX
  have h1 : ϖ ^ E * (v * b) = ϖ ^ E * (ϖ ^ s * t) := by rw [← mul_assoc, hb, ht, pow_add, mul_assoc]
  have h2 := mul_left_cancel₀ (pow_ne_zero E hϖ) h1
  obtain ⟨w, hw⟩ := hv
  refine ⟨t * ↑w⁻¹, ?_⟩
  calc b = ↑w⁻¹ * (v * b) := by rw [← hw, ← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [h2]; ring

omit [IsDomain O] in
theorem exDiv {E : ℕ} {v X : O} (hv : IsUnit v) (hX : ϖ ^ E ∣ X) : ∃ b, ϖ ^ E * v * b = X := by
  obtain ⟨t, ht⟩ := hX
  obtain ⟨w, hw⟩ := hv
  exact ⟨↑w⁻¹ * t, by rw [ht, ← hw, mul_assoc, ← mul_assoc (w : O), Units.mul_inv, one_mul]⟩
end
end PhiModuleTheory.PowerSeriesDivisionCancellation

end
end
section

noncomputable section
namespace PhiModuleTheory.BinomialSeriesLimit
open ChangeOfWeight ChangeOfWeight.BinomialWeightLine PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.PowerSeriesDivisionCancellation Finset

section
variable {O : Type} [CommRing O] {ϖ : O}

theorem truncCoeffDvd (q : O) (b : ℕ → O) (N n : ℕ) {m : ℕ} (h : ∀ k, ϖ ^ m ∣ b k) :
    ϖ ^ m ∣ (trunc q b N).coeff n := by
  unfold trunc
  rw [Polynomial.finset_sum_coeff]
  exact Finset.dvd_sum fun k _ => by rw [Polynomial.coeff_C_mul]; exact dvd_mul_of_dvd_left (h k) _

theorem limDvd (hC : AdicCompl ϖ) (q : O) (b : ℕ → O) (hb : ∀ k, ϖ ^ k ∣ b k) {m : ℕ} (h : ∀ k, ϖ ^ m ∣ b k) :
    PowerSeries.C ϖ ^ m ∣ seriesLim ϖ q b := by
  rw [← map_pow]
  refine psDvd fun n => ?_
  have h1 := seriesLim_spec ϖ q b hC hb n m
  have h2 := truncCoeffDvd q b m n h
  have := dvd_sub h2 h1
  rwa [sub_sub_cancel] at this
end

section
variable {O : Type} [CommRing O] [IsDomain O] {ϖ : O} {ι : Type} {w : ι → ℕ} {c : ℕ}

theorem binSeries (hc : 0 < c) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hϖ : ϖ ≠ 0) {u : O}
    (hpu : (p : O) = ϖ ^ e * u) (hu : IsUnit u) (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : O)) (hC : AdicCompl ϖ)
    {Z : MvPowerSeries ι O} (hZ : Decay ϖ w c 0 Z) (hZd : ∀ l, ϖ ^ (4 * e + 2) ∣ MvPowerSeries.coeff l Z) :
    ∃ A : MvPowerSeries ι (PowerSeries O), Decay (PowerSeries.C ϖ) w (2 * c) 0 A ∧
      ∀ (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r →
        ∀ l, ev (MvPowerSeries.coeff l A) = MvPowerSeries.coeff l ((1 + Z) ^ r) := by
  classical
  have hZk : ∀ k l, ϖ ^ ((4 * e + 2) * k) ∣ MvPowerSeries.coeff l (Z ^ k) := by
    choose t ht using hZd
    let T : MvPowerSeries ι O := t
    have hZe : Z = MvPowerSeries.C (ϖ ^ (4 * e + 2)) * T := by
      ext l; rw [MvPowerSeries.coeff_C_mul]; exact ht l
    intro k l
    rw [hZe, mul_pow, ← map_pow, MvPowerSeries.coeff_C_mul, ← pow_mul]
    exact dvd_mul_right _ _
  have hZD : ∀ k, Decay ϖ w c 0 (Z ^ k) := fun k => by simpa using hZ.pow hc k
  have hex : ∀ k l, ∃ b : O, (k.factorial : O) * (p : O) ^ k * b = MvPowerSeries.coeff l (Z ^ k) ∧
      ϖ ^ k ∣ b ∧ ∀ r : ℕ, 0 + ((2 * c : ℕ) : ℤ) * (r : ℤ) ≤ (weightedDegree w l : ℤ) + ((2 * c : ℕ) : ℤ) - 1 → ϖ ^ r ∣ b := by
    intro k l
    obtain ⟨s, hs, v, hv, hK⟩ := factFac hp hpu hu hunit k
    have hes : e * (s + k) ≤ 2 * e * k := by nlinarith
    obtain ⟨b, hb⟩ := exDiv (E := e * (s + k)) hv
      ((pow_dvd_pow ϖ (by nlinarith : e * (s + k) ≤ (4 * e + 2) * k)).trans (hZk k l))
    refine ⟨b, by rw [hK]; exact hb, cancelDvd hϖ hv hb ((pow_dvd_pow ϖ (by nlinarith)).trans (hZk k l)),
      fun r hr => cancelDvd hϖ hv hb ?_⟩
    rcases le_or_gt r ((2 * e + 2) * k) with h | h
    · exact (pow_dvd_pow ϖ (by nlinarith)).trans (hZk k l)
    · refine hZD k l _ ?_
      have h2 : 2 * e * k + 1 ≤ r := by nlinarith
      have h3 : c * (e * (s + k) + r) ≤ c * (2 * r - 1) := Nat.mul_le_mul_left c (by omega)
      have h5 : ((2 * r - 1 : ℕ) : ℤ) = 2 * r - 1 := by
        have : 1 ≤ 2 * r := by omega
        push_cast [this]; ring
      have h3' : ((c * (e * (s + k) + r) : ℕ) : ℤ) ≤ (c : ℤ) * (2 * r - 1) := by
        rw [← h5]; exact_mod_cast h3
      push_cast at hr h3' ⊢
      linarith
  choose b hb using hex
  refine ⟨fun l => seriesLim ϖ (p : O) (fun k => b k l), ?_, ?_⟩
  · intro l r hr
    exact limDvd hC _ _ (fun k => (hb k l).2.1) (fun k => (hb k l).2.2 r (by simpa using hr))
  · intro ev r hev l
    have hy : ev PowerSeries.X = ϖ * (ϖ ^ (e - 1) * u * r) := by
      rw [hev, hpu, show ϖ ^ e = ϖ * ϖ ^ (e - 1) by rw [← pow_succ']; congr 1; omega]; ring
    show ev (seriesLim ϖ (p : O) (fun k => b k l)) = _
    rw [evEq hC ev _ hy]
    refine evalAt_seriesLim ϖ (p : O) (fun k => b k l) hC (fun k => (hb k l).2.1) _ _ r fun N hN => ?_
    rw [← hy, hev]
    have hL : ∀ k, b k l * ((p : O) ^ k * (r.descFactorial k : O)) =
        (r.choose k : O) * MvPowerSeries.coeff l (Z ^ k) := by
      intro k
      rw [← (hb k l).1, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
    have hR : MvPowerSeries.coeff l ((1 + Z) ^ r) =
        ∑ k ∈ range (r + 1), (r.choose k : O) * MvPowerSeries.coeff l (Z ^ k) := by
      rw [add_comm, add_pow, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, ← map_natCast (MvPowerSeries.C (σ := ι) (R := O)), mul_comm, MvPowerSeries.coeff_C_mul]
    rw [hR]
    simp only [trunc, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, eval_fall, hL]
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp at hk'; omega), Nat.cast_zero, zero_mul]
end

end PhiModuleTheory.BinomialSeriesLimit

end
end
section

noncomputable section
namespace PhiModuleTheory.UnitPowerMonomialSeries
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.BinomialWeightLine PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.RestrictedSeriesMatrixEvaluation PhiModuleTheory.PowerSeriesDivisionCancellation PhiModuleTheory.BinomialSeriesLimit PhiModuleTheory.DecayUnitPowerCongruence

theorem unitsPow {κ : Type} [Fintype κ] {G : Type} [CommGroup G] (a : κ → G) (β η' : κ → ℤ) (n : ℕ) :
    ∏ k, a k ^ (β k + (n : ℤ) * η' k) = (∏ k, a k ^ β k) * (∏ k, a k ^ η' k) ^ n := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [zpow_add, mul_comm (n : ℤ), zpow_mul, zpow_natCast]

section
variable {O : Type} [CommRing O] [IsDomain O] {ϖ : O} {ι : Type} [Fintype ι] {w : ι → ℕ} {c : ℕ}
  [IsAdicComplete (Ideal.span {ϖ}) O]

omit [IsDomain O] in
theorem evMono (hw : ∀ i, 0 < w i) {Z : ι → MvPowerSeries ι O} {o : ι → ℤ} (hZ : ∀ x, Decay ϖ w c (o x) (Z x))
    (j : ι →₀ ℕ) (y : ι → O) :
    evF (Ideal.span {ϖ}) (j.prod fun x n => Z x ^ n) y = j.prod fun x n => evF (Ideal.span {ϖ}) (Z x) y ^ n := by
  unfold Finsupp.prod
  rw [evProd _ _ (fun x _ => resPow ((hZ x).isRes hw) _)]
  exact Finset.prod_congr rfl fun x _ => evPow ((hZ x).isRes hw) _ y

theorem series (hw : ∀ i, 0 < w i) (hc : 0 < c) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hϖ : ϖ ≠ 0) {u : O}
    (hpu : (p : O) = ϖ ^ e * u) (hu : IsUnit u) (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : O)) (hC : AdicCompl ϖ)
    {κ : Type} [Fintype κ] (U : κ → decayZeroUnits ϖ w c hc) (β η' : κ → ℤ) (M₀ : ℕ)
    (hV : MvPowerSeries.C (ϖ ^ (4 * e + 2)) ∣
      (((∏ k, U k ^ η' k : decayZeroUnits ϖ w c hc) : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) ^ M₀ - 1)
    (Z : ι → MvPowerSeries ι O) (hZ : ∀ x, Decay ϖ w c (w x) (Z x)) :
    ∃ G : (ι →₀ ℕ) → MvPowerSeries ι (PowerSeries O),
      (∀ j, Decay (PowerSeries.C ϖ) w (2 * c) (weightedDegree w j) (G j)) ∧
      ∀ (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ j (y : ι → O),
        evF (Ideal.span {ϖ}) (MvPowerSeries.map ev (G j)) y =
          ((∏ k, evUnit hw hc y (U k) ^ (β k + ((M₀ * p * r : ℕ) : ℤ) * η' k) : Oˣ) : O) *
            j.prod fun x n => evF (Ideal.span {ϖ}) (Z x) y ^ n := by
  classical
  obtain ⟨V, hVdef⟩ : ∃ V : decayZeroUnits ϖ w c hc, V = ∏ k, U k ^ η' k := ⟨_, rfl⟩
  rw [← hVdef] at hV
  obtain ⟨Zw, hZwdef⟩ : ∃ Zw : MvPowerSeries ι O,
    Zw = ((V : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) ^ (M₀ * p) - 1 := ⟨_, rfl⟩
  have hZw : Decay ϖ w c 0 Zw := by
    have := (V.2.1.pow hc (M₀ * p)).sub (dcOne (ϖ := ϖ) (w := w) (c := c))
    rw [hZwdef]; simpa using this
  have hZwd : ∀ l, ϖ ^ (4 * e + 2) ∣ MvPowerSeries.coeff l Zw := by
    obtain ⟨t, ht⟩ := hV.trans (show _ ∣ Zw by
      rw [hZwdef, pow_mul]
      simpa using sub_dvd_pow_sub_pow (((V : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) ^ M₀) 1 p)
    intro l
    rw [ht, MvPowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _
  obtain ⟨A, hAD, hAev⟩ := binSeries hc hp he hϖ hpu hu hunit hC hZw hZwd
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : (ι →₀ ℕ) → MvPowerSeries ι O, Φ = fun j =>
    (∏ k, (((U k ^ β k : decayZeroUnits ϖ w c hc) : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O)) * j.prod fun x n => Z x ^ n :=
    ⟨_, rfl⟩
  have hΦ : ∀ j, Decay ϖ w c (weightedDegree w j) (Φ j) := by
    intro j
    have h1 : Decay ϖ w c 0 (∏ k, (((U k ^ β k : decayZeroUnits ϖ w c hc) : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O)) := by
      simpa using Decay.prod hc Finset.univ (fun _ => (0 : ℤ)) _ fun k _ => (U k ^ β k).2.1
    have h2 : Decay ϖ w c (weightedDegree w j) (j.prod fun x n => Z x ^ n) := by
      have := Decay.prod hc j.support (fun x => ((j x : ℕ) : ℤ) * (w x : ℤ)) (fun x => Z x ^ j x)
        fun x _ => (hZ x).pow hc (j x)
      refine this.mono (le_of_eq ?_)
      unfold weightedDegree Finsupp.sum
      push_cast
      exact Finset.sum_congr rfl fun x _ => by ring
    have h3 := h1.mul hc h2
    rw [zero_add] at h3
    rw [hΦdef]; exact h3
  refine ⟨fun j => MvPowerSeries.map PowerSeries.C (Φ j) * A, fun j => ?_, fun ev r hev j y => ?_⟩
  · have h1 : Decay (PowerSeries.C (R := O) ϖ) w c (weightedDegree w j) (MvPowerSeries.map (PowerSeries.C (R := O)) (Φ j)) :=
      Decay.map (A' := PowerSeries O) (PowerSeries.C (R := O)) (hΦ j)
    have h2 : Decay (PowerSeries.C ϖ) w (2 * c) (weightedDegree w j) (MvPowerSeries.map (PowerSeries.C (R := O)) (Φ j)) :=
      h1.rate (by omega)
    have h3 := h2.mul (by omega) hAD
    rwa [add_zero] at h3
  · have hmC : MvPowerSeries.map ev (MvPowerSeries.map PowerSeries.C (Φ j)) = Φ j := by
      ext l; simp [MvPowerSeries.coeff_map, evConst]
    have hmA : MvPowerSeries.map ev A = (1 + Zw) ^ r := by
      ext l; rw [MvPowerSeries.coeff_map]; exact hAev ev r hev l
    have h1Zw : 1 + Zw = ((V : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) ^ (M₀ * p) := by
      rw [hZwdef]; ring
    rw [map_mul, hmC, hmA, h1Zw, ← pow_mul]
    have hVr := V.2.1.isRes hw
    rw [restricted_eval_mul ((hΦ j).isRes hw) (resPow hVr _), evPow hVr]
    rw [hΦdef]
    simp only []
    rw [restricted_eval_mul (resProd _ _ fun k _ => (U k ^ β k).2.1.isRes hw) (by
      have := Decay.prod hc j.support (fun x => ((j x : ℕ) : ℤ) * (w x : ℤ)) (fun x => Z x ^ j x)
        fun x _ => (hZ x).pow hc (j x)
      exact this.isRes hw), evProd _ _ (fun k _ => (U k ^ β k).2.1.isRes hw), evMono hw hZ j y]
    rw [unitsPow, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod, Units.coe_prod]
    have hV' : evF (Ideal.span {ϖ}) (((V : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O)) y =
        ∏ k, ((evUnit hw hc y (U k) ^ η' k : Oˣ) : O) := by
      rw [← evUVal hw hc y V, hVdef, map_prod, Units.coe_prod]
      simp only [map_zpow]
    rw [hV']
    have hb : ∀ k, ((evUnit hw hc y (U k) ^ β k : Oˣ) : O) =
        evF (Ideal.span {ϖ}) (((U k ^ β k : decayZeroUnits ϖ w c hc) : (MvPowerSeries ι O)ˣ) : MvPowerSeries ι O) y := by
      intro k; rw [← map_zpow, evUVal hw hc y]
    simp only [hb]
    ring
end

end PhiModuleTheory.UnitPowerMonomialSeries

end
end
section

noncomputable section
namespace PhiModuleTheory.DecompositionUniqueness₂
open ChangeOfWeight Classicality PhiModuleTheory.RootHeightWeights

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {L : Classicality.LocalDataAtPrime p O E} {N : ℕ}

theorem decOne (y : L.Var N → O) : LocalDataAtPrime.Dec (1 : L.G N) y y (fun _ _ => 1) := by
  intro e
  refine ⟨1, 0, fun i j h => Matrix.one_apply_ne h.ne, fun i => by simp, ?_⟩
  rw [Pi.one_apply, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]

theorem decMul {δ δ' : L.G N} {y y₁ y₂ : L.Var N → O} {u₁ u₂ : L.Emb → Fin N → Oˣ}
    (h₁ : LocalDataAtPrime.Dec δ' y y₁ u₁) (h₂ : LocalDataAtPrime.Dec δ y₁ y₂ u₂) :
    LocalDataAtPrime.Dec (δ * δ') y y₂ (fun e i => u₂ e i * u₁ e i) := by
  intro e
  obtain ⟨b₁, k₁, hl₁, hd₁, he₁⟩ := h₁ e
  obtain ⟨b₂, k₂, hl₂, hd₂, he₂⟩ := h₂ e
  refine ⟨b₂ * b₁, k₂ + k₁, fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases lt_or_ge i m with h | h
    · rw [hl₂ i m h, zero_mul]
    · rw [hl₁ m j (lt_of_le_of_lt h hij), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i (fun m _ hm => ?_) (by simp), hd₁, hd₂, Units.val_mul, map_mul,
      Pi.add_apply, zpow_add₀ (tauNe L e)]
    · ring
    · rcases lt_or_gt_of_ne hm with h | h
      · rw [hl₁ m i h, mul_zero]
      · rw [hl₂ i m h, zero_mul]
  · rw [Pi.mul_apply, Units.val_mul, mapMulH, Matrix.mul_assoc, he₁, ← Matrix.mul_assoc, he₂, Matrix.mul_assoc]

theorem unitEq (hinj : Function.Injective (algebraMap O E)) {t : E} (ht : t ≠ 0) {π : O} (hπ : algebraMap O E π = t)
    (hπu : ¬ IsUnit π) {ka kb : ℤ} {a b : Oˣ} (h : t ^ ka * algebraMap O E a = t ^ kb * algebraMap O E b) : a = b := by
  wlog hk : ka ≤ kb generalizing ka kb a b
  · exact (this h.symm (le_of_not_ge hk)).symm
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  have h1 : t ^ kb = t ^ ka * t ^ n := by
    rw [← zpow_natCast, ← zpow_add₀ ht, ← hn]; ring_nf
  rw [h1, mul_assoc] at h
  have h2 := mul_left_cancel₀ (zpow_ne_zero ka ht) h
  rw [← hπ, ← map_pow, ← map_mul] at h2
  have h3 := hinj h2
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simpa [Units.ext_iff] using h3
  · exfalso
    have : IsUnit (π ^ n * (b : O)) := h3 ▸ a.isUnit
    exact hπu ((isUnit_pow_iff h0.ne').1 (isUnit_of_mul_isUnit_left this))

theorem uniIs (y : PositiveRoot N → O) : ChangeOfWeight.IwahoriLUDecomposition.IsUni ((upperUnipotentMatrix y).map (algebraMap O E)) := by
  refine ⟨fun i j hij => ?_, fun i => by simp [upperUnipotentMatrix]⟩
  have hij' : j < i := hij
  simp only [upperUnipotentMatrix, Matrix.map_apply, Matrix.of_apply]
  rw [dif_neg (not_lt.2 hij'.le), if_neg hij'.ne', map_zero]

theorem decUniq (hinj : Function.Injective (algebraMap O E)) {δ : L.G N} {y ya yb : L.Var N → O}
    {ua ub : L.Emb → Fin N → Oˣ} (ha : LocalDataAtPrime.Dec δ y ya ua) (hb : LocalDataAtPrime.Dec δ y yb ub) : ya = yb ∧ ua = ub := by
  have key : ∀ e, (∀ α, ya (e, α) = yb (e, α)) ∧ ∀ i, ua e i = ub e i := by
    intro e
    obtain ⟨ba, ka, hla, hda, hea⟩ := ha e
    obtain ⟨bb, kb, hlb, hdb, heb⟩ := hb e
    have hgood : ChangeOfWeight.GoodLowerTriangular.IsRegularLowerTriangular ba := ⟨fun i j h => hla i j h, fun i => by
      rw [hda i]
      exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (zpow_ne_zero _ (tauNe L e))
        ((ua e i).isUnit.map (algebraMap O E)).ne_zero)⟩
    obtain ⟨h1, h2⟩ := ChangeOfWeight.GoodLowerTriangular.upper_lower_factorization_unique (uniIs _) (uniIs _) hgood (fun i j h => hlb i j h) (hea.symm.trans heb)
    refine ⟨fun α => hinj ?_, fun i => ?_⟩
    · have := congrFun (congrFun h1 α.1.1) α.1.2
      simpa [upperUnipotentMatrix, Matrix.map_apply, α.2] using this
    · have := congrFun (congrFun h2 i) i
      rw [hda, hdb] at this
      exact unitEq hinj (tauNe L e) (tauOSpec L (L.mem _).1)
        (L.τϖ e _ (tauOSpec L (L.mem _).1)) this
  exact ⟨funext fun x => (key x.1).1 x.2, funext fun e => funext fun i => (key e).2 i⟩
end

end PhiModuleTheory.DecompositionUniqueness₂

end
end
section

noncomputable section
namespace PhiModuleTheory.MonomialCoefficientConstruction
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.BinomialWeightLine PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.RestrictedSeriesMatrixEvaluation PhiModuleTheory.RootHeightWeights PhiModuleTheory.GoodMatrixSubmonoid PhiModuleTheory.DecayUnitPowerCongruence PhiModuleTheory.UnitPowerMonomialSeries Classicality

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] (L : Classicality.LocalDataAtPrime p O E) {ϖ : O} [IsAdicComplete (Ideal.span {ϖ}) O]

omit [IsDomain O] [IsLocalRing O] [IsAdicComplete (Ideal.span {ϖ}) O] in
theorem degEq {N : ℕ} (j : L.MonomialExponent N) : weightedDegree (wtVar L) j = LocalDataAtPrime.deg j := by
  unfold weightedDegree LocalDataAtPrime.deg wtVar
  exact Finsupp.sum_congr fun x _ => by ring

omit [IsDomain O] [IsLocalRing O] [IsAdicComplete (Ideal.span {ϖ}) O] in
theorem wtCast {N : ℕ} (x : L.Var N) : ((wtVar L x : ℕ) : ℤ) = htInt x.2 := by
  unfold wtVar htInt
  have h : (x.2.1.1 : ℕ) < x.2.1.2 := x.2.2
  push_cast [h.le]; ring

theorem construct (hϖm : ϖ ∈ IsLocalRing.maximalIdeal O) (hinj : Function.Injective (algebraMap O E))
    (hmax : ∀ y : O, ¬ IsUnit y → ϖ ∣ y) (hϖ0 : ϖ ≠ 0) {e : ℕ} (he : 1 ≤ e) {u : O}
    (hpu : (p : O) = ϖ ^ e * u) (hu : IsUnit u) (hunit : ∀ m : ℕ, ¬ p ∣ m → IsUnit (m : O)) (hC : AdicCompl ϖ)
    [Finite (IsLocalRing.ResidueField O)] (N : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ β η : L.Emb → Fin N → ℤ, (∀ e i, (M₀ : ℤ) ∣ η e i) →
      ∃ G : L.IwahoriDominantMonoid N → L.MonomialExponent N → MvPowerSeries (L.Var N) (PowerSeries O),
        (∀ δ j, Decay (PowerSeries.C ϖ) (wtVar L) (2 * (N + 1)) (LocalDataAtPrime.deg j) (G δ j)) ∧
        ∀ (δ : L.IwahoriDominantMonoid N) (y : L.Var N → O), ∃ (y' : L.Var N → O) (u' : L.Emb → Fin N → Oˣ),
          LocalDataAtPrime.Dec (δ : L.G N) y y' u' ∧ ∀ (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r →
            ∀ j, evF (Ideal.span {ϖ}) (MvPowerSeries.map ev (G δ j)) y =
              ((∏ e, ∏ i, u' e i ^ (β e i + p * r * η e i) : Oˣ) : O) * j.prod fun x k => y' x ^ k := by
  classical
  set c := N + 1 with hcdef
  have hc : 0 < c := by omega
  have hNc : N ≤ c := by omega
  have hw : ∀ x : L.Var N, 0 < wtVar L x := wtVarPos L
  have hpϖ : ϖ ∣ (p : O) := by rw [hpu]; exact dvd_mul_of_dvd_left (dvd_pow_self ϖ (by omega)) _
  obtain ⟨M₀, hM₀, hpow⟩ := powOne (ι := L.Var N) (w := wtVar L) hw hc (Fact.out : p.Prime) hpϖ hmax (4 * e + 1)
  refine ⟨M₀, hM₀, fun β η hη => ?_⟩
  choose η' hη' using hη
  have hY : ∀ (e' : L.Emb) (α : PositiveRoot N),
      Decay ϖ (wtVar L) c (htInt α) (MvPowerSeries.X ((e', α) : L.Var N) : MvPowerSeries (L.Var N) O) := by
    intro e' α
    have := decay_X (ϖ := ϖ) (w := wtVar L) (c := c) ((e', α) : L.Var N)
    rwa [wtCast] at this
  have hgood : ∀ (δ : L.IwahoriDominantMonoid N) (e' : L.Emb), ∃ (Z : PositiveRoot N → MvPowerSeries (L.Var N) O) (k : Fin N → ℤ)
      (Bd : Fin N → MvPowerSeries (L.Var N) O),
      (∀ α, Decay ϖ (wtVar L) c (htInt α) (Z α)) ∧
      (∀ i, Decay ϖ (wtVar L) c 0 (Bd i) ∧ IsUnit (MvPowerSeries.constantCoeff (Bd i))) ∧
      ∀ y : L.Var N → O, ∃ b : Matrix (Fin N) (Fin N) E, (∀ i j, i < j → b i j = 0) ∧
        (∀ i, b i i = L.τ e' (L.ϖ (L.pl e') : L.K (L.pl e')) ^ k i *
          algebraMap O E (evF (Ideal.span {ϖ}) (Bd i) y)) ∧
        ((δ : L.G N) (L.pl e')).val.map (L.τ e') *
            (upperUnipotentMatrix fun α => evF (Ideal.span {ϖ}) (MvPowerSeries.X ((e', α) : L.Var N)) y).map (algebraMap O E) =
          (upperUnipotentMatrix fun α => evF (Ideal.span {ϖ}) (Z α) y).map (algebraMap O E) * b :=
    fun δ e' => good_of_mem_delta L ϖ c hc hNc hϖm hinj hmax e' δ.2 _ (hY e')
  choose Z k Bd hZ hBd hpt using hgood
  have hU : ∀ (δ : L.IwahoriDominantMonoid N) (q : L.Emb × Fin N), ∃ U : (MvPowerSeries (L.Var N) O)ˣ,
      U ∈ decayZeroUnits ϖ (wtVar L) c hc ∧ (U : MvPowerSeries (L.Var N) O) = Bd δ q.1 q.2 := by
    intro δ q
    obtain ⟨U, h1, h2⟩ := unitOf hc (hBd δ q.1 q.2).1 (hBd δ q.1 q.2).2
    exact ⟨U, h1, h2⟩
  choose U hUm hUv using hU
  have hser : ∀ δ : L.IwahoriDominantMonoid N, ∃ G : L.MonomialExponent N → MvPowerSeries (L.Var N) (PowerSeries O),
      (∀ j, Decay (PowerSeries.C ϖ) (wtVar L) (2 * c) (weightedDegree (wtVar L) j) (G j)) ∧
      ∀ (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ j (y : L.Var N → O),
        evF (Ideal.span {ϖ}) (MvPowerSeries.map ev (G j)) y =
          ((∏ q : L.Emb × Fin N, evUnit hw hc y ⟨U δ q, hUm δ q⟩ ^
              (β q.1 q.2 + ((M₀ * p * r : ℕ) : ℤ) * η' q.1 q.2) : Oˣ) : O) *
            j.prod fun x n => evF (Ideal.span {ϖ}) (Z δ x.1 x.2) y ^ n := by
    intro δ
    refine series hw hc (Fact.out : p.Prime) he hϖ0 hpu hu hunit hC (fun q => ⟨U δ q, hUm δ q⟩)
      (fun q => β q.1 q.2) (fun q => η' q.1 q.2) M₀ ?_ (fun x => Z δ x.1 x.2) fun x => ?_
    · have := hpow _ (∏ q, (⟨U δ q, hUm δ q⟩ : decayZeroUnits ϖ (wtVar L) c hc) ^ η' q.1 q.2).2
      simpa [show 4 * e + 1 + 1 = 4 * e + 2 by ring] using this
    · rw [wtCast]; exact hZ δ x.1 x.2
  choose G hGD hGev using hser
  refine ⟨G, fun δ j => ?_, fun δ y => ?_⟩
  · rw [← degEq]; exact hGD δ j
  refine ⟨fun x => evF (Ideal.span {ϖ}) (Z δ x.1 x.2) y, fun e' i => evUnit hw hc y ⟨U δ (e', i), hUm δ (e', i)⟩,
    fun e' => ?_, fun ev r hev j => ?_⟩
  · obtain ⟨b, hl, hd, heq⟩ := hpt δ e' y
    refine ⟨b, k δ e', hl, fun i => ?_, ?_⟩
    · rw [hd i, evUVal hw hc y, hUv δ (e', i)]
    · have hX : (fun α : PositiveRoot N => evF (Ideal.span {ϖ}) (MvPowerSeries.X ((e', α) : L.Var N)) y) =
          fun α => y (e', α) := funext fun α => restricted_eval_X _ _
      rw [hX] at heq
      exact heq
  · rw [hGev δ ev r hev j y, Fintype.prod_prod_type]
    congr 2
    refine Finset.prod_congr rfl fun e' _ => Finset.prod_congr rfl fun i _ => ?_
    congr 1
    rw [hη' e' i]; push_cast; ring
end

end PhiModuleTheory.MonomialCoefficientConstruction

end
end
section

noncomputable section
namespace PhiModuleTheory.CoefficientFamilyBound
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries Classicality PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.RootHeightWeights PhiModuleTheory.PowerSeriesDivisionCancellation PhiModuleTheory.MonomialCoefficientConstruction PhiModuleTheory.DecompositionUniqueness₂

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {L : Classicality.LocalDataAtPrime p O E} {N : ℕ}

def IsBoundedCoefficientFamily (ϖ : O) (C : ℕ) (a : L.IwahoriDominantMonoid N → L.MonomialExponent N → L.MonomialExponent N → PowerSeries O) : Prop :=
  ∀ δ j l (r : ℕ), LocalDataAtPrime.deg j + C * r ≤ LocalDataAtPrime.deg l + (C - 1) → PowerSeries.C ϖ ^ r ∣ a δ j l

def HasPointValues (ϖ : O) (C : ℕ) (β η : L.Emb → Fin N → ℤ) (a : L.IwahoriDominantMonoid N → L.MonomialExponent N → L.MonomialExponent N → PowerSeries O) : Prop :=
  ∀ (δ : L.IwahoriDominantMonoid N) (y : L.Var N → O), ∃ y' u, LocalDataAtPrime.Dec (δ : L.G N) y y' u ∧
    ∀ (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r →
      ∀ (j : L.MonomialExponent N) (R : ℕ) (S : Finset (L.MonomialExponent N)), (∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * R → l ∈ S) →
        ϖ ^ R ∣ ∑ l ∈ S, ev (a δ j l) * (l.prod fun x k => y x ^ k) -
          ((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O) * j.prod fun x k => y' x ^ k

def CoefficientFamilyIdentityTheorem (ϖ : O) (L : Classicality.LocalDataAtPrime p O E) (N : ℕ) : Prop :=
  ∀ c : L.MonomialExponent N → PowerSeries O, (∀ R : ℕ, {l | ¬ PowerSeries.C ϖ ^ R ∣ c l}.Finite) →
    (∀ (y : L.Var N → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ R : ℕ,
      ∃ S₀ : Finset (L.MonomialExponent N), ∀ S ⊇ S₀, ϖ ^ R ∣ ∑ l ∈ S, ev (c l) * l.prod fun x k => y x ^ k) → ∀ l, c l = 0

theorem finite_monomials_deg_le (d : ℕ) : {l : L.MonomialExponent N | LocalDataAtPrime.deg l ≤ d}.Finite := by
  have := finDeg (wtVarPos L (N := N)) d
  simpa [degEq] using this

theorem evDvd (ev : PowerSeries O →ₐ[O] O) {ϖ : O} {R : ℕ} {f : PowerSeries O} (h : PowerSeries.C ϖ ^ R ∣ f) :
    ϖ ^ R ∣ ev f := by
  have := map_dvd ev h
  rwa [map_pow, PhiModuleTheory.PowerSeriesDivisionCancellation.evConst] at this

theorem coefDvd {ϖ : O} {R : ℕ} {f : PowerSeries O} (h : PowerSeries.C ϖ ^ R ∣ f) (n : ℕ) :
    ϖ ^ R ∣ PowerSeries.coeff n f := by
  obtain ⟨g, hg⟩ := h
  rw [hg, ← map_pow, PowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _

theorem oneF (hinj : Function.Injective (algebraMap O E)) {ϖ : O} {C : ℕ} {β η : L.Emb → Fin N → ℤ}
    {a : L.IwahoriDominantMonoid N → L.MonomialExponent N → L.MonomialExponent N → PowerSeries O} (hB : IsBoundedCoefficientFamily ϖ C a) (hP : HasPointValues ϖ C β η a) (hId : CoefficientFamilyIdentityTheorem ϖ L N)
    (j : L.MonomialExponent N) : a 1 j j = 1 ∧ ∀ l, j ≠ l → a 1 j l = 0 := by
  classical
  set c : L.MonomialExponent N → PowerSeries O := fun l => a 1 j l - if j = l then 1 else 0 with hcdef
  have hfin : ∀ R : ℕ, {l | ¬ PowerSeries.C ϖ ^ R ∣ c l}.Finite := by
    intro R
    refine (finite_monomials_deg_le (LocalDataAtPrime.deg j + C * R)).subset fun l hl => ?_
    simp only [Set.mem_ofPred_eq] at hl ⊢
    by_contra hlt
    apply hl
    have hjl : j ≠ l := by rintro rfl; exact hlt le_self_add
    simp only [hcdef]
    rw [if_neg hjl, sub_zero]
    exact hB 1 j l R (by omega)
  have hpts : ∀ (y : L.Var N → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ R : ℕ,
      ∃ S₀ : Finset (L.MonomialExponent N), ∀ S ⊇ S₀, ϖ ^ R ∣ ∑ l ∈ S, ev (c l) * l.prod fun x k => y x ^ k := by
    intro y ev r hev R
    obtain ⟨y', u, hD, hQ⟩ := hP 1 y
    have hD' : LocalDataAtPrime.Dec (1 : L.G N) y y' u := by simpa using hD
    obtain ⟨rfl, rfl⟩ := decUniq hinj hD' (decOne y)
    refine ⟨(finite_monomials_deg_le (LocalDataAtPrime.deg j + C * R)).toFinset ∪ {j}, fun S hS => ?_⟩
    have hQ' := hQ ev r hev j R S fun l hl => hS (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hl))
    have hj : j ∈ S := hS (Finset.mem_union_right _ (Finset.mem_singleton_self j))
    have e1 : ∑ l ∈ S, ev (c l) * (l.prod fun x k => y' x ^ k) =
        ∑ l ∈ S, ev (a 1 j l) * (l.prod fun x k => y' x ^ k) - j.prod fun x k => y' x ^ k := by
      simp only [hcdef, map_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single j (fun l _ hl => by rw [if_neg (Ne.symm hl), map_zero, zero_mul])
        (fun h => absurd hj h), if_pos rfl, map_one, one_mul]
    rw [e1]
    simpa using hQ'
  have h := hId c hfin hpts
  refine ⟨?_, fun l hl => ?_⟩
  · have := h j
    simp only [hcdef, if_pos rfl] at this
    exact sub_eq_zero.1 this
  · have := h l
    simp only [hcdef, if_neg hl, sub_zero] at this
    exact this
end

end PhiModuleTheory.CoefficientFamilyBound

end
end
section

noncomputable section
namespace PhiModuleTheory.CoefficientFamilyMultiplicativity
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries Classicality PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.RootHeightWeights PhiModuleTheory.PowerSeriesDivisionCancellation PhiModuleTheory.MonomialCoefficientConstruction PhiModuleTheory.DecompositionUniqueness₂ PhiModuleTheory.CoefficientFamilyBound

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {L : Classicality.LocalDataAtPrime p O E} {N : ℕ} {ϖ : O} [IsAdicComplete (Ideal.span {ϖ}) O]

omit [IsAdicComplete (Ideal.span {ϖ}) O] in
theorem qZero {R : ℕ} {x : O} (h : Ideal.Quotient.mk (Ideal.span {ϖ ^ R}) x = 0) : ϖ ^ R ∣ x :=
  Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)

omit [IsAdicComplete (Ideal.span {ϖ}) O] in
theorem qEqual {R : ℕ} {x y : O} (h : ϖ ^ R ∣ x - y) :
    Ideal.Quotient.mk (Ideal.span {ϖ ^ R}) x = Ideal.Quotient.mk (Ideal.span {ϖ ^ R}) y :=
  Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)

theorem coeffFamily_mul_congr_sum (hinj : Function.Injective (algebraMap O E)) {C : ℕ} (hC : 0 < C) {β η : L.Emb → Fin N → ℤ}
    {a : L.IwahoriDominantMonoid N → L.MonomialExponent N → L.MonomialExponent N → PowerSeries O} (hB : IsBoundedCoefficientFamily ϖ C a) (hP : HasPointValues ϖ C β η a) (hId : CoefficientFamilyIdentityTheorem ϖ L N)
    (δ δ' : L.IwahoriDominantMonoid N) (j l' : L.MonomialExponent N) (r : ℕ) (S : Finset (L.MonomialExponent N))
    (hS : ∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * r → l ∈ S) :
    PowerSeries.C ϖ ^ r ∣ a (δ * δ') j l' - ∑ l ∈ S, a δ j l * a δ' l l' := by
  classical
  have hE1 : ∀ l l' (R : ℕ), LocalDataAtPrime.deg j + C * R ≤ LocalDataAtPrime.deg l + (C - 1) →
      PowerSeries.C ϖ ^ R ∣ a δ j l * a δ' l l' := fun l l' R h => dvd_mul_of_dvd_left (hB δ j l R h) _
  have hE2 : ∀ l l' (R : ℕ), LocalDataAtPrime.deg j + C * R ≤ LocalDataAtPrime.deg l' + (C - 1) →
      PowerSeries.C ϖ ^ R ∣ a δ j l * a δ' l l' := by
    intro l l' R h
    refine pairDvd (A := PowerSeries O) (ϖ := PowerSeries.C ϖ) (c := C) hC (o₁ := LocalDataAtPrime.deg j) (o₂ := LocalDataAtPrime.deg l)
      (D₁ := LocalDataAtPrime.deg l) (D₂ := LocalDataAtPrime.deg l') (fun r hr => hB δ j l r (by omega)) (fun r hr => hB δ' l l' r (by omega))
      R (by push_cast; omega)
  have hnull : ∀ l' n, IsNull (Ideal.span {ϖ}) (fun l => PowerSeries.coeff n (a δ j l * a δ' l l')) := by
    intro l' n k
    refine (finite_monomials_deg_le (LocalDataAtPrime.deg j + C * k)).subset fun l hl => ?_
    simp only [Set.mem_ofPred_eq] at hl ⊢
    by_contra hlt
    apply hl
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.2 (coefDvd (hE1 l l' k (by omega)) n)
  obtain ⟨T, hT⟩ : ∃ T : L.MonomialExponent N → PowerSeries O, T = fun l' => PowerSeries.mk fun n =>
      adicSum₂ (Ideal.span {ϖ}) (fun l => PowerSeries.coeff n (a δ j l * a δ' l l')) := ⟨_, rfl⟩
  have hT1 : ∀ l' (R : ℕ) (S : Finset (L.MonomialExponent N)), (∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * R → l ∈ S) →
      PowerSeries.C ϖ ^ R ∣ T l' - ∑ l ∈ S, a δ j l * a δ' l l' := by
    intro l' R S hS
    rw [← map_pow]
    refine psDvd fun n => ?_
    have h := (isLimSum_nsum (hnull l' n)).sub_mem (k := R) (S := S) fun l hl => by
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.2 (coefDvd (hE1 l l' R (by
        have := mt (hS l) hl; omega)) n)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    rw [map_sub, map_sum, hT, PowerSeries.coeff_mk]
    rw [← dvd_neg, neg_sub]
    exact h
  have hT2 : ∀ l' (R : ℕ), LocalDataAtPrime.deg j + C * R ≤ LocalDataAtPrime.deg l' + (C - 1) → PowerSeries.C ϖ ^ R ∣ T l' := by
    intro l' R h
    rw [← map_pow]
    refine psDvd fun n => ?_
    rw [hT, PowerSeries.coeff_mk]
    have := nsum_mem_pow (hnull l' n) (k := R) fun l => by
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.2 (coefDvd (hE2 l l' R h) n)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
    exact this
  have hfin : ∀ R : ℕ, {l' | ¬ PowerSeries.C ϖ ^ R ∣ a (δ * δ') j l' - T l'}.Finite := by
    intro R
    refine (finite_monomials_deg_le (LocalDataAtPrime.deg j + C * R)).subset fun l' hl => ?_
    simp only [Set.mem_ofPred_eq] at hl ⊢
    by_contra hlt
    exact hl (dvd_sub (hB _ j l' R (by omega)) (hT2 l' R (by omega)))
  have hpts : ∀ (y : L.Var N → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ R : ℕ,
      ∃ S₀ : Finset (L.MonomialExponent N), ∀ S ⊇ S₀,
        ϖ ^ R ∣ ∑ l ∈ S, ev (a (δ * δ') j l - T l) * l.prod fun x k => y x ^ k := by
    intro y ev r hev R
    obtain ⟨y₁, u₁, hD₁, hQ₁⟩ := hP δ' y
    obtain ⟨y₂, u₂, hD₂, hQ₂⟩ := hP δ y₁
    obtain ⟨y₃, u₃, hD₃, hQ₃⟩ := hP (δ * δ') y
    have hD₃' : LocalDataAtPrime.Dec ((δ : L.G N) * (δ' : L.G N)) y y₃ u₃ := by simpa using hD₃
    obtain ⟨rfl, rfl⟩ := decUniq hinj hD₃' (decMul hD₁ hD₂)
    set D := LocalDataAtPrime.deg j + C * R with hDdef
    set Sf := (finite_monomials_deg_le (L := L) D).toFinset with hSf
    refine ⟨(finite_monomials_deg_le (L := L) (D + C * R)).toFinset, fun S' hS' => ?_⟩
    have mS' : ∀ l', LocalDataAtPrime.deg l' ≤ D + C * R → l' ∈ S' := fun l' h => hS' ((Set.Finite.mem_toFinset _).2 h)
    have mSf : ∀ l, LocalDataAtPrime.deg l ≤ D → l ∈ Sf := fun l h => (Set.Finite.mem_toFinset _).2 h
    set φ := Ideal.Quotient.mk (Ideal.span {ϖ ^ R}) with hφ
    set U₁ : O := ((∏ e, ∏ i, u₁ e i ^ (β e i + p * r * η e i) : Oˣ) : O)
    set U₂ : O := ((∏ e, ∏ i, u₂ e i ^ (β e i + p * r * η e i) : Oˣ) : O)
    have F3 := qEqual (hQ₃ ev r hev j R S' fun l h => mS' l (by omega))
    have F2 := qEqual (hQ₂ ev r hev j R Sf fun l h => mSf l h)
    have F1 : ∀ l ∈ Sf, φ (∑ l' ∈ S', ev (a δ' l l') * l'.prod fun x k => y x ^ k) =
        φ (U₁ * l.prod fun x k => y₁ x ^ k) := by
      intro l hl
      have hl' : LocalDataAtPrime.deg l ≤ D := (Set.Finite.mem_toFinset (finite_monomials_deg_le (L := L) D)).1 hl
      exact qEqual (hQ₁ ev r hev l R S' fun l' h => mS' l' (by omega))
    have FT : ∀ l', φ (ev (T l')) = φ (∑ l ∈ Sf, ev (a δ j l) * ev (a δ' l l')) := by
      intro l'
      have := evDvd ev (hT1 l' R Sf fun l h => mSf l h)
      rw [map_sub, map_sum] at this
      simp only [map_mul] at this
      exact qEqual this
    have hU : ((∏ e, ∏ i, (u₂ e i * u₁ e i) ^ (β e i + p * r * η e i) : Oˣ) : O) = U₂ * U₁ := by
      simp only [U₁, U₂, ← Units.val_mul, ← Finset.prod_mul_distrib, mul_zpow]
    refine qZero ?_
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, map_sum, map_mul] at F3 ⊢
    rw [sub_eq_zero]
    have lhs : ∑ x ∈ S', φ (ev (a (δ * δ') j x)) * φ (x.prod fun x k => y x ^ k) =
        φ (U₂ * U₁) * φ (j.prod fun x k => y₃ x ^ k) := by
      rw [F3, hU, map_mul]
    have rhs : ∑ x ∈ S', φ (ev (T x)) * φ (x.prod fun x k => y x ^ k) =
        φ (U₂ * U₁) * φ (j.prod fun x k => y₃ x ^ k) := by
      simp only [FT, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e1 : ∀ l ∈ Sf, ∑ l' ∈ S', φ (ev (a δ j l)) * φ (ev (a δ' l l')) * φ (l'.prod fun x k => y x ^ k) =
          φ (ev (a δ j l)) * φ (U₁ * l.prod fun x k => y₁ x ^ k) := by
        intro l hl
        rw [← F1 l hl, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l' _ => by rw [map_mul]; ring
      rw [Finset.sum_congr rfl e1]
      have e2 := F2
      simp only [map_sum, map_mul] at e2
      have e3 : ∑ l ∈ Sf, φ (ev (a δ j l)) * φ (U₁ * l.prod fun x k => y₁ x ^ k) =
          φ U₁ * ∑ l ∈ Sf, φ (ev (a δ j l)) * φ (l.prod fun x k => y₁ x ^ k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
      rw [e3, show (∑ l ∈ Sf, φ (ev (a δ j l)) * φ (l.prod fun x k => y₁ x ^ k)) =
        φ U₂ * φ (j.prod fun x k => y₃ x ^ k) from e2]
      ring
    rw [lhs, rhs]
  have hc := hId (fun l' => a (δ * δ') j l' - T l') hfin hpts l'
  rw [sub_eq_zero.1 hc]
  exact hT1 l' r S hS
end

end PhiModuleTheory.CoefficientFamilyMultiplicativity

end
end
section

noncomputable section
namespace PhiModuleTheory.MonomialModuleExistence
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.BinomialWeightLine Classicality PhiModuleTheory.PowerSeriesDecay PhiModuleTheory.RestrictedSeriesMatrixEvaluation PhiModuleTheory.RootHeightWeights PhiModuleTheory.PowerSeriesDivisionCancellation PhiModuleTheory.MonomialCoefficientConstruction PhiModuleTheory.CoefficientFamilyBound
  PhiModuleTheory.CoefficientFamilyMultiplicativity

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E]
  [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O}

theorem maxEq (hO : CoefficientRingConditions p O E ϖ) : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} := hO.irr.maximalIdeal_eq

theorem adicSpan (hO : CoefficientRingConditions p O E ϖ) : IsAdicComplete (Ideal.span {ϖ}) O := by
  have := hO.cpl; rwa [maxEq hO] at this

theorem dvdNonunit (hO : CoefficientRingConditions p O E ϖ) (y : O) (hy : ¬ IsUnit y) : ϖ ∣ y := by
  have h : y ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal y).2 hy
  rw [maxEq hO] at h
  exact Ideal.mem_span_singleton.1 h

theorem memMax (hO : CoefficientRingConditions p O E ϖ) : ϖ ∈ IsLocalRing.maximalIdeal O := by
  rw [maxEq hO]; exact Ideal.mem_span_singleton_self ϖ

theorem injAlg (hO : CoefficientRingConditions p O E ϖ) : Function.Injective (algebraMap O E) := by
  haveI := hO.frac; exact IsFractionRing.injective O E

theorem pNonzero (hO : CoefficientRingConditions p O E ϖ) : (p : O) ≠ 0 := by
  intro h
  have h1 : algebraMap O E (p : O) = 0 := by rw [h, map_zero]
  rw [map_natCast] at h1
  have h2 : algebraMap ℚ_[p] E (p : ℚ_[p]) = algebraMap ℚ_[p] E 0 := by rw [map_natCast, map_zero]; exact h1
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) ((algebraMap ℚ_[p] E).injective h2)

theorem pFac (hO : CoefficientRingConditions p O E ϖ) : ∃ e : ℕ, 1 ≤ e ∧ ∃ u : O, IsUnit u ∧ (p : O) = ϖ ^ e * u := by
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (pNonzero hO) hO.irr
  refine ⟨n, ?_, u, u.isUnit, by rw [hu, mul_comm]⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exfalso
    have hpm := hO.pm
    rw [hu, h0, pow_zero, mul_one] at hpm
    exact (IsLocalRing.mem_maximalIdeal _).1 hpm u.isUnit
  · exact h0

theorem natUnit (hO : CoefficientRingConditions p O E ϖ) (m : ℕ) (hm : ¬ p ∣ m) : IsUnit (m : O) := by
  by_contra h
  have h1 : (m : O) ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 h
  have hcop : IsCoprime ((p : ℤ) : O) ((m : ℤ) : O) :=
    (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)).map (Int.castRingHom O)
  obtain ⟨x, y, hxy⟩ := hcop
  push_cast at hxy
  have : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [← hxy]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hO.pm) (Ideal.mul_mem_left _ _ h1)
  exact (IsLocalRing.mem_maximalIdeal _).1 this isUnit_one

theorem modExOf (hId : T.PtsId) : T.ModEx := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N
  haveI := adicSpan hO
  haveI : Finite (IsLocalRing.ResidueField O) := hO.fin
  obtain ⟨e, he, u, hu, hpu⟩ := pFac hO
  have hinj := injAlg hO
  obtain ⟨M₀, hM₀, hcon⟩ := construct L (memMax hO) hinj (dvdNonunit hO) hO.irr.ne_zero he hpu hu (natUnit hO)
    (adicCompl_of_isAdicComplete ϖ) N
  refine ⟨2 * (N + 1), M₀, hM₀, fun C hC β η hη => ?_⟩
  obtain ⟨G, hGD, hGpt⟩ := hcon β η hη
  set a : L.IwahoriDominantMonoid N → L.MonomialExponent N → L.MonomialExponent N → PowerSeries O := fun δ j l => MvPowerSeries.coeff l (G δ j) with hadef
  have hC1 : 0 < C := by omega
  have hbnd : IsBoundedCoefficientFamily ϖ C a := by
    intro δ j l r h
    refine ((hGD δ j).rate hC) l r ?_
    rw [degEq]
    have : (1 : ℤ) ≤ C := by exact_mod_cast hC1
    have h' : ((LocalDataAtPrime.deg j + C * r : ℕ) : ℤ) ≤ ((LocalDataAtPrime.deg l + (C - 1) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hC1] at h'
    linarith
  have hpts : HasPointValues ϖ C β η a := by
    intro δ y
    obtain ⟨y', u', hD, hev⟩ := hGpt δ y
    refine ⟨y', u', hD, fun ev r hr j R S hS => ?_⟩
    have hH : Decay ϖ (wtVar L) (2 * (N + 1)) (LocalDataAtPrime.deg j)
        (MvPowerSeries.map (ev : PowerSeries O →+* O) (G δ j)) := by
      have := Decay.map (A' := O) (ev : PowerSeries O →+* O) (hGD δ j)
      rwa [show (ev : PowerSeries O →+* O) (PowerSeries.C ϖ) = ϖ from evConst ev ϖ] at this
    have htr := truncDvd (hH.isRes (wtVarPos L)) y R S fun l hl => by
      refine hH l R ?_
      have hlt : ¬ LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * R := fun h => hl (hS l h)
      have h2 : 2 * (N + 1) * R ≤ C * R := Nat.mul_le_mul_right R hC
      rw [degEq]
      have h3 : LocalDataAtPrime.deg j + 2 * (N + 1) * R < LocalDataAtPrime.deg l := by omega
      have h4 : ((LocalDataAtPrime.deg j + 2 * (N + 1) * R : ℕ) : ℤ) < (LocalDataAtPrime.deg l : ℤ) := by exact_mod_cast h3
      push_cast at h4 ⊢
      linarith
    rw [hev ev r hr j] at htr
    simpa [hadef, MvPowerSeries.coeff_map] using htr
  have hIdF : CoefficientFamilyIdentityTheorem ϖ L N := fun c h1 h2 => hId p O E ϖ L hO (L.Var N) c h1 h2
  refine ⟨⟨a, hC1, fun d => finite_monomials_deg_le d, hbnd, fun j l => ?_, fun δ δ' j l' r S hS =>
    coeffFamily_mul_congr_sum hinj hC1 hbnd hpts hIdF δ δ' j l' r S hS⟩, hpts⟩
  split_ifs with h
  · subst h; exact (oneF hinj hbnd hpts hIdF j).1
  · exact (oneF hinj hbnd hpts hIdF j).2 l h
end

end PhiModuleTheory.MonomialModuleExistence

end
end
section

namespace PhiModuleTheory.MonomialModuleReduction

theorem decUniqHolds : PhiModuleTheory.MonomialModuleExistenceStatements.DecUniq :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinj ha hb => PhiModuleTheory.DecompositionUniqueness₂.decUniq hinj ha hb

theorem redHolds : PhiModuleTheory.MonomialModuleExistenceStatements.Red := PhiModuleTheory.MonomialModuleExistence.modExOf

end PhiModuleTheory.MonomialModuleReduction

namespace Classicality

theorem modEx_holds : T.ModEx := PhiModuleTheory.MonomialModuleReduction.redHolds ptsId_holds

end Classicality
end
