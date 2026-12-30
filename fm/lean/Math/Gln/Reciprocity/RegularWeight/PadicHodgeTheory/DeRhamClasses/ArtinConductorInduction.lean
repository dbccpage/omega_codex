import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenFinitenessStatements
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.OpenSubgroupCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.RamificationQuotients
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.NumberFieldRamificationGroups
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh induceCharacter chQ nrm deligneEpsilon psi sd nPsi cond ptV ptP subgroupExtendByZero₃ ch)
noncomputable section
open TotallyRealModularity TotallyRealModularity.EllipticConductor
namespace PhiModuleTheory.ArtinConductorTheory
namespace InertiaRamificationLemmas

lemma gal_anti' {a b : Fld} (h : a ≤ b) : Gal b ≤ Gal a := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg z (h hz)

lemma conj_mem_inertia_of_mem_decomposition₃ {P : Ideal Zb} {g y : G} (hg : g ∈ Dec P) (hy : y ∈ Ine P) : g * y * g⁻¹ ∈ Ine P := by
  intro a
  have h1 := hy (g⁻¹ • a)
  have hg' : g • P = P := hg
  have : g • (y • (g⁻¹ • a) - g⁻¹ • a) ∈ g • P := Ideal.smul_mem_pointwise_smul_iff.2 h1
  rw [hg', smul_sub, smul_smul, smul_smul, smul_inv_smul] at this
  simpa [mul_smul] using this

lemma inRam_mul {N : Fld} {P : Ideal Zb} {i : ℕ} {g h : G} (hh : h ∈ Gal N) :
    InRam N P i (g * h) ↔ InRam N P i g := by
  have e : ∀ z : 𝓞 N, (g * h) ((z : N) : Qb) = g ((z : N) : Qb) := fun z => by
    rw [AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (z : N).2]
  simp only [InRam, e]

lemma iOf_mul {N : Fld} {P : Ideal Zb} {g h : G} (hh : h ∈ Gal N) : iOf N P (g * h) = iOf N P g := by
  simp only [iOf, inRam_mul hh]

lemma iOf_conj (R : RamificationGroupProperties) {x : Pt} {N : Fld} (hN : Lev x N) {c g : G} (hc : c ∈ x.D) (hg : g ∈ LocalInertiaGroup x.k x.P) :
    iOf N x.P (c⁻¹ * g * c) = iOf N x.P g := by
  have key : ∀ i, InRam N x.P i (c⁻¹ * g * c) ↔ InRam N x.P i g := fun i => by
    obtain ⟨H, h1, -, h3⟩ := R.grp x N i hN
    have hI : c⁻¹ * g * c ∈ LocalInertiaGroup x.k x.P := by
      refine ⟨?_, ?_⟩
      · simpa using conj_mem_inertia_of_mem_decomposition₃ (Subgroup.inv_mem _ hc.1) hg.1
      · exact (Gal x.k).mul_mem ((Gal x.k).mul_mem ((Gal x.k).inv_mem hc.2) hg.2) hc.2
    constructor
    · intro h
      have := h3 c hc _ ((h1 _).2 ⟨hI, h⟩)
      have e : c * (c⁻¹ * g * c) * c⁻¹ = g := by group
      rw [e] at this
      exact ((h1 _).1 this).2
    · intro h
      have := h3 c⁻¹ (x.D.inv_mem hc) _ ((h1 _).2 ⟨hg, h⟩)
      rw [inv_inv] at this
      exact ((h1 _).1 this).2
  simp only [iOf, key]

lemma weilInductionSetting_of_character {x y : Pt} {N : Fld} {n : ℕ} {θ : G → ℂ} (hle : x.IsLocalExtension y) (hy : y.k ≤ N) (hN : Lev x N)
    (hθ : IsCh y.k y.P n θ) (hf : Fac y N θ) :
    WeilInductionSetting (LocalInertiaGroup x.k x.P) (LocalInertiaGroup y.k y.P) (Gal N) x.W y.W θ where
  SubgroupLeInertia := fun g hg => ⟨by rw [hle.2]; exact hg.1, gal_anti' hle.1 hg.2⟩
  InertiaInfLe := fun g hg => ⟨by rw [← hle.2]; exact hg.1.1, gal_anti' hy hg.2⟩
  IW := (WeilDeligneTheory.weil.le x).1
  c1 := fun c hc g hg => by
    have h := (WeilDeligneTheory.weil.le x).2 hc
    exact ⟨conj_mem_inertia_of_mem_decomposition₃ h.1 hg.1, (Gal x.k).mul_mem ((Gal x.k).mul_mem h.2 hg.2) ((Gal x.k).inv_mem h.2)⟩
  c2 := fun c hc g hg => hN.2.2 c ((WeilDeligneTheory.weil.le x).2 hc).2 g hg.2
  MemOfMemInertia := fun g hg hV => ⟨by rw [← hle.2]; exact hg.1, ((WeilDeligneTheory.weil.le y).2 hV).2⟩
  off := fun g hg => by
    obtain ⟨ρ, -, rfl⟩ := hθ
    simp [ch, subgroupExtendByZero₃, hg]
  fac := hf

end InertiaRamificationLemmas
open InertiaRamificationLemmas

theorem artin_conductor_induction : AIndOf := fun R hb x y N n θ f hle hy hN hq hθ hf => by
  have S := weilInductionSetting_of_character hle hy hN hθ hf
  refine ⟨fun g hg h hh => S.facInd g hg h hh, ?_⟩
  obtain ⟨-, f', hf0, hq', -, hfi, hrel⟩ := WeilDeligneTheory.weil.sub x y hle
  have hff : f' = f := Nat.pow_right_injective (WeilDeligneTheory.weil.phi x).2.2.1 (hq'.symm.trans hq)
  subst hff
  have hfd := hN.1
  have hfi' := WeilDeligneTheory.gal_fi hfd
  have _fx : Finite (InertiaQuotientGroup x N) := Subgroup.finite_quotient_of_finiteIndex
  have _fy : Finite (InertiaQuotientGroup y N) := Subgroup.finite_quotient_of_finiteIndex
  have _fw : Finite (x.W ⧸ y.W.subgroupOf x.W) := Subgroup.finite_quotient_of_finiteIndex
  have hiy : ∀ g, iOf N y.P g = iOf N x.P g := fun g => by rw [hle.2]
  have hT := S.sumInd (iOf N x.P) (fun c hc g hg => iOf_conj R hN ((WeilDeligneTheory.weil.le x).2 hc) hg)
    (fun g _ h hh => iOf_mul hh.2)
  have h1 := ind_one (W := x.W) (V := y.W) (θ := θ)
  have h2 : θ 1 = n := by
    obtain ⟨ρ, -, rfl⟩ := hθ
    have e : ch ρ 1 = (ρ 1).trace := dif_pos y.W.one_mem
    rw [e, map_one, Matrix.trace_one]
    simp
  have hc := card_quot _ _ (Gal N) S.SubgroupLeInertia S.InertiaInfLe
  have hx : nPsi (ptP N hfd x.P x.max) (psi (ptP N hfd x.P x.max)) =
      Nat.card (InertiaQuotientGroup x N) * nPsi x (psi x) + dSum x N := hb x _ ⟨hN.2.1, rfl⟩ hN.2
  have hz : nPsi (ptP N hfd x.P x.max) (psi (ptP N hfd x.P x.max)) =
      Nat.card (InertiaQuotientGroup y N) * nPsi y (psi y) + dSum y N :=
    hb y _ ⟨hy, hle.2.symm⟩ ⟨hy, fun g hg h hh => hN.2.2 g (gal_anti' hle.1 hg) h hh⟩
  have ax : artin x N (induceCharacter x.W y.W θ) = ((dSum x N : ℂ) * induceCharacter x.W y.W θ 1 -
      (y.W.relIndex x.W : ℂ) * ∑ᶠ q : InertiaQuotientGroup y N, (iOf N x.P (q.out : G) : ℂ) * θ (q.out : G)) /
        Nat.card (InertiaQuotientGroup x N) := by
    rw [← hT]
    exact congrArg (· / _) (sum_split _ (Gal N) (iOf N x.P) _ _)
  have ay : artin y N θ = ((dSum y N : ℂ) * θ 1 -
      ∑ᶠ q : InertiaQuotientGroup y N, (iOf N x.P (q.out : G) : ℂ) * θ (q.out : G)) / Nat.card (InertiaQuotientGroup y N) := by
    simp only [artin, dSum, hiy]
    exact congrArg (· / _) (sum_split _ (Gal N) (iOf N x.P) _ _)
  have hb0 : (Nat.card (InertiaQuotientGroup y N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have ha0 : (Nat.card (InertiaQuotientGroup x N) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hcc : (Nat.card (InertiaQuotientGroup x N) : ℂ) = Nat.card (InertiaQuotientGroup y N) * ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) := by
    exact_mod_cast hc
  have he0 : ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) ≠ 0 := fun h => ha0 (by rw [hcc, h, mul_zero])
  have key : (dSum x N : ℂ) - dSum y N = Nat.card (InertiaQuotientGroup y N) * (nPsi y (psi y) : ℂ) -
      Nat.card (InertiaQuotientGroup y N) * ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) * (nPsi x (psi x) : ℂ) := by
    have := hx.symm.trans hz
    have h3 : ((Nat.card (InertiaQuotientGroup x N) * nPsi x (psi x) + dSum x N : ℤ) : ℂ) =
      ((Nat.card (InertiaQuotientGroup y N) * nPsi y (psi y) + dSum y N : ℤ) : ℂ) := congrArg _ this
    push_cast at h3
    rw [hcc] at h3
    linear_combination h3
  have hbb : (Nat.card (InertiaQuotientGroup y N) : ℂ) * (Nat.card (InertiaQuotientGroup y N) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hee : ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) * ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ he0
  rw [ax, ay, h1, h2, hcc, hrel]
  push_cast
  generalize (Nat.card (InertiaQuotientGroup y N) : ℂ) = b at *
  generalize ((LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) : ℂ) = e at *
  generalize (∑ᶠ q : InertiaQuotientGroup y N, (iOf N x.P (q.out : G) : ℂ) * θ (q.out : G)) = T at *
  generalize (dSum x N : ℂ) = D at *
  generalize (dSum y N : ℂ) = D' at *
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination ((f' : ℂ) * n * b⁻¹) * key +
    ((f' : ℂ) * n * (nPsi y (psi y) : ℂ) - f' * n * e * (nPsi x (psi x) : ℂ)) * hbb +
    ((f' : ℂ) * (D * n - T) * b⁻¹) * hee

end PhiModuleTheory.ArtinConductorTheory
end
end
section
              open scoped NumberField Classical nonZeroDivisors
open NumberField IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
open TotallyRealModularity TotallyRealModularity.EllipticConductor
namespace PhiModuleTheory.ArtinConductorTheory.TraceIntegralityConductor.TraceDifferentConductor

theorem trace_int_of_dvd (x : Pt) {m : ℕ} (hm : x.v.asIdeal ^ m ∣ differentIdeal ℤ (𝓞 x.k)) {q : x.k}
    (h1 : ∀ w : HeightOneSpectrum (𝓞 x.k), w ≠ x.v → w.valuation x.k q ≤ 1)
    (h2 : x.v.valuation x.k q ≤ WithZero.exp (m : ℤ)) : ∃ n : ℤ, Algebra.trace ℚ x.k q = n := by
  have o0 : (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) ≠ 0 := one_ne_zero
  have hq : q ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k) := by
    have e := coeIdeal_differentIdeal ℤ ℚ x.k (𝓞 x.k)
    rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 x.k)⁰ x.k)), ← e,
      FractionalIdeal.mem_inv_iff (by rw [e]; exact inv_ne_zero (FractionalIdeal.dual_ne_zero _ _ o0))]
    intro d hd
    obtain ⟨d, hd', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hd
    have dm : d ∈ x.v.asIdeal ^ m := Ideal.dvd_iff_le.1 hm hd'
    have dv : x.v.intValuation d ≤ WithZero.exp (-(m : ℤ)) := by
      have := (x.v.intValuation_le_pow_iff_mem d m).2 dm
      simpa using this
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one x.k (q * algebraMap _ _ d) fun w => by
      rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap]
      by_cases e : w = x.v
      · subst e
        calc x.v.valuation x.k q * x.v.intValuation d ≤ WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) :=
              mul_le_mul' h2 dv
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · exact mul_le_one' (h1 w e) (w.intValuation_le_one d)
    exact (FractionalIdeal.mem_one_iff _).2 ⟨a, ha⟩
  rw [FractionalIdeal.mem_dual o0] at hq
  obtain ⟨n, hn⟩ := hq 1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨1, map_one _⟩)
  exact ⟨n, by rw [Algebra.traceForm_apply, mul_one] at hn; rw [← hn]; simp⟩

theorem le_nPsi_of_pow_dvd_differentIdeal (x : Pt) {m : ℕ} (hm : x.v.asIdeal ^ m ∣ differentIdeal ℤ (𝓞 x.k)) :
    (m : ℤ) ≤ nPsi x (psi x) := by
  refine (F.trivial_iff_le_conductor x (F.psi_good x) m).1 fun y hy => ?_
  obtain ⟨q, hq⟩ := F.exists_ap (v := x.v) y
  rw [(F.psi_std x).eq hq]
  refine F.eT_eq_one.2 (trace_int_of_dvd x hm hq.2 ?_)
  rw [← F.val_alg]
  have e : algebraMap x.k (F.FinitePlaceCompletion x.v) q = y - (y - algebraMap x.k (F.FinitePlaceCompletion x.v) q) := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le hy (hq.1.trans ?_))
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact Int.natCast_nonneg m

theorem dvd_iff (x : Pt) (m : ℕ) :
    x.v.asIdeal ^ m ∣ differentIdeal ℤ (𝓞 x.k) ↔ (m : ℤ) ≤ nPsi x (psi x) := by
  refine ⟨le_nPsi_of_pow_dvd_differentIdeal x, fun h => (pow_dvd_pow _ ?_).trans (CyclicBaseChange.L.TraceIntegralityDifferent.dvd_diff x)⟩
  have := CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg x
  unfold CyclicBaseChange.L.cψ; omega


section mono
variable {T L : Type} [Field T] [Field L] [NumberField T] [NumberField L] [Algebra T L]
variable (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal]

theorem val_map (c : T) :
    𝔓.valuation L (algebraMap T L c) = 𝔮.valuation T c ^ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal :=
  (HeightOneSpectrum.valuation_liesOver L 𝔮 𝔓 c).symm

theorem val_term {π : L} (hπ : 𝔓.valuation L π = WithZero.exp (-1)) {c : T} (hc : c ≠ 0) (m : ℕ) :
    𝔓.valuation L (algebraMap T L c * π ^ m) = WithZero.exp
      ((𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal : ℤ) * WithZero.log (𝔮.valuation T c) - m) := by
  have h0 : 𝔮.valuation T c ≠ 0 := by simpa using hc
  obtain ⟨k, hk⟩ : ∃ k, 𝔮.valuation T c = WithZero.exp k := ⟨_, (WithZero.exp_log h0).symm⟩
  rw [hk, WithZero.log_exp, map_mul, map_pow, hπ, val_map 𝔓 𝔮, hk, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  congr 1; simp; ring

theorem coeff_le (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) {π : L}
    (hπ : 𝔓.valuation L π = WithZero.exp (-1)) (pb : PowerBasis T L) (hg : pb.gen = π) {b : L}
    (hb : 𝔓.valuation L b ≤ 1) (i : Fin pb.dim) : 𝔮.valuation T (pb.basis.repr b i) ≤ 1 := by
  classical
  set e := 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal with he
  have hd : pb.dim ≤ e := pb.finrank ▸ hn
  set c := fun i => pb.basis.repr b i
  set t : Fin pb.dim → L := fun i => algebraMap T L (c i) * π ^ (i : ℕ) with ht
  have hsum : ∑ i, t i = b := by
    conv_rhs => rw [← pb.basis.sum_repr b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pb.basis_eq_pow, hg, Algebra.smul_def]
  by_contra H
  push Not at H
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => 𝔓.valuation L (t i)) ⟨i, Finset.mem_univ i⟩
  have ci : c i ≠ 0 := fun e0 => by simp [c, e0] at H
  have ki : 0 < WithZero.log (𝔮.valuation T (c i)) := by
    have h0 : 𝔮.valuation T (c i) ≠ 0 := by simpa using ci
    have := WithZero.exp_log h0
    rw [← this, ← WithZero.exp_zero, WithZero.exp_lt_exp] at H
    exact H
  have big : 1 < 𝔓.valuation L (t j) := by
    refine lt_of_lt_of_le ?_ (hj i (Finset.mem_univ i))
    rw [ht, val_term 𝔓 𝔮 hπ ci, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    have := i.2
    nlinarith
  have cj : c j ≠ 0 := fun e0 => by simp [t, c, e0] at big
  have lt : ∀ i', i' ≠ j → 𝔓.valuation L (t i') < 𝔓.valuation L (t j) := fun i' hi' => by
    by_cases c0 : c i' = 0
    · simp only [t, c0, map_zero, zero_mul]; exact lt_of_le_of_lt zero_le (lt_trans zero_lt_one big)
    refine lt_of_le_of_ne (hj i' (Finset.mem_univ _)) fun eq => hi' ?_
    rw [ht, val_term 𝔓 𝔮 hπ c0, val_term 𝔓 𝔮 hπ cj, WithZero.exp_inj] at eq
    have dv : (e : ℤ) ∣ ((i' : ℕ) : ℤ) - (j : ℕ) :=
      ⟨WithZero.log (𝔮.valuation T (c i')) - WithZero.log (𝔮.valuation T (c j)), by linarith⟩
    have := Int.eq_zero_of_abs_lt_dvd dv (by
      rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  have vb : 𝔓.valuation L b = 𝔓.valuation L (t j) := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    refine Valuation.map_add_eq_of_lt_left _ ?_
    exact Valuation.map_sum_lt _ (ne_of_gt (lt_trans zero_lt_one big)) fun i' hi' =>
      lt i' (Finset.ne_of_mem_erase hi')
  exact absurd (vb ▸ hb) (not_le.2 big)


theorem mul_mem_adjoin (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) (π : 𝓞 L)
    (hπ : 𝔓.valuation L (π : L) = WithZero.exp (-1)) (hx : Algebra.adjoin T {(π : L)} = ⊤) (b : 𝓞 L) :
    ∃ s ∈ 𝔮.asIdeal.primeCompl, algebraMap (𝓞 T) (𝓞 L) s * b ∈ Algebra.adjoin (𝓞 T) {π} := by
  classical
  have hKx : IsIntegral T (π : L) := Algebra.IsIntegral.isIntegral _
  let pb := (Algebra.adjoin.powerBasis' hKx).map ((Subalgebra.equivOfEq _ _ hx).trans Subalgebra.topEquiv)
  have pbgen : pb.gen = (π : L) := by simp [pb]
  set c := fun i => pb.basis.repr (algebraMap (𝓞 L) L b) i
  have hc : ∀ i, 𝔮.valuation T (c i) ≤ 1 := fun i =>
    coeff_le 𝔓 𝔮 hn hπ pb pbgen (𝔓.valuation_le_one b) i
  choose n d hnd using fun i => HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer 𝔮 _ (hc i)
  refine ⟨((∏ i, d i : 𝔮.asIdeal.primeCompl) : 𝓞 T), (∏ i, d i).2, ?_⟩
  have hT : ∀ i, algebraMap (𝓞 T) T ((∏ j, d j : 𝔮.asIdeal.primeCompl) : 𝓞 T) * c i =
      algebraMap (𝓞 T) T ((∏ j ∈ Finset.univ.erase i, (d j : 𝓞 T)) * n i) := fun i => by
    rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, ← hnd i]
    ring
  have hb : algebraMap (𝓞 L) L b = ∑ i, algebraMap T L (c i) * (π : L) ^ (i : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr (algebraMap (𝓞 L) L b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pb.basis_eq_pow, pbgen, Algebra.smul_def]
  have key : algebraMap (𝓞 T) (𝓞 L) ((∏ i, d i : 𝔮.asIdeal.primeCompl) : 𝓞 T) * b =
      ∑ i, algebraMap (𝓞 T) (𝓞 L) ((∏ j ∈ Finset.univ.erase i, (d j : 𝓞 T)) * n i) * π ^ (i : ℕ) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_mul, map_sum, map_pow]
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← IsScalarTower.algebraMap_apply (𝓞 T) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 T) T L]
    rw [← mul_assoc, ← map_mul, hT i, map_mul, map_mul]
  rw [key]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ ?_
  · exact Subalgebra.algebraMap_mem _ _
  · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton π)) _

theorem conductor_not_le (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) (π : 𝓞 L)
    (hπ : 𝔓.valuation L (π : L) = WithZero.exp (-1)) (hx : Algebra.adjoin T {(π : L)} = ⊤) :
    ¬ conductor (𝓞 T) π ≤ 𝔓.asIdeal := by
  classical
  let β := RingOfIntegers.basis L
  choose s hs hm using fun j => mul_mem_adjoin 𝔓 𝔮 hn π hπ hx (β j)
  let S : 𝔮.asIdeal.primeCompl := ∏ j, ⟨s j, hs j⟩
  have hS : ∀ j, algebraMap (𝓞 T) (𝓞 L) (S : 𝓞 T) * β j ∈ Algebra.adjoin (𝓞 T) {π} := fun j => by
    have : (S : 𝓞 T) = (∏ k ∈ Finset.univ.erase j, s k) * s j := by
      rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rw [this, map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hm j)
  intro h
  have mem : algebraMap (𝓞 T) (𝓞 L) (S : 𝓞 T) ∈ conductor (𝓞 T) π := by
    rw [mem_conductor_iff]
    intro b
    rw [← β.sum_repr b, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.zsmul_mem _ (hS j) _
  have := h mem
  rw [← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def 𝔓.asIdeal 𝔮.asIdeal] at this
  exact S.2 this

end mono
end PhiModuleTheory.ArtinConductorTheory.TraceIntegralityConductor.TraceDifferentConductor
end
end
section
open scoped NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
open TotallyRealModularity TotallyRealModularity.EllipticConductor
namespace PhiModuleTheory.ArtinConductorTheory.TraceIntegralityConductor.InertiaField₂

def inField (K L : Fld) (P : Ideal Zb) : Fld := L ⊓ IntermediateField.fixedField (LocalInertiaGroup K P)

variable {K L : Fld} {P : Ideal Zb}

theorem mem_inField {a : Qb} : a ∈ inField K L P ↔ a ∈ L ∧ ∀ g ∈ LocalInertiaGroup K P, g a = a := by
  rw [inField, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff]

theorem inField_le : inField K L P ≤ L := inf_le_left

theorem le_inField (h : K ≤ L) : K ≤ inField K L P := fun a ha =>
  mem_inField.2 ⟨h ha, fun g hg => mem_Gal.1 (Subgroup.mem_inf.1 hg).2 a ha⟩

theorem inertia_le_gal_inertiaField : LocalInertiaGroup K P ≤ Gal (inField K L P) := fun g hg =>
  mem_Gal.2 fun a ha => (mem_inField.1 ha).2 g hg

theorem inertia_inertiaField_eq (h : K ≤ L) : LocalInertiaGroup (inField K L P) P = LocalInertiaGroup K P :=
  le_antisymm (inf_le_inf_left _ (Gal_anti (le_inField h)))
    fun g hg => Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, inertia_le_gal_inertiaField hg⟩

theorem galOver_inField (h : GalOver K L) : GalOver (inField K L P) L :=
  ⟨inField_le, fun g hg n hn => h.2 g (Gal_anti (le_inField h.1) hg) n hn⟩

instance fd_inField [FiniteDimensional ℚ L] : FiniteDimensional ℚ (inField K L P) :=
  FiniteDimensional.of_injective (IntermediateField.inclusion inField_le).toLinearMap
    fun _ _ e => (IntermediateField.inclusion inField_le).injective e

instance nf_inField [FiniteDimensional ℚ L] : NumberField (inField K L P) := NumberField.mk

theorem rho_ex [NumberField L] (h : GalOver K L) :
    letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
    IsGalois (inField K L P) L ∧ ∃ ρ : LocalInertiaGroup K P →* (L ≃ₐ[inField K L P] L), Function.Surjective ρ ∧
      (∀ g (a : L), (ρ g a : Qb) = (g : G) a) ∧ ∀ g, ρ g = 1 ↔ (g : G) ∈ Gal L := by
  letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
  obtain ⟨hG, r, -, rv, rk⟩ := ClassFieldsTheory.I.gal_res (galOver_inField (P := P) h)
  have : FiniteDimensional (inField K L P) L := Module.Finite.of_restrictScalars_finite ℚ _ L
  let ρ : LocalInertiaGroup K P →* (L ≃ₐ[inField K L P] L) := r.comp (Subgroup.inclusion inertia_le_gal_inertiaField)
  refine ⟨hG, ρ, fun σ => ?_, fun g a => rv _ a, fun g => rk _⟩
  let H₀ := ρ.range
  have hb : IntermediateField.fixedField H₀ = ⊥ := by
    refine eq_bot_iff.2 fun y hy => ?_
    rw [IntermediateField.mem_fixedField_iff] at hy
    have m : (y : Qb) ∈ inField K L P := mem_inField.2 ⟨y.2, fun g hg => by
      have := hy (ρ ⟨g, hg⟩) ⟨_, rfl⟩
      have e : ((ρ ⟨g, hg⟩ y : L) : Qb) = g y := rv ⟨g, inertia_le_gal_inertiaField hg⟩ y
      rw [this] at e; exact e.symm⟩
    exact IntermediateField.mem_bot.2 ⟨⟨y, m⟩, rfl⟩
  have : H₀ = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField H₀, hb, IntermediateField.fixingSubgroup_bot]
  obtain ⟨g, hg⟩ := (this ▸ Subgroup.mem_top σ : σ ∈ H₀)
  exact ⟨g, hg⟩

theorem finrank_inField [NumberField L] (h : GalOver K L) :
    letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
    Module.finrank (inField K L P) L = (Gal L).relIndex (LocalInertiaGroup K P) := by
  letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
  obtain ⟨hG, ρ, rs, -, rk⟩ := rho_ex (P := P) h
  have : FiniteDimensional (inField K L P) L := Module.Finite.of_restrictScalars_finite ℚ _ L
  rw [← IsGalois.card_aut_eq_finrank, Subgroup.relIndex]
  have hk : ρ.ker = (Gal L).subgroupOf (LocalInertiaGroup K P) := Subgroup.ext fun g => rk g
  rw [← hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 rs, Subgroup.card_top]

theorem ram_inField [NumberField K] [NumberField L] [P.IsMaximal] (h : GalOver K L) :
    (letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P));
      (P.under (𝓞 L)).ramificationIdx (𝓞 (inField K L P)) = (Gal L).relIndex (LocalInertiaGroup K P)) ∧
    (letI := ClassFieldsTheory.I.alg (le_inField (K := K) (L := L) (P := P) h.1);
      (P.under (𝓞 (inField K L P))).ramificationIdx (𝓞 K) = 1) := by
  constructor
  · letI := ClassFieldsTheory.I.alg (inField_le (K := K) (L := L) (P := P))
    have : IsScalarTower (inField K L P) L Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsGalois (inField K L P) L := (rho_ex (P := P) h).1
    have := (cards (inField K L P) L P).1
    rw [this, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal, ← LocalInertiaGroup, inertia_inertiaField_eq h.1]
  · letI := ClassFieldsTheory.I.alg (le_inField (K := K) (L := L) (P := P) h.1)
    have : IsScalarTower K (inField K L P) Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [(dict K (inField K L P) P).1, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact inertia_le_gal_inertiaField

end PhiModuleTheory.ArtinConductorTheory.TraceIntegralityConductor.InertiaField₂
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial
noncomputable section
open TotallyRealModularity TotallyRealModularity.EllipticConductor
namespace PhiModuleTheory.ArtinConductorTheory.TraceIntegralityConductor.DifferentMultiplicityTower
section galois
variable {T L : Type} [Field T] [Field L] [NumberField T] [NumberField L] [Algebra T L] [IsGalois T L]

theorem adjoin_top {π : L} (hfix : ∀ σ : L ≃ₐ[T] L, σ π = π → σ = 1) : Algebra.adjoin T {π} = ⊤ := by
  have h1 : (IntermediateField.adjoin T {π}).fixingSubgroup = ⊥ := eq_bot_iff.2 fun σ hσ =>
    hfix σ (hσ ⟨π, IntermediateField.mem_adjoin_simple_self T π⟩)
  have h2 : IntermediateField.adjoin T {π} = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin T {π}), h1,
      IntermediateField.fixedField_bot]
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic π), h2,
    IntermediateField.top_toSubalgebra]

theorem map_minpoly {π : L} (hfix : ∀ σ : L ≃ₐ[T] L, σ π = π → σ = 1) :
    (minpoly T π).map (algebraMap T L) = ∏ σ : L ≃ₐ[T] L, (X - C (σ π)) := by
  classical
  have hinj : Function.Injective fun σ : L ≃ₐ[T] L => σ π := fun σ τ e => by
    have := hfix (τ⁻¹ * σ) (by
      simp only at e
      rw [AlgEquiv.mul_apply, e, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
    exact (inv_mul_eq_one.1 this).symm
  have hg : (∏ σ : L ≃ₐ[T] L, (X - C (σ π))).Monic := monic_prod_of_monic _ _ fun σ _ => monic_X_sub_C _
  have hdeg : (∏ σ : L ≃ₐ[T] L, (X - C (σ π))).natDegree = Module.finrank T L := by
    rw [natDegree_prod_of_monic _ _ fun σ _ => monic_X_sub_C _]
    simp [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have hdvd : (∏ σ : L ≃ₐ[T] L, (X - C (σ π))) ∣ (minpoly T π).map (algebraMap T L) := by
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hinj).set_pairwise _) fun σ _ => ?_
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply (σ : L →ₐ[T] L) π (minpoly T π)
    rw [minpoly.aeval, map_zero] at this
    exact this
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg ((minpoly.monic
    (Algebra.IsIntegral.isIntegral π)).map _) hdvd ?_
  rw [hdeg, natDegree_map]
  exact minpoly.natDegree_le π

theorem deriv_eval {π : L} (hfix : ∀ σ : L ≃ₐ[T] L, σ π = π → σ = 1) :
    aeval π (derivative (minpoly T π)) = ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[T] L), (π - σ π) := by
  classical
  rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, map_minpoly hfix, derivative_prod_finset, eval_finsetSum,
    Finset.sum_eq_single (1 : L ≃ₐ[T] L)]
  · simp [eval_prod]
  · intro σ _ hσ
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := 1) (Finset.mem_erase.2 ⟨Ne.symm hσ, Finset.mem_univ _⟩)
      (by simp), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal]

theorem emult_diff (hn : Module.finrank T L ≤ 𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal) (π : 𝓞 L)
    (hπ : 𝔓.valuation L (π : L) = WithZero.exp (-1)) (hfix : ∀ σ : L ≃ₐ[T] L, σ (π : L) = π → σ = 1) :
    emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) =
      ∑ σ ∈ Finset.univ.erase (1 : L ≃ₐ[T] L), emultiplicity 𝔓.asIdeal (Ideal.span {σ • π - π}) := by
  classical
  have hx : Algebra.adjoin T {algebraMap (𝓞 L) L π} = ⊤ := adjoin_top hfix
  have hc := conductor_mul_differentIdeal (𝓞 T) T L π hx
  have hP : Prime 𝔓.asIdeal := 𝔓.prime
  have e1 : emultiplicity 𝔓.asIdeal (conductor (𝓞 T) π * differentIdeal (𝓞 T) (𝓞 L)) =
      emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) := by
    rw [emultiplicity_mul hP, emultiplicity_eq_zero.2 fun d =>
      TraceDifferentConductor.conductor_not_le 𝔓 𝔮 hn π hπ hx (Ideal.le_of_dvd d), zero_add]
  have hAx : IsIntegral (𝓞 T) π := IsIntegralClosure.isIntegral (𝓞 T) L π
  have key : aeval π (derivative (minpoly (𝓞 T) π)) = ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[T] L), (π - σ • π) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap T, ← derivative_map,
      ← minpoly.isIntegrallyClosed_eq_field_fractions T L hAx, deriv_eval hfix, map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_sub, algebraMap.smul']
    rfl
  rw [← e1, hc, key, ← Ideal.prod_span_singleton, Finset.emultiplicity_prod hP]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← neg_sub, Ideal.span_singleton_neg]
end galois

section tower
variable {K T L : Type} [Field K] [Field T] [Field L] [NumberField K] [NumberField T] [NumberField L]
  [Algebra K T] [Algebra T L] [Algebra K L] [IsScalarTower K T L]

theorem emult_tower (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal] :
    emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 K) (𝓞 L)) = emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) +
      𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal * emultiplicity 𝔮.asIdeal (differentIdeal (𝓞 K) (𝓞 T)) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (A := 𝓞 K) (B := 𝓞 T) (C := 𝓞 L),
    emultiplicity_mul 𝔓.prime, Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul differentIdeal_ne_bot 𝔮.irreducible
      𝔓.irreducible 𝔓.ne_bot]

theorem emult_tower_int (𝔓 : HeightOneSpectrum (𝓞 L)) (𝔮 : HeightOneSpectrum (𝓞 T)) [𝔓.asIdeal.LiesOver 𝔮.asIdeal] :
    emultiplicity 𝔓.asIdeal (differentIdeal ℤ (𝓞 L)) = emultiplicity 𝔓.asIdeal (differentIdeal (𝓞 T) (𝓞 L)) +
      𝔮.asIdeal.ramificationIdx' 𝔓.asIdeal * emultiplicity 𝔮.asIdeal (differentIdeal ℤ (𝓞 T)) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (A := ℤ) (B := 𝓞 T) (C := 𝓞 L),
    emultiplicity_mul 𝔓.prime, Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul differentIdeal_ne_bot 𝔮.irreducible
      𝔓.irreducible 𝔓.ne_bot]

theorem emult_unram (𝔮 : HeightOneSpectrum (𝓞 T)) (h : 𝔮.asIdeal.ramificationIdx (𝓞 K) = 1) :
    emultiplicity 𝔮.asIdeal (differentIdeal (𝓞 K) (𝓞 T)) = 0 :=
  emultiplicity_eq_zero.2 (not_dvd_differentIdeal_iff.2 (Ideal.ramificationIdx_eq_one_iff.1 h))

end tower
end PhiModuleTheory.ArtinConductorTheory.TraceIntegralityConductor.DifferentMultiplicityTower
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
open TotallyRealModularity TotallyRealModularity.EllipticConductor
namespace PhiModuleTheory.ArtinConductorTheory.TraceIntegralityConductor.DifferentExponentSum
open InertiaField₂

theorem emultiplicity_differentIdeal_eq_nPsi (x : Pt) :
    emultiplicity x.v.asIdeal (differentIdeal ℤ (𝓞 x.k)) = ((nPsi x (psi x)).toNat : ℕ∞) := by
  have h0 := CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg x
  rw [emultiplicity_eq_coe]
  refine ⟨(TraceDifferentConductor.dvd_iff x _).2 (by omega), fun d => ?_⟩
  have := (TraceDifferentConductor.dvd_iff x _).1 d
  omega

theorem iOf_one {N : Fld} {P : Ideal Zb} {g : G} (hg : g ∈ Gal N) : iOf N P g = 0 := by
  have : {i : ℕ | InRam N P i g} = Set.univ := Set.eq_univ_of_forall fun i z =>
    ⟨0, zero_mem _, by simp [mem_Gal.1 hg _ (z : N).2]⟩
  rw [iOf, this, Nat.card_univ, Nat.card_eq_zero_of_infinite]

theorem iOf_eq (hR : RamificationGroupProperties) {x : Pt} {N : Fld} [NumberField N] (hN : Lev x N) {π : 𝓞 N} (h1 : π ∈ x.P.under (𝓞 N))
    (h2 : π ∉ (x.P.under (𝓞 N)) ^ 2) {g : G} (hg : g ∈ LocalInertiaGroup x.k x.P) {δ : 𝓞 N}
    (hδ : ((δ : N) : Qb) = g ((π : N) : Qb) - ((π : N) : Qb)) (h0 : δ ≠ 0) (hP : Prime (x.P.under (𝓞 N))) :
    (iOf N x.P g : ℕ∞) = emultiplicity (x.P.under (𝓞 N)) (Ideal.span {δ}) := by
  have key : ∀ i, InRam N x.P i g ↔ δ ∈ (x.P.under (𝓞 N)) ^ (i + 1) := fun i => by
    rw [hR.unif x N i π hN h1 h2 g hg]
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨δ, h, hδ⟩⟩
    have : y = δ := RingOfIntegers.ext (Subtype.ext (e.trans hδ.symm))
    exact this ▸ hy
  have hsp : Ideal.span {δ} ≠ ⊥ := by simpa using h0
  have hfin := FiniteMultiplicity.of_prime_left hP hsp
  rw [hfin.emultiplicity_eq_multiplicity]
  suffices e : iOf N x.P g = multiplicity (x.P.under (𝓞 N)) (Ideal.span {δ}) by rw [e]
  have hset : {i : ℕ | InRam N x.P i g} = {i | i < multiplicity (x.P.under (𝓞 N)) (Ideal.span {δ})} := by
    ext i
    simp only [Set.mem_ofPred_eq, key]
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
      hfin.emultiplicity_eq_multiplicity, Nat.cast_le]
    omega
  rw [iOf, hset]
  exact (Nat.card_congr Fin.equivSubtype.symm).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin _))


theorem sum_reindex {Q A : Type} [Fintype A] (E : Q ≃ A) (f : Q → ℕ) : (∑ᶠ q, f q) = ∑ a, f (E.symm a) := by
  rw [← finsum_comp_equiv E.symm, finsum_eq_sum_of_fintype]

theorem main (hR : RamificationGroupProperties) (x z : Pt) (hle : x.IsLocalExtension z) (hg : GalOver x.k z.k) :
    nPsi z (psi z) = Nat.card (InertiaQuotientGroup x z.k) * nPsi x (psi x) + dSum x z.k := by
  haveI := x.max
  have hN : Lev x z.k := ⟨z.fd, hg⟩
  have hov : x.P.under (𝓞 z.k) = z.v.asIdeal := by rw [hle.2]; exact z.ov
  letI iKL : Algebra x.k z.k := ClassFieldsTheory.I.alg hg.1
  letI iTL : Algebra (inField x.k z.k x.P) z.k := ClassFieldsTheory.I.alg inField_le
  letI iKT : Algebra x.k (inField x.k z.k x.P) := ClassFieldsTheory.I.alg (le_inField hg.1)
  haveI : IsScalarTower x.k (inField x.k z.k x.P) z.k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower x.k z.k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (inField x.k z.k x.P) z.k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower x.k (inField x.k z.k x.P) Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hGal, ρ, rs, rv, rk⟩ := rho_ex (P := x.P) hg
  have qmax : (x.P.under (𝓞 (inField x.k z.k x.P))).IsMaximal := Ideal.IsMaximal.under _ _
  let 𝔮 : HeightOneSpectrum (𝓞 (inField x.k z.k x.P)) := ⟨x.P.under _, qmax.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField qmax (RingOfIntegers.not_isField _)⟩
  haveI : z.v.asIdeal.LiesOver 𝔮.asIdeal := ⟨by rw [← hov]; exact (Ideal.under_under _).symm⟩
  haveI : 𝔮.asIdeal.LiesOver x.v.asIdeal := ⟨by rw [← x.ov]; exact (Ideal.under_under _).symm⟩
  haveI : z.v.asIdeal.LiesOver x.v.asIdeal := ⟨by rw [← hov, ← x.ov]; exact (Ideal.under_under _).symm⟩
  obtain ⟨π, hπ⟩ := z.v.intValuation_exists_uniformizer
  have hπv : z.v.valuation z.k (π : z.k) = WithZero.exp (-1) := by
    rw [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, hπ]
  have h1 : π ∈ x.P.under (𝓞 z.k) := by
    rw [hov]
    simpa using (z.v.intValuation_le_pow_iff_mem π 1).1 (by rw [hπ]; simp)
  have h2 : π ∉ (x.P.under (𝓞 z.k)) ^ 2 := by
    rw [hov]
    intro m
    have := (z.v.intValuation_le_pow_iff_mem π 2).2 m
    rw [hπ, WithZero.exp_le_exp] at this
    omega
  have fixI : ∀ g : LocalInertiaGroup x.k x.P, (g : G) ((π : z.k) : Qb) = ((π : z.k) : Qb) → (g : G) ∈ Gal z.k := fun g hgp => by
    obtain ⟨b, hb⟩ := hR.fin x z.k hN
    exact hb g g.2 ((hR.unif x z.k b π hN h1 h2 g g.2).2 ⟨0, zero_mem _, by simp [hgp]⟩)
  have hfix : ∀ σ : z.k ≃ₐ[inField x.k z.k x.P] z.k, σ (π : z.k) = π → σ = 1 := fun σ hσ => by
    obtain ⟨g, rfl⟩ := rs σ
    refine (rk g).2 (fixI g ?_)
    rw [← rv g (π : z.k), hσ]
  have hn : Module.finrank (inField x.k z.k x.P) z.k ≤ 𝔮.asIdeal.ramificationIdx' z.v.asIdeal := by
    rw [finrank_inField hg, Ideal.ramificationIdx'_eq_ramificationIdx _ _ 𝔮.ne_bot, ← hov, (ram_inField hg).1]
  have A1 := DifferentMultiplicityTower.emult_tower_int z.v x.v
  have A2 := DifferentMultiplicityTower.emult_tower (K := x.k) z.v 𝔮
  have A3 := DifferentMultiplicityTower.emult_unram (K := x.k) 𝔮 (ram_inField hg).2
  have A4 := DifferentMultiplicityTower.emult_diff z.v 𝔮 hn π hπv hfix
  have A6 : x.v.asIdeal.ramificationIdx' z.v.asIdeal = Nat.card (InertiaQuotientGroup x z.k) := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ x.v.ne_bot, ← hov, WeilDeligneTheory.ram_eq x.k z.k x.P, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    rfl
  have hk : ρ.ker = (Gal z.k).subgroupOf (LocalInertiaGroup x.k x.P) := Subgroup.ext fun g => rk g
  haveI : ((Gal z.k).subgroupOf (LocalInertiaGroup x.k x.P)).Normal := hk ▸ ρ.normal_ker
  let E : InertiaQuotientGroup x z.k ≃* (z.k ≃ₐ[inField x.k z.k x.P] z.k) :=
    (QuotientGroup.quotientMulEquivOfEq hk.symm).trans (QuotientGroup.quotientKerEquivOfSurjective ρ rs)
  have hE : ∀ q, E q = ρ q.out := fun q => by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hP : Prime (x.P.under (𝓞 z.k)) := hov ▸ z.v.prime
  have A5 : (dSum x z.k : ℕ∞) =
      emultiplicity z.v.asIdeal (differentIdeal (𝓞 (inField x.k z.k x.P)) (𝓞 z.k)) := by
    rw [A4, dSum, sum_reindex E.toEquiv (fun q : InertiaQuotientGroup x z.k => iOf z.k x.P q.out), Nat.cast_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    have e1 : iOf z.k x.P (E.toEquiv.symm 1).out = 0 :=
      iOf_one ((rk _).1 (by rw [← hE]; exact E.toEquiv.apply_symm_apply 1))
    rw [e1, Nat.cast_zero, zero_add]
    refine Finset.sum_congr (by congr) fun σ hσ => ?_
    have hgσ : ρ (E.toEquiv.symm σ).out = σ := by rw [← hE]; exact E.toEquiv.apply_symm_apply σ
    have c1 : ((σ • π : 𝓞 z.k) : z.k) = σ (π : z.k) := by
      rw [RingOfIntegers.coe_eq_algebraMap, algebraMap.smul']; rfl
    refine (iOf_eq hR hN h1 h2 (E.toEquiv.symm σ).out.2 (δ := σ • π - π) ?_ ?_ hP).trans (by rw [hov])
    · have : ((σ • π - π : 𝓞 z.k) : z.k) = σ (π : z.k) - (π : z.k) := by
        rw [← c1]; rfl
      have rv' := rv (E.toEquiv.symm σ).out (π : z.k)
      rw [hgσ] at rv'
      rw [this]
      push_cast
      rw [rv']
    · intro h0
      refine (Finset.mem_erase.1 hσ).1 (hfix σ ?_)
      rw [← c1, sub_eq_zero.1 h0]
  have key : ((nPsi z (psi z)).toNat : ℕ∞) = dSum x z.k + Nat.card (InertiaQuotientGroup x z.k) * (nPsi x (psi x)).toNat := by
    rw [← emultiplicity_differentIdeal_eq_nPsi z, A1, A2, A3, mul_zero, add_zero, ← A5, A6, emultiplicity_differentIdeal_eq_nPsi x]
  have key' : (nPsi z (psi z)).toNat = dSum x z.k + Nat.card (InertiaQuotientGroup x z.k) * (nPsi x (psi x)).toNat := by
    exact_mod_cast key
  rw [← Int.toNat_of_nonneg (CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg x), ← Int.toNat_of_nonneg (CyclicBaseChange.L.TraceIntegralityDifferent.nPsi_psi_nonneg z), key']
  push_cast
  ring

end PhiModuleTheory.ArtinConductorTheory.TraceIntegralityConductor.DifferentExponentSum
end
end
section
open TotallyRealModularity TotallyRealModularity.EllipticConductor
namespace PhiModuleTheory.ArtinConductorTheory

theorem hilbert_different_formula : HilbOf := fun hR x z hle hg => TraceIntegralityConductor.DifferentExponentSum.main hR x z hle hg

end PhiModuleTheory.ArtinConductorTheory
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
open TotallyRealModularity TotallyRealModularity.EllipticConductor
namespace PhiModuleTheory.ArtinConductorTheory

theorem artin_conductor_character : ChrOf := fun hE hR hQ hA x N χ hL hc hF =>
  let ⟨M, hM, ho⟩ := InertiaQuotientCharacters.CharacterConductorExponent.exists_ord hL hF
  InertiaQuotientCharacters.CharacterConductorExponent.artin_chQ_eq_cond hE hR hQ hA M hM x N χ hL hc hF ho

end PhiModuleTheory.ArtinConductorTheory
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge TotallyRealModularity.EllipticConductor PhiModuleTheory.X.FixedPlaceConductor PhiModuleTheory.X.ArtinConductorMul PhiModuleTheory.X.CharacterOrthogonality₂

noncomputable section
namespace PhiModuleTheory.X.ArtinConductorTrace
variable {p : ℕ} [Fact p.Prime]

theorem hChr : Chr := PhiModuleTheory.ArtinConductorTheory.artin_conductor_character epsF ramF (quotOf ramF) (PhiModuleTheory.ArtinConductorTheory.artin_conductor_induction ramF (PhiModuleTheory.ArtinConductorTheory.hilbert_different_formula ramF))

theorem res_dec (g : Γ p) : res (jp p).j g ∈ Dec (jp p).P := by
  rw [← (trans p).range (jp p).P (jp p).j (jp p).ind]; exact ⟨g, rfl⟩
theorem mem_decomposition_of_mem_inertia₃ {g : CharactersWithLocalConditions.G} (h : g ∈ Ine (jp p).P) : g ∈ Dec (jp p).P := Ideal.inertia_le_stabilizer _ h
def globalInertiaOf (H : Subgroup (Γ p)) : Subgroup CharactersWithLocalConditions.G := Ine (jp p).P ⊓ H.map (res (jp p).j)
theorem mem_globalInertiaOf {H : Subgroup (Γ p)} {g : CharactersWithLocalConditions.G} : g ∈ globalInertiaOf H ↔ g ∈ Ine (jp p).P ∧ pre (p := p) g ∈ H :=
  and_congr_right fun h => ⟨fun ⟨a, b, c⟩ => by rw [← c, pre_res]; exact b, fun a => ⟨_, a, res_pre (mem_decomposition_of_mem_inertia₃ h)⟩⟩
theorem mem_loc {H : Subgroup (Γ p)} {k : Fld} (h : localGaloisComap (jp p).j k (jp p).P = H) {g : Γ p} :
    g ∈ H ↔ res (jp p).j g ∈ Gal k := h ▸ ⟨fun a => a.2, fun a => ⟨res_dec g, a⟩⟩
theorem inertia_eq_globalInertiaOf {H : Subgroup (Γ p)} {k : Fld} (h : localGaloisComap (jp p).j k (jp p).P = H) :
    WeilDeligneTheory.LocalInertiaGroup k (jp p).P = globalInertiaOf H := Subgroup.ext fun g => by
  rw [mem_globalInertiaOf]
  exact and_congr_right fun a => by rw [mem_loc h, res_pre (mem_decomposition_of_mem_inertia₃ a)]; rfl
def thC {H : Subgroup (Γ p)} (ψ : H →* ℂˣ) (g : CharactersWithLocalConditions.G) : ℂ :=
  if h : pre (p := p) g ∈ H then (ψ ⟨_, h⟩ : ℂ) else 0
def smQ {A : Type} [AddCommMonoid A] (I : Subgroup CharactersWithLocalConditions.G) (N : Fld) (F : CharactersWithLocalConditions.G → A) : A :=
  ∑ᶠ q : I ⧸ (Gal N).subgroupOf I, F q.out
def subgroupQuotientCard (I : Subgroup CharactersWithLocalConditions.G) (N : Fld) : ℕ := Nat.card (I ⧸ (Gal N).subgroupOf I)
theorem finite_quotient_gal_subgroupOf (I : Subgroup CharactersWithLocalConditions.G) {N : Fld} (h : FiniteDimensional ℚ N) : Finite (I ⧸ (Gal N).subgroupOf I) := by
  have := (Gal N).quotient_finite_of_isOpen N.fixingSubgroup_isOpen
  have : (Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  infer_instance
theorem subgroupQuotientCard_ne_zero (I : Subgroup CharactersWithLocalConditions.G) {N : Fld} (h : FiniteDimensional ℚ N) : subgroupQuotientCard I N ≠ 0 :=
  have := finite_quotient_gal_subgroupOf I h
  Nat.card_pos.ne'
theorem iOf_mul (N : Fld) (P) (g : CharactersWithLocalConditions.G) {h : CharactersWithLocalConditions.G} (hh : h ∈ Gal N) : iOf N P (g * h) = iOf N P g := by
  have : ∀ z : NumberField.RingOfIntegers N, (g * h) ((z : N) : Qb) = g ((z : N) : Qb) := fun z =>
    congrArg g ((IntermediateField.mem_fixingSubgroup_iff N h).1 hh _ z.1.2)
  simp only [iOf, InRam, this]
theorem character_mul_of_mem_inertia_inf_gal {H : Subgroup (Γ p)} {N : Fld} (ψ : H →* ℂˣ) (h1 : ∀ g : H, res (jp p).j g.1 ∈ Gal N → ψ g = 1) :
    ∀ g ∈ globalInertiaOf H, ∀ h ∈ globalInertiaOf H ⊓ Gal N, thC ψ (g * h) = thC ψ g := fun g hg h hh => by
  have a := mem_globalInertiaOf.1 hg
  have b := mem_globalInertiaOf.1 hh.1
  have e := pre_mul (p := p) (mem_decomposition_of_mem_inertia₃ a.1) (mem_decomposition_of_mem_inertia₃ b.1)
  have c : pre (p := p) (g * h) ∈ H := e ▸ mul_mem a.2 b.2
  rw [thC, thC, dif_pos c, dif_pos a.2, show (⟨_, c⟩ : H) = ⟨_, a.2⟩ * ⟨_, b.2⟩ from Subtype.ext e, map_mul,
    h1 ⟨_, b.2⟩ (by rw [res_pre (mem_decomposition_of_mem_inertia₃ b.1)]; exact hh.2), mul_one]

theorem art {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ψ : H →* ℂˣ} (hψ : OpK ψ) {N : Fld}
    (hN : Lev (pt H) N) (h1 : ∀ g : H, res (jp p).j g.1 ∈ Gal N → ψ g = 1) :
    (aC H ψ : ℂ) * subgroupQuotientCard (globalInertiaOf H) N = smQ (globalInertiaOf H) N fun g => iOf N (jp p).P g * (1 - thC ψ g) := by
  have eI : WeilDeligneTheory.LocalInertiaGroup (pt H).k (pt H).P = globalInertiaOf H := inertia_eq_globalInertiaOf (kOf_spec hH)
  have ch : ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup (pt H).k (pt H).P, WeilDeligneTheory.chQ (pt H) (chi ψ) g = thC ψ g := fun g hg => by
    have w := (WeilDeligneTheory.weil.le (pt H)).1 hg
    rw [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos w, chi_rec hH hψ, weilGroupCharacter_apply, thC, dif_pos]
  have h := hChr (pt H) N (chi ψ) hN (chi_cont ψ) fun g hg h hh => by
    rw [ch _ (mul_mem hg hh.1), ch _ hg]
    exact character_mul_of_mem_inertia_inf_gal ψ h1 g (eI ▸ hg) h (eI ▸ hh)
  have t1 : thC ψ 1 = 1 := by
    have c : pre (p := p) 1 ∈ H := pre_one (p := p) ▸ one_mem H
    rw [thC, dif_pos c, show (⟨_, c⟩ : H) = 1 from Subtype.ext pre_one, map_one, Units.val_one]
  rw [aC, ← h, ← eI, artin, subgroupQuotientCard, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (subgroupQuotientCard_ne_zero _ hN.1)), smQ]
  exact finsum_congr fun q => by rw [ch _ q.out.2, ch _ (one_mem _), t1]; rfl

theorem ex_lev (k : Fld) (h : FiniteDimensional ℚ k) : ∃ N : Fld, FiniteDimensional ℚ N ∧ k ≤ N ∧
    ∀ k' ≤ N, GalOver k' N := by
  let N := IntermediateField.normalClosure ℚ k Qb
  have : (Gal N).Normal := (InfiniteGalois.normal_iff_isGalois N).2 IsGalois.mk
  exact ⟨N, inferInstance, IntermediateField.le_normalClosure _, fun k' a => ⟨a, fun g _ h b => this.conj_mem h b g⟩⟩

variable {G' G : Subgroup (Γ p)}
theorem globalInertiaOf_mono (h : G' ≤ G) : globalInertiaOf G' ≤ globalInertiaOf G := inf_le_inf_left _ (Subgroup.map_mono h)
theorem relIndex_globalInertiaOf_eq (h : IsTotallyRamifiedOpenSubgroup G' G) : (globalInertiaOf G').relIndex (globalInertiaOf G) = G'.relIndex G := by
  have i := ((trans p).inj (jp p).j).1
  rw [← Subgroup.relIndex_map_map_of_injective G' G i, ← rel_eq (J := globalInertiaOf G) inf_le_right]
  · rw [← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right (G'.map _)]
    congr 1
    exact le_antisymm (inf_le_inf_right _ inf_le_right) fun g hg => ⟨⟨hg.2.1, hg.1⟩, hg.2⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨i, a, b, c⟩ := h.2.2 g hg
    exact ⟨res _ i, ⟨((trans p).ine _ _ i (jp p).ind).2 b, i, a, rfl⟩, _, c, by rw [map_mul, map_inv]⟩
theorem rel_ne (h : IsTotallyRamifiedOpenSubgroup G' G) : G'.relIndex G ≠ 0 := by
  have := G'.quotient_finite_of_isOpen h.1
  have : G'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.FiniteIndex.index_ne_zero
theorem orth' (h : IsTotallyRamifiedOpenSubgroup G' G) {X : Finset (G →* ℂˣ)} (hX : IsDual G' G X) {g : CharactersWithLocalConditions.G} (hg : g ∈ globalInertiaOf G) :
    ∑ χ ∈ X, thC χ g = if g ∈ globalInertiaOf G' then (G'.relIndex G : ℂ) else 0 := by
  have a := mem_globalInertiaOf.1 hg
  simp only [thC, dif_pos a.2]
  rw [orth (G'.subgroupOf G) (rel_ne h) X hX.1 hX.2]
  exact if_congr ⟨fun b => mem_globalInertiaOf.2 ⟨a.1, b⟩, fun b => (mem_globalInertiaOf.1 b).2⟩ rfl rfl
theorem isOpen_ker_of_mem_dual (h : IsTotallyRamifiedOpenSubgroup G' G) {X : Finset (G →* ℂˣ)} (hX : IsDual G' G X) {χ} (m : χ ∈ X) : OpK χ :=
  ⟨G', h.1, h.2.1, (hX.1 χ).1 m⟩
theorem quotientSum_eq_sum_out {A : Type} [AddCommMonoid A] (I : Subgroup CharactersWithLocalConditions.G) (N : Fld) (F : CharactersWithLocalConditions.G → A)
    [Fintype (I ⧸ (Gal N).subgroupOf I)] : smQ I N F = ∑ q : I ⧸ (Gal N).subgroupOf I, F q.out :=
  finsum_eq_sum_of_fintype _

theorem aC_res (G' G : Subgroup (Γ p)) (h : IsTotallyRamifiedOpenSubgroup G' G) (X : Finset (G →* ℂˣ)) (ψ : G →* ℂˣ) (hX : IsDual G' G X)
    (hψ : OpK ψ) : aC G' (ψ.comp (Subgroup.inclusion h.2.1)) + ∑ χ ∈ X, aC G χ = ∑ χ ∈ X, aC G (ψ * χ) := by
  have hG : IsOpen (G : Set (Γ p)) := Subgroup.isOpen_mono h.2.1 h.1
  obtain ⟨U, u1, u2, u3⟩ := id hψ
  have := kOf_fd G; have := kOf_fd G'; have := kOf_fd U
  obtain ⟨N, fN, le, gN⟩ := ex_lev (kOf G ⊔ kOf G' ⊔ kOf U) inferInstance
  have l1 : kOf G ≤ N := (le_sup_left.trans le_sup_left).trans le
  have l2 : kOf G' ≤ N := (le_sup_right.trans le_sup_left).trans le
  have m2 : ∀ g, res (jp p).j g ∈ Gal N → g ∈ G' := fun g a => (mem_loc (kOf_spec h.1)).2 (Gal_anti l2 a)
  have m3 : ∀ g : G, res (jp p).j g.1 ∈ Gal N → ψ g = 1 := fun g a =>
    u3 g ((mem_loc (kOf_spec u1)).2 (Gal_anti (le_sup_right.trans le) a))
  have mM : ∀ g ∈ globalInertiaOf G, g ∈ Gal N → g ∈ globalInertiaOf G' := fun g a b => mem_globalInertiaOf.2 ⟨a.1, m2 _ (by
    rw [res_pre (mem_decomposition_of_mem_inertia₃ a.1)]; exact b)⟩
  have a1 := fun χ (m : χ ∈ X) => art hG (isOpen_ker_of_mem_dual h hX m) ⟨fN, gN _ l1⟩ fun g a => (hX.1 χ).1 m g (m2 _ a)
  have a2 := fun χ (m : χ ∈ X) => art hG (hasOpenKernel_mul hψ (isOpen_ker_of_mem_dual h hX m)) ⟨fN, gN _ l1⟩ fun g a => by
    rw [MonoidHom.mul_apply, m3 g a, (hX.1 χ).1 m g (m2 _ a), one_mul]
  have a3 := art h.1 (ψ := ψ.comp (Subgroup.inclusion h.2.1))
    ⟨U ⊓ G', u1.inter h.1, inf_le_right, fun g a => u3 _ a.1⟩ ⟨fN, gN _ l2⟩ fun g a => m3 _ a
  have cs : subgroupQuotientCard (globalInertiaOf G) N = subgroupQuotientCard (globalInertiaOf G') N * G'.relIndex G := relIndex_globalInertiaOf_eq h ▸ card_sub (globalInertiaOf_mono h.2.1) mM
  have s1 := sum_sub (globalInertiaOf_mono h.2.1) mM
    (fun g => (iOf N (jp p).P g * (1 - thC ψ g) * if g ∈ globalInertiaOf G' then (G'.relIndex G : ℂ) else 0))
    (fun g a b c => by
      rw [iOf_mul _ _ _ c.2, character_mul_of_mem_inertia_inf_gal ψ m3 g a b c,
        if_congr ((globalInertiaOf G').mul_mem_cancel_right (mM b c.1 c.2)) rfl rfl])
    (fun g _ b => by rw [if_neg b, mul_zero])
  have := finite_quotient_gal_subgroupOf (globalInertiaOf G) fN; have := finite_quotient_gal_subgroupOf (globalInertiaOf G') fN
  let _ := Fintype.ofFinite (globalInertiaOf G ⧸ (Gal N).subgroupOf (globalInertiaOf G))
  let _ := Fintype.ofFinite (globalInertiaOf G' ⧸ (Gal N).subgroupOf (globalInertiaOf G'))
  refine Nat.cast_injective (R := ℂ) (mul_right_cancel₀ (Nat.cast_ne_zero.2 (subgroupQuotientCard_ne_zero (globalInertiaOf G) fN)) ?_)
  push_cast
  rw [add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_congr rfl a1, Finset.sum_congr rfl a2, cs, Nat.cast_mul,
    ← mul_assoc, a3]
  simp only [quotientSum_eq_sum_out, finsum_eq_sum_of_fintype] at s1 ⊢
  rw [Finset.sum_mul, Finset.sum_comm, Finset.sum_comm (s := X), (Finset.sum_congr rfl fun q _ => ?_).trans s1.symm,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [← orth' h hX q.out.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have a := (mem_globalInertiaOf.1 q.out.2).2
    simp only [thC, dif_pos a, MonoidHom.mul_apply, Units.val_mul]
    ring
  · have a := (mem_globalInertiaOf.1 q.out.2).2
    rw [if_pos q.out.2, thC, thC, dif_pos a, dif_pos (h.2.1 a)]
    rfl

end PhiModuleTheory.X.ArtinConductorTrace
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge WeilDeligneTheory WeilDeligneTheory.F WithZero ClassFieldsTheory.LT ClassFieldsTheory.LA

noncomputable section
namespace PhiModuleTheory.X.EmbeddingTraceNorm
variable {l : ℕ} [Fact l.Prime] {x y : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {e' : y.K →+* Ql l}

theorem emb_sum (h : ClassFieldsTheory.T.Emb x j e) (h' : ClassFieldsTheory.T.Emb y j e') (hl : x.IsLocalExtension y) (s : Finset (PadicHodge.Γ l))
    (h1 : ∀ g ∈ s, g ∈ localGaloisComap j x.k x.P) (h2 : ∀ g ∈ localGaloisComap j x.k x.P, ∃! a, a ∈ s ∧ a⁻¹ * g ∈ localGaloisComap j y.k y.P) (b) :
    e (x.tr y b) = ∑ g ∈ s, g (e' b) ∧ e (x.nm y b) = ∏ g ∈ s, g (e' b) := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
  have ec := emb_comp h h' hl.1 hf
  let _ := f.toAlgebra
  have := hf.fin
  let _ : Algebra x.K (Ql l) := e.toAlgebra
  have : CharZero x.K := e.charZero
  let m : s → (y.K →ₐ[x.K] Ql l) := fun g => ⟨(g.1 : Ql l →+* Ql l).comp e', fun a =>
    (congrArg g.1 (ec a)).trans ((mem_decompositionSubgroup_iff_fixes h).1 (h1 _ g.2) a)⟩
  have bj : Function.Bijective m := ⟨fun g g' H => Subtype.ext ((h2 g' (h1 _ g'.2)).unique
      ⟨g.2, (mem_decompositionSubgroup_iff_fixes h').2 fun a => by
        rw [AlgEquiv.mul_apply, ← show g.1 (e' a) = g'.1 (e' a) from DFunLike.congr_fun H a,
          ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl⟩ ⟨g'.2, by rw [inv_mul_cancel]; exact one_mem _⟩), fun σ => by
    obtain ⟨d, hd⟩ := ext_emb h' σ.toRingHom fun b r hb => by
      obtain ⟨a, ha⟩ := rng h.2.1 r
      obtain rfl : f a = b := e'.injective (by rw [ec, ha, hb])
      exact (σ.commutes a).trans (ec a).symm
    obtain ⟨a, ⟨a1, a2⟩, -⟩ := h2 d ((mem_decompositionSubgroup_iff_fixes h).2 fun a => by
      rw [← ec, ← hd, ec]; exact σ.commutes a)
    refine ⟨⟨a, a1⟩, AlgHom.ext fun b => ?_⟩
    refine Eq.trans ?_ (hd b).symm
    change a (e' b) = _
    rw [← (mem_decompositionSubgroup_iff_fixes h').1 a2 b, ← AlgEquiv.mul_apply, mul_inv_cancel_left, (mem_decompositionSubgroup_iff_fixes h').1 a2 b]⟩
  constructor
  · rw [tr_eq hl.1 hf, ← Finset.sum_coe_sort]
    exact (trace_eq_sum_embeddings (Ql l)).trans (bj.sum_comp fun σ => σ b).symm
  · rw [localNorm_eq₂ hl.1 hf, ← Finset.prod_coe_sort]
    exact (Algebra.norm_eq_prod_embeddings x.K (Ql l) b).trans (bj.prod_comp fun σ => σ b).symm

theorem valuation_norm_eq_of_totallyRamified (hl : x.IsLocalExtension y) (ht : ∀ w ∈ x.W, ∃ i ∈ LocalInertiaGroup x.k x.P, i⁻¹ * w ∈ Gal y.k) {b : y.K} (hb : b ≠ 0) :
    Valued.v (x.nm y b) = Valued.v b := by
  have R := WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil
  obtain ⟨e1, f, f0, -, e2, -⟩ := weil.sub x y hl
  obtain ⟨p1, p2, -⟩ := weil.phi x
  obtain ⟨i, i1, i2⟩ := ht _ p1
  have iw := inv_mem ((weil.le x).1 i1)
  have := e2 _ (by rw [e1]; exact ⟨mul_mem iw p1, i2⟩)
  rw [weil.mul x _ iw _ p1, (weil.ker x _ iw).1.2 (inv_mem i1), p2, zero_add] at this
  obtain rfl : f = 1 := by
    have := Int.isUnit_iff_natAbs_eq.1 (isUnit_of_mul_isUnit_left (this ▸ isUnit_one.neg))
    simpa using this
  obtain ⟨w, hw⟩ := R.surj y (Units.mk0 b hb)
  have m : (w : CharactersWithLocalConditions.G) ∈ x.W := (e1 ▸ w.2 : (w : CharactersWithLocalConditions.G) ∈ x.W ⊓ Gal y.k).1
  have h3 := R.norm x y hl ⟨w, m⟩ w rfl
  have h4 := R.val y w
  rw [hw] at h3 h4
  rw [show x.nm y b = _ from h3.symm, R.val, show Valued.v b = _ from h4, e2 _ w.2]
  simp

theorem tr_val (hl : x.IsLocalExtension y) {n D i : ℕ} (hv : ∀ f, x.IsExt y f → ∀ a, Valued.v (f a) = Valued.v a ^ n)
    (hD : nPsi y (psi y) = n * nPsi x (psi x) + D) (hi : i * n ≤ D) {b : y.K} (hb : Valued.v b ≤ 1) :
    Valued.v (x.tr y b) ≤ exp (-(i : ℤ)) := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
  have k : ∀ a, Valued.v a ≤ exp (nPsi x (psi x) + i) → psi x (a * x.tr y b) = 1 := fun a ha => by
    have : a * x.tr y b = x.tr y (f a * b) := by
      rw [tr_eq hl.1 hf, tr_eq hl.1 hf]
      let _ := f.toAlgebra
      exact ((Algebra.trace x.K y.K).map_smul a b).symm
    rw [this, ← psi'.tr x y hl]
    refine (psi'.additiveCharacterLevel y _ (psi'.std y).2 _).2 le_rfl _ ?_
    rw [map_mul, hv f ((isExt_iff hl.1).2 hf)]
    refine (mul_le_of_le_one_right' hb).trans ((pow_le_pow_left' ha n).trans ?_)
    rw [← WithZero.exp_nsmul, exp_le_exp, hD, nsmul_eq_mul]
    have : (i : ℤ) * n ≤ D := by exact_mod_cast hi
    nlinarith
  by_contra hn
  have hn := not_le.1 hn
  have v0 : Valued.v (x.tr y b) ≠ 0 := fun e => by rw [e] at hn; exact not_lt_zero' hn
  have t0 : x.tr y b ≠ 0 := fun e => v0 (by rw [e, map_zero])
  have := (psi'.additiveCharacterLevel x _ (psi'.std x).2 (nPsi x (psi x) + 1)).1 fun z hz => by
    rw [← div_mul_cancel₀ z t0]
    refine k _ ?_
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 v0), ← exp_log v0, ← exp_add]
    rw [← exp_log v0, exp_lt_exp] at hn
    exact hz.trans (exp_le_exp.2 (by omega))
  omega

theorem norm_le (h : Continuous e) {a : x.K} (ha : Valued.v a ≤ 1) : ‖e a‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := ((compact_O x.v).image h).isBounded.exists_norm_le
  by_contra hn
  obtain ⟨n, h1⟩ := pow_unbounded_of_one_lt C (not_le.1 hn)
  have := hC _ ⟨a ^ n, show Valued.v (a ^ n) ≤ 1 by rw [map_pow]; exact pow_le_one' ha n, rfl⟩
  rw [map_pow, norm_pow] at this
  exact h1.not_ge this

end PhiModuleTheory.X.EmbeddingTraceNorm
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge WeilDeligneTheory WithZero TotallyRealModularity.EllipticConductor PhiModuleTheory.X.FixedPlaceConductor PhiModuleTheory.X.ArtinConductorMul PhiModuleTheory.X.CharacterOrthogonality₂ PhiModuleTheory.X.EmbeddingTraceNorm

namespace PhiModuleTheory.X.ArtinConductorTrace
variable {p : ℕ} [Fact p.Prime]

theorem nPsi_eq_relIndex_mul_add_sum {G' G : Subgroup (PadicHodge.Γ p)} (h : IsTotallyRamifiedOpenSubgroup G' G) {X : Finset (G →* ℂˣ)} (hX : IsDual G' G X) {y : Pt}
    (hl : (pt G).IsLocalExtension y) (hy : localGaloisComap (jp p).j y.k (jp p).P = G') :
    nPsi y (psi y) = G'.relIndex G * nPsi (pt G) (psi (pt G)) + (∑ χ ∈ X, aC G χ : ℕ) := by
  have hG : IsOpen (G : Set (PadicHodge.Γ p)) := Subgroup.isOpen_mono h.2.1 h.1
  obtain ⟨N, fN, l2, gN⟩ := ex_lev y.k y.fd
  have l1 : kOf G ≤ N := hl.1.trans l2
  have m2 : ∀ g, res (jp p).j g ∈ Gal N → g ∈ G' := fun g a => (mem_loc hy).2 (Gal_anti l2 a)
  have mM : ∀ g ∈ globalInertiaOf G, g ∈ Gal N → g ∈ globalInertiaOf G' := fun g a b => mem_globalInertiaOf.2 ⟨a.1, m2 _ (by
    rw [res_pre (mem_decomposition_of_mem_inertia₃ a.1)]; exact b)⟩
  have a1 := fun χ (m : χ ∈ X) => art hG (isOpen_ker_of_mem_dual h hX m) ⟨fN, gN _ l1⟩ fun g a => (hX.1 χ).1 m g (m2 _ a)
  have cs : subgroupQuotientCard (globalInertiaOf G) N = subgroupQuotientCard (globalInertiaOf G') N * G'.relIndex G := relIndex_globalInertiaOf_eq h ▸ card_sub (globalInertiaOf_mono h.2.1) mM
  have s1 := sum_sub (globalInertiaOf_mono h.2.1) mM (fun g => if g ∈ globalInertiaOf G' then (iOf N (jp p).P g : ℂ) else 0)
    (fun g a b c => by
      rw [iOf_mul _ _ _ c.2, if_congr ((globalInertiaOf G').mul_mem_cancel_right (mM b c.1 c.2)) rfl rfl])
    (fun g _ b => if_neg b)
  let z := ptP N fN (jp p).P (jp p).max
  have yP : y.P = (jp p).P := hl.2.symm
  have H1 : nPsi z (psi z) = subgroupQuotientCard (LocalInertiaGroup (kOf G) (jp p).P) N * nPsi (pt G) (psi (pt G)) +
      smQ (LocalInertiaGroup (kOf G) (jp p).P) N (iOf N (jp p).P) := PhiModuleTheory.ArtinConductorTheory.hilbert_different_formula ramF (pt G) z ⟨l1, rfl⟩ (gN _ l1)
  have H2 : nPsi z (psi z) = subgroupQuotientCard (LocalInertiaGroup y.k y.P) N * nPsi y (psi y) + smQ (LocalInertiaGroup y.k y.P) N (iOf N y.P) :=
    PhiModuleTheory.ArtinConductorTheory.hilbert_different_formula ramF y z ⟨l2, yP⟩ (gN _ l2)
  rw [inertia_eq_globalInertiaOf (kOf_spec hG), cs] at H1
  rw [yP, inertia_eq_globalInertiaOf hy] at H2
  have := finite_quotient_gal_subgroupOf (globalInertiaOf G) fN; have := finite_quotient_gal_subgroupOf (globalInertiaOf G') fN
  let _ := Fintype.ofFinite (globalInertiaOf G ⧸ (Gal N).subgroupOf (globalInertiaOf G))
  let _ := Fintype.ofFinite (globalInertiaOf G' ⧸ (Gal N).subgroupOf (globalInertiaOf G'))
  have n0 : (G'.relIndex G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (rel_ne h)
  have k : ((∑ χ ∈ X, aC G χ : ℕ) : ℂ) * subgroupQuotientCard (globalInertiaOf G') N + (smQ (globalInertiaOf G') N (iOf N (jp p).P) : ℕ) =
      (smQ (globalInertiaOf G) N (iOf N (jp p).P) : ℕ) := by
    refine mul_right_cancel₀ n0 ?_
    rw [add_mul, mul_assoc, ← Nat.cast_mul (subgroupQuotientCard _ _), ← cs, Nat.cast_sum, Finset.sum_mul, Finset.sum_congr rfl a1]
    simp only [quotientSum_eq_sum_out, finsum_eq_sum_of_fintype] at s1 ⊢
    replace s1 := s1.trans (Finset.sum_congr rfl fun q _ => if_pos q.out.2)
    push_cast
    rw [← s1, Finset.sum_comm, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, orth' h hX q.out.2, Finset.sum_const, hX.2]
    split_ifs <;> simp
  have k' : ((∑ χ ∈ X, aC G χ : ℕ) : ℤ) * subgroupQuotientCard (globalInertiaOf G') N + (smQ (globalInertiaOf G') N (iOf N (jp p).P) : ℕ) =
      (smQ (globalInertiaOf G) N (iOf N (jp p).P) : ℕ) := by exact_mod_cast k
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (subgroupQuotientCard_ne_zero (globalInertiaOf G') fN)) ?_
  rw [Nat.cast_mul] at H1
  linear_combination H1 - H2 - k'

theorem card_s {G' G : Subgroup (PadicHodge.Γ p)} {s : Finset (PadicHodge.Γ p)} (h1 : ∀ g ∈ s, g ∈ G)
    (h2 : ∀ g ∈ G, ∃! x, x ∈ s ∧ x⁻¹ * g ∈ G') : s.card = G'.relIndex G := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun a : s => (QuotientGroup.mk ⟨a.1, h1 _ a.2⟩ : G ⧸ G'.subgroupOf G)) ⟨fun a b e => ?_, fun q => ?_⟩)
  · exact Subtype.ext ((h2 b (h1 _ b.2)).unique ⟨a.2, (QuotientGroup.eq (s := G'.subgroupOf G)).1 e⟩
      ⟨b.2, by rw [inv_mul_cancel]; exact one_mem _⟩)
  · induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := h2 g g.2
      exact ⟨⟨a, a1⟩, QuotientGroup.eq.2 a2⟩

theorem aC_tr (G' G : Subgroup (PadicHodge.Γ p)) (X : Finset (G →* ℂˣ)) (s : Finset (PadicHodge.Γ p)) (z : Qp p) (j e : ℕ)
    (hv : Valued.v (p : (pt G).K) = exp (-(e : ℤ))) (h : IsTotallyRamifiedOpenSubgroup G' G) (hX : IsDual G' G X)
    (h1 : ∀ g ∈ s, g ∈ G) (h2 : ∀ g ∈ G, ∃! x, x ∈ s ∧ x⁻¹ * g ∈ G') (hz : ∀ g ∈ G', g z = z) (z1 : ‖z‖ ≤ 1)
    (hj : j * G'.relIndex G ≤ ∑ χ ∈ X, aC G χ) : ‖∑ g ∈ s, g z‖ ^ e ≤ ‖(p : Qp p)‖ ^ j := by
  have hG : IsOpen (G : Set (PadicHodge.Γ p)) := Subgroup.isOpen_mono h.2.1 h.1
  have eG := kOf_spec hG
  obtain ⟨k', l, fd, hy⟩ := (trans p).exact (jp p).P (jp p).j (kOf G) (jp p).ind (kOf_fd G) G'
    (eG.symm ▸ h.2.1) h.1
  let y := ptP k' fd (jp p).P (jp p).max
  have hl : (pt G).IsLocalExtension y := ⟨l, rfl⟩
  obtain ⟨ε, he⟩ := ClassFieldsTheory.LT.exists_emb (y := pt G) (jp p).ind
  obtain ⟨ε', he'⟩ := ClassFieldsTheory.LT.exists_emb (y := y) (jp p).ind
  have es := emb_sum he he' hl s (fun g a => show g ∈ localGaloisComap _ (kOf G) _ from eG.symm ▸ h1 g a) fun g a => by
    have := h2 g (eG ▸ a)
    rwa [← hy] at this
  obtain ⟨b, rfl⟩ : z ∈ ε'.fieldRange := ClassFieldsTheory.LT.mem_of_fix he'.2.1 ε'.fieldRange (fun a => ⟨a, rfl⟩) fun γ H =>
    hz γ (hy ▸ (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes he').2 fun a => H _ ⟨a, rfl⟩)
  have t := tr_val hl (n := G'.relIndex G) (fun f hf a => ?_) (nPsi_eq_relIndex_mul_add_sum h hX hl hy) hj (ClassFieldsTheory.LA.le_of he'.2.1 z1)
  · have p0 : (p : (pt G).K) ≠ 0 := fun c => by rw [c, map_zero] at hv; exact exp_ne_zero hv.symm
    have := norm_le he.2.1 (a := (pt G).tr y b ^ e / p ^ j) (by
      rw [map_div₀, map_pow, map_pow, hv, div_le_one₀ (pow_pos (zero_lt_iff.2 exp_ne_zero) _)]
      refine (pow_le_pow_left' t e).trans ?_
      rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul] <;> simp [mul_comm])
    have q0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rwa [map_div₀, map_pow, map_pow, map_natCast, (es b).1, norm_div, norm_pow, norm_pow,
      div_le_one (pow_pos q0 _)] at this
  · by_cases a0 : a = 0
    · rw [a0, map_zero, map_zero, map_zero, zero_pow (rel_ne h)]
    rw [← valuation_norm_eq_of_totallyRamified hl (fun w hw => ?_) ((map_ne_zero f).2 a0), ← map_pow, ← card_s h1 h2]
    · refine congrArg _ (ε.injective ?_)
      rw [(es _).2, ClassFieldsTheory.LT.emb_comp he he' l ((WeilDeligneTheory.F.isExt_iff l).1 hf), map_pow, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun g a => (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes he).1 (show g ∈ localGaloisComap _ (kOf G) _ from eG.symm ▸ h1 g a) _
    · have d := W_le_D _ hw
      obtain ⟨i, i1, i2, i3⟩ := h.2.2 _ (mem_of_D hG d)
      refine ⟨res _ i, ⟨((trans p).ine _ _ i (jp p).ind).2 i2, (mem_loc eG).1 i1⟩, ?_⟩
      have := (mem_loc hy).1 i3
      rwa [map_mul, map_inv, res_pre d.1] at this

end PhiModuleTheory.X.ArtinConductorTrace

theorem PhiModuleTheory.X.ramAll (p : ℕ) [Fact p.Prime] : PhiModuleTheory.X.RamificationDataExist p := PhiModuleTheory.X.RamificationData.ram_of PhiModuleTheory.X.ArtinConductorTrace.aC_res PhiModuleTheory.X.ArtinConductorTrace.aC_tr
end
