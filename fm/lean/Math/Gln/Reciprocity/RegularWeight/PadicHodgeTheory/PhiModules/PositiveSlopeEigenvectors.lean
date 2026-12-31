import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
section

namespace PhiModuleTheory.C
namespace PositiveSlopeEigenvectors₂
open PadicHodge Ideal AnnulusPeriodRelation

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C : Type} [CommRing C] [Algebra ℤ_[p] C]
  {F : Type} [NontriviallyNormedField F] {al : Fl p →+* F} {A : AnnulusRings p F} {w : C}

theorem a1_le (u : A.B) : ‖A.a1 u‖ ≤ ‖u‖ := by
  rw [A.nm u]; exact le_max_left _ _

theorem a2_le (u : A.B) : ‖A.a2 u‖ ≤ ‖u‖ := by
  rw [A.nm u]; exact le_max_right _ _

theorem norm_frobenius_le_of_le_one (u : A.B) (h : ‖u‖ ≤ 1) : ‖A.fa u‖ ≤ ‖u‖ := by
  have e : ‖A.fa u‖ = ‖A.a2 u‖ ^ p := A.nφ _
  rw [e]
  exact (pow_le_of_le_one (norm_nonneg _) ((a2_le u).trans h)
    (Fact.out : p.Prime).ne_zero).trans (a2_le u)

theorem frobenius_teichmuller₂ (c : F) : A.fa (A.tm c) = A.a1 (A.tm (c ^ p)) := A.φtm c
theorem frobenius_uniformizer : A.fa A.π = A.a1 A.π := A.φπ

theorem phi_i (a : Ainf p) : (mφ p C).B (rB p C (iR p C a)) = rB p C (iR p C (φA a)) := by
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl

theorem phi_w (a : C) : (mφ p C).B (rB p C (aR p C a)) = rB p C (aR p C a) := by
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem rel_pow {K : Kappa al A C w} {b : A.B1} {y : BmaxPlusWithCoefficients p C} (h : IsKappaValue K b y) (n : ℕ) :
    IsKappaValue K (b ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using rel_one
  | succ n ih => simpa [pow_succ] using rel_mul ih h

def Good (K : Kappa al A C w) (i0 : BmaxPlusWithCoefficients p C →+* BdRPlusWithCoefficients p C) (ι : A.B →+* BdRPlusWithCoefficients p C) (g : A.B) : Prop :=
  ∃ y z, IsKappaValue K (A.a1 g) y ∧ IsKappaValue K (A.fa g) z ∧ (mφ p C).B y = z ∧ i0 y = ι g

def GoodSub (K : Kappa al A C w) (i0 : BmaxPlusWithCoefficients p C →+* BdRPlusWithCoefficients p C) (ι : A.B →+* BdRPlusWithCoefficients p C) : Subring A.B where
  carrier := {g | Good K i0 ι g}
  mul_mem' := by
    rintro a b ⟨y, z, h1, h2, h3, h4⟩ ⟨y', z', h1', h2', h3', h4'⟩
    refine ⟨y * y', z * z', ?_, ?_, by rw [map_mul, h3, h3'], by rw [map_mul, map_mul, h4, h4']⟩
    · rw [map_mul]; exact rel_mul h1 h1'
    · rw [map_mul]; exact rel_mul h2 h2'
  add_mem' := by
    rintro a b ⟨y, z, h1, h2, h3, h4⟩ ⟨y', z', h1', h2', h3', h4'⟩
    refine ⟨y + y', z + z', ?_, ?_, by rw [map_add, h3, h3'], by rw [map_add, map_add, h4, h4']⟩
    · rw [map_add]; exact rel_add h1 h1'
    · rw [map_add]; exact rel_add h2 h2'
  neg_mem' := by
    rintro a ⟨y, z, h1, h2, h3, h4⟩
    refine ⟨-y, -z, ?_, ?_, by rw [map_neg, h3], by rw [map_neg, map_neg, h4]⟩
    · rw [map_neg]; exact rel_neg h1
    · rw [map_neg]; exact rel_neg h2
  one_mem' := ⟨1, 1, by rw [map_one]; exact rel_one, by rw [map_one]; exact rel_one, map_one _,
    by rw [map_one, map_one]⟩
  zero_mem' := ⟨0, 0, by rw [map_zero]; exact rel_zero, by rw [map_zero]; exact rel_zero,
    map_zero _, by rw [map_zero, map_zero]⟩

variable {K : Kappa al A C w} {i0 : BmaxPlusWithCoefficients p C →+* BdRPlusWithCoefficients p C} {ι : A.B →+* BdRPlusWithCoefficients p C}

theorem teichmuller_mem_goodSub (hi : IsIota p C i0) (hι : IsDeRhamMap al A C w ι) (x : Fl p) :
    A.tm (al x) ∈ GoodSub K i0 ι := by
  refine ⟨_, rB p C (iR p C (PadicHodge.tm (x ^ p))), isKappaValue_teichmuller x, ?_, ?_, ?_⟩
  · rw [frobenius_teichmuller₂, ← map_pow]; exact isKappaValue_teichmuller _
  · rw [phi_i, frobenius_teichmuller_ainf₂]
  · rw [hi.1, hι.tm]

theorem good_pi (hi : IsIota p C i0) (hι : IsDeRhamMap al A C w ι) : (A.π : A.B) ∈ GoodSub K i0 ι := by
  refine ⟨_, _, rel_pi, ?_, phi_w w, ?_⟩
  · rw [frobenius_uniformizer]; exact rel_pi
  · rw [hi.1, hι.π]

theorem good_pi' (hi : IsIota p C i0) (hι : IsDeRhamMap al A C w ι) :
    ((A.π⁻¹ : A.Bˣ) : A.B) ∈ GoodSub K i0 ι := by
  obtain ⟨y, hy⟩ := rel_pi' (K := K)
  have e1 : A.a1 A.π * A.a1 (A.π⁻¹ : A.Bˣ) = 1 := by rw [← map_mul]; simp
  have e2 : A.fa (A.π⁻¹ : A.Bˣ) = A.a1 (A.π⁻¹ : A.Bˣ) := by
    have e3 : A.fa (A.π⁻¹ : A.Bˣ) * A.a1 A.π = 1 := by
      rw [← frobenius_uniformizer, ← map_mul]; simp
    calc A.fa (A.π⁻¹ : A.Bˣ) = A.fa (A.π⁻¹ : A.Bˣ) * (A.a1 A.π * A.a1 (A.π⁻¹ : A.Bˣ)) := by
          rw [e1, mul_one]
      _ = _ := by rw [← mul_assoc, e3, one_mul]
  have e4 : rB p C (aR p C w) * y = 1 := rel_uniq (e1 ▸ rel_mul rel_pi hy) rel_one
  refine ⟨y, y, hy, e2 ▸ hy, ?_, ?_⟩
  · have e5 := congrArg (mφ p C).B e4
    rw [map_mul, phi_w, map_one] at e5
    calc (mφ p C).B y = (mφ p C).B y * (rB p C (aR p C w) * y) := by rw [e4, mul_one]
      _ = (rB p C (aR p C w) * (mφ p C).B y) * y := by ring
      _ = y := by rw [e5, one_mul]
  · have e6 := congrArg i0 e4
    rw [map_mul, hi.1, ← hι.π, map_one] at e6
    have e7 : ι A.π * ι (A.π⁻¹ : A.Bˣ) = 1 := by rw [← map_mul]; simp
    calc i0 y = (ι A.π * ι (A.π⁻¹ : A.Bˣ)) * i0 y := by rw [e7, one_mul]
      _ = (ι A.π * i0 y) * ι (A.π⁻¹ : A.Bˣ) := by ring
      _ = _ := by rw [e6, one_mul]

theorem good_zpow (hi : IsIota p C i0) (hι : IsDeRhamMap al A C w ι) (i : ℤ) :
    ((A.π ^ i : A.Bˣ) : A.B) ∈ GoodSub K i0 ι := by
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact pow_mem (good_pi hi hι) _
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem (good_pi' hi hι) _

theorem digitSum_mem_goodSub (hal : IsTilt al) (hi : IsIota p C i0) (hι : IsDeRhamMap al A C w ι) (x : ℤ →₀ F)
    (hx : ∀ i, ‖x i‖ ≤ 1) : A.ds x ∈ GoodSub K i0 ι := by
  refine Subring.sum_mem _ fun i _ => mul_mem ?_ (good_zpow hi hι i)
  obtain ⟨y, hy⟩ := hal.2 _ (hx i)
  rw [← hy]
  exact teichmuller_mem_goodSub hi hι y

theorem main (hM : T.AmaxCoefficientProperties p C) (hD : T.DeRhamRingEmbedding p C) (hi : IsIota p C i0) (hι : IsDeRhamMap al A C w ι)
    {f : A.B} (hap : ∀ ε : ℝ, 0 < ε → ∃ g ∈ GoodSub K i0 ι, ‖f - g‖ < ε) {d : ℕ}
    (hf : A.fa f = A.pw d * A.a1 f) : ∃ y, IsKappaValue K (A.a1 f) y ∧
      (mφ p C).B y = rB p C (aR p C w) ^ d * y ∧ i0 y = ι f := by
  have hmem : A.a1 f ∈ K.P := by
    have : A.a1 f ∈ closure (K.P : Set A.B1) := Metric.mem_closure_iff.2 fun ε h => by
      obtain ⟨g, ⟨y, z, h1, _⟩, hg⟩ := hap ε h
      refine ⟨A.a1 g, h1.choose, ?_⟩
      rw [dist_eq_norm, ← map_sub]
      exact lt_of_le_of_lt (a1_le _) hg
    rwa [K.cl.closure_eq] at this
  have hy : IsKappaValue K (A.a1 f) (K.κ ⟨_, hmem⟩) := ⟨hmem, rfl⟩
  generalize K.κ ⟨_, hmem⟩ = y at hy
  have hpw : IsKappaValue K (A.pw d) (rB p C (aR p C w) ^ d) := by
    have : A.pw d = A.a1 A.π ^ d := by
      simp [AnnulusRings.pw, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
    rw [this]
    exact rel_pow rel_pi d
  have hz' : IsKappaValue K (A.fa f) (rB p C (aR p C w) ^ d * y) := hf ▸ rel_mul hpw hy
  refine ⟨y, hy, sub_eq_zero.1 (eq_zero_of_forall_padicFiltration_mem hM fun m => ?_), sub_eq_zero.1 (d_zero hD fun κ m => ?_)⟩
  · obtain ⟨ε, h0, hε⟩ := rel_small (K := K) m
    obtain ⟨g, ⟨y', z', r1, r2, r3, _⟩, hg⟩ := hap (min ε 1) (lt_min h0 one_pos)
    have hg1 := hg.trans_le (min_le_left _ _)
    have hg2 := hg.le.trans (min_le_right _ _)
    have s1 : IsPowMultipleOfAmax p C m (y - y') := hε _ _ (rel_sub hy r1) (by
      rw [← map_sub]; exact lt_of_le_of_lt (a1_le _) hg1)
    have s2 : IsPowMultipleOfAmax p C m (rB p C (aR p C w) ^ d * y - z') := hε _ _ (rel_sub hz' r2) (by
      rw [← map_sub]; exact lt_of_le_of_lt (norm_frobenius_le_of_le_one _ hg2) hg1)
    have := padicFiltration_add_mem (padicFiltration_frobenius_mem s1) (padicFiltration_neg_mem s2)
    convert this using 1
    rw [map_sub, r3]; ring
  · obtain ⟨ε, h0, hε⟩ := rel_small (K := K) (m + κ)
    obtain ⟨ε', h0', hε'⟩ := hι.cont κ m
    obtain ⟨g, ⟨y', z', r1, _, _, r4⟩, hg⟩ := hap (min ε ε') (lt_min h0 h0')
    have s1 : IsPowMultipleOfAmax p C (m + κ) (y - y') := hε _ _ (rel_sub hy r1) (by
      rw [← map_sub]; exact lt_of_le_of_lt (a1_le _) (hg.trans_le (min_le_left _ _)))
    have s3 := hε' (g - f) (by
      rw [norm_sub_rev]; exact hg.trans_le (min_le_right _ _))
    have := deRhamSmall_add (deRhamSmall_map_of_padicFiltration_mem i0 hi s1) s3
    convert this using 1
    rw [map_sub, map_sub, r4]; ring

end PositiveSlopeEigenvectors₂

open PadicHodge in
theorem tBrid (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] (_h1 : T.AnnulusIndexTheory p F) (h2 : T.PositiveSlopeIntegralDigitSums p F) : T.AnnulusPeriodComparison p F := by
  intro al A C _ _ w ι hal hc ⟨K⟩ hι
  obtain ⟨i0, hi, he⟩ := (PadicHodge.drs (p := p) C hc).iota
  refine ⟨K.P.comap A.a1, K.κ.comp (A.a1.restrict _ K.P fun x hx => hx), fun d f hd hf => ?_⟩
  obtain ⟨y, ⟨hm, rfl⟩, e1, e2⟩ := PositiveSlopeEigenvectors₂.main (K := K) (PadicHodge.max (p := p) C hc)
    (PadicHodge.drs (p := p) C hc) hi hι (f := f) (fun ε h => by
      obtain ⟨x, hx, hε⟩ := h2 A d f (by exact_mod_cast hd) hf ε h
      exact ⟨_, PositiveSlopeEigenvectors₂.digitSum_mem_goodSub hal hi hι x hx, hε⟩) hf
  exact ⟨hm, e1, by rw [← he]; exact e2⟩

end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
namespace XiDivisibilityLimit
open PadicHodge Ideal

theorem gen_lim {R : Type} [CommRing R] (c : R) (hc : IsPrecomplete (span {c}) R) (f : ℕ → R)
    (h : ∀ n, c ^ n ∣ f (n + 1) - f n) : ∃ L, ∀ n, c ^ n ∣ L - f n := by
  have hle : ∀ m n, m ≤ n → c ^ m ∣ f n - f m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have := dvd_add ih ((pow_dvd_pow c hn).trans (h n))
      simpa using this
  obtain ⟨L, hL⟩ := hc.prec (f := f) (fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
    simpa using (dvd_neg.2 (hle m n hmn)))
  refine ⟨L, fun n => ?_⟩
  have := hL n
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton] at this
  simpa using dvd_neg.2 this

variable {p : ℕ} [Fact p.Prime]

theorem bd : T.BdRPlusProperties p := PadicHodge.bdRPlusProperties_of_max_deRham PadicHodge.max PadicHodge.drs

theorem unit_of_th (y : BdRPlus p) (h : thD p y ≠ 0) : IsUnit y := by
  obtain ⟨hd, hv, hi⟩ := (bd (p := p)).dom
  by_contra hu
  have h1 : y ∈ IsLocalRing.maximalIdeal (BdRPlus p) := (IsLocalRing.mem_maximalIdeal _).2 hu
  rw [hi.maximalIdeal_eq, ← (bd (p := p)).ker] at h1
  exact h h1

theorem th_p : thD p (p : BdRPlus p) ≠ 0 := by
  rw [map_natCast]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem th_xi : thD p (aD p (xi p)) = 0 := by
  have : aD p (xi p) ∈ RingHom.ker (thD p) := by
    rw [(bd (p := p)).ker]; exact mem_span_singleton_self _
  exact this

theorem deRham_xi_eq_sub_teichmuller : aD p (xi p) = (p : BdRPlus p) - aD p (tm (pb p)) := by
  simp [xi, map_sub, map_natCast]

noncomputable def PrimeUnitBdRPlus : (BdRPlus p)ˣ := (unit_of_th (p : BdRPlus p) th_p).unit
noncomputable def PFlatUnitBdRPlus : (BdRPlus p)ˣ := (unit_of_th (aD p (tm (pb p))) (by
  have h := congrArg (thD p) (deRham_xi_eq_sub_teichmuller (p := p))
  rw [th_xi, map_sub] at h
  intro h2
  rw [h2, sub_zero] at h
  exact th_p h.symm)).unit

@[simp] theorem coe_PU_eq_p : ((PrimeUnitBdRPlus : (BdRPlus p)ˣ) : BdRPlus p) = p := rfl
@[simp] theorem coe_QU_eq_aD_teichmuller : ((PFlatUnitBdRPlus : (BdRPlus p)ˣ) : BdRPlus p) = aD p (tm (pb p)) := rfl

def MemAinfPowAddXiPow (κ : ℕ) (e : ℤ) (y : BdRPlus p) : Prop :=
  ∃ r d, y = ((PrimeUnitBdRPlus ^ e : (BdRPlus p)ˣ) : BdRPlus p) * aD p r + aD p (xi p) ^ κ * d

theorem small_iff_memAinfPowAddXiPow {κ m : ℕ} {y : BdRPlus p} : SmP κ m y ↔ MemAinfPowAddXiPow κ m y := by
  unfold SmP MemAinfPowAddXiPow
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, coe_PU_eq_p]

theorem memAinfPowAddXiPow_add {κ e} {y z : BdRPlus p} (h : MemAinfPowAddXiPow κ e y) (h' : MemAinfPowAddXiPow κ e z) : MemAinfPowAddXiPow κ e (y + z) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨r', d', rfl⟩ := h'
  exact ⟨r + r', d + d', by rw [map_add]; ring⟩

theorem memAinfPowAddXiPow_neg {κ e} {y : BdRPlus p} (h : MemAinfPowAddXiPow κ e y) : MemAinfPowAddXiPow κ e (-y) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨-r, -d, by rw [map_neg]; ring⟩

theorem memAinfPowAddXiPow_sub {κ e} {y z : BdRPlus p} (h : MemAinfPowAddXiPow κ e y) (h' : MemAinfPowAddXiPow κ e z) : MemAinfPowAddXiPow κ e (y - z) := by
  rw [sub_eq_add_neg]; exact memAinfPowAddXiPow_add h (memAinfPowAddXiPow_neg h')

theorem memAinfPowAddXiPow_zero {κ e} : MemAinfPowAddXiPow κ e (0 : BdRPlus p) := ⟨0, 0, by simp⟩

theorem memAinfPowAddXiPow_sum {κ e} {ι : Type} (s : Finset ι) (f : ι → BdRPlus p) (h : ∀ i ∈ s, MemAinfPowAddXiPow κ e (f i)) :
    MemAinfPowAddXiPow κ e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memAinfPowAddXiPow_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memAinfPowAddXiPow_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem memAinfPowAddXiPow_mul {κ e e'} {y z : BdRPlus p} (h : MemAinfPowAddXiPow κ e y) (h' : MemAinfPowAddXiPow κ e' z) :
    MemAinfPowAddXiPow κ (e + e') (y * z) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨r', d', rfl⟩ := h'
  refine ⟨r * r', d * (((PrimeUnitBdRPlus ^ e' : (BdRPlus p)ˣ) : BdRPlus p) * aD p r') +
    ((PrimeUnitBdRPlus ^ e : (BdRPlus p)ˣ) : BdRPlus p) * aD p r * d' + aD p (xi p) ^ κ * d * d', ?_⟩
  rw [map_mul, zpow_add, Units.val_mul]
  ring

theorem memAinfPowAddXiPow_mono {κ} {e e' : ℤ} {y : BdRPlus p} (he : e ≤ e') (h : MemAinfPowAddXiPow κ e' y) : MemAinfPowAddXiPow κ e y := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, e' = e + t := ⟨(e' - e).toNat, by omega⟩
  obtain ⟨r, d, rfl⟩ := h
  refine ⟨(p : Ainf p) ^ t * r, d, ?_⟩
  rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, coe_PU_eq_p, map_mul, map_pow,
    map_natCast]
  ring

theorem memAinfPowAddXiPow_ainf {κ} (a : Ainf p) : MemAinfPowAddXiPow κ 0 (aD p a) := ⟨a, 0, by simp⟩

theorem smZ_PU_zpow {κ} (e : ℤ) : MemAinfPowAddXiPow κ e (((PrimeUnitBdRPlus ^ e : (BdRPlus p)ˣ) : BdRPlus p)) := ⟨1, 0, by simp⟩

theorem memAinfPowAddXiPow_xi_pow_mul {κ} (e : ℤ) (d : BdRPlus p) : MemAinfPowAddXiPow κ e (aD p (xi p) ^ κ * d) := ⟨0, d, by simp⟩

noncomputable def vv : BdRPlus p := aD p (xi p) * ((PrimeUnitBdRPlus⁻¹ : (BdRPlus p)ˣ) : BdRPlus p)

theorem coe_QU_mul_PU_inv_eq_one_sub : ((PFlatUnitBdRPlus * PrimeUnitBdRPlus⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) = 1 - vv := by
  have h : ((PrimeUnitBdRPlus : (BdRPlus p)ˣ) : BdRPlus p) * ((PrimeUnitBdRPlus⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) = 1 := by simp
  rw [vv, deRham_xi_eq_sub_teichmuller, Units.val_mul, coe_QU_eq_aD_teichmuller]
  rw [coe_PU_eq_p] at h
  linear_combination h

theorem vv_pow_eq_xi_pow_mul (l : ℕ) : (vv : BdRPlus p) ^ l =
    aD p (xi p) ^ l * ((PrimeUnitBdRPlus ^ (-(l : ℤ)) : (BdRPlus p)ˣ) : BdRPlus p) := by
  rw [vv, mul_pow, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

theorem smZ_neg_vv_pow (κ l : ℕ) : MemAinfPowAddXiPow κ (-(κ : ℤ)) ((vv : BdRPlus p) ^ l) := by
  rw [vv_pow_eq_xi_pow_mul]
  rcases le_total l κ with h | h
  · refine memAinfPowAddXiPow_mono (e' := -(l : ℤ)) (by omega) ?_
    exact ⟨xi p ^ l, 0, by rw [map_pow]; ring⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_assoc]
    exact memAinfPowAddXiPow_xi_pow_mul _ _

def Gd (κ : ℕ) (y : BdRPlus p) : Prop :=
  ∃ (g : Polynomial (Ainf p)) (d : BdRPlus p), y = g.eval₂ (aD p) vv + aD p (xi p) ^ κ * d

theorem isXiOverPPolynomialModPow_mul {κ} {y z : BdRPlus p} (h : Gd κ y) (h' : Gd κ z) : Gd κ (y * z) := by
  obtain ⟨g, d, rfl⟩ := h
  obtain ⟨g', d', rfl⟩ := h'
  refine ⟨g * g', d * (g'.eval₂ (aD p) vv) + g.eval₂ (aD p) vv * d' +
    aD p (xi p) ^ κ * d * d', ?_⟩
  rw [Polynomial.eval₂_mul]
  ring

theorem smZ_neg_of_gd {κ} {y : BdRPlus p} (h : Gd κ y) : MemAinfPowAddXiPow κ (-(κ : ℤ)) y := by
  obtain ⟨g, d, rfl⟩ := h
  refine memAinfPowAddXiPow_add ?_ (memAinfPowAddXiPow_xi_pow_mul _ _)
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [Polynomial.eval₂_add]; exact memAinfPowAddXiPow_add hf hg
  | monomial l a =>
    rw [Polynomial.eval₂_monomial]
    simpa using memAinfPowAddXiPow_mul (memAinfPowAddXiPow_ainf a) (smZ_neg_vv_pow κ l)

theorem isXiOverPPolynomialModPow_one {κ} : Gd κ (1 : BdRPlus p) := ⟨1, 0, by simp⟩

noncomputable def PFlatDivPrimeUnit : (BdRPlus p)ˣ := PFlatUnitBdRPlus * PrimeUnitBdRPlus⁻¹

theorem gd_coe_UU {κ} : Gd κ ((PFlatDivPrimeUnit : (BdRPlus p)ˣ) : BdRPlus p) :=
  ⟨1 - Polynomial.X, 0, by rw [PFlatDivPrimeUnit, coe_QU_mul_PU_inv_eq_one_sub]; simp⟩

theorem gd_coe_UU_inv {κ} : Gd κ (((PFlatDivPrimeUnit⁻¹ : (BdRPlus p)ˣ)) : BdRPlus p) := by
  refine ⟨∑ l ∈ Finset.range κ, Polynomial.X ^ l,
    ((PrimeUnitBdRPlus ^ (-(κ : ℤ)) : (BdRPlus p)ˣ) : BdRPlus p) * ((PFlatDivPrimeUnit⁻¹ : (BdRPlus p)ˣ) : BdRPlus p), ?_⟩
  have h1 : ((PFlatDivPrimeUnit⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * (1 - vv) = 1 := by
    rw [← coe_QU_mul_PU_inv_eq_one_sub]; exact (PFlatDivPrimeUnit (p := p)).inv_mul
  have h2 := geom_sum_mul_neg (vv : BdRPlus p) κ
  have h3 : (Polynomial.eval₂ (aD p) vv (∑ l ∈ Finset.range κ, (Polynomial.X : Polynomial (Ainf p)) ^ l)) =
      ∑ l ∈ Finset.range κ, (vv : BdRPlus p) ^ l := by
    simp [Polynomial.eval₂_finsetSum]
  rw [h3, ← mul_assoc, ← vv_pow_eq_xi_pow_mul]
  linear_combination (∑ l ∈ Finset.range κ, (vv : BdRPlus p) ^ l) * h1 - ((PFlatDivPrimeUnit⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * h2

theorem gd_coe_UU_zpow (κ : ℕ) (w : ℤ) : Gd κ (((PFlatDivPrimeUnit ^ w : (BdRPlus p)ˣ)) : BdRPlus p) := by
  have hn : ∀ (u : (BdRPlus p)ˣ), Gd κ (u : BdRPlus p) → ∀ n : ℕ, Gd κ (((u ^ n : (BdRPlus p)ˣ)) : BdRPlus p) := by
    intro u hu n
    induction n with
    | zero => simpa using isXiOverPPolynomialModPow_one
    | succ n ih => rw [pow_succ, Units.val_mul]; exact isXiOverPPolynomialModPow_mul ih hu
  obtain ⟨n, rfl | rfl⟩ := w.eq_nat_or_neg
  · simpa using hn _ gd_coe_UU n
  · simpa using hn _ gd_coe_UU_inv n

theorem small_teichmuller_pFlat_zpow (κ : ℕ) (w : ℤ) : MemAinfPowAddXiPow κ (w - κ) (((PFlatUnitBdRPlus ^ w : (BdRPlus p)ˣ)) : BdRPlus p) := by
  have h : (PFlatUnitBdRPlus : (BdRPlus p)ˣ) ^ w = PrimeUnitBdRPlus ^ w * PFlatDivPrimeUnit ^ w := by
    rw [PFlatDivPrimeUnit, mul_zpow, inv_zpow]
    simp [mul_comm]
  rw [h, Units.val_mul, sub_eq_add_neg]
  exact memAinfPowAddXiPow_mul (smZ_PU_zpow w) (smZ_neg_of_gd (gd_coe_UU_zpow κ w))

theorem tiltNorm_pFlat₂ : nF (pb p) = ‖(p : ℂ_[p])‖ := by
  unfold nF
  rw [(PadicHodge.fl1 (p := p)).pb]
  simp

theorem norm_prime_ne_zero : ‖(p : ℂ_[p])‖ ≠ 0 := by
  rw [norm_ne_zero_iff]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem pFlat_ne_zero₆ : pb p ≠ 0 := by
  intro h
  have := (PadicHodge.fl1 (p := p)).zero (pb p)
  exact norm_prime_ne_zero (tiltNorm_pFlat₂ (p := p) ▸ this.2 h)

theorem xi_coeff (κ : ℕ) : (xi p ^ κ).coeff 0 ≠ 0 := by
  have h1 : WittVector.constantCoeff (xi p) = - pb p := by
    simp [xi, map_sub, map_natCast, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  have h2 : (xi p ^ κ).coeff 0 = (- pb p) ^ κ := by
    rw [← h1, ← map_pow]; rfl
  rw [h2]
  exact pow_ne_zero _ (neg_ne_zero.2 pFlat_ne_zero₆)

theorem xi_dvd (κ : ℕ) (a : Ainf p) (h : aD p (xi p) ^ κ ∣ aD p a) : xi p ^ κ ∣ a := by
  obtain ⟨hd, -, hi⟩ := (bd (p := p)).dom
  induction κ generalizing a with
  | zero => simp
  | succ κ ih =>
    have h0 : thD p (aD p a) = 0 := by
      obtain ⟨d, hd'⟩ := h
      rw [hd', pow_succ, map_mul, map_mul, th_xi]; simp
    have h1 : θ p a = 0 := by
      have := (bd (p := p)).th_a a
      rw [h0] at this
      exact Subtype.ext this.symm
    have h2 : a ∈ span {xi p} := by
      rw [← (PadicHodge.ai (p := p)).ker]; exact h1
    obtain ⟨b, rfl⟩ := mem_span_singleton.1 h2
    have h3 : aD p (xi p) ^ κ ∣ aD p b := by
      obtain ⟨d, hd'⟩ := h
      refine ⟨d, mul_left_cancel₀ hi.ne_zero ?_⟩
      rw [← map_mul] at *
      rw [hd']; ring
    obtain ⟨c, rfl⟩ := ih b h3
    exact ⟨c, by ring⟩

theorem sep {κ : ℕ} {y : BdRPlus p} (h : ∀ m, SmP κ m y) : aD p (xi p) ^ κ ∣ y := by
  obtain ⟨r0, d0, h0⟩ := h 0
  simp only [pow_zero, one_mul] at h0
  have hs : ∀ m, ∃ r, xi p ^ κ ∣ r0 - (p : Ainf p) ^ m * r := by
    intro m
    obtain ⟨r, d, hm⟩ := h m
    refine ⟨r, xi_dvd κ _ ⟨d - d0, ?_⟩⟩
    rw [map_sub, map_mul, map_pow, map_natCast]
    linear_combination hm - h0
  have hc : xi p ^ κ ∣ r0 := by
    have hp : (p : Ainf p) ∈ J0 p := by
      rw [(PadicHodge.ai (p := p)).J]; exact subset_span (by simp)
    refine (PadicHodge.ai (p := p)).closed _ _ (xi_coeff κ) fun k => ?_
    obtain ⟨r, hr⟩ := hs k
    have := Submodule.add_mem_sup (mem_span_singleton.2 hr)
      ((J0 p ^ k).mul_mem_right r (pow_mem_pow hp k))
    simpa using this
  obtain ⟨c, rfl⟩ := hc
  refine ⟨aD p c + d0, ?_⟩
  rw [h0, map_mul, map_pow]
  ring

theorem exists_limit_of_smP_succ_sub (κ : ℕ) (z : ℕ → BdRPlus p) (h : ∀ m, SmP κ m (z (m + 1) - z m)) :
    ∃ y, ∀ m, SmP κ m (y - z m) := by
  choose a b hab using h
  obtain ⟨L, hL⟩ := gen_lim (p : Ainf p) WittVector.isAdicCompleteIdealSpanP.toIsPrecomplete
    (fun n => ∑ i ∈ Finset.range n, (p : Ainf p) ^ i * a i) (fun n => by
      simp only [Finset.sum_range_succ, add_sub_cancel_left]
      exact dvd_mul_right _ _)
  have hz : ∀ m, z m = z 0 + aD p (∑ i ∈ Finset.range m, (p : Ainf p) ^ i * a i) +
      aD p (xi p) ^ κ * ∑ i ∈ Finset.range m, b i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_mul, map_pow, map_natCast]
      linear_combination ih + hab m
  refine ⟨z 0 + aD p L, fun m => ?_⟩
  obtain ⟨c, hc⟩ := hL m
  refine ⟨c, -∑ i ∈ Finset.range m, b i, ?_⟩
  have := congrArg (aD p) hc
  rw [map_sub, map_mul, map_pow, map_natCast] at this
  linear_combination this - hz m

theorem lim_xi (y : ℕ → BdRPlus p) (h : ∀ κ, aD p (xi p) ^ κ ∣ y (κ + 1) - y κ) :
    ∃ Y, ∀ κ, aD p (xi p) ^ κ ∣ Y - y κ :=
  gen_lim _ (bd (p := p)).complete.toIsPrecomplete y h

end XiDivisibilityLimit
end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
namespace DeRhamDigitTerms
open PadicHodge Ideal XiDivisibilityLimit

variable {p : ℕ} [Fact p.Prime]

theorem exists_teichmuller_digit_step (a : Ainf p) : ∃ x b, a = tm x + (p : Ainf p) * b := by
  refine ⟨a.coeff 0, ?_⟩
  have h : a - tm (a.coeff 0) ∈ span {(p : Ainf p)} := by
    refine (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).2 ?_
    have : WittVector.constantCoeff (a - tm (a.coeff 0)) = 0 := by
      simp [map_sub, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    exact this
  obtain ⟨b, hb⟩ := mem_span_singleton.1 h
  exact ⟨b, by linear_combination hb⟩

theorem digits (a : Ainf p) (N : ℕ) : ∃ (x : ℕ → Fl p) (b : Ainf p),
    a = ∑ i ∈ Finset.range N, tm (x i) * (p : Ainf p) ^ i + (p : Ainf p) ^ N * b := by
  induction N with
  | zero => exact ⟨0, a, by simp⟩
  | succ N ih =>
    obtain ⟨x, b, h⟩ := ih
    obtain ⟨y, c, hb⟩ := exists_teichmuller_digit_step b
    refine ⟨Function.update x N y, c, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self,
      Finset.sum_congr rfl (g := fun i => tm (x i) * (p : Ainf p) ^ i) (fun i hi => by
        rw [Function.update_of_ne (Finset.mem_range.1 hi).ne])]
    rw [h, hb]
    ring

theorem tiltNorm_one : nF (1 : Fl p) = 1 := by
  have h0 : nF (1 : Fl p) ≠ 0 := fun h => one_ne_zero (((PadicHodge.fl1 (p := p)).zero 1).1 h)
  have h := (PadicHodge.fl1 (p := p)).mul 1 1
  rw [mul_one] at h
  exact (mul_eq_left₀ h0).1 h.symm

theorem exists_teichmuller_eq_mul_zpow (x : Fl p) (W : ℤ) (h : nF x ≤ ‖(p : ℂ_[p])‖ ^ W) :
    ∃ y, aD p (tm x) = aD p (tm y) * ((PFlatUnitBdRPlus ^ W : (BdRPlus p)ˣ) : BdRPlus p) := by
  obtain ⟨n, rfl | rfl⟩ := W.eq_nat_or_neg
  · have h1 : nF x ≤ nF (pb p ^ n) := by
      have : ∀ n : ℕ, nF (pb p ^ n) = ‖(p : ℂ_[p])‖ ^ n := by
        intro n
        induction n with
        | zero => simpa using tiltNorm_one
        | succ n ih => rw [pow_succ, (PadicHodge.fl1 (p := p)).mul, ih, tiltNorm_pFlat₂, pow_succ]
      rw [this]; simpa using h
    obtain ⟨y, rfl⟩ := ((PadicHodge.fl1 (p := p)).dvd _ _).2 h1
    refine ⟨y, ?_⟩
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, coe_QU_eq_aD_teichmuller, tm, map_mul, map_pow]
    ring
  · refine ⟨x * pb p ^ n, ?_⟩
    have h2 : ((PFlatUnitBdRPlus ^ (n : ℤ) : (BdRPlus p)ˣ) : BdRPlus p) * ((PFlatUnitBdRPlus ^ (-(n : ℤ)) : (BdRPlus p)ˣ) : BdRPlus p) = 1 := by
      rw [← Units.val_mul, ← zpow_add]; simp
    have h3 : aD p (tm (x * pb p ^ n)) = aD p (tm x) * ((PFlatUnitBdRPlus ^ (n : ℤ) : (BdRPlus p)ˣ) : BdRPlus p) := by
      simp only [zpow_natCast, Units.val_pow_eq_pow_val, coe_QU_eq_aD_teichmuller, tm, map_mul, map_pow]
    rw [h3]
    linear_combination (-aD p (tm x)) * h2

theorem term_gen (κ n i : ℕ) (c : Ainf p) (W : ℤ) :
    MemAinfPowAddXiPow κ (W + i - 2 * n - κ) (aD p c * ((PFlatUnitBdRPlus ^ W : (BdRPlus p)ˣ) : BdRPlus p) * (p : BdRPlus p) ^ i *
      (((PrimeUnitBdRPlus * PFlatUnitBdRPlus) ^ (-(n : ℤ)) : (BdRPlus p)ˣ) : BdRPlus p)) := by
  have h := memAinfPowAddXiPow_mul (memAinfPowAddXiPow_ainf (κ := κ) c) (memAinfPowAddXiPow_mul (small_teichmuller_pFlat_zpow κ (W - n)) (smZ_PU_zpow (κ := κ) ((i : ℤ) - n)))
  have hu : (PFlatUnitBdRPlus : (BdRPlus p)ˣ) ^ (W - n) * PrimeUnitBdRPlus ^ ((i : ℤ) - n) =
      PFlatUnitBdRPlus ^ W * PrimeUnitBdRPlus ^ (i : ℤ) * (PrimeUnitBdRPlus * PFlatUnitBdRPlus) ^ (-(n : ℤ)) := by
    rw [mul_zpow, zpow_sub, zpow_sub, zpow_neg, zpow_neg]
    ac_rfl
  rw [← Units.val_mul, hu] at h
  have he : (0 : ℤ) + (W - n - κ + ((i : ℤ) - n)) = W + i - 2 * n - κ := by ring
  rw [he] at h
  convert h using 1
  simp only [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, coe_PU_eq_p]
  ring

theorem cmp_real (x r q : ℝ) (i n : ℕ) (e : ℤ) (hr : 0 < r) (hq : 0 < q)
    (h : x * r ^ i ≤ (r * q) ^ n * q ^ e) (hc : r ^ ((n : ℤ) - i) ≤ q ^ ((n : ℤ) - i)) :
    x ≤ q ^ (e + 2 * n - i) := by
  have h1 : (r * q) ^ n * q ^ e = r ^ ((n : ℤ) - i) * q ^ ((n : ℤ) + e) * r ^ i := by
    rw [mul_pow, zpow_sub₀ hr.ne', zpow_add₀ hq.ne']
    simp only [zpow_natCast]
    field_simp
  rw [h1] at h
  have h2 := le_of_mul_le_mul_right h (pow_pos hr i)
  have h3 : q ^ (e + 2 * n - i) = q ^ ((n : ℤ) - i) * q ^ ((n : ℤ) + e) := by
    rw [← zpow_add₀ hq.ne']; congr 1; ring
  rw [h3]
  exact h2.trans (mul_le_mul_of_nonneg_right hc (zpow_nonneg hq.le _))

end DeRhamDigitTerms
end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
namespace DeRhamTermEstimate
open PadicHodge XiDivisibilityLimit DeRhamDigitTerms

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F]

noncomputable def zf (x : ℕ → F) (N : ℕ) : ℤ →₀ F :=
  Finsupp.onFinset ((Finset.range N).map Nat.castEmbedding)
    (fun i => if 0 ≤ i ∧ i < N then x i.toNat else 0) (by
      intro i hi
      have h : 0 ≤ i ∧ i < N := by
        by_contra h
        simp [h] at hi
      rw [Finset.mem_map]
      exact ⟨i.toNat, by simp only [Finset.mem_range]; omega, by simp; omega⟩)

theorem truncatedDigits_apply (x : ℕ → F) (N k : ℕ) (hk : k < N) : zf x N k = x k := by
  simp [zf, hk]

theorem dsum_zf_eq_sum_range {B : Type} [CommRing B] (t : F →*₀ B) (π : Bˣ) (x : ℕ → F) (N : ℕ) :
    teichmullerDigitSum t π (zf x N) = ∑ i ∈ Finset.range N, t (x i) * (π : B) ^ i := by
  unfold teichmullerDigitSum
  rw [Finsupp.sum_of_support_subset (zf x N) (s := (Finset.range N).map Nat.castEmbedding)
    Finsupp.support_onFinset_subset _ (by simp), Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [truncatedDigits_apply x N i (Finset.mem_range.1 hi)]

theorem side_bd (A : AnnulusRings p F) (al : Fl p →+* F) (j : Ainf p →+* A.B) (hal : IsTilt al)
    (hb : IsBase al A j) {R : Type} [NormedCommRing R] [IsUltrametricDist R] (a : A.B →+* R)
    (r : ℝ) (hr : 0 < r) (hn : ∀ f, ‖a f‖ ≤ ‖f‖)
    (ht : ∀ (c : F) (i : ℤ), ‖a (A.tm c * ((A.π ^ i : A.Bˣ) : A.B))‖ = ‖c‖ * r ^ i)
    (ho : ∀ (x : ℤ →₀ F) (i : ℤ), ‖x i‖ * r ^ i ≤ ‖a (teichmullerDigitSum A.tm A.π x)‖)
    (aa : Ainf p) (N : ℕ) (x : ℕ → Fl p) (b : Ainf p)
    (hab : aa = ∑ i ∈ Finset.range N, tm (x i) * (p : Ainf p) ^ i + (p : Ainf p) ^ N * b)
    (f : A.B) (n : ℕ) (hf : j aa = j ((p : Ainf p) * tm (pb p)) ^ n * f) (E : ℝ) (hfE : ‖f‖ ≤ E)
    (hN : r ^ N ≤ (r * ‖(p : ℂ_[p])‖) ^ n * E) (i : ℕ) (hi : i < N) :
    nF (x i) * r ^ i ≤ (r * ‖(p : ℂ_[p])‖) ^ n * E := by
  have hπ : j (p : Ainf p) = (A.π : A.B) := by
    rw [map_natCast, A.hp, hb.e, pow_one]
  have hs : j ((p : Ainf p) * tm (pb p)) ^ n =
      A.tm (al (pb p) ^ n) * ((A.π ^ (n : ℤ) : A.Bˣ) : A.B) := by
    rw [map_mul, hπ, hb.tm, mul_pow, map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    ring
  have hq : ‖al (pb p) ^ n‖ = ‖(p : ℂ_[p])‖ ^ n := by
    rw [norm_pow, hal.1, tiltNorm_pFlat₂]
  have h1 : ‖a (j aa)‖ ≤ (r * ‖(p : ℂ_[p])‖) ^ n * E := by
    rw [hf, map_mul, hs]
    refine (norm_mul_le _ _).trans ?_
    rw [ht, hq, zpow_natCast, mul_pow, mul_comm (‖(p : ℂ_[p])‖ ^ n)]
    exact mul_le_mul_of_nonneg_left ((hn f).trans hfE) (by positivity)
  have h2 : ‖a (j ((p : Ainf p) ^ N * b))‖ ≤ r ^ N := by
    have h3 : j ((p : Ainf p) ^ N) = A.tm 1 * ((A.π ^ (N : ℤ) : A.Bˣ) : A.B) := by
      rw [map_pow, hπ, map_one, one_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [map_mul, map_mul, h3]
    refine (norm_mul_le _ _).trans ?_
    rw [ht, norm_one, one_mul, zpow_natCast]
    exact mul_le_of_le_one_right (by positivity) ((hn _).trans (hb.le b))
  have h3 : teichmullerDigitSum A.tm A.π (zf (fun i => al (x i)) N) =
      j aa - j ((p : Ainf p) ^ N * b) := by
    rw [dsum_zf_eq_sum_range, hab, map_add, add_sub_cancel_right, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hb.tm, map_pow, hπ]
  have h4 := ho (zf (fun i => al (x i)) N) i
  rw [h3, truncatedDigits_apply _ _ _ hi, map_sub, hal.1, zpow_natCast] at h4
  have h5 : ∀ u v : R, ‖u - v‖ ≤ max ‖u‖ ‖v‖ := fun u v => by
    simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u (-v)
  exact h4.trans ((h5 _ _).trans (max_le h1 (h2.trans hN)))

theorem rho_le (A : AnnulusRings p F) (hρ : A.ρ ^ 3 = ‖(p : ℂ_[p])‖ ^ 2) :
    ‖(p : ℂ_[p])‖ ≤ A.ρ ∧ A.ρ ^ p ≤ ‖(p : ℂ_[p])‖ := by
  have q0 : 0 < ‖(p : ℂ_[p])‖ := lt_of_le_of_ne (norm_nonneg _) norm_prime_ne_zero.symm
  have q1 : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt
  have r0 := A.ρ0
  constructor
  · by_contra h
    rw [not_le] at h
    have h1 : A.ρ ^ 3 < ‖(p : ℂ_[p])‖ ^ 3 := pow_lt_pow_left₀ h r0.le (by norm_num)
    have h2 : ‖(p : ℂ_[p])‖ ^ 3 ≤ ‖(p : ℂ_[p])‖ ^ 2 := pow_le_pow_of_le_one q0.le q1.le (by norm_num)
    linarith
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    refine (pow_le_pow_of_le_one r0.le A.ρ1.le hp2).trans ?_
    refine (pow_le_pow_iff_left₀ (by positivity) q0.le (n := 3) (by norm_num)).1 ?_
    have h1 : (A.ρ ^ 2) ^ 3 = ‖(p : ℂ_[p])‖ ^ 4 := by
      rw [← pow_mul, mul_comm, pow_mul, hρ, ← pow_mul]
    rw [h1]
    exact pow_le_pow_of_le_one q0.le q1.le (by norm_num)

theorem key [IsUltrametricDist F] (A : AnnulusRings p F) (al : Fl p →+* F) (j : Ainf p →+* A.B)
    (hal : IsTilt al) (hb : IsBase al A j) (κ m n : ℕ) (aa : Ainf p) (f : A.B) (y : BdRPlus p)
    (hf : j aa = j ((p : Ainf p) * tm (pb p)) ^ n * f)
    (hfE : ‖f‖ ≤ ‖(p : ℂ_[p])‖ ^ ((m : ℤ) + κ))
    (hy : y = aD p aa * (((PrimeUnitBdRPlus * PFlatUnitBdRPlus) ^ (-(n : ℤ)) : (BdRPlus p)ˣ) : BdRPlus p)) : SmP κ m y := by
  obtain ⟨h1, h2⟩ := rho_le A hb.ρ
  have q0 : 0 < ‖(p : ℂ_[p])‖ := lt_of_le_of_ne (norm_nonneg _) norm_prime_ne_zero.symm
  have r0 := A.ρ0
  have r1 := A.ρ1
  have s0 : 0 < A.ρ ^ p := pow_pos r0 _
  have s1 : A.ρ ^ p < 1 := pow_lt_one₀ r0.le r1 (Fact.out : p.Prime).ne_zero
  have E0 : 0 < ‖(p : ℂ_[p])‖ ^ ((m : ℤ) + κ) := zpow_pos q0 _
  obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one
    (mul_pos (pow_pos (mul_pos r0 q0) n) E0) r1
  obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one
    (mul_pos (pow_pos (mul_pos s0 q0) n) E0) s1
  obtain ⟨N, hNa, hNb, hNc⟩ : ∃ N, N1 ≤ N ∧ N2 ≤ N ∧ m + 2 * n + κ ≤ N :=
    ⟨max (max N1 N2) (m + 2 * n + κ), by omega, by omega, by omega⟩
  have hN1' := (pow_le_pow_of_le_one r0.le r1.le hNa).trans hN1.le
  have hN2' := (pow_le_pow_of_le_one s0.le s1.le hNb).trans hN2.le
  obtain ⟨x, b, hab⟩ := digits aa N
  have hbd : ∀ i, i < N → nF (x i) ≤ ‖(p : ℂ_[p])‖ ^ ((m : ℤ) + κ + 2 * n - i) := by
    intro i hi
    rcases le_total i n with hin | hin
    · refine cmp_real _ (A.ρ ^ p) _ i n _ s0 q0
        (side_bd A al j hal hb A.a1 _ s0 (fun f => by rw [A.nm]; exact le_max_left _ _)
          A.term1 A.orth1 aa N x b hab f n hf _ hfE hN2' i hi) ?_
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hin
      have : (n : ℤ) - i = t := by omega
      rw [this, zpow_natCast, zpow_natCast]
      exact pow_le_pow_left₀ s0.le h2 _
    · refine cmp_real _ A.ρ _ i n _ r0 q0
        (side_bd A al j hal hb A.a2 _ r0 (fun f => by rw [A.nm]; exact le_max_right _ _)
          A.term2 A.orth2 aa N x b hab f n hf _ hfE hN1' i hi) ?_
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hin
      have : (n : ℤ) - i = -(t : ℤ) := by omega
      rw [this, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos q0 _) (pow_le_pow_left₀ q0.le h1 _)
  have hexp : y = ∑ i ∈ Finset.range N, aD p (tm (x i)) * (p : BdRPlus p) ^ i *
        (((PrimeUnitBdRPlus * PFlatUnitBdRPlus) ^ (-(n : ℤ)) : (BdRPlus p)ˣ) : BdRPlus p) +
      aD p b * (p : BdRPlus p) ^ N * (((PrimeUnitBdRPlus * PFlatUnitBdRPlus) ^ (-(n : ℤ)) : (BdRPlus p)ˣ) : BdRPlus p) := by
    rw [hy, hab, map_add, map_sum, add_mul, Finset.sum_mul, map_mul, map_pow, map_natCast]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_natCast]
    · ring
  rw [small_iff_memAinfPowAddXiPow, hexp]
  refine memAinfPowAddXiPow_add (memAinfPowAddXiPow_sum _ _ fun i hi => ?_) ?_
  · obtain ⟨y0, hy0⟩ := exists_teichmuller_eq_mul_zpow (x i) _ (hbd i (Finset.mem_range.1 hi))
    have h := term_gen κ n i (tm y0) ((m : ℤ) + κ + 2 * n - i)
    rw [← hy0] at h
    refine memAinfPowAddXiPow_mono (le_of_eq ?_) h
    ring
  · have h := term_gen κ n N b 0
    rw [zpow_zero, Units.val_one, mul_one] at h
    exact memAinfPowAddXiPow_mono (by omega) h

end DeRhamTermEstimate
end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
namespace DeRhamLimitExtension
open PadicHodge XiDivisibilityLimit

variable {p : ℕ} [Fact p.Prime]

theorem deRhamSmall_of_succ {κ : ℕ} {e : ℤ} {y : BdRPlus p} (h : MemAinfPowAddXiPow (κ + 1) e y) : MemAinfPowAddXiPow κ e y := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨r, aD p (xi p) * d, by ring⟩

theorem sub_max {B : Type} [NormedCommRing B] [IsUltrametricDist B] {u v : B} {E : ℝ}
    (hu : ‖u‖ ≤ E) (hv : ‖v‖ ≤ E) : ‖u - v‖ ≤ E := by
  have := IsUltrametricDist.norm_add_le_max u (-v)
  rw [norm_neg] at this
  rw [sub_eq_add_neg]
  exact this.trans (max_le hu hv)

theorem add_max {B : Type} [NormedCommRing B] [IsUltrametricDist B] {u v : B} {E : ℝ}
    (hu : ‖u‖ ≤ E) (hv : ‖v‖ ≤ E) : ‖u + v‖ ≤ E :=
  (IsUltrametricDist.norm_add_le_max u v).trans (max_le hu hv)

theorem eq_of_xi {y : BdRPlus p} (h : ∀ κ, aD p (xi p) ^ κ ∣ y) : y = 0 := by
  refine (bd (p := p)).complete.toIsHausdorff.haus y fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h n

section
variable {S B : Type} [CommRing S] [NormedCommRing B] [IsUltrametricDist B]
  (J : S →+* B) (D : S →+* BdRPlus p) (q : ℝ)

def IsDeRhamLimitOf (f : B) (y : BdRPlus p) : Prop :=
  ∀ (κ m : ℕ) (r : S), ‖J r - f‖ ≤ q ^ (m + κ) → MemAinfPowAddXiPow κ m (y - D r)

variable {J D q}
variable (q0 : 0 < q) (q1 : q < 1) (hK : ∀ (κ m : ℕ) (r : S), ‖J r‖ ≤ q ^ (m + κ) → MemAinfPowAddXiPow κ m (D r))
  (hd : ∀ (f : B) (ε : ℝ), 0 < ε → ∃ r, ‖f - J r‖ < ε)
  (hb : ∀ (κ : ℕ) (r : S), ∃ c : ℕ, MemAinfPowAddXiPow κ (-(c : ℤ)) (D r))
include q0 hd in
theorem pick (f : B) (t : ℕ) : ∃ r, ‖J r - f‖ ≤ q ^ t := by
  obtain ⟨r, hr⟩ := hd f _ (pow_pos q0 t)
  exact ⟨r, by rw [norm_sub_rev]; exact hr.le⟩

include q1 in
theorem q_mono {a b : ℕ} (h : a ≤ b) (q0 : 0 < q) : q ^ b ≤ q ^ a :=
  pow_le_pow_of_le_one q0.le q1.le h

include hK in
theorem close {f : B} {r r' : S} {κ m : ℕ} (h : ‖J r - f‖ ≤ q ^ (m + κ))
    (h' : ‖J r' - f‖ ≤ q ^ (m + κ)) : MemAinfPowAddXiPow κ m (D r - D r') := by
  rw [← map_sub]
  refine hK κ m _ ?_
  rw [map_sub]
  simpa using sub_max h h'

include q0 q1 hK hd in
theorem lim_one (f : B) (κ : ℕ) : ∃ y, ∀ (m : ℕ) (r : S), ‖J r - f‖ ≤ q ^ (m + κ) →
    MemAinfPowAddXiPow κ m (y - D r) := by
  choose z hz using fun m : ℕ => pick q0 hd f (m + κ)
  obtain ⟨y, hy⟩ := exists_limit_of_smP_succ_sub κ (fun m => D (z m)) fun m => by
    refine small_iff_memAinfPowAddXiPow.2 (close hK ?_ (hz m))
    exact (hz (m + 1)).trans (q_mono q1 (by omega) q0)
  refine ⟨y, fun m r hr => ?_⟩
  have h := memAinfPowAddXiPow_add (small_iff_memAinfPowAddXiPow.1 (hy m)) (close hK (hz m) hr)
  simpa using h

include q0 q1 hK hd in
theorem lim_ex (f : B) : ∃ y, IsDeRhamLimitOf J D q f y := by
  choose y hy using lim_one q0 q1 hK hd f
  obtain ⟨Y, hY⟩ := lim_xi y fun κ => sep fun m => by
    obtain ⟨r, hr⟩ := pick q0 hd f (m + (κ + 1))
    refine small_iff_memAinfPowAddXiPow.2 ?_
    have h1 := deRhamSmall_of_succ (hy (κ + 1) m r hr)
    have h2 := hy κ m r (hr.trans (q_mono q1 (by omega) q0))
    simpa using memAinfPowAddXiPow_sub h1 h2
  refine ⟨Y, fun κ m r hr => ?_⟩
  obtain ⟨d, hd'⟩ := hY κ
  have h := memAinfPowAddXiPow_add (memAinfPowAddXiPow_xi_pow_mul (κ := κ) (m : ℤ) d) (hy κ m r hr)
  rw [← hd'] at h
  simpa using h

include q0 hd in
theorem lim_uniq {f : B} {y z : BdRPlus p} (h : IsDeRhamLimitOf J D q f y) (h' : IsDeRhamLimitOf J D q f z) : y = z := by
  refine sub_eq_zero.1 (eq_of_xi fun κ => sep fun m => ?_)
  obtain ⟨r, hr⟩ := pick q0 hd f (m + κ)
  refine small_iff_memAinfPowAddXiPow.2 ?_
  simpa using memAinfPowAddXiPow_sub (h κ m r hr) (h' κ m r hr)

include hK in
theorem lim_J (r : S) : IsDeRhamLimitOf J D q (J r) (D r) := by
  intro κ m r' hr
  rw [← map_sub, ← neg_sub, map_neg]
  refine memAinfPowAddXiPow_neg (hK κ m _ ?_)
  rw [map_sub]
  exact hr

include q0 hd in
theorem lim_add {f g : B} {y z : BdRPlus p} (h : IsDeRhamLimitOf J D q f y) (h' : IsDeRhamLimitOf J D q g z) :
    IsDeRhamLimitOf J D q (f + g) (y + z) := by
  intro κ m r hr
  obtain ⟨r1, h1⟩ := pick q0 hd f (m + κ)
  have h2 : ‖J (r - r1) - g‖ ≤ q ^ (m + κ) := by
    have := sub_max hr h1
    rw [map_sub]
    convert this using 2
    ring
  have h3 := memAinfPowAddXiPow_add (h κ m r1 h1) (h' κ m _ h2)
  convert h3 using 1
  rw [map_sub]
  ring

include q0 hd hb in
theorem lim_bdd {f : B} {y : BdRPlus p} (h : IsDeRhamLimitOf J D q f y) (κ : ℕ) :
    ∃ c : ℕ, MemAinfPowAddXiPow κ (-(c : ℤ)) y := by
  obtain ⟨r, hr⟩ := pick q0 hd f (0 + κ)
  obtain ⟨c, hc⟩ := hb κ r
  refine ⟨c, ?_⟩
  have h1 := h κ 0 r hr
  have h2 := memAinfPowAddXiPow_add (memAinfPowAddXiPow_mono (e := -(c : ℤ)) (by simp) h1) hc
  simpa using h2

theorem mul_small {f g u v : B} {δ C E : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (hC : 1 ≤ C) (hf : ‖f‖ ≤ C)
    (hg : ‖g‖ ≤ C) (hu : ‖u - f‖ ≤ δ) (hv : ‖v - g‖ ≤ δ) (hE : δ * C ≤ E) :
    ‖u * v - f * g‖ ≤ E := by
  have e : u * v - f * g = (u - f) * (v - g) + (u - f) * g + f * (v - g) := by ring
  have b1 : ‖(u - f) * (v - g)‖ ≤ E := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (u - f), norm_nonneg (v - g)])
  have b2 : ‖(u - f) * g‖ ≤ E := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (u - f), norm_nonneg g])
  have b3 : ‖f * (v - g)‖ ≤ E := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg f, norm_nonneg (v - g)])
  rw [e]
  exact add_max (add_max b1 b2) b3

include q0 q1 hK hd hb in
theorem lim_mul {f g : B} {y z : BdRPlus p} (h : IsDeRhamLimitOf J D q f y) (h' : IsDeRhamLimitOf J D q g z) :
    IsDeRhamLimitOf J D q (f * g) (y * z) := by
  intro κ m r hr
  obtain ⟨c1, hy⟩ := lim_bdd q0 hd hb h κ
  obtain ⟨c2, hz⟩ := lim_bdd q0 hd hb h' κ
  have hC : 1 ≤ max ‖f‖ ‖g‖ + 1 := by
    have : 0 ≤ max ‖f‖ ‖g‖ := (norm_nonneg f).trans (le_max_left _ _)
    linarith
  obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one
    (div_pos (pow_pos q0 (m + κ)) (lt_of_lt_of_le one_pos hC)) q1
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, t0 ≤ M + κ ∧ m + c1 + c2 ≤ M := ⟨t0 + m + c1 + c2, by omega, by omega⟩
  obtain ⟨r1, h1⟩ := pick q0 hd f (M + κ)
  obtain ⟨r2, h2⟩ := pick q0 hd g (M + κ)
  have hs : ‖J r1 * J r2 - f * g‖ ≤ q ^ (m + κ) := by
    refine mul_small (pow_pos q0 _).le (pow_le_one₀ q0.le q1.le) hC
      ((le_max_left _ _).trans (by linarith)) ((le_max_right _ _).trans (by linarith)) h1 h2 ?_
    have := ((q_mono q1 hM1 q0).trans ht0.le)
    exact (le_div_iff₀ (lt_of_lt_of_le one_pos hC)).1 this
  have h3 := hK κ m (r1 * r2 - r) (by
    rw [map_sub, map_mul]
    simpa using sub_max hs hr)
  have a1 := h κ M r1 h1
  have a2 := h' κ M r2 h2
  have hD1 : MemAinfPowAddXiPow κ (-(c1 : ℤ)) (D r1) := by
    have := memAinfPowAddXiPow_sub hy (memAinfPowAddXiPow_mono (e := -(c1 : ℤ)) (by omega) a1)
    simpa using this
  have t1 := memAinfPowAddXiPow_mono (e := m) (by omega) (memAinfPowAddXiPow_mul a1 hz)
  have t2 := memAinfPowAddXiPow_mono (e := m) (by omega) (memAinfPowAddXiPow_mul hD1 a2)
  have t3 := memAinfPowAddXiPow_add (memAinfPowAddXiPow_add t1 t2) h3
  convert t3 using 1
  rw [map_sub, map_mul]
  ring

include q0 q1 hK hd hb in
theorem exists_extension_deRham_small : ∃ ι : B →+* BdRPlus p, (∀ r, ι (J r) = D r) ∧
    ∀ (κ m : ℕ) (f : B), ‖f‖ ≤ q ^ (m + κ) → MemAinfPowAddXiPow κ m (ι f) := by
  choose ι hι using lim_ex (J := J) (D := D) q0 q1 hK hd
  have hJ : ∀ r, ι (J r) = D r := fun r => lim_uniq q0 hd (hι _) (lim_J hK r)
  refine ⟨{ toFun := ι, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hJ, ?_⟩
  · have := hJ 1
    simpa using this
  · exact fun f g => lim_uniq q0 hd (hι _) (lim_mul q0 q1 hK hd hb (hι f) (hι g))
  · have := hJ 0
    simpa using this
  · exact fun f g => lim_uniq q0 hd (hι _) (lim_add q0 hd (hι f) (hι g))
  · intro κ m f hf
    obtain ⟨r, hr⟩ := pick q0 hd f (m + κ)
    have h1 : ‖J r‖ ≤ q ^ (m + κ) := by
      have := add_max hr hf
      simpa using this
    have := memAinfPowAddXiPow_add (hι f κ m r hr) (hK κ m r h1)
    simpa using this

end

end DeRhamLimitExtension
end PhiModuleTheory.C
end
section

namespace PhiModuleTheory.C
namespace DeRhamEmbeddingExists
open PadicHodge XiDivisibilityLimit DeRhamDigitTerms DeRhamTermEstimate DeRhamLimitExtension

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

noncomputable def sS : Ainf p := (p : Ainf p) * tm (pb p)

theorem aD_s : aD p (sS (p := p)) = ((PrimeUnitBdRPlus * PFlatUnitBdRPlus : (BdRPlus p)ˣ) : BdRPlus p) := by
  simp [sS, Units.val_mul, map_mul, map_natCast]

variable (p) in
abbrev Loc : Type := Localization.Away (sS (p := p))

theorem dense_range (A : AnnulusRings p F) (al : Fl p →+* F) (j : Ainf p →+* A.B) (hal : IsTilt al)
    (hb : IsBase al A j) (J : Loc p →+* A.B)
    (hJ : ∀ a, J (algebraMap _ _ a) = j a) (f : A.B) (ε : ℝ) (hε : 0 < ε) :
    ∃ r, ‖f - J r‖ < ε := by
  have hπ : j (p : Ainf p) = (A.π : A.B) := by
    rw [map_natCast, A.hp, hb.e, pow_one]
  have hjm : ∀ a, j a ∈ J.range := fun a => ⟨algebraMap _ _ a, hJ a⟩
  obtain ⟨w, hw, hws⟩ : ∃ w ∈ J.range, w * ((A.π : A.B) * A.tm (al (pb p))) = 1 := by
    refine ⟨J (IsLocalization.Away.invSelf (sS (p := p))), ⟨_, rfl⟩, ?_⟩
    have h1 : j (sS (p := p)) = (A.π : A.B) * A.tm (al (pb p)) := by
      rw [sS, map_mul, hπ, hb.tm]
    rw [← h1, ← hJ, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hπm : (A.π : A.B) ∈ J.range := hπ ▸ hjm _
  have hτm : A.tm (al (pb p)) ∈ J.range := hb.tm (pb p) ▸ hjm _
  have hπi : ((A.π⁻¹ : A.Bˣ) : A.B) ∈ J.range := by
    rw [Units.inv_eq_of_mul_eq_one_right (a := w * A.tm (al (pb p))) (by linear_combination hws)]
    exact mul_mem hw hτm
  have hzp : ∀ i : ℤ, ((A.π ^ i : A.Bˣ) : A.B) ∈ J.range := by
    intro i
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem hπm n
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; exact pow_mem hπi n
  have hq : ‖al (pb p)‖ = ‖(p : ℂ_[p])‖ := by rw [hal.1, tiltNorm_pFlat₂]
  have q0 : 0 < ‖(p : ℂ_[p])‖ := lt_of_le_of_ne (norm_nonneg _) norm_prime_ne_zero.symm
  have htm : ∀ c : F, A.tm c ∈ J.range := by
    intro c
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖c‖ + 1) by positivity)
      (norm_p_lt (p := p))
    have h1 : ‖c * al (pb p) ^ n‖ ≤ 1 := by
      rw [norm_mul, norm_pow, hq]
      have h2 := (lt_div_iff₀ (by positivity)).1 hn
      have h3 : 0 ≤ ‖(p : ℂ_[p])‖ ^ n := by positivity
      nlinarith
    obtain ⟨y, hy⟩ := hal.2 _ h1
    have h4 : A.tm c = j (tm y) * (w * (A.π : A.B)) ^ n := by
      have h5 : A.tm (al (pb p)) * (w * (A.π : A.B)) = 1 := by linear_combination hws
      rw [hb.tm, hy, map_mul, map_pow, mul_assoc, ← mul_pow, h5, one_pow, mul_one]
    rw [h4]
    exact mul_mem (hjm _) (pow_mem (mul_mem hw hπm) n)
  obtain ⟨x, hx⟩ := A.dense f ε hε
  have hm : teichmullerDigitSum A.tm A.π x ∈ J.range := by
    unfold teichmullerDigitSum Finsupp.sum
    exact sum_mem fun i _ => mul_mem (htm _) (hzp i)
  obtain ⟨r, hr⟩ := hm
  exact ⟨r, by rwa [hr]⟩

theorem main (A : AnnulusRings p F) (al : Fl p →+* F) (j : Ainf p →+* A.B) (hal : IsTilt al)
    (hb : IsBase al A j) : ∃ ι, IsBdRPlusEmbedding (A := A) j ι := by
  have hπ : j (p : Ainf p) = (A.π : A.B) := by
    rw [map_natCast, A.hp, hb.e, pow_one]
  have hne : al (pb p) ≠ 0 := by
    intro h
    have h1 := hal.1 (pb p)
    rw [h, norm_zero, tiltNorm_pFlat₂] at h1
    exact norm_prime_ne_zero h1.symm
  have hsj : IsUnit (j (sS (p := p))) := by
    rw [sS, map_mul, hπ, hb.tm]
    exact A.π.isUnit.mul ((isUnit_iff_ne_zero.2 hne).map A.tm)
  have hsd : IsUnit (aD p (sS (p := p))) := by
    rw [aD_s]; exact Units.isUnit _
  let J : Loc p →+* A.B := IsLocalization.Away.lift (sS (p := p)) hsj
  let D : Loc p →+* BdRPlus p := IsLocalization.Away.lift (sS (p := p)) hsd
  have hJ : ∀ a, J (algebraMap _ _ a) = j a := fun a => IsLocalization.Away.lift_eq _ hsj a
  have hD : ∀ a, D (algebraMap _ _ a) = aD p a := fun a => IsLocalization.Away.lift_eq _ hsd a
  have hrep : ∀ r : Loc p, ∃ (n : ℕ) (a : Ainf p), j a = j (sS (p := p)) ^ n * J r ∧
      D r = aD p a * (((PrimeUnitBdRPlus * PFlatUnitBdRPlus) ^ (-(n : ℤ)) : (BdRPlus p)ˣ) : BdRPlus p) := by
    intro r
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (sS (p := p)) r
    refine ⟨n, a, ?_, ?_⟩
    · have := congrArg J h
      rw [map_mul, map_pow, hJ, hJ] at this
      rw [← this, mul_comm]
    · have := congrArg D h
      rw [map_mul, map_pow, hD, hD, aD_s] at this
      rw [← this, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      simp
  have q0 : 0 < ‖(p : ℂ_[p])‖ := lt_of_le_of_ne (norm_nonneg _) norm_prime_ne_zero.symm
  have hK : ∀ (κ m : ℕ) (r : Loc p), ‖J r‖ ≤ ‖(p : ℂ_[p])‖ ^ (m + κ) → MemAinfPowAddXiPow κ m (D r) := by
    intro κ m r hr
    obtain ⟨n, a, h1, h2⟩ := hrep r
    refine small_iff_memAinfPowAddXiPow.1 (key A al j hal hb κ m n a (J r) (D r) h1 ?_ h2)
    have : ((m : ℤ) + κ) = ((m + κ : ℕ) : ℤ) := by simp
    rwa [this, zpow_natCast]
  have hB : ∀ (κ : ℕ) (r : Loc p), ∃ c : ℕ, MemAinfPowAddXiPow κ (-(c : ℤ)) (D r) := by
    intro κ r
    obtain ⟨n, a, -, h2⟩ := hrep r
    refine ⟨2 * n + κ, ?_⟩
    have h := term_gen κ n 0 a 0
    rw [zpow_zero, Units.val_one, mul_one, pow_zero, mul_one, ← h2] at h
    exact memAinfPowAddXiPow_mono (by simp; omega) h
  obtain ⟨ι, h1, h2⟩ := exists_extension_deRham_small q0 norm_p_lt hK (dense_range A al j hal hb J hJ) hB
  refine ⟨ι, fun a => ?_, fun κ m => ⟨‖(p : ℂ_[p])‖ ^ (m + κ), pow_pos q0 _,
    fun f hf => small_iff_memAinfPowAddXiPow.2 (h2 κ m f hf.le)⟩⟩
  rw [← hJ, h1, hD]

end DeRhamEmbeddingExists

theorem tIo (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] (_h : T.AnnulusIndexTheory p F) : T.TIo p F :=
  fun al A j hal hb => DeRhamEmbeddingExists.main A al j hal hb

end PhiModuleTheory.C
end
