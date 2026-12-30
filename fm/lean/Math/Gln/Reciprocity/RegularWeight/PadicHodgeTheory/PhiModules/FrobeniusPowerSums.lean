import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.MorphismsSectionsBaseChange
section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.C
namespace FrobeniusPowerTerms
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem frobZero (c : F) : frob p 0 c = c := by simp [frob]

theorem frobSucc (n : ℤ) (c : F) : frob p (n + 1) c = (frob p n c) ^ p := by
  unfold frob
  rw [add_comm, zpow_add, zpow_one]
  rfl

theorem frobAdd (m n : ℤ) (c : F) : frob p (m + n) c = frob p m (frob p n c) := by
  unfold frob
  rw [zpow_add]
  rfl

theorem frobMul (n : ℤ) (c c' : F) : frob p n (c * c') = frob p n c * frob p n c' := by
  unfold frob
  exact map_mul _ _ _

theorem frobNorm (n : ℤ) (c : F) : ‖frob p n c‖ = ‖c‖ ^ ((p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ (n : ℤ) (c : F), ‖c‖ ^ ((p : ℝ) ^ (n + 1)) = (‖c‖ ^ ((p : ℝ) ^ n)) ^ p := by
    intro n c
    rw [zpow_add_one₀ hp.ne', Real.rpow_mul (norm_nonneg _), Real.rpow_natCast]
  induction n using Int.induction_on with
  | zero => simp [frobZero]
  | succ n ih =>
    rw [frobSucc, norm_pow, ih, ← key]
  | pred n ih =>
    have h1 : (‖frob p (-(n : ℤ) - 1) c‖) ^ p = (‖c‖ ^ ((p : ℝ) ^ (-(n : ℤ) - 1))) ^ p := by
      rw [← norm_pow, ← frobSucc, ← key]
      simpa using ih
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _) hp0).1 h1

theorem exists_norm_le_of_hasSum_ne_zero {ι R : Type} [NormedAddCommGroup R] [IsUltrametricDist R] {g : ι → R} {s : R}
    (hs : HasSum g s) (h0 : s ≠ 0) : ∃ i, ‖s‖ ≤ ‖g i‖ := by
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 h0
  have hev := (Metric.tendsto_nhds.1 hs) ‖s‖ hpos
  obtain ⟨S, hS⟩ := hev.exists
  rw [dist_eq_norm] at hS
  have h1 : ‖s‖ ≤ ‖∑ i ∈ S, g i‖ := by
    have h2 : s = (∑ i ∈ S, g i) + -((∑ i ∈ S, g i) - s) := by abel
    have h3 := IsUltrametricDist.norm_add_le_max (∑ i ∈ S, g i) (-((∑ i ∈ S, g i) - s))
    rw [← h2, norm_neg] at h3
    rcases le_max_iff.1 h3 with h | h
    · exact h
    · exact absurd h (not_le.2 hS)
  have hne : S.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    subst hE
    simp at h1
    exact h0 h1
  obtain ⟨i, _, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne g
  exact ⟨i, h1.trans hi⟩

theorem hasSumLe {ι R : Type} [NormedAddCommGroup R] [IsUltrametricDist R] {g : ι → R} {s : R}
    {C : ℝ} (hs : HasSum g s) (hC : 0 ≤ C) (h : ∀ i, ‖g i‖ ≤ C) : ‖s‖ ≤ C := by
  by_cases h0 : s = 0
  · simpa [h0] using hC
  · obtain ⟨i, hi⟩ := exists_norm_le_of_hasSum_ne_zero hs h0
    exact hi.trans (h i)

theorem tendCof {R : Type} [NormedAddCommGroup R] {g : ℤ → R}
    (h1 : Filter.Tendsto (fun n : ℕ => g n) Filter.atTop (nhds 0))
    (h2 : Filter.Tendsto (fun n : ℕ => g (-(n : ℤ))) Filter.atTop (nhds 0)) :
    Filter.Tendsto g Filter.cofinite (nhds 0) := by
  rw [Int.cofinite_eq, Filter.tendsto_sup]
  constructor
  · rw [← Filter.map_neg_atTop, ← Nat.map_cast_int_atTop, Filter.map_map, Filter.tendsto_map'_iff]
    exact h2
  · rw [← Nat.map_cast_int_atTop, Filter.tendsto_map'_iff]
    exact h1

theorem realDecay (t r : ℝ) (ht0 : 0 ≤ t) (ht : t < 1) (hr0 : 0 < r) :
    Filter.Tendsto (fun n : ℕ => t ^ (p ^ n) * (r⁻¹) ^ n) Filter.atTop (nhds 0) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < min (r / 2) (1 / 2) by positivity) ht
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < p by exact_mod_cast hp2.trans_lt' one_lt_two)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, K * n ≤ p ^ n := by
    have h1 := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((K : ℝ) + 1) by positivity)))
    filter_upwards [h1] with n hn
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
    rw [div_lt_div_iff₀ hpn (by positivity)] at hn
    have : (K : ℝ) * n ≤ (p : ℝ) ^ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast this
  have hg : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ hg
  filter_upwards [hev] with n hn
  have h1 : t ^ (p ^ n) ≤ (t ^ K) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ht0 ht.le hn
  have h2 : (t ^ K) ^ n ≤ (r / 2) ^ n :=
    pow_le_pow_left₀ (by positivity) (hK.le.trans (min_le_left _ _)) n
  calc t ^ (p ^ n) * (r⁻¹) ^ n ≤ (r / 2) ^ n * (r⁻¹) ^ n :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    _ = (1 / 2) ^ n := by rw [← mul_pow]; congr 1; field_simp

variable (A : AnnulusRings p F)

theorem normA1 (f : A.B) : ‖A.a1 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_left _ _
theorem normA2 (f : A.B) : ‖A.a2 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_right _ _

theorem contA1 : Continuous A.a1 :=
  AddMonoidHomClass.continuous_of_bound A.a1 1 (fun f => by simpa using normA1 A f)

theorem norm_frobenius_annulus (f : A.B) : ‖A.fa f‖ = ‖A.a2 f‖ ^ p := A.nφ _

theorem continuous_annulus_frob : Continuous A.fa := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine continuous_of_continuousAt_zero A.fa ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Filter.Tendsto (fun f : A.B => ‖f‖ ^ p) (nhds 0) (nhds 0) := by
    have : Continuous fun f : A.B => ‖f‖ ^ p := by fun_prop
    simpa [hp0] using this.tendsto 0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun f => ?_) h1
  rw [norm_frobenius_annulus]
  exact pow_le_pow_left₀ (norm_nonneg _) (normA2 A f) p

theorem frob_uniformizer_zpow (l : ℤ) : A.fa ((A.π ^ l : A.Bˣ) : A.B) = A.a1 ((A.π ^ l : A.Bˣ) : A.B) := by
  have h : Units.map (A.fa : A.B →* A.B1) A.π = Units.map (A.a1 : A.B →* A.B1) A.π :=
    Units.ext A.φπ
  have := congrArg (fun u : A.B1ˣ => (u : A.B1)) (congrArg (· ^ l) h)
  simpa [← map_zpow] using this

theorem frobenius_term (c : F) (i : ℤ) : A.fa (A.trm c i) = A.a1 (A.trm (c ^ p) i) := by
  have h1 : A.fa (A.tm c) = A.a1 (A.tm (c ^ p)) := A.φtm c
  unfold AnnulusRings.trm
  rw [map_mul, map_mul, h1, frob_uniformizer_zpow]

theorem pow_mul_term_image_eq_shift (k : ℤ) (c : F) (i : ℤ) : A.pw k * A.a1 (A.trm c i) = A.a1 (A.trm c (k + i)) := by
  unfold AnnulusRings.trm AnnulusRings.pw
  rw [zpow_add, Units.val_mul, map_mul, map_mul, map_mul]
  ring

theorem annulus_term_mul_term (c c' : F) (i j : ℤ) : A.trm c i * A.trm c' j = A.trm (c * c') (i + j) := by
  unfold AnnulusRings.trm
  rw [zpow_add, Units.val_mul, map_mul]
  ring

theorem norm_term_eq_max (c : F) (i : ℤ) :
    ‖A.trm c i‖ = max (‖c‖ * (A.ρ ^ p) ^ i) (‖c‖ * A.ρ ^ i) := by
  rw [A.nm]
  exact congrArg₂ max (A.term1 c i) (A.term2 c i)

end FrobeniusPowerTerms
end PhiModuleTheory.C
end
section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.C
namespace EigenvectorSmallness
open FrobeniusPowerTerms
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]
variable (A : AnnulusRings p F)

theorem normT1 (c : F) (i : ℤ) : ‖A.a1 (A.trm c i)‖ = ‖c‖ * (A.ρ ^ p) ^ i := A.term1 c i

theorem rhoPow : A.ρ ^ p ≤ A.ρ :=
  pow_le_of_le_one A.ρ0.le A.ρ1.le (Fact.out : p.Prime).ne_zero

theorem rhoPowPos : 0 < A.ρ ^ p := pow_pos A.ρ0 _

theorem frobNat (n : ℕ) (x : F) : ‖frob p (n : ℤ) x‖ = ‖x‖ ^ (p ^ n) := by
  rw [frobNorm, zpow_natCast, ← Nat.cast_pow, Real.rpow_natCast]

theorem frobLeOne {x : F} (hx : ‖x‖ ≤ 1) (l : ℤ) : ‖frob p l x‖ ≤ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [frobNorm]
  exact Real.rpow_le_one (norm_nonneg _) hx (by positivity)

theorem summable_frobenius_terms (x : F) (hx : ‖x‖ < 1) :
    Summable fun l : ℤ => A.trm (frob p l x) (-l) := by
  have hr := rhoPowPos A
  have hr1 : A.ρ ^ p < 1 := (rhoPow A).trans_lt A.ρ1
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendCof ?_ ?_)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ n : ℕ, ‖A.trm (frob p (n : ℤ) x) (-(n : ℤ))‖ =
        max (‖x‖ ^ (p ^ n) * ((A.ρ ^ p)⁻¹) ^ n) (‖x‖ ^ (p ^ n) * (A.ρ⁻¹) ^ n) := by
      intro n
      rw [norm_term_eq_max, frobNat, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, inv_pow]
    simp_rw [e]
    have := (realDecay (p := p) ‖x‖ (A.ρ ^ p) (norm_nonneg _) hx hr).max
      (realDecay (p := p) ‖x‖ A.ρ (norm_nonneg _) hx A.ρ0)
    simpa using this
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).max
      (tendsto_pow_atTop_nhds_zero_of_lt_one A.ρ0.le A.ρ1)
    rw [max_self] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    rw [norm_term_eq_max, neg_neg, zpow_natCast, zpow_natCast]
    have hb := frobLeOne (p := p) hx.le (-(n : ℤ))
    exact max_le_max
      (mul_le_of_le_one_left (by positivity) hb)
      (mul_le_of_le_one_left (pow_nonneg A.ρ0.le _) hb)

theorem frobenius_eigenvector_eq (x : F) (f : A.B) (hf : IsTeichmullerSeries A x f) : A.fa f = A.pw 1 * A.a1 f := by
  have hf' : HasSum (fun l : ℤ => A.trm (frob p l x) (-l)) f := hf
  have h2 := hf'.map A.fa (continuous_annulus_frob A)
  have h1 := (hf'.map A.a1 (contA1 A)).mul_left (A.pw 1)
  have h3 := (Equiv.hasSum_iff (Equiv.addRight (1 : ℤ))).2 h1
  have e : (A.fa ∘ fun l : ℤ => A.trm (frob p l x) (-l)) =
      ((fun i => A.pw 1 * (A.a1 ∘ fun l : ℤ => A.trm (frob p l x) (-l)) i) ∘
        (Equiv.addRight (1 : ℤ))) := by
    funext l
    simp only [Function.comp, Equiv.coe_addRight]
    rw [frobenius_term, pow_mul_term_image_eq_shift, ← frobSucc]
    congr 2
    ring
  rw [← e] at h3
  exact h2.unique h3

theorem norm_frobenius_term_le (h : A.HasIndexTheory) {x : F} {f : A.B} (hf : IsTeichmullerSeries A x f) (l : ℤ) :
    ‖frob p l x‖ * (A.ρ ^ p) ^ (-l) ≤ ‖A.a1 f‖ := by
  have hf' : HasSum (fun l : ℤ => A.trm (frob p l x) (-l)) f := hf
  have h1 := hf'.map A.a1 (contA1 A)
  have h3 := (Equiv.hasSum_iff (Equiv.neg ℤ)).2 h1
  have := h.s1.orth (fun i => frob p (-i) x) (A.a1 f) (by
    convert h3 using 1
    funext i
    simp) (-l)
  simpa using this

theorem norm_eigenvector_lt_of_norm_lt (h : A.HasIndexTheory) (x y : F) (f g : A.B) (hf : IsTeichmullerSeries A x f) (hg : IsTeichmullerSeries A y g)
    (hyx : ‖y‖ < ‖x‖) : ‖A.a1 g‖ < ‖A.a1 f‖ := by
  have hx0 : 0 < ‖x‖ := (norm_nonneg y).trans_lt hyx
  have hr := rhoPowPos A
  by_cases h0 : A.a1 g = 0
  · have := norm_frobenius_term_le A h hf 0
    rw [h0, norm_zero]
    simp only [frobZero, neg_zero, zpow_zero, mul_one] at this
    exact hx0.trans_le this
  · have hg' : HasSum (fun l : ℤ => A.trm (frob p l y) (-l)) g := hg
    obtain ⟨l, hl⟩ := exists_norm_le_of_hasSum_ne_zero (hg'.map A.a1 (contA1 A)) h0
    simp only [Function.comp] at hl
    rw [normT1] at hl
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hlt : ‖frob p l y‖ < ‖frob p l x‖ := by
      rw [frobNorm, frobNorm]
      exact Real.rpow_lt_rpow (norm_nonneg _) hyx (by positivity)
    refine hl.trans_lt (lt_of_lt_of_le ?_ (norm_frobenius_term_le A h hf l))
    exact mul_lt_mul_of_pos_right hlt (zpow_pos hr _)

theorem smallSide (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) (N : ℕ) (hN : A.ρ ^ N ≤ η) (x : F)
    (hx : ‖x‖ ≤ min (A.ρ ^ p) (η ^ (p ^ N))) (r : ℝ) (hr : A.ρ ^ p ≤ r) (hr' : r ≤ A.ρ) (l : ℤ) :
    ‖frob p l x‖ * r ^ (-l) ≤ η := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : 0 < r := (rhoPowPos A).trans_le hr
  have hx1 := hx.trans (min_le_left _ _)
  have hx2 := hx.trans (min_le_right _ _)
  have hρ1 := (rhoPow A).trans_lt A.ρ1
  have hr1 : r ≤ 1 := hr'.trans A.ρ1.le
  have hη : η ^ (p ^ N) ≤ η :=
    pow_le_of_le_one h0.le h1 (pow_pos (Fact.out : p.Prime).pos _).ne'
  rcases le_total 0 l with hl | hl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    rw [frobNat, zpow_neg, zpow_natCast]
    have hn : n + 1 ≤ p ^ n := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    have e1 : ‖x‖ ^ (p ^ n) ≤ ‖x‖ ^ (n + 1) :=
      pow_le_pow_of_le_one (norm_nonneg _) (hx1.trans hρ1.le) hn
    have e2 : ‖x‖ ^ (n + 1) ≤ r ^ n * η := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hx1.trans hr) n) (hx2.trans hη)
        (norm_nonneg _) (by positivity)
    calc ‖x‖ ^ (p ^ n) * (r ^ n)⁻¹ ≤ (r ^ n * η) * (r ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right (e1.trans e2) (by positivity)
      _ = η := by field_simp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hl)
    have hl' : l = -(n : ℤ) := by omega
    subst hl'
    rw [neg_neg, zpow_natCast]
    rcases le_total N n with hNn | hNn
    · have e1 : r ^ n ≤ A.ρ ^ N :=
        (pow_le_pow_left₀ hr0.le hr' n).trans (pow_le_pow_of_le_one A.ρ0.le A.ρ1.le hNn)
      exact (mul_le_of_le_one_left (by positivity)
        (frobLeOne (hx1.trans hρ1.le) _)).trans (e1.trans hN)
    · have e1 : ‖frob p (-(n : ℤ)) x‖ ≤ η := by
        rw [frobNorm]
        have hz : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos hp0 _
        refine (Real.rpow_le_rpow (norm_nonneg _) hx2 hz.le).trans ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        refine (Real.rpow_le_rpow_of_exponent_ge h0 h1 ?_).trans_eq (Real.rpow_one η)
        have : (((p ^ N : ℕ) : ℝ)) * (p : ℝ) ^ (-(n : ℤ)) = (p : ℝ) ^ ((N : ℤ) - n) := by
          rw [sub_eq_add_neg, zpow_add₀ hp0.ne', zpow_natCast]
          push_cast
          rfl
        rw [this]
        exact one_le_zpow₀ hp1 (by omega)
      exact (mul_le_mul e1 (pow_le_one₀ hr0.le hr1) (by positivity) h0.le).trans_eq (mul_one η)

theorem norm_eigenvector_small (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ x f, IsTeichmullerSeries A x f → ‖x‖ < δ → ‖f‖ < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < min (ε / 2) 1 by positivity) A.ρ1
  set η := min (ε / 2) 1 with hηd
  have h0 : 0 < η := by positivity
  have h1 : η ≤ 1 := min_le_right _ _
  refine ⟨min (A.ρ ^ p) (η ^ (p ^ N)), lt_min (rhoPowPos A) (by positivity), ?_⟩
  intro x f hf hx
  have hf' : HasSum (fun l : ℤ => A.trm (frob p l x) (-l)) f := hf
  have hb : ‖f‖ ≤ η := hasSumLe hf' h0.le fun l => by
    rw [norm_term_eq_max]
    exact max_le
      (smallSide A η h0 h1 N hN.le x hx.le _ le_rfl (rhoPow A) l)
      (smallSide A η h0 h1 N hN.le x hx.le _ (rhoPow A) le_rfl l)
  have : η ≤ ε / 2 := min_le_left _ _
  linarith

end EigenvectorSmallness

theorem tFx (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] (h1 : T.AnnulusIndexTheory p F) : T.TFx p F := fun A =>
  { ex := fun x hx => ⟨_, (EigenvectorSmallness.summable_frobenius_terms A x hx).hasSum⟩
    eig := EigenvectorSmallness.frobenius_eigenvector_eq A
    lt := fun x y f g hf hg hyx _ => EigenvectorSmallness.norm_eigenvector_lt_of_norm_lt A (h1 A) x y f g hf hg hyx
    small := EigenvectorSmallness.norm_eigenvector_small A }

end PhiModuleTheory.C
end
section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.C
namespace EigenvectorDigitSumProduct
open FrobeniusPowerTerms EigenvectorSmallness

theorem bern (m : ℕ) (v : ℝ) (hv : 0 < v) : ((m : ℝ) + 1) * v ^ m - m * v ^ (m + 1) ≤ 1 := by
  have h := one_add_mul_le_pow (a := v⁻¹ - 1)
    (by have : 0 < v⁻¹ := inv_pos.2 hv
        linarith) (m + 1)
  have e : 1 + (v⁻¹ - 1) = v⁻¹ := by ring
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_right h (pow_pos hv (m + 1)).le
  have e1 : (v⁻¹) ^ (m + 1) * v ^ (m + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hv.ne', one_pow]
  have e2 : (1 + ((m + 1 : ℕ) : ℝ) * (v⁻¹ - 1)) * v ^ (m + 1) =
      v ^ (m + 1) + ((m : ℝ) + 1) * (v ^ m - v ^ (m + 1)) := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [e1, e2] at h2
  linarith

theorem amGmConstant_nonneg (m : ℕ) : 0 ≤ amGmConstant m := by unfold amGmConstant; positivity

theorem mul_pow_sub_mul_pow_succ_le_amGm (m : ℕ) (hm : 0 < m) (b χ u : ℝ) (hb : 0 ≤ b) (hχ : 0 < χ) (hu : 0 < u) :
    b * u ^ m - χ * u ^ (m + 1) ≤ amGmConstant m * b ^ (m + 1) / χ ^ m := by
  have hK0 := amGmConstant_nonneg m
  rcases hb.eq_or_lt with rfl | hb
  · have h1 : 0 ≤ χ * u ^ (m + 1) := by positivity
    simp
    linarith
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c = (m : ℝ) * b / (((m : ℝ) + 1) * χ) :=
      ⟨_, by positivity, rfl⟩
    obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 < v ∧ u = c * v := ⟨u / c, by positivity, by field_simp⟩
    have hK : 0 ≤ amGmConstant m * b ^ (m + 1) / χ ^ m := by positivity
    have e1 : b * c ^ m = amGmConstant m * b ^ (m + 1) / χ ^ m * ((m : ℝ) + 1) := by
      unfold amGmConstant
      rw [hc, div_pow, mul_pow, mul_pow]
      field_simp
      ring
    have e2 : χ * c ^ (m + 1) = amGmConstant m * b ^ (m + 1) / χ ^ m * m := by
      unfold amGmConstant
      rw [hc, div_pow, mul_pow, mul_pow]
      field_simp
      ring
    have e : b * (c * v) ^ m - χ * (c * v) ^ (m + 1) =
        amGmConstant m * b ^ (m + 1) / χ ^ m * (((m : ℝ) + 1) * v ^ m - m * v ^ (m + 1)) := by
      rw [mul_pow, mul_pow]
      linear_combination v ^ m * e1 - v ^ (m + 1) * e2
    rw [e]
    exact mul_le_of_le_one_right hK (bern m v hv)

theorem rpow_exponent_identity (P : ℝ) (hP : 0 < P) (m : ℕ) (s l : ℤ) :
    P ^ ((s : ℝ) / ((m : ℝ) + 1)) =
        P ^ ((s - m * l : ℤ) : ℝ) * (P ^ ((((m : ℝ) + 1) * l - s) / ((m : ℝ) + 1))) ^ m ∧
    P ^ (l : ℝ) =
        P ^ ((s - m * l : ℤ) : ℝ) * (P ^ ((((m : ℝ) + 1) * l - s) / ((m : ℝ) + 1))) ^ (m + 1) := by
  have hD : (m : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.rpow_add hP]
    congr 1
    push_cast
    field_simp
    ring
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.rpow_add hP]
    congr 1
    push_cast
    field_simp
    ring

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem termBound (m : ℕ) (hm : 0 < m) (b χ : ℝ) (hb : 0 ≤ b) (hχ : 0 < χ) (c x : F) (s l : ℤ)
    (h1 : ‖c‖ ≤ Real.exp (b * (p : ℝ) ^ ((s : ℝ) / ((m + 1 : ℕ) : ℝ))))
    (h2 : ‖x‖ ≤ Real.exp (-χ)) :
    ‖c * frob p l x‖ ≤ Real.exp (amGmConstant m * b ^ (m + 1) / χ ^ m *
      (p : ℝ) ^ (((s - m * l : ℤ) : ℝ) / ((1 : ℕ) : ℝ))) := by
  have hP : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨e1, e2⟩ := rpow_exponent_identity (p : ℝ) hP m s l
  have h3 : ‖frob p l x‖ ≤ Real.exp (-χ * (p : ℝ) ^ (l : ℝ)) := by
    rw [frobNorm, Real.rpow_intCast, Real.exp_mul]
    exact Real.rpow_le_rpow (norm_nonneg _) h2 (zpow_pos hP _).le
  rw [norm_mul]
  refine (mul_le_mul h1 h3 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  push_cast at e1 e2 ⊢
  rw [div_one, e1, e2]
  have hu : 0 < (p : ℝ) ^ ((((m : ℝ) + 1) * l - s) / ((m : ℝ) + 1)) := Real.rpow_pos_of_pos hP _
  have hR : 0 < (p : ℝ) ^ ((s : ℝ) - m * l) := Real.rpow_pos_of_pos hP _
  have := mul_le_mul_of_nonneg_left (mul_pow_sub_mul_pow_succ_le_amGm m hm b χ _ hb hχ hu) hR.le
  linarith

section
variable {A A' : AnnulusRings p F} {m : ℕ} (X : RootExtensionData A A' m)

theorem continuous_firstExtensionMap : Continuous X.β1 :=
  AddMonoidHomClass.continuous_of_bound X.β1 1 (fun f => by rw [X.n1, one_mul])

theorem betaUnit (i : ℤ) : X.β ((A.π ^ i : A.Bˣ) : A.B) = ((A'.π ^ ((m : ℤ) * i) : A'.Bˣ) : A'.B) := by
  have h : Units.map (X.β : A.B →* A'.B) A.π = A'.π ^ m := Units.ext (by simpa using X.π)
  have := congrArg (fun u : A'.Bˣ => (u : A'.B)) (congrArg (· ^ i) h)
  simpa [← map_zpow, zpow_mul] using this

theorem rootExtension_term (c : F) (i : ℤ) : X.β1 (A.a1 (A.trm c i)) = A'.a1 (A'.trm c (m * i)) := by
  rw [← X.a1]
  unfold AnnulusRings.trm
  rw [map_mul, X.tm, betaUnit]

theorem hasSum_eigenvector_mul_term {x : F} {f : A.B} (hf : IsTeichmullerSeries A x f) (c : F) (s : ℤ) :
    HasSum (fun l : ℤ => A'.a1 (A'.trm (c * frob p l x) (s - m * l)))
      (X.β1 (A.a1 f) * A'.a1 (A'.trm c s)) := by
  have hf' : HasSum (fun l : ℤ => A.trm (frob p l x) (-l)) f := hf
  have h := ((hf'.map A.a1 (contA1 A)).map X.β1 (continuous_firstExtensionMap X)).mul_right (A'.a1 (A'.trm c s))
  have e : (fun l : ℤ => A'.a1 (A'.trm (c * frob p l x) (s - m * l))) = fun i =>
      (X.β1 ∘ A.a1 ∘ fun l : ℤ => A.trm (frob p l x) (-l)) i * A'.a1 (A'.trm c s) := by
    funext l
    simp only [Function.comp]
    rw [rootExtension_term, ← map_mul, annulus_term_mul_term, mul_comm c]
    congr 2
    ring
  rw [e]
  exact h
end

theorem inner_digitSum_eq_sum (A : AnnulusRings p F) (t : Finset ℤ) (ω : ℤ →₀ F) (h : ω.support ⊆ t) :
    A.a1 (A.ds ω) = ∑ s ∈ t, A.a1 (A.trm (ω s) s) := by
  unfold AnnulusRings.ds teichmullerDigitSum
  rw [Finsupp.sum_of_support_subset _ h _ (by intro i _; simp), map_sum]
  rfl

section
variable {A A' : AnnulusRings p F} {m : ℕ} (X : RootExtensionData A A' m)

theorem bounded_eigenvector_mul_digitSum (hB : BoundedElementsClosure A') {x : F} {f : A.B} {χ b : ℝ} (hf : IsTeichmullerSeries A x f) (hχ : 0 < χ)
    (hx : ‖x‖ ≤ Real.exp (-χ)) (hb : 0 ≤ b) (y : ℤ →₀ F)
    (hy : ∀ i : ℤ, ‖y i‖ ≤ Real.exp (b * (p : ℝ) ^ ((i : ℝ) / ((m + 1 : ℕ) : ℝ)))) :
    Bdd A' 1 (amGmConstant m * b ^ (m + 1) / χ ^ m) (X.β1 (A.a1 f) * A'.a1 (A'.ds y)) := by
  have hB0 : 0 ≤ amGmConstant m * b ^ (m + 1) / χ ^ m := by
    have := amGmConstant_nonneg m
    positivity
  rw [inner_digitSum_eq_sum A' y.support y le_rfl, Finset.mul_sum]
  refine hB.hsum 1 _ _ _ _ one_pos hB0 (Finset.hasSum y.support _) fun j => ?_
  refine hB.hsum 1 _ ℤ _ _ one_pos hB0 (hasSum_eigenvector_mul_term X hf (y j) j) fun l => ?_
  exact hB.trm 1 _ _ _ (termBound m X.hm b χ hb hχ _ _ _ _ (hy j) hx)

theorem prodBdd (hB : BoundedElementsClosure A') {x : F} {f : A.B} {χ b : ℝ} {a : A'.B1} (hf : IsTeichmullerSeries A x f)
    (hχ : 0 < χ) (hx : ‖x‖ ≤ Real.exp (-χ)) (hb : 0 ≤ b) (ha : Bdd A' (m + 1) b a) :
    Bdd A' 1 (amGmConstant m * b ^ (m + 1) / χ ^ m) (X.β1 (A.a1 f) * a) := by
  have hc := hB.closed 1 (amGmConstant m * b ^ (m + 1) / χ ^ m)
  have : X.β1 (A.a1 f) * a ∈ closure {y | Bdd A' 1 (amGmConstant m * b ^ (m + 1) / χ ^ m) y} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set G := ‖X.β1 (A.a1 f)‖ with hG
    have hG0 : 0 ≤ G := norm_nonneg _
    obtain ⟨y, h1, h2⟩ := ha (ε / (G + 1)) (by positivity)
    refine ⟨_, bounded_eigenvector_mul_digitSum X hB hf hχ hx hb y h2, ?_⟩
    rw [dist_eq_norm, ← mul_sub]
    refine (norm_mul_le _ _).trans_lt ?_
    calc G * ‖a - A'.a1 (A'.ds y)‖ ≤ G * (ε / (G + 1)) :=
          mul_le_mul_of_nonneg_left h1.le hG0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  rw [hc.closure_eq] at this
  exact this
end

end EigenvectorDigitSumProduct
end PhiModuleTheory.C
end
section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.C
namespace CongruenceWindowDecomposition
open FrobeniusPowerTerms EigenvectorSmallness EigenvectorDigitSumProduct

def windowIndex₂ (m : ℕ) (i ε : ℤ) : ℤ := i + (-ε - i) % ((m : ℤ) + 1)
def windowQuotient (m : ℕ) (i ε : ℤ) : ℤ := (ε + windowIndex₂ m i ε) / ((m : ℤ) + 1)
def windowIndex₄ (m : ℕ) (i ε : ℤ) : ℤ := windowIndex₂ m i ε - m * windowQuotient m i ε

theorem sDvd (m : ℕ) (i ε : ℤ) : ((m : ℤ) + 1) ∣ ε + windowIndex₂ m i ε := by
  unfold windowIndex₂
  rw [Int.emod_def]
  exact ⟨-((-ε - i) / ((m : ℤ) + 1)), by ring⟩

theorem sEq (m : ℕ) (i ε : ℤ) : ε + windowIndex₂ m i ε = ((m : ℤ) + 1) * windowQuotient m i ε :=
  (Int.mul_ediv_cancel' (sDvd m i ε)).symm

theorem windowIndex_mem_window (m : ℕ) (i ε : ℤ) : i ≤ windowIndex₂ m i ε ∧ windowIndex₂ m i ε < i + ((m : ℤ) + 1) := by
  have hD : (0 : ℤ) < (m : ℤ) + 1 := by positivity
  have h1 := Int.emod_nonneg (-ε - i) hD.ne'
  have h2 := Int.emod_lt_of_pos (-ε - i) hD
  unfold windowIndex₂
  constructor <;> linarith

theorem sUniq (m : ℕ) (i ε s : ℤ) (h1 : i ≤ s) (h2 : s < i + ((m : ℤ) + 1))
    (hd : ((m : ℤ) + 1) ∣ ε + s) : s = windowIndex₂ m i ε := by
  obtain ⟨h3, h4⟩ := windowIndex_mem_window m i ε
  have h5 : ((m : ℤ) + 1) ∣ s - windowIndex₂ m i ε := by
    have := dvd_sub hd (sDvd m i ε)
    simpa using this
  have h6 : |s - windowIndex₂ m i ε| < (m : ℤ) + 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have := Int.eq_zero_of_abs_lt_dvd h5 h6
  linarith

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

variable (p) in
noncomputable def windowCoeff (m : ℕ) (i : ℤ) (ω : ℤ →₀ F) (ε : ℤ) : F :=
  frob p ((m : ℤ) * windowQuotient m i ε - windowIndex₂ m i ε) (ω (windowIndex₂ m i ε))

theorem frobTerm (m : ℕ) (i : ℤ) (ω : ℤ →₀ F) (x : F) (ε : ℤ) :
    frob p (windowIndex₄ m i ε) (windowCoeff p m i ω ε * frob p ε x) = ω (windowIndex₂ m i ε) * frob p (windowQuotient m i ε) x := by
  have h := sEq m i ε
  unfold windowCoeff windowIndex₄
  rw [frobMul, ← frobAdd, ← frobAdd]
  have e1 : windowIndex₂ m i ε - m * windowQuotient m i ε + ((m : ℤ) * windowQuotient m i ε - windowIndex₂ m i ε) = 0 := by ring
  have e2 : windowIndex₂ m i ε - m * windowQuotient m i ε + ε = windowQuotient m i ε := by linarith
  rw [e1, e2, frobZero]

theorem expId (P : ℝ) (hP : 0 < P) (m : ℕ) (ε s l : ℤ) (h : ε + s = ((m : ℤ) + 1) * l) (b : ℝ) :
    Real.exp (b * P ^ ((s : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (P ^ ((m : ℤ) * l - s)) =
      Real.exp (b * P ^ ((m : ℝ) * ε / ((m : ℝ) + 1))) := by
  have hD : (m : ℝ) + 1 ≠ 0 := by positivity
  have h' : (ε : ℝ) = ((m : ℝ) + 1) * l - s := by
    have : ((ε + s : ℤ) : ℝ) = ((((m : ℤ) + 1) * l : ℤ) : ℝ) := by rw [h]
    push_cast at this
    linarith
  rw [← Real.exp_mul, mul_assoc, ← Real.rpow_intCast, ← Real.rpow_add hP]
  congr 3
  rw [h']
  push_cast
  field_simp
  ring

section
variable {A A' : AnnulusRings p F} {m : ℕ} (X : RootExtensionData A A' m)

theorem decSum (ω : ℤ →₀ F) (i : ℤ) (hW : ∀ k, ω k ≠ 0 → i ≤ k ∧ k < i + (m + 1 : ℕ))
    {x : F} {f : A.B} (hf : IsTeichmullerSeries A x f) :
    HasSum (fun ε => A'.a1 (A'.trm (frob p (windowIndex₄ m i ε) (windowCoeff p m i ω ε * frob p ε x)) (windowIndex₄ m i ε)))
      (X.β1 (A.a1 f) * A'.a1 (A'.ds ω)) := by
  have hD : (0 : ℤ) < (m : ℤ) + 1 := by positivity
  have hsub : ω.support ⊆ Finset.Ico i (i + ((m : ℤ) + 1)) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hW k (Finsupp.mem_support_iff.1 hk)
    push_cast at h2
    exact Finset.mem_Ico.2 ⟨h1, h2⟩
  rw [inner_digitSum_eq_sum A' _ ω hsub, Finset.mul_sum]
  let G : ℤ → ℤ → A'.B1 := fun s ε => if ((m : ℤ) + 1) ∣ ε + s then
    A'.a1 (A'.trm (ω s * frob p ((ε + s) / ((m : ℤ) + 1)) x)
      (s - m * ((ε + s) / ((m : ℤ) + 1)))) else 0
  have hG : ∀ s, HasSum (G s) (X.β1 (A.a1 f) * A'.a1 (A'.trm (ω s) s)) := by
    intro s
    have inj : Function.Injective (fun l : ℤ => ((m : ℤ) + 1) * l - s) := by
      intro a b hab
      have : ((m : ℤ) + 1) * a = ((m : ℤ) + 1) * b := by simpa using hab
      exact mul_left_cancel₀ hD.ne' this
    rw [← inj.hasSum_iff]
    · have e : G s ∘ (fun l : ℤ => ((m : ℤ) + 1) * l - s) =
          fun l : ℤ => A'.a1 (A'.trm (ω s * frob p l x) (s - m * l)) := by
        funext l
        have e1 : ((m : ℤ) + 1) * l - s + s = ((m : ℤ) + 1) * l := by ring
        simp only [Function.comp, G, e1, Dvd.intro _ rfl, if_true,
          Int.mul_ediv_cancel_left _ hD.ne']
      rw [e]
      exact hasSum_eigenvector_mul_term X hf (ω s) s
    · intro ε hε
      have : ¬ ((m : ℤ) + 1) ∣ ε + s := by
        rintro ⟨l, hl⟩
        exact hε ⟨l, by simp only; linarith⟩
      simp only [G, this, if_false]
  have h := hasSum_sum (s := Finset.Ico i (i + ((m : ℤ) + 1))) (fun s _ => hG s)
  have e : (fun ε => A'.a1 (A'.trm (frob p (windowIndex₄ m i ε) (windowCoeff p m i ω ε * frob p ε x)) (windowIndex₄ m i ε))) =
      fun ε => ∑ s ∈ Finset.Ico i (i + ((m : ℤ) + 1)), G s ε := by
    funext ε
    rw [Finset.sum_eq_single (windowIndex₂ m i ε)]
    · rw [frobTerm]
      simp only [G, sDvd m i ε, if_true]
      rfl
    · intro s hs hne
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hs
      have : ¬ ((m : ℤ) + 1) ∣ ε + s := fun hd => hne (sUniq m i ε s h1 h2 hd)
      simp only [G, this, if_false]
    · intro hn
      exact absurd (Finset.mem_Ico.2 (windowIndex_mem_window m i ε)) hn
  rw [e]
  exact h

include X in
theorem decBound (hA : A.HasIndexTheory) (ω : ℤ →₀ F) (i : ℤ) {x : F} {f : A.B} (hf : IsTeichmullerSeries A x f) (ε : ℤ) :
    ‖frob p (windowIndex₄ m i ε) (windowCoeff p m i ω ε * frob p ε x)‖ * (A'.ρ ^ p) ^ windowIndex₄ m i ε ≤
      ‖A.a1 f‖ * ‖A'.a1 (A'.ds ω)‖ := by
  have hr := rhoPowPos A'
  have e1 : (A'.ρ ^ p) ^ m = A.ρ ^ p := by rw [← pow_mul, mul_comm, pow_mul, X.hρ]
  have e2 : (A'.ρ ^ p) ^ windowIndex₄ m i ε =
      (A'.ρ ^ p) ^ windowIndex₂ m i ε * (A.ρ ^ p) ^ (-windowQuotient m i ε) := by
    have e3 : (A.ρ ^ p) ^ (-windowQuotient m i ε) = (A'.ρ ^ p) ^ (-((m : ℤ) * windowQuotient m i ε)) := by
      rw [← e1, ← zpow_natCast (A'.ρ ^ p) m, ← zpow_mul]
      congr 1
      ring
    unfold windowIndex₄
    rw [e3, sub_eq_add_neg, zpow_add₀ hr.ne']
  rw [frobTerm, e2, norm_mul]
  have h1 := norm_frobenius_term_le A hA hf (windowQuotient m i ε)
  have h2 : ‖ω (windowIndex₂ m i ε)‖ * (A'.ρ ^ p) ^ windowIndex₂ m i ε ≤ ‖A'.a1 (A'.ds ω)‖ := A'.orth1 ω _
  have h3 := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  calc _ = ‖frob p (windowQuotient m i ε) x‖ * (A.ρ ^ p) ^ (-windowQuotient m i ε) *
        (‖ω (windowIndex₂ m i ε)‖ * (A'.ρ ^ p) ^ windowIndex₂ m i ε) := by ring
    _ ≤ _ := h3
end

end CongruenceWindowDecomposition

open CongruenceWindowDecomposition in
theorem tProd (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] (h1 : T.AnnulusIndexTheory p F) (h2 : T.BoundedElementsClosureTheorem p F) : T.TProd p F := by
  intro A A' m X
  have hP : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun x f χ b a hf hχ hx hb ha => EigenvectorDigitSumProduct.prodBdd X (h2 A') hf hχ hx hb ha, ?_⟩
  intro ω i hW
  refine ⟨windowCoeff p m i ω, windowIndex₄ m i, fun x f hf => ⟨decSum X ω i hW hf, decBound X (h1 A) ω i hf⟩, ?_, ?_⟩
  · intro b hb ε
    unfold windowCoeff
    rw [FrobeniusPowerTerms.frobNorm, ← expId (p : ℝ) hP m ε (windowIndex₂ m i ε) (windowQuotient m i ε) (sEq m i ε) b]
    exact Real.rpow_le_rpow (norm_nonneg _) (hb _) (zpow_pos hP _).le
  · intro s b hs ε hd
    have hne : ω s ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hs
      exact (Real.exp_pos _).ne hs
    obtain ⟨w1, w2⟩ := hW s hne
    push_cast at w2
    have e := sUniq m i ε s w1 w2 hd
    unfold windowCoeff
    rw [FrobeniusPowerTerms.frobNorm, ← e, hs, ← expId (p : ℝ) hP m ε s (windowQuotient m i ε) (e ▸ sEq m i ε) b]

end PhiModuleTheory.C
end
section

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.C
namespace AnnulusNormalForm
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]
variable (A : AnnulusRings p F)

def NormalFormAlternative (d : ℕ) (θ : ℝ) (a : A.B1) : Prop :=
  ∃ (b : A.B) (ω : ℤ →₀ F) (r : A.B1) (i s : ℤ) (A0 A1 : ℝ),
    a - (A.a1 b - A.pw d * A.fa b) = A.a1 (A.ds ω) + r ∧ (∀ k, ω k ≠ 0 → i ≤ k ∧ k < i + d) ∧
    0 < A0 ∧ θ * A0 < A1 ∧ A1 ≤ A0 ∧
    (∀ k : ℤ, ‖ω k‖ ≤ Real.exp (A0 * (p : ℝ) ^ ((k : ℝ) / d))) ∧
    ‖ω s‖ = Real.exp (A1 * (p : ℝ) ^ ((s : ℝ) / d)) ∧
    Bdd A d (A0 * (p : ℝ) ^ (-(A.e : ℝ) / d)) r

theorem altOf {d : ℕ} {θ b : ℝ} {a y : A.B1} {w : A.B} {ω : ℤ →₀ F} {r : A.B1} {M : ℝ} {i s : ℤ}
    (hw : a - y = A.a1 w - A.pw d * A.fa w) (hb : 0 < b)
    (hE : Eqv A d M y (A.a1 (A.ds ω) + r)) (hwin : ∀ k, ω k ≠ 0 → i ≤ k ∧ k < i + d)
    (hω : ∀ k : ℤ, ‖ω k‖ ≤ Real.exp (b * (p : ℝ) ^ ((k : ℝ) / d)))
    (hs : Real.exp (θ * b * (p : ℝ) ^ ((s : ℝ) / d)) < ‖ω s‖)
    (hr : Bdd A d (b * (p : ℝ) ^ (-(A.e : ℝ) / d)) r) : NormalFormAlternative A d θ a := by
  have hP : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨z, e, _, _⟩ := hE
  have hQ : 0 < (p : ℝ) ^ ((s : ℝ) / d) := Real.rpow_pos_of_pos hP _
  have hpos : 0 < ‖ω s‖ := (Real.exp_pos _).trans hs
  refine ⟨w + z, ω, r, i, s, b, Real.log ‖ω s‖ / (p : ℝ) ^ ((s : ℝ) / d), ?_, hwin, hb, ?_, ?_, hω,
    ?_, hr⟩
  · rw [map_add, map_add]
    linear_combination hw + e
  · rw [lt_div_iff₀ hQ]
    exact (Real.lt_log_iff_exp_lt hpos).2 hs
  · rw [div_le_iff₀ hQ]
    exact (Real.log_le_iff_le_exp hpos).2 (hω s)
  · rw [div_mul_cancel₀ _ hQ.ne', Real.exp_log hpos]

theorem stepNF (hB : BoundedElementsClosure A) {d : ℕ} (hd : 0 < d) {θ θ' b W : ℝ} (hb : 0 < b) (hθ0 : 0 < θ)
    (hθ : θ ≤ θ') (he : (p : ℝ) ^ (-(A.e : ℝ) / d) ≤ θ') {i : ℤ}
    (hi : Real.exp (b * (p : ℝ) ^ (((i : ℝ) + d) / d)) * (A.ρ ^ p) ^ i ≤ W) {y : A.B1}
    (hy : Bdd A d b y) :
    (∃ (ω : ℤ →₀ F) (r : A.B1) (s : ℤ), Eqv A d (max ‖y‖ W) y (A.a1 (A.ds ω) + r) ∧
      (∀ k, ω k ≠ 0 → i ≤ k ∧ k < i + d) ∧
      (∀ k : ℤ, ‖ω k‖ ≤ Real.exp (b * (p : ℝ) ^ ((k : ℝ) / d))) ∧
      Real.exp (θ * b * (p : ℝ) ^ ((s : ℝ) / d)) < ‖ω s‖ ∧
      Bdd A d (b * (p : ℝ) ^ (-(A.e : ℝ) / d)) r) ∨
    ∃ y', Bdd A d (θ' * b) y' ∧ Eqv A d (max ‖y‖ W) y y' ∧ ‖y'‖ ≤ W := by
  have hP : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ω, r, hE, hwin, hω, hr, hn⟩ := hB.boundedMergeWindow d b W y i hd hb hy hi
  by_cases hs : ∃ s : ℤ, Real.exp (θ * b * (p : ℝ) ^ ((s : ℝ) / d)) < ‖ω s‖
  · obtain ⟨s, hs⟩ := hs
    exact Or.inl ⟨ω, r, s, hE, hwin, hω, hs, hr⟩
  · push Not at hs
    have hθb : 0 ≤ θ' * b := mul_nonneg (hθ0.le.trans hθ) hb.le
    refine Or.inr ⟨_, hB.add d _ _ _ hd hθb ?_ ?_, hE, hn⟩
    · intro ε hε
      refine ⟨ω, by simpa using hε, fun k => (hs k).trans (Real.exp_le_exp.2 ?_)⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ hb.le)
        (Real.rpow_pos_of_pos hP _).le
    · refine hB.mono d _ _ r ?_ hr
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right he hb.le

theorem exists_eq_sub_frobenius_of_equivalent_seq (hB : BoundedElementsClosure A) (d : ℕ) (y : ℕ → A.B1) (W : ℕ → ℝ)
    (hW : Filter.Tendsto W Filter.atTop (nhds 0))
    (h1 : ∀ n, Eqv A d (max ‖y n‖ (W n)) (y n) (y (n + 1))) (h2 : ∀ n, ‖y (n + 1)‖ ≤ W n) :
    ∃ z, y 0 = A.a1 z - A.pw d * A.fa z := by
  have hy : Filter.Tendsto (fun n => ‖y n‖) Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact squeeze_zero (fun _ => norm_nonneg _) h2 hW
  have hM : Filter.Tendsto (fun n => max ‖y n‖ (W n)) Filter.atTop (nhds 0) := by
    simpa using hy.max hW
  obtain ⟨z, hz⟩ := hB.boundedSummation d _ y (fun n => y (n + 1)) hM h1
  refine ⟨z, ?_⟩
  have h3 := hz.tendsto_sum_nat
  simp_rw [Finset.sum_range_sub'] at h3
  have h4 : Filter.Tendsto (fun n => y 0 - y n) Filter.atTop (nhds (y 0 - 0)) :=
    tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.2 hy)
  rw [sub_zero] at h4
  exact tendsto_nhds_unique h4 h3

theorem seqData {d : ℕ} (hd : 0 < d) {θ' b0 : ℝ} (h0 : 0 < θ') (h1 : θ' < 1) (hb0 : 0 < b0) :
    ∃ (i : ℕ → ℤ) (W : ℕ → ℝ), Filter.Tendsto W Filter.atTop (nhds 0) ∧
      ∀ n, Real.exp ((θ' ^ n * b0) * (p : ℝ) ^ (((i n : ℝ) + d) / d)) * (A.ρ ^ p) ^ (i n) ≤ W n := by
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlogP : 0 < Real.log p := Real.log_pos hP1
  have hlogθ : Real.log θ' < 0 := Real.log_neg h0 h1
  have hr0 : 0 < A.ρ ^ p := pow_pos A.ρ0 _
  have hr1 : A.ρ ^ p < 1 := pow_lt_one₀ A.ρ0.le A.ρ1 (Fact.out : p.Prime).ne_zero
  let L : ℕ → ℝ := fun n => d * Real.logb p (1 / (θ' ^ n * b0))
  have hL : Filter.Tendsto L Filter.atTop Filter.atTop := by
    have e : ∀ n : ℕ, L n = (d * (-Real.log θ') / Real.log p) * n +
        d * (-Real.log b0) / Real.log p := by
      intro n
      simp only [L, Real.logb, one_div]
      rw [Real.log_inv, Real.log_mul (by positivity) hb0.ne', Real.log_pow]
      field_simp
      ring
    have hc : 0 < d * (-Real.log θ') / Real.log p := by
      have : 0 < -Real.log θ' := by linarith
      positivity
    refine Filter.Tendsto.congr (fun n => (e n).symm) ?_
    exact Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hI : Filter.Tendsto (fun n => ⌊L n⌋) Filter.atTop Filter.atTop :=
    tendsto_floor_atTop.comp hL
  have hZ : Filter.Tendsto (fun i : ℤ => (A.ρ ^ p) ^ i) Filter.atTop (nhds 0) := by
    rw [← Nat.map_cast_int_atTop, Filter.tendsto_map'_iff]
    simpa [Function.comp_def] using tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  refine ⟨fun n => ⌊L n⌋, fun n => Real.exp p * (A.ρ ^ p) ^ ⌊L n⌋, ?_, fun n => ?_⟩
  · simpa using (hZ.comp hI).const_mul (Real.exp p)
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (zpow_pos hr0 _).le
    have hb : 0 < θ' ^ n * b0 := by positivity
    have hf : ((⌊L n⌋ : ℤ) : ℝ) ≤ L n := Int.floor_le _
    have e1 : (((⌊L n⌋ : ℤ) : ℝ) + d) / d = ((⌊L n⌋ : ℤ) : ℝ) / d + 1 := by field_simp
    have e2 : (p : ℝ) ^ (((⌊L n⌋ : ℤ) : ℝ) / d) ≤ 1 / (θ' ^ n * b0) := by
      have e3 : L n / d = Real.logb p (1 / (θ' ^ n * b0)) := by
        simp only [L]
        field_simp
      calc (p : ℝ) ^ (((⌊L n⌋ : ℤ) : ℝ) / d) ≤ (p : ℝ) ^ (L n / d) :=
            Real.rpow_le_rpow_of_exponent_le hP1.le (div_le_div_of_nonneg_right hf hd'.le)
        _ = 1 / (θ' ^ n * b0) := by
            rw [e3, Real.rpow_logb hP0 hP1.ne' (by positivity)]
    rw [e1, Real.rpow_add hP0, Real.rpow_one]
    calc θ' ^ n * b0 * ((p : ℝ) ^ (((⌊L n⌋ : ℤ) : ℝ) / d) * p)
        ≤ θ' ^ n * b0 * (1 / (θ' ^ n * b0) * p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 hP0.le) hb.le
      _ = p := by field_simp

theorem nfMain (hB : BoundedElementsClosure A) (d : ℕ) (θ : ℝ) (a : A.B1) (hd : 0 < d) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hno : ¬ NormalFormAlternative A d θ a) : ∃ b : A.B, a = A.a1 b - A.pw d * A.fa b := by
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he' : (0 : ℝ) < A.e := by exact_mod_cast A.he
  obtain ⟨θ', hθ', he, h0, h1⟩ : ∃ θ' : ℝ, θ ≤ θ' ∧ (p : ℝ) ^ (-(A.e : ℝ) / d) ≤ θ' ∧ 0 < θ' ∧
      θ' < 1 := by
    refine ⟨max θ ((p : ℝ) ^ (-(A.e : ℝ) / d)), le_max_left _ _, le_max_right _ _,
      hθ0.trans_le (le_max_left _ _), max_lt hθ1 ?_⟩
    exact Real.rpow_lt_one_of_one_lt_of_neg hP1 (div_neg_of_neg_of_pos (by linarith) hd')
  obtain ⟨b0, hb0, hy0⟩ := hB.ex d a hd
  obtain ⟨i, W, hW, hi⟩ := seqData A hd h0 h1 hb0
  have step : ∀ (n : ℕ) (y : A.B1), (Bdd A d (θ' ^ n * b0) y ∧
      ∃ w, a - y = A.a1 w - A.pw d * A.fa w) → ∃ y', (Bdd A d (θ' ^ (n + 1) * b0) y' ∧
      ∃ w, a - y' = A.a1 w - A.pw d * A.fa w) ∧ Eqv A d (max ‖y‖ (W n)) y y' ∧ ‖y'‖ ≤ W n := by
    rintro n y ⟨hy, w, hw⟩
    have hb : 0 < θ' ^ n * b0 := by positivity
    rcases stepNF A hB hd hb hθ0 hθ' he (hi n) hy with ⟨ω, r, s, hE, hwin, hω, hs, hr⟩ |
      ⟨y', hy', hE, hn⟩
    · exact absurd (altOf A hw hb hE hwin hω hs hr) hno
    · refine ⟨y', ⟨?_, ?_⟩, hE, hn⟩
      · have e : θ' ^ (n + 1) * b0 = θ' * (θ' ^ n * b0) := by ring
        rw [e]
        exact hy'
      · obtain ⟨z, e, _, _⟩ := hE
        refine ⟨w + z, ?_⟩
        rw [map_add, map_add]
        linear_combination hw + e
  choose! nxt hnxt using step
  let y : ℕ → A.B1 := fun n => Nat.rec a (fun n v => nxt n v) n
  have hyP : ∀ n, Bdd A d (θ' ^ n * b0) (y n) ∧ ∃ w, a - y n = A.a1 w - A.pw d * A.fa w := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero, one_mul]; exact hy0, 0, by show a - a = _; simp⟩
    | succ n ih => exact (hnxt n (y n) ih).1
  exact exists_eq_sub_frobenius_of_equivalent_seq A hB d y W hW (fun n => (hnxt n (y n) (hyP n)).2.1)
    (fun n => (hnxt n (y n) (hyP n)).2.2)

end AnnulusNormalForm

theorem tNF (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] (_h1 : T.AnnulusIndexTheory p F) (h2 : T.BoundedElementsClosureTheorem p F) : T.PhiModuleInitialReduction p F := by
  intro A d θ a hd hθ0 hθ1
  by_cases h : AnnulusNormalForm.NormalFormAlternative A d θ a
  · exact Or.inr h
  · exact Or.inl (AnnulusNormalForm.nfMain A (h2 A) d θ a hd hθ0 hθ1 h)

end PhiModuleTheory.C
end
