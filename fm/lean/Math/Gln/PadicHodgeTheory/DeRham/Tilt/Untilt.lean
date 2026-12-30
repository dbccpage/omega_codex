import Gln.PadicHodgeTheory.DeRham.Tilt.Basic
import Gln.PadicHodgeTheory.DeRham.Tilt.ApproximateRoots

noncomputable section

namespace DeRhamLocal.PurityAux

open Polynomial WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem q_pos : 0 < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

theorem exists_q_pow_le {η : ℝ} (pos : 0 < η) : ∃ n : ℕ, 𝐪 ^ p ^ n ≤ η := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (q_lt_one (p := p))
  exact ⟨n, (pow_le_pow_of_le_one q_pos.le q_lt_one.le
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans hn.le⟩

theorem nrm_zero : nrm (0 : Flat p) = 0 := nrm_eq_zero.2 rfl

theorem nrm_one : nrm (1 : Flat p) = 1 := by simp [nrm]

theorem nrm_pos {x : Flat p} (h : x ≠ 0) : 0 < nrm x :=
  (nrm_nonneg x).lt_of_ne fun e => h (nrm_eq_zero.1 e.symm)

theorem norm_add_le' {a b : ℂ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem norm_sub_le' {a b : ℂ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact norm_add_le' ha (by rwa [norm_neg])

theorem norm_p_mul_theta (b : Ainf p) : ‖(p : ℂ_[p]) * theta p b‖ ≤ 𝐪 := by
  rw [norm_mul, norm_p_C]
  exact mul_le_of_le_one_right q_pos.le (norm_theta_le b)

theorem norm_theta_sub_sharp (a : Ainf p) : ‖theta p a - sharp p (constantCoeff a)‖ ≤ 𝐪 := by
  obtain ⟨b, e, -⟩ := exists_eq_teichmuller_add a
  have : theta p a = sharp p (a.coeff 0) + p * theta p b := by
    conv_lhs => rw [e]
    simp [theta_teichmuller]
  rw [this]
  simpa using norm_p_mul_theta b

theorem nrm_sub_le_of_sharp {x y : Flat p} (h : ‖sharp p x - sharp p y‖ ≤ 𝐪) : nrm (x - y) ≤ 𝐪 := by
  have := norm_theta_sub_sharp (teichmuller p x - teichmuller p y)
  simp only [map_sub, theta_teichmuller, WittVector.constantCoeff_apply, teichmuller_coeff_zero] at this
  simpa [nrm] using norm_sub_le' h this

structure Saturated (B : Subring (Flat p)) : Prop where
  int : ∀ z, IsIntegral B z → z ∈ B
  div : ∀ x y, x ∈ B → x ≠ 0 → x * y ∈ B → y ∈ B
  eps : rt 1 (epsF p) ∈ B

def wittOf (B : Subring (Flat p)) : Subring (Ainf p) := (WittVector.map (p := p) B.subtype).range

def untilt (B : Subring (Flat p)) : Subring ℂ_[p] := ((wittOf B).map (theta p)).topologicalClosure

variable {B : Subring (Flat p)}

theorem mem_wittOf {a : Ainf p} : a ∈ wittOf B ↔ ∀ n, a.coeff n ∈ B := by
  constructor
  · rintro ⟨b, rfl⟩ n
    rw [map_coeff]
    exact (b.coeff n).2
  · intro h
    exact ⟨WittVector.mk p fun n => ⟨_, h n⟩, by ext n : 1; simp [map_coeff]⟩

theorem isClosed_untilt : IsClosed (untilt B : Set ℂ_[p]) := Subring.isClosed_topologicalClosure _

theorem theta_mem {a : Ainf p} (h : a ∈ wittOf B) : theta p a ∈ untilt B :=
  Subring.le_topologicalClosure _ ⟨a, h, rfl⟩

theorem teich_mem {x : Flat p} (h : x ∈ B) : teichmuller p x ∈ wittOf B :=
  ⟨teichmuller p ⟨x, h⟩, map_teichmuller ..⟩

theorem sharp_mem {x : Flat p} (h : x ∈ B) : sharp p x ∈ untilt B := theta_mem (teich_mem h)

theorem exists_theta_near {s : ℂ_[p]} (h : s ∈ untilt B) {η : ℝ} (pos : 0 < η) :
    ∃ a ∈ wittOf B, ‖s - theta p a‖ < η := by
  obtain ⟨_, ⟨a, ha, rfl⟩, lt⟩ := Metric.mem_closure_iff.1 h η pos
  exact ⟨a, ha, by rwa [dist_eq_norm] at lt⟩

theorem exists_sharp_near {s : ℂ_[p]} (h : s ∈ untilt B) : ∃ y ∈ B, ‖s - sharp p y‖ ≤ 𝐪 := by
  obtain ⟨a, ha, lt⟩ := exists_theta_near h (q_pos (p := p))
  exact ⟨constantCoeff a, mem_wittOf.1 ha 0, by simpa using norm_add_le' lt.le (norm_theta_sub_sharp a)⟩

theorem padicInt_mem (c : ℤ_[p]) : algebraMap ℚ_[p] ℂ_[p] c ∈ untilt B := by
  rw [← theta_padicIntToAinf]
  refine theta_mem (mem_wittOf.2 fun n => ?_)
  simp only [zW, RingHom.comp_apply, map_coeff]
  generalize WittVector.coeff _ n = t
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective t
  rw [map_natCast]
  exact natCast_mem B k

namespace Saturated

variable (hB : Saturated B)
include hB

theorem root_mem₂ {x : Flat p} (h : x ∈ B) (n : ℕ) : rt n x ∈ B := by
  refine hB.int _ (IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n) ?_)
  rw [root_pow₂]
  exact isIntegral_algebraMap (x := (⟨x, h⟩ : B))

theorem exists_mul {x y : Flat p} (hx : x ∈ B) (hy : y ∈ B) (pos : 0 < nrm x) (le : nrm y ≤ nrm x) :
    ∃ w ∈ B, y = x * w := by
  obtain ⟨w, rfl⟩ := flat_dvd_iff.2 le
  exact ⟨w, hB.div x w hx (by rintro rfl; simp [nrm_zero] at pos) hy, rfl⟩

theorem exists_root {P : B[X]} (m : P.Monic) (pos : 0 < P.natDegree) : ∃ z ∈ B, aeval z P = 0 := by
  obtain ⟨z, hz⟩ := (flat_splits (m.map (algebraMap B (Flat p)))).exists_eval_eq_zero (by
    rw [m.degree_map]
    exact (natDegree_pos_iff_degree_pos.1 pos).ne')
  rw [eval_map_algebraMap] at hz
  exact ⟨z, hB.int z ⟨P, m, hz⟩, hz⟩

theorem theta_eq {a : Ainf p} (h : a ∈ wittOf B) :
    ∃ b ∈ wittOf B, theta p a = sharp p (constantCoeff a) + p * theta p b := by
  obtain ⟨b, e, hb⟩ := exists_eq_teichmuller_add a
  refine ⟨b, mem_wittOf.2 fun n => hb n ▸ hB.root_mem₂ (mem_wittOf.1 h _) 1, ?_⟩
  conv_lhs => rw [e]
  simp [theta_teichmuller]

theorem inv_mem {s : ℂ_[p]} (h : s ∈ untilt B) (one : ‖s‖ = 1) : s⁻¹ ∈ untilt B := by
  obtain ⟨y, hy, le⟩ := exists_sharp_near h
  have ny : nrm y = 1 := by
    refine (nrm_le_one y).antisymm (not_lt.1 fun lt => ?_)
    have := (IsUltrametricDist.norm_add_le_max (s - sharp p y) (sharp p y)).trans_lt
      (max_lt (le.trans_lt q_lt_one) lt)
    simp [one] at this
  obtain ⟨v, hv, e⟩ := hB.exists_mul hy (one_mem _) (by simp [ny]) (by simp [ny, nrm_one])
  have e' : sharp p y * sharp p v = 1 := by rw [← map_mul, ← e, map_one]
  have lt : ‖1 - s * sharp p v‖ < 1 := by
    rw [show 1 - s * sharp p v = -((s - sharp p y) * sharp p v) by rw [← e']; ring, norm_neg, norm_mul]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (nrm_le_one v)).trans le).trans_lt q_lt_one
  have := mul_mem (inv_one_sub_mem _ isClosed_untilt
    (sub_mem (one_mem _) (mul_mem h (sharp_mem hv))) lt) (sharp_mem hv)
  have v0 : sharp p v ≠ 0 := right_ne_zero_of_mul_eq_one e'
  rwa [sub_sub_cancel, mul_inv, inv_mul_cancel_right₀ v0] at this

theorem exists_uniformizer : ∃ ϖ ∈ B, nrm ϖ = 𝐪 ∧ ∃ u ∈ untilt B, (p : ℂ_[p]) = sharp p ϖ * u := by
  have hξ := associated_xi (p := p)
  set ξ := ∑ i ∈ Finset.range p, teichmuller p (rt 1 (epsF p)) ^ i
  have mem : ξ ∈ wittOf B := sum_mem fun i _ => pow_mem (teich_mem hB.eps) i
  have h0 : theta p ξ = 0 := theta_eq_zero_iff.2 hξ.symm.dvd
  have hn : nrm (constantCoeff ξ) = 𝐪 := by
    have h := hξ.map (constantCoeff (p := p) (R := Flat p))
    have e : constantCoeff (omega p) = pF p := by
      rw [omega, map_sub, map_natCast, CharP.cast_eq_zero, sub_zero, WittVector.constantCoeff_apply,
        teichmuller_coeff_zero]
    rw [e] at h
    rw [← tiltNorm_pFlat]
    exact le_antisymm (flat_dvd_iff.1 h.symm.dvd) (flat_dvd_iff.1 h.dvd)
  obtain ⟨b, hb, e⟩ := hB.theta_eq mem
  have e' : sharp p (constantCoeff ξ) = p * (-theta p b) := by
    rw [h0] at e
    linear_combination -e
  have nb : ‖-theta p b‖ = 1 := by
    have := hn
    rw [nrm, e', norm_mul, norm_p_C] at this
    exact mul_left_cancel₀ q_pos.ne' (this.trans (mul_one _).symm)
  refine ⟨_, mem_wittOf.1 mem 0, hn, _, hB.inv_mem (neg_mem (theta_mem hb)) nb, ?_⟩
  have b0 : -theta p b ≠ 0 := by
    intro h
    simp [h] at nb
  rw [← WittVector.constantCoeff_apply, e', mul_inv_cancel_right₀ b0]

theorem div_sharp_mem_aux {s : ℂ_[p]} (h : s ∈ untilt B) {x : Flat p} (hx : x ∈ B) (big : 𝐪 ≤ nrm x)
    (le : ‖s‖ ≤ nrm x) : s / sharp p x ∈ untilt B := by
  have pos : 0 < nrm x := q_pos.trans_le big
  have x0 : sharp p x ≠ 0 := norm_pos_iff.1 pos
  obtain ⟨ϖ, hϖ, nϖ, u, hu, e⟩ := hB.exists_uniformizer
  obtain ⟨w, hw, rfl⟩ := hB.exists_mul hx hϖ pos (nϖ ▸ big)
  rw [← SetLike.mem_coe, ← isClosed_untilt.closure_eq, Metric.mem_closure_iff]
  intro η hη
  obtain ⟨a, ha, lt⟩ := exists_theta_near h (lt_min pos (mul_pos hη pos))
  refine ⟨theta p a / sharp p x, ?_, ?_⟩
  · obtain ⟨b, hb, e'⟩ := hB.theta_eq ha
    have h1 : ‖theta p a‖ ≤ nrm x := by
      simpa using norm_sub_le' le (lt.le.trans (min_le_left ..))
    have h2 : nrm (constantCoeff a) ≤ nrm x := by
      simpa [nrm] using norm_sub_le' h1 ((norm_theta_sub_sharp a).trans big)
    obtain ⟨y, hy, e''⟩ := hB.exists_mul hx (mem_wittOf.1 ha 0) pos h2
    have : theta p a / sharp p x = sharp p y + sharp p w * u * theta p b := by
      rw [div_eq_iff x0, e', WittVector.constantCoeff_apply, e'', e, map_mul, map_mul]
      ring
    rw [this]
    exact add_mem (sharp_mem hy) (mul_mem (mul_mem (sharp_mem hw) hu) (theta_mem hb))
  · rw [dist_eq_norm, ← sub_div, norm_div]
    exact (div_lt_iff₀ pos).2 (lt.trans_le (min_le_right ..))

theorem div_sharp_mem {s : ℂ_[p]} (h : s ∈ untilt B) {x : Flat p} (hx : x ∈ B) (pos : 0 < nrm x)
    (le : ‖s‖ ≤ nrm x) : s / sharp p x ∈ untilt B := by
  obtain ⟨n, hn⟩ := exists_q_pow_le (p := p) pos
  have hy := hB.root_mem₂ hx n
  rw [← root_pow₂ n x] at le hn ⊢
  generalize rt n x = y at hy le hn
  rw [nrm_pow] at hn le
  have big : 𝐪 ≤ nrm y :=
    le_of_pow_le_pow_left₀ (pow_pos (Fact.out : p.Prime).pos n).ne' (nrm_nonneg y) hn
  have pos : 0 < nrm y := q_pos.trans_le big
  rw [map_pow]
  clear hn
  generalize p ^ n = k at le
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ] at le
    rw [pow_succ, ← div_div]
    refine hB.div_sharp_mem_aux
      (ih (le.trans (mul_le_of_le_one_right (pow_pos pos k).le (nrm_le_one y)))) hy big ?_
    rw [norm_div, norm_pow]
    exact (div_le_iff₀' (pow_pos pos k)).2 le

theorem exists_nrm_eq {c : ℂ_[p]} (le : ‖c‖ ≤ 1) : ∃ x ∈ B, nrm x = ‖c‖ := by
  by_cases c0 : c = 0
  · exact ⟨0, zero_mem _, by simp [c0, nrm_zero]⟩
  obtain ⟨a, e⟩ := exists_norm_eq_rpow c0
  have a0 : 0 ≤ a := by
    by_contra h
    have : (a : ℝ) < 0 := by exact_mod_cast not_le.1 h
    have := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (q_pos (p := p)) q_lt_one this
    linarith
  obtain ⟨ϖ, hϖ, nϖ, -⟩ := hB.exists_uniformizer
  obtain ⟨z, hz, h⟩ := hB.exists_root (monic_X_pow_sub_C ((⟨ϖ, hϖ⟩ : B) ^ a.num.toNat) a.den_ne_zero)
    (by rw [natDegree_X_pow_sub_C]; exact a.den_pos)
  have h' : z ^ a.den = ϖ ^ a.num.toNat := by
    rw [← sub_eq_zero]
    simp only [map_sub, map_pow, aeval_X, aeval_C] at h
    exact h
  refine ⟨z, hz, (pow_left_inj₀ (nrm_nonneg z) (norm_nonneg c) a.den_ne_zero).1 ?_⟩
  rw [← nrm_pow, h', nrm_pow, nϖ, e, ← Real.rpow_mul_natCast q_pos.le, ← Real.rpow_natCast]
  congr 1
  have h1 : ((a.num.toNat : ℤ) : ℝ) = (a.num : ℝ) := by rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 a0)]
  have h2 : (a : ℝ) * a.den = a.num := by exact_mod_cast Rat.mul_den_eq_num a
  rw [h2, ← h1, Int.cast_natCast]

theorem div_mem {t s : ℂ_[p]} (ht : t ∈ untilt B) (hs : s ∈ untilt B) (le : ‖t / s‖ ≤ 1) :
    t / s ∈ untilt B := by
  by_cases s0 : s = 0
  · simp [s0]
  have pos := norm_pos_iff.2 s0
  rw [norm_div, div_le_one pos] at le
  have s1 : ‖s‖ ≤ 1 := by
    obtain ⟨y, -, h⟩ := exists_sharp_near hs
    simpa using norm_add_le' (h.trans q_lt_one.le) (nrm_le_one y)
  obtain ⟨x, hx, e⟩ := hB.exists_nrm_eq s1
  have x0 : sharp p x ≠ 0 := norm_pos_iff.1 (pos.trans_eq e.symm)
  have := mul_mem (hB.div_sharp_mem ht hx (e ▸ pos) (e ▸ le))
    (hB.inv_mem (hB.div_sharp_mem hs hx (e ▸ pos) e.ge) (by
      rw [norm_div, ← e]
      exact div_self (e ▸ pos).ne'))
  convert this using 1
  field_simp

theorem toPadicComplex_mem_untilt (a : PadicAlgClIntegers₃ p) : toC p a ∈ untilt B := by
  let K := (Subfield.closure (untilt B : Set ℂ_[p])).topologicalClosure
  have sub : ∀ s ∈ untilt B, s ∈ K := fun s h =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure h)
  have ball : ∀ c ∈ K, ‖c‖ ≤ 1 → c ∈ untilt B := by
    intro c hc le
    rw [← SetLike.mem_coe, ← isClosed_untilt.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨b, hb, lt⟩ := Metric.mem_closure_iff.1 hc _ (lt_min hη one_pos)
    obtain ⟨t, ht, s, hs, rfl⟩ := Subfield.mem_closure_iff.1 hb
    rw [Subring.closure_eq] at ht hs
    refine ⟨_, hB.div_mem ht hs ?_, lt.trans_le (min_le_left ..)⟩
    rw [dist_eq_norm] at lt
    have := norm_sub_le' le (lt.le.trans (min_le_right ..))
    rwa [sub_sub_cancel] at this
  refine ball _ ?_ (norm_toPadicComplex_le_one a)
  refine mem_of_approx_roots K (Subfield.isClosed_topologicalClosure _)
    ⟨(p : ℂ_[p])⁻¹, K.inv_mem (natCast_mem K p), ?_⟩ (q_pos (p := p)).le q_lt_one ?_ ?_ ?_ (norm_toPadicComplex_le_one a)
  · rw [norm_inv, norm_p_C, inv_inv]
    exact Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  · intro c le
    obtain ⟨x, hx, e⟩ := hB.exists_nrm_eq le
    exact ⟨_, sub _ (sharp_mem hx), e⟩
  · intro Q m pos le
    choose y hy near using fun n => exists_sharp_near (ball _ (Q.coeff n).2 (le n))
    have hdeg := degree_sum_fin_lt fun i : Fin Q.natDegree => (⟨y i, hy i⟩ : B)
    obtain ⟨z, hz, h⟩ := hB.exists_root (monic_X_pow_add hdeg) (by
      rwa [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow])
    have h' : z ^ Q.natDegree + ∑ i ∈ Finset.range Q.natDegree, y i * z ^ i = 0 := by
      rw [Finset.sum_range]
      simp only [map_add, map_pow, map_sum, map_mul, aeval_X, aeval_C] at h
      exact h
    have := norm_theta_sub_sharp (teichmuller p z ^ Q.natDegree +
      ∑ i ∈ Finset.range Q.natDegree, teichmuller p (y i) * teichmuller p z ^ i)
    simp only [map_add, map_pow, map_sum, map_mul, theta_teichmuller, WittVector.constantCoeff_apply,
      teichmuller_coeff_zero] at this
    rw [h', show sharp p 0 = 0 from norm_eq_zero.1 nrm_zero, sub_zero] at this
    refine ⟨⟨_, sub _ (sharp_mem hz)⟩, ?_⟩
    have h2 : ‖∑ i ∈ Finset.range Q.natDegree,
        ((Q.coeff i : ℂ_[p]) - sharp p (y i)) * sharp p z ^ i‖ ≤ 𝐪 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg q_pos.le fun i _ => by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (nrm_le_one z))).trans (near i)
    refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le' this h2)
    conv_lhs => rw [m.as_sum]
    simp only [sub_mul, Finset.sum_sub_distrib, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_C]
    rw [add_assoc, add_sub_cancel]
    rfl
  · obtain ⟨F, m, h⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) a
    let f : ℤ_[p] →+* K := ((toC p).comp (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p))).codRestrict K fun c =>
      sub _ (by rw [RingHom.comp_apply, toC_algebraMap]; exact padicInt_mem c)
    refine ⟨F.map f, m.map f, ?_⟩
    rw [eval₂_map]
    have := congrArg (toC p) h
    rwa [hom_eval₂, map_zero] at this

theorem exists_near (x : Flat p) {η : ℝ} (pos : 0 < η) : ∃ y ∈ B, nrm (x - y) ≤ η := by
  obtain ⟨n, hn⟩ := exists_q_pow_le (p := p) pos
  obtain ⟨a, ha⟩ := exists_norm_sub_toPadicComplex_le (nrm_le_one (rt n x)) (q_pos (p := p))
  obtain ⟨y, hy, h⟩ := exists_sharp_near (hB.toPadicComplex_mem_untilt a)
  have := nrm_sub_le_of_sharp (x := rt n x) (y := y) (by simpa using norm_add_le' ha h)
  refine ⟨y ^ p ^ n, pow_mem hy _, ?_⟩
  rw [← root_pow₂ n x, ← sub_pow_char_pow, nrm_pow]
  exact (pow_le_pow_left₀ (nrm_nonneg _) this _).trans hn

end Saturated

end DeRhamLocal.PurityAux
