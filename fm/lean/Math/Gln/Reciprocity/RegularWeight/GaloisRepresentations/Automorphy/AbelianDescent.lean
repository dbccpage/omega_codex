import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace AlmostEverywherePowerSumMatching

variable {W : World} {k K : Fld} {p n m : ℕ} [Fact p.Prime]

theorem gal_le (B : Basic) (h : k ≤ K) : Gal K ≤ Gal k := ((B.gal.1 k K).1).2 h

theorem scale_eq (B : Basic) {c : ℂ} (hc : c ≠ 0) {s t : Multiset ℂ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ N : ℕ, 0 < N → (s.map fun z => (c * z) ^ N).sum = (t.map fun z => (c * z) ^ N).sum) : s = t := by
  have := B.ms.1 _ _ (zero_not_scale hc hs) (zero_not_scale hc ht) fun N hN => by
    rw [sum_scale, sum_scale]; exact h N hN
  exact Multiset.map_injective (mul_right_injective₀ hc) this

theorem trc_continuousOn {ρ : Rep p n} (h : IsRep k ρ) : ContinuousOn (trc ρ) (Gal k) :=
  (Continuous.matrix_trace continuous_id).comp_continuousOn h.2

theorem rank_eq_of_match (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n}
    (h : FrobeniusSatakeMatch ι A w ρ) : rank A = n := by
  obtain ⟨P, hP, H, G⟩ := almostEvery_exists_maximal B (almostEvery_inter h (almostEvery_spherical_card_satake a hk A))
  obtain ⟨f, hf⟩ := exists_frob B (fin_of_nice hk) hP
  have hq := q_gt B (fin_of_nice hk) hP
  have hc : (Real.sqrt (qN k P) : ℂ) ^ w ≠ 0 := zpow_ne_zero _ (sq_ne hq)
  have key := (B.ms.2.2 p n ι (ρ f⁻¹) ((satI A P).map (((Real.sqrt (qN k P) : ℂ) ^ w) * ·))
    (zero_not_scale hc G.2.2)).2
  rw [Multiset.map_map] at key
  have := (key (H f hf)).1
  rw [Multiset.card_map, G.2.1] at this
  exact this

theorem ps_of_tr {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n} {ρ' : Rep p m} {P : Ideal Zb}
    (h : PS ι A w ρ P) (ht : ∀ g ∈ Gal k, trc ρ' g = trc ρ g) : PS ι A w ρ' P := fun f hf N hN => by
  rw [ht _ ((Gal k).pow_mem ((Gal k).inv_mem hf.1) N)]
  exact h f hf N hN

theorem tr_dense (B : Basic) (hk : IsFiniteOverRat k) {ι : Ql p ≃+* ℂ} {u u' : AbsGaloisRat → Ql p}
    (hu : ContinuousOn u (Gal k)) (hu' : ContinuousOn u' (Gal k))
    (h : AEv fun P => ∀ f, IsFrob k P f → ι (u f⁻¹) = ι (u' f⁻¹)) : ∀ g ∈ Gal k, u g = u' g :=
  B.dense p k u u' hk hu hu' (almostAll_mono h fun P _ H f hf => ι.injective (H f hf))

theorem mt_iff_trace_eq (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n}
    (hρ : IsRep k ρ) {ρ' : Rep p m} (hρ' : IsRep k ρ') (h : FrobeniusSatakeMatch ι A w ρ) :
    FrobeniusSatakeMatch ι A w ρ' ↔ ∀ g ∈ Gal k, trc ρ' g = trc ρ g := by
  have h1 := (ps_iff B a hk ι A w hρ).2 h
  constructor
  · intro h'
    have h2 := (ps_iff B a hk ι A w hρ').2 h'
    refine tr_dense (ι := ι) B (fin_of_nice hk) (trc_continuousOn hρ') (trc_continuousOn hρ) (almostAll_mono (almostEvery_inter h1 h2) fun P _ H f hf => ?_)
    have e1 := H.1 f hf 1 one_pos
    have e2 := H.2 f hf 1 one_pos
    rw [pow_one] at e1 e2
    rw [e1, e2]
  · intro ht
    exact (ps_iff B a hk ι A w hρ').1 (almostAll_mono h1 fun P _ H => ps_of_tr H ht)

theorem satI_normalized_ae_eq_of_match (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A A' : W.I k} {w w' : ℤ} {ρ : Rep p n}
    (hρ : IsRep k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (h' : FrobeniusSatakeMatch ι A' w' ρ) :
    AEv fun P => (satI A P).map (((Real.sqrt (qN k P) : ℂ) ^ w) * ·) = (satI A' P).map (((Real.sqrt (qN k P) : ℂ) ^ w') * ·) := by
  have h1 := (ps_iff B a hk ι A w hρ).2 h
  have h2 := (ps_iff B a hk ι A' w' hρ).2 h'
  refine almostAll_mono (almostEvery_inter (almostEvery_inter h1 h2) (almostEvery_inter (almostEvery_spherical_card_satake a hk A) (almostEvery_spherical_card_satake a hk A'))) fun P hP H => ?_
  obtain ⟨f, hf⟩ := exists_frob B (fin_of_nice hk) hP
  have hq := q_gt B (fin_of_nice hk) hP
  refine B.ms.1 _ _ (zero_not_scale (zpow_ne_zero _ (sq_ne hq)) H.2.1.2.2)
    (zero_not_scale (zpow_ne_zero _ (sq_ne hq)) H.2.2.2.2) fun N hN => ?_
  rw [sum_scale, sum_scale, ← H.1.1 f hf N hN, ← H.1.2 f hf N hN]

theorem eq_of_mt_of_mt (B : Basic) (a : W.RankFunctorialityLaw) (L : W.Laws) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A A' : W.I k} {w : ℤ} {ρ : Rep p n}
    (hρ : IsRep k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (h' : FrobeniusSatakeMatch ι A' w ρ) : A = A' := by
  refine L.smo k hk A A' (almostAll_mono (satI_normalized_ae_eq_of_match B a hk hρ h h') fun P hP H => ?_)
  exact Multiset.map_injective (mul_right_injective₀ (zpow_ne_zero _ (sq_ne (q_gt B (fin_of_nice hk) hP)))) H

theorem norm_sq {a : ℕ} : ‖(Real.sqrt a : ℂ)‖ = Real.sqrt a := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem sq_gt {a : ℕ} (h : 1 < a) : 1 < Real.sqrt a := by
  rw [Real.lt_sqrt (by norm_num)]
  have : (1 : ℝ) < a := by exact_mod_cast h
  simpa using this

theorem zpow_cancel {a : ℕ} (h : 1 < a) {w w' : ℤ} {z z' : ℂ} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (e : (Real.sqrt a : ℂ) ^ w * z = (Real.sqrt a : ℂ) ^ w' * z') : w = w' := by
  have := congrArg norm e
  rw [norm_mul, norm_mul, hz, hz', mul_one, mul_one, norm_zpow, norm_zpow, norm_sq] at this
  exact zpow_right_injective₀ (by linarith [sq_gt h]) (sq_gt h).ne' this

theorem matching_wt (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A A' : W.I k} {w w' : ℤ} {ρ : Rep p n}
    (hρ : IsRep k ρ) (h : FrobeniusSatakeMatch ι A w ρ) (h' : FrobeniusSatakeMatch ι A' w' ρ) (hn : 0 < n) (ht : IsTemperedAlmostEverywhere₂ A) (ht' : IsTemperedAlmostEverywhere₂ A') : w = w' := by
  obtain ⟨P, hP, H, T, T', G⟩ := almostEvery_exists_maximal B (almostEvery_inter (satI_normalized_ae_eq_of_match B a hk hρ h h') (almostEvery_inter ht (almostEvery_inter ht' (almostEvery_spherical_card_satake a hk A))))
  have hc : 0 < (satI A P).card := by rw [G.2.1, rank_eq_of_match B a hk h]; exact hn
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 hc
  have h1 : (Real.sqrt (qN k P) : ℂ) ^ w * z ∈ (satI A P).map (((Real.sqrt (qN k P) : ℂ) ^ w) * ·) :=
    Multiset.mem_map_of_mem _ hz
  rw [H] at h1
  obtain ⟨z', hz', e⟩ := Multiset.mem_map.1 h1
  exact zpow_cancel (q_gt B (fin_of_nice hk) hP) (T z hz) (T' z' hz') e.symm

theorem sq_rel {a b d : ℕ} (h : b = a ^ d) : (Real.sqrt b : ℂ) = (Real.sqrt a : ℂ) ^ d := by
  have : Real.sqrt (b : ℝ) = Real.sqrt a ^ d := by
    rw [h, Nat.cast_pow, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by positivity)]
  rw [this]; push_cast; rfl

theorem q_rel (B : Basic) (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) (h : k ≤ K) {P : Ideal Zb} (hP : P.IsMaximal) :
    qN K P = qN k P ^ (resDeg K P / resDeg k P) := by
  rw [q_eq B hK hP, q_eq B hk hP, ← pow_mul, Nat.mul_div_cancel' (deg_dvd B hk hK h hP)]

theorem trace_frobenius_inv_pow_tower (B : Basic) (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) (h : k ≤ K) {ρ : Rep p n} (hρ : IsRep k ρ) {P : Ideal Zb}
    (hP : P.IsMaximal) (hu : UnrAt k P ρ) {f f' : AbsGaloisRat} (hf : IsFrob k P f) (hf' : IsFrob K P f') (N : ℕ) :
    trc ρ (f'⁻¹ ^ N) = trc ρ (f⁻¹ ^ ((resDeg K P / resDeg k P) * N)) := by
  have hf'k := gal_le B h hf'.1
  have e := rep_eq_of_inv_mul_mem_inertia hρ hu hf'k ((Gal k).pow_mem hf.1 _) (frobenius_inv_mul_pow_mem_inertia₂ B hk hK h hP hf hf')
  have e2 : f⁻¹ ^ ((resDeg K P / resDeg k P) * N) = ((f ^ (resDeg K P / resDeg k P))⁻¹) ^ N := by
    rw [pow_mul, inv_pow]
  unfold trc
  rw [e2, rep_pow hρ ((Gal k).inv_mem hf'k), rep_pow hρ ((Gal k).inv_mem ((Gal k).pow_mem hf.1 _)),
    rep_inv hρ hf'k, rep_inv hρ ((Gal k).pow_mem hf.1 _), e]

theorem zero_not_pow {s : Multiset ℂ} (h : 0 ∉ s) (d : ℕ) : 0 ∉ s.map (· ^ d) ∨ d = 0 := by
  by_cases hd : d = 0
  · exact Or.inr hd
  · left
    intro h'
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h'
    have : z = 0 := by simpa [hd] using e
    exact h (this ▸ hz)

theorem satI_pow_iff_match_at_prime (B : Basic) (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) (h : k ≤ K) {ι : Ql p ≃+* ℂ} {A : W.I k} {A' : W.I K} {w : ℤ}
    {ρ : Rep p n} (hρ : IsRep k ρ) {P : Ideal Zb} (hP : P.IsMaximal) (hu : UnrAt k P ρ) (hp : PS ι A w ρ P)
    (h0 : 0 ∉ satI A P) (h0' : 0 ∉ satI A' P) :
    satI A' P = (satI A P).map (· ^ (resDeg K P / resDeg k P)) ↔ PS ι A' w ρ P := by
  have hdpos : 0 < resDeg K P / resDeg k P :=
    Nat.div_pos (Nat.le_of_dvd (deg_pos B hK hP) (deg_dvd B hk hK h hP)) (deg_pos B hk hP)
  have hrel := sq_rel (q_rel B hk hK h hP)
  obtain ⟨f, hf⟩ := exists_frob B hk hP
  have term : ∀ (N : ℕ) (z : ℂ), ((Real.sqrt (qN k P) : ℂ) ^ w * z) ^ ((resDeg K P / resDeg k P) * N) =
      ((Real.sqrt (qN K P) : ℂ) ^ w * z ^ (resDeg K P / resDeg k P)) ^ N := by
    intro N z
    have e : ((Real.sqrt (qN k P) : ℂ) ^ (resDeg K P / resDeg k P)) ^ w =
        ((Real.sqrt (qN k P) : ℂ) ^ w) ^ (resDeg K P / resDeg k P) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [hrel, pow_mul, mul_pow, e]
  have base : ∀ f', IsFrob K P f' → ∀ N : ℕ, 0 < N → ι (trc ρ (f'⁻¹ ^ N)) =
      ((satI A P).map fun z => ((Real.sqrt (qN K P) : ℂ) ^ w * z ^ (resDeg K P / resDeg k P)) ^ N).sum := by
    intro f' hf' N hN
    rw [trace_frobenius_inv_pow_tower B hk hK h hρ hP hu hf hf' N, hp f hf _ (Nat.mul_pos hdpos hN)]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => term N z)
  constructor
  · intro e f' hf' N hN
    rw [base f' hf' N hN, e, Multiset.map_map]
    rfl
  · intro hp'
    obtain ⟨f', hf'⟩ := exists_frob B hK hP
    refine scale_eq B (zpow_ne_zero w (sq_ne (q_gt B hK hP))) h0' ((zero_not_pow h0 _).resolve_right hdpos.ne') fun N hN => ?_
    rw [← hp' f' hf' N hN, base f' hf' N hN, Multiset.map_map]
    rfl

theorem isBC_iff_match (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) (hK : Nice K) (h : k ≤ K) {ι : Ql p ≃+* ℂ} {A : W.I k} {A' : W.I K}
    {w : ℤ} {ρ : Rep p n} (hρ : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (hm : FrobeniusSatakeMatch ι A w ρ) : IsBC A A' ↔ FrobeniusSatakeMatch ι A' w ρ := by
  have hρK : IsRep K ρ := ((B.ops p n k ρ (fin_of_nice hk) hρ).2.2.2.2.2 K (fin_of_nice hK) h).1
  have h1 := (ps_iff B a hk ι A w hρ).2 hm
  obtain ⟨b, hb⟩ := hu
  have hU : AEv fun P => UnrAt k P ρ := ⟨b, hb⟩
  have hg := almostEvery_inter (almostEvery_inter h1 hU) (almostEvery_inter (almostEvery_spherical_card_satake a hk A) (almostEvery_spherical_card_satake a hK A'))
  rw [← ps_iff B a hK ι A' w hρK]
  constructor
  · intro e
    exact almostAll_mono (almostEvery_inter e hg) fun P hP H =>
      (satI_pow_iff_match_at_prime B (fin_of_nice hk) (fin_of_nice hK) h hρ hP H.2.1.2 H.2.1.1 H.2.2.1.2.2 H.2.2.2.2.2).1 H.1
  · intro e
    exact almostAll_mono (almostEvery_inter e hg) fun P hP H =>
      (satI_pow_iff_match_at_prime B (fin_of_nice hk) (fin_of_nice hK) h hρ hP H.2.1.2 H.2.1.1 H.2.2.1.2.2 H.2.2.2.2.2).2 H.1

end AlmostEverywherePowerSumMatching
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace AlmostEverywherePowerSumMatching

variable {W : World} {k K : Fld} {p n m l : ℕ} [Fact p.Prime]

theorem sum_mulM (u v g : ℂ → ℂ) (hg : ∀ a b, g (a * b) = u a * v b) (s t : Multiset ℂ) :
    ((mulM s t).map g).sum = (s.map u).sum * (t.map v).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [mulM]
  | cons a s ih =>
    have : mulM (a ::ₘ s) t = t.map (a * ·) + mulM s t := by simp [mulM]
    rw [this, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_map, Multiset.map_cons, Multiset.sum_cons, add_mul]
    congr 1
    rw [← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun b _ => hg a b)

theorem zero_not_mulM {s t : Multiset ℂ} (hs : 0 ∉ s) (ht : 0 ∉ t) : 0 ∉ mulM s t := by
  intro h
  obtain ⟨a, ha, h⟩ := Multiset.mem_bind.1 h
  obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 h
  rcases mul_eq_zero.1 e with e | e
  · exact hs (e ▸ ha)
  · exact ht (e ▸ hb)

theorem satake_eq_mul_iff_of_tensor (B : Basic) (hk : IsFiniteOverRat k) {ι : Ql p ≃+* ℂ} {A C T : W.I k} {w w' : ℤ} {ρ : Rep p n} {σ : Rep p m}
    {τ : Rep p l} (ht : ∀ g ∈ Gal k, trc τ g = trc ρ g * trc σ g) {P : Ideal Zb} (hP : P.IsMaximal)
    (h1 : PS ι A w ρ P) (h2 : PS ι C w' σ P) (hA : 0 ∉ satI A P) (hC : 0 ∉ satI C P) (hT : 0 ∉ satI T P) :
    satI T P = mulM (satI A P) (satI C P) ↔ PS ι T (w + w') τ P := by
  have hq := q_gt B hk hP
  have hc : (Real.sqrt (qN k P) : ℂ) ≠ 0 := sq_ne hq
  have base : ∀ f, IsFrob k P f → ∀ N : ℕ, 0 < N → ι (trc τ (f⁻¹ ^ N)) =
      ((mulM (satI A P) (satI C P)).map fun z => ((Real.sqrt (qN k P) : ℂ) ^ (w + w') * z) ^ N).sum := by
    intro f hf N hN
    rw [ht _ ((Gal k).pow_mem ((Gal k).inv_mem hf.1) N), map_mul, h1 f hf N hN, h2 f hf N hN]
    refine (sum_mulM _ _ _ (fun a b => ?_) _ _).symm
    rw [← mul_pow, zpow_add₀ hc]
    congr 1
    ring
  constructor
  · intro e f hf N hN
    rw [base f hf N hN, e]
  · intro h
    obtain ⟨f, hf⟩ := exists_frob B hk hP
    refine scale_eq B (zpow_ne_zero (w + w') hc) hT (zero_not_mulM hA hC) fun N hN => ?_
    rw [← h f hf N hN, base f hf N hN]

theorem isTen_iff_match (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A C T : W.I k} {w w' : ℤ} {ρ : Rep p n}
    {σ : Rep p m} {τ : Rep p l} (hρ : IsRep k ρ) (hσ : IsRep k σ) (hτ : IsRep k τ)
    (ht : ∀ g ∈ Gal k, trc τ g = trc ρ g * trc σ g) (h1 : FrobeniusSatakeMatch ι A w ρ) (h2 : FrobeniusSatakeMatch ι C w' σ) :
    IsSatakeTensor₂ A C T ↔ FrobeniusSatakeMatch ι T (w + w') τ := by
  have g1 := (ps_iff B a hk ι A w hρ).2 h1
  have g2 := (ps_iff B a hk ι C w' hσ).2 h2
  have hg := almostEvery_inter (almostEvery_inter g1 g2) (almostEvery_inter (almostEvery_spherical_card_satake a hk A) (almostEvery_inter (almostEvery_spherical_card_satake a hk C) (almostEvery_spherical_card_satake a hk T)))
  rw [← ps_iff B a hk ι T (w + w') hτ]
  constructor
  · intro e
    exact almostAll_mono (almostEvery_inter e hg) fun P hP H =>
      (satake_eq_mul_iff_of_tensor B (fin_of_nice hk) ht hP H.2.1.1 H.2.1.2 H.2.2.1.2.2 H.2.2.2.1.2.2 H.2.2.2.2.2.2).1 H.1
  · intro e
    exact almostAll_mono (almostEvery_inter e hg) fun P hP H =>
      (satake_eq_mul_iff_of_tensor B (fin_of_nice hk) ht hP H.2.1.1 H.2.1.2 H.2.2.1.2.2 H.2.2.2.1.2.2 H.2.2.2.2.2.2).2 H.1

theorem trc_chRep (χ : AbsGaloisRat → (Ql p)ˣ) (g : AbsGaloisRat) : trc (chRep χ) g = χ g := by
  simp [trc, chRep]

theorem ps_neg (B : Basic) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n} (hρ : IsRep k ρ) {P : Ideal Zb}
    (hq : 1 < qN k P) (h0 : 0 ∉ satI A P) (hp : PS ι A w ρ P) {f : AbsGaloisRat} (hf : IsFrob k P f) (N : ℕ) :
    ι (trc ρ (f ^ N)) = ((satI A P).map fun z => ((Real.sqrt (qN k P) : ℂ) ^ (-w) * z⁻¹) ^ N).sum := by
  have hc : (Real.sqrt (qN k P) : ℂ) ^ w ≠ 0 := zpow_ne_zero _ (sq_ne hq)
  have key := (B.ms.2.2 p n ι (ρ f⁻¹) ((satI A P).map (((Real.sqrt (qN k P) : ℂ) ^ w) * ·))
    (zero_not_scale hc h0)).2
  rw [Multiset.map_map] at key
  have h2 := (key ((charpoly_eq_satake_polynomial_iff B ι w hρ hq h0).2 hp f hf)).2 (-(N : ℤ))
  have e : ((ρ f⁻¹ ^ (-(N : ℤ)) : GL (Fin n) (Ql p))) = ρ (f ^ N) := by
    rw [rep_pow hρ hf.1, rep_inv hρ hf.1, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  rw [e] at h2
  unfold trc
  rw [h2, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp]
  rw [zpow_neg, zpow_neg, zpow_natCast, ← inv_pow, mul_inv]

theorem satI_inv_iff_match_at_prime (B : Basic) (hk : IsFiniteOverRat k) {ι : Ql p ≃+* ℂ} {A C : W.I k} {w : ℤ} {ρ τ : Rep p n} (hρ : IsRep k ρ)
    (ht : ∀ g ∈ Gal k, trc τ g = trc ρ g⁻¹) {P : Ideal Zb} (hP : P.IsMaximal) (h1 : PS ι A w ρ P)
    (hA : 0 ∉ satI A P) (hC : 0 ∉ satI C P) : satI C P = (satI A P).map (·⁻¹) ↔ PS ι C (-w) τ P := by
  have hq := q_gt B hk hP
  have base : ∀ f, IsFrob k P f → ∀ N : ℕ, ι (trc τ (f⁻¹ ^ N)) =
      (((satI A P).map (·⁻¹)).map fun z => ((Real.sqrt (qN k P) : ℂ) ^ (-w) * z) ^ N).sum := by
    intro f hf N
    rw [ht _ ((Gal k).pow_mem ((Gal k).inv_mem hf.1) N), inv_pow, inv_inv, ps_neg B hρ hq hA h1 hf N, Multiset.map_map]
    rfl
  constructor
  · intro e f hf N hN
    rw [base f hf N, e]
  · intro h
    obtain ⟨f, hf⟩ := exists_frob B hk hP
    have h0 : (0 : ℂ) ∉ (satI A P).map (·⁻¹) := by
      intro h'
      obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h'
      exact hA (inv_eq_zero.1 e ▸ hz)
    refine scale_eq B (zpow_ne_zero (-w) (sq_ne hq)) hC h0 fun N hN => ?_
    rw [← h f hf N hN, base f hf N]

theorem isSatakeDual_iff_match (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A C : W.I k} {w : ℤ} {ρ τ : Rep p n}
    (hρ : IsRep k ρ) (hτ : IsRep k τ) (ht : ∀ g ∈ Gal k, trc τ g = trc ρ g⁻¹) (h1 : FrobeniusSatakeMatch ι A w ρ) :
    IsSatakeDual A C ↔ FrobeniusSatakeMatch ι C (-w) τ := by
  have g1 := (ps_iff B a hk ι A w hρ).2 h1
  have hg := almostEvery_inter g1 (almostEvery_inter (almostEvery_spherical_card_satake a hk A) (almostEvery_spherical_card_satake a hk C))
  rw [← ps_iff B a hk ι C (-w) hτ]
  constructor
  · intro e
    exact almostAll_mono (almostEvery_inter e hg) fun P hP H =>
      (satI_inv_iff_match_at_prime B (fin_of_nice hk) hρ ht hP H.2.1 H.2.2.1.2.2 H.2.2.2.2.2).1 H.1
  · intro e
    exact almostAll_mono (almostEvery_inter e hg) fun P hP H =>
      (satI_inv_iff_match_at_prime B (fin_of_nice hk) hρ ht hP H.2.1 H.2.2.1.2.2 H.2.2.2.2.2).2 H.1

theorem conj_pow' (s g : AbsGaloisRat) (N : ℕ) : (s⁻¹ * g * s) ^ N = s⁻¹ * g ^ N * s := by
  have := conj_pow (a := s⁻¹) (b := g) (i := N)
  simpa using this

theorem aev_smul_iff (B : Basic) (s : AbsGaloisRat) {q : Ideal Zb → Prop} : AEv (fun P => q (s • P)) ↔ AEv q := by
  constructor
  · intro h
    exact almostAll_mono (almostEvery_galois_translate B h) fun P _ H => by simpa using H s⁻¹
  · intro h
    exact almostAll_mono (almostEvery_galois_translate B h) fun P _ H => H s

theorem satI_smul_iff_match_conjugateRep (B : Basic) (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) {ι : Ql p ≃+* ℂ} {A : W.I k} {C : W.I K} {w : ℤ} {ρ : Rep p n}
    {s : AbsGaloisRat} (hs : Moves s k K) {P : Ideal Zb} (hP : P.IsMaximal) (h1 : PS ι A w ρ P)
    (hA : 0 ∉ satI A P) (hC : 0 ∉ satI C (s • P)) : satI C (s • P) = satI A P ↔ PS ι C w (conjugateRep s ρ) (s • P) := by
  have hq := q_gt B hk hP
  have hsP := max_move B hP s
  have hqe := q_move B hk hP hs
  have base : ∀ f, IsFrob K (s • P) f → ∀ N : ℕ, 0 < N → ι (trc (conjugateRep s ρ) (f⁻¹ ^ N)) =
      ((satI A P).map fun z => ((Real.sqrt (qN k P) : ℂ) ^ w * z) ^ N).sum := by
    intro f hf N hN
    have hf' := frob_move B hK hsP (moves_inv hs) hf
    rw [inv_smul_smul, inv_inv] at hf'
    rw [← h1 _ hf' N hN]
    have e : (s⁻¹ * f * s)⁻¹ = s⁻¹ * f⁻¹ * s := by group
    rw [e, conj_pow']
    rfl
  constructor
  · intro e f hf N hN
    rw [base f hf N hN, e, hqe]
  · intro h
    obtain ⟨f, hf⟩ := exists_frob B hk hP
    have hf' := frob_move B hk hP hs hf
    refine scale_eq B (zpow_ne_zero w (sq_ne hq)) hC hA fun N hN => ?_
    rw [← base _ hf' N hN, h _ hf' N hN, hqe]

theorem isCj_iff_match_conjugateRep (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) (hK : Nice K) {ι : Ql p ≃+* ℂ} {A : W.I k} {C : W.I K} {w : ℤ}
    {ρ : Rep p n} {s : AbsGaloisRat} (hs : Moves s k K) (hρ : IsRep k ρ) (h1 : FrobeniusSatakeMatch ι A w ρ) :
    IsGaloisConjugate₂ s A C ↔ FrobeniusSatakeMatch ι C w (conjugateRep s ρ) := by
  have hτ : IsRep K (conjugateRep s ρ) := ((B.ops p n k ρ (fin_of_nice hk) hρ).2.2.2.1 s K hs).1
  have g1 := (ps_iff B a hk ι A w hρ).2 h1
  have hg := almostEvery_inter g1 (almostEvery_inter (almostEvery_spherical_card_satake a hk A) ((aev_smul_iff B s).2 (almostEvery_spherical_card_satake a hK C)))
  rw [← ps_iff B a hK ι C w hτ, ← aev_smul_iff B s]
  constructor
  · intro e
    exact almostAll_mono (almostEvery_inter e hg) fun P hP H =>
      (satI_smul_iff_match_conjugateRep B (fin_of_nice hk) (fin_of_nice hK) hs hP H.2.1 H.2.2.1.2.2 H.2.2.2.2.2).1 H.1
  · intro e
    exact almostAll_mono (almostEvery_inter e hg) fun P hP H =>
      (satI_smul_iff_match_conjugateRep B (fin_of_nice hk) (fin_of_nice hK) hs hP H.2.1 H.2.2.1.2.2 H.2.2.2.2.2).2 H.1

end AlmostEverywherePowerSumMatching
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace AlmostEverywherePowerSumMatching

variable {W : World} {k K F : Fld} {p n m : ℕ} [Fact p.Prime]

def AbsoluteFrobeniusMatch (ι : Ql p ≃+* ℂ) (A : W.I k) (w : ℤ) (ρ : Rep p n) (P : Ideal Zb) : Prop :=
  ∀ f, IsFrob ⊥ P f → ∀ N : ℕ, 0 < N → (if f ^ N ∈ Gal k then ι (trc ρ (f⁻¹ ^ N)) else 0) =
    ((Real.sqrt (qN ⊥ P) : ℂ) ^ w) ^ N * pw A P N

theorem term_abs {a b r : ℕ} (h : b = a ^ r) (w : ℤ) (M : ℕ) (z : ℂ) :
    ((Real.sqrt b : ℂ) ^ w * z) ^ M = ((Real.sqrt a : ℂ) ^ w) ^ (r * M) * z ^ M := by
  have e : ((Real.sqrt a : ℂ) ^ r) ^ w = ((Real.sqrt a : ℂ) ^ w) ^ r := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [sq_rel h, e, mul_pow, pow_mul]

theorem match_iff_absoluteFrobeniusMatch (B : Basic) (hk : IsFiniteOverRat k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n} (hρ : IsRep k ρ)
    {P : Ideal Zb} (hP : P.IsMaximal) (hu : UnrAt k P ρ) (hfg : FrobeniusGenericAt k P) : PS ι A w ρ P ↔ AbsoluteFrobeniusMatch ι A w ρ P := by
  have hr := deg_pos B hk hP
  have hq := q_eq B hk hP
  have main : ∀ M : ℕ, ((satI A P).map fun z => ((Real.sqrt (qN k P) : ℂ) ^ w * z) ^ M).sum =
      ((Real.sqrt (qN ⊥ P) : ℂ) ^ w) ^ (resDeg k P * M) * ((satI A P).map (· ^ M)).sum := by
    intro M
    rw [← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => term_abs hq w M z)
  have pwv : ∀ M : ℕ, pw A P (resDeg k P * M) = ((satI A P).map (· ^ M)).sum := by
    intro M
    unfold pw
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hr]
  constructor
  · intro hp f hf N hN
    obtain ⟨hF, hd⟩ := hfg.2 f hf
    by_cases h : resDeg k P ∣ N
    · rw [if_pos ((hd N).2 h)]
      obtain ⟨M, rfl⟩ := h
      have hM : 0 < M := by
        rcases Nat.eq_zero_or_pos M with e | e
        · simp [e] at hN
        · exact e
      have := hp _ hF M hM
      rw [inv_pow, ← pow_mul, ← inv_pow] at this
      rw [this, main, pwv]
    · rw [if_neg (fun h' => h ((hd N).1 h'))]
      unfold pw
      rw [if_neg h, mul_zero]
  · intro ha f' hf' M hM
    obtain ⟨f, hf⟩ := exists_frob B fin_bot hP
    obtain ⟨hF, hd⟩ := hfg.2 f hf
    have h1 := ha f hf (resDeg k P * M) (Nat.mul_pos hr hM)
    rw [if_pos ((hd _).2 (dvd_mul_right _ _)), pwv] at h1
    have h2 := trace_frobenius_inv_pow_tower B hk hk le_rfl hρ hP hu hF hf' M
    have e : ((f ^ resDeg k P)⁻¹) ^ M = f⁻¹ ^ (resDeg k P * M) :=
      (inv_pow (f ^ resDeg k P) M).trans ((congrArg _ (pow_mul f _ M).symm).trans (inv_pow f _).symm)
    rw [Nat.div_self hr, one_mul, e] at h2
    rw [h2, h1, main]

theorem ind_pt (B : Basic) (hFk : Gal k ≤ Gal F) {ι : Ql p ≃+* ℂ} {A : W.I k} {C : W.I F} {w : ℤ} {ρ : Rep p n}
    {r : Rep p m} {J : Type} [Fintype J] {x : J → AbsGaloisRat} (hx : ∀ i, x i ∈ Gal F)
    (ht : ∀ g ∈ Gal F, trc r g = ∑ i, if (x i)⁻¹ * g * x i ∈ Gal k then trc ρ ((x i)⁻¹ * g * x i) else 0)
    {P : Ideal Zb} (hP : P.IsMaximal) (ha : ∀ i, AbsoluteFrobeniusMatch ι A w ρ ((x i)⁻¹ • P)) :
    (∀ N : ℕ, 0 < N → pw C P N = ∑ i, pw A ((x i)⁻¹ • P) N) ↔ AbsoluteFrobeniusMatch ι C w r P := by
  have he : ((Real.sqrt (qN ⊥ P) : ℂ) ^ w) ≠ 0 := zpow_ne_zero _ (sq_ne (q_bot B hP))
  have key : ∀ f, IsFrob ⊥ P f → ∀ N : ℕ, 0 < N → (if f ^ N ∈ Gal F then ι (trc r (f⁻¹ ^ N)) else 0) =
      ((Real.sqrt (qN ⊥ P) : ℂ) ^ w) ^ N * ∑ i, pw A ((x i)⁻¹ • P) N := by
    intro f hf N hN
    have hfi : ∀ i, IsFrob ⊥ ((x i)⁻¹ • P) ((x i)⁻¹ * f * x i) := fun i => by
      have := frob_move B fin_bot hP (moves_bot (x i)⁻¹) hf
      rwa [inv_inv] at this
    have hai : ∀ i, (if ((x i)⁻¹ * f * x i) ^ N ∈ Gal k then ι (trc ρ (((x i)⁻¹ * f * x i)⁻¹ ^ N)) else 0) =
        ((Real.sqrt (qN ⊥ P) : ℂ) ^ w) ^ N * pw A ((x i)⁻¹ • P) N := fun i => by
      have := ha i _ (hfi i) N hN
      rwa [q_move_bot B hP] at this
    by_cases h : f ^ N ∈ Gal F
    · have hg : f⁻¹ ^ N ∈ Gal F := by
        rw [inv_pow]
        exact (Gal F).inv_mem h
      rw [if_pos h, ht _ hg, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hai i]
      have e0 : ((x i)⁻¹ * f * x i)⁻¹ = (x i)⁻¹ * f⁻¹ * x i := by group
      have e1 : (x i)⁻¹ * f⁻¹ ^ N * x i = ((x i)⁻¹ * f * x i)⁻¹ ^ N := by rw [e0, conj_pow']
      have e2 : ((x i)⁻¹ * f * x i)⁻¹ ^ N ∈ Gal k ↔ ((x i)⁻¹ * f * x i) ^ N ∈ Gal k := by
        rw [inv_pow]
        exact inv_mem_iff
      rw [e1]
      by_cases h3 : ((x i)⁻¹ * f * x i) ^ N ∈ Gal k
      · rw [if_pos (e2.2 h3), if_pos h3]
      · rw [if_neg (mt e2.1 h3), if_neg h3, map_zero]
    · have hz : ∀ i, pw A ((x i)⁻¹ • P) N = 0 := fun i => by
        have h3 : ((x i)⁻¹ * f * x i) ^ N ∉ Gal k := fun h3 => by
          have := hFk h3
          rw [conj_pow'] at this
          exact h ((moves_mem (hx i) _).2 this)
        have := hai i
        rw [if_neg h3] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ he)
      rw [if_neg h, Finset.sum_eq_zero fun i _ => hz i, mul_zero]
  constructor
  · intro h f hf N hN
    rw [key f hf N hN, h N hN]
  · intro h N hN
    obtain ⟨f, hf⟩ := exists_frob B fin_bot hP
    have := key f hf N hN
    rw [h f hf N hN] at this
    exact mul_left_cancel₀ (pow_ne_zero _ he) this

theorem pw_smul_of_mem_gal (B : Basic) (L : W.Laws) (hk : Nice k) (A : W.I k) {h : AbsGaloisRat} (hh : h ∈ Gal k) {Q : Ideal Zb}
    (hQ : Q.IsMaximal) (N : ℕ) : pw A (h • Q) N = pw A Q N := by
  have e : satI A (h • Q) = satI A Q :=
    Multiset.bind_congr fun π _ => ((L.bas k hk π).2.2.2.1 Q hQ h hh).2
  unfold pw
  rw [deg_move B (fin_of_nice hk) hQ (moves_mem hh), e]

theorem sum_reps {J J' : Type} [Fintype J] [Fintype J'] {x : J → AbsGaloisRat} {y : J' → AbsGaloisRat} (hx : Reps F k x) (hy : Reps F k y)
    {G : AbsGaloisRat → ℂ} (hG : ∀ u ∈ Gal F, ∀ h ∈ Gal k, G (u * h) = G u) : ∑ i, G (y i) = ∑ i, G (x i) := by
  have hex : ∀ i', ∃ i, (x i)⁻¹ * y i' ∈ Gal k := fun i' => (hx.2 _ (hy.1 i')).exists
  choose e he using hex
  have hb : Function.Bijective e := by
    constructor
    · intro i1 i2 h12
      have a1 := he i1
      have a2 := he i2
      rw [h12] at a1
      have b1 : (y i1)⁻¹ * y i1 ∈ Gal k := by simp [(Gal k).one_mem]
      have b2 : (y i2)⁻¹ * y i1 ∈ Gal k := by
        have := (Gal k).mul_mem ((Gal k).inv_mem a2) a1
        simpa [mul_assoc] using this
      exact (hy.2 _ (hy.1 i1)).unique b1 b2
    · intro i
      obtain ⟨i', hi', _⟩ := hy.2 _ (hx.1 i)
      refine ⟨i', (hx.2 _ (hy.1 i')).unique (he i') ?_⟩
      have := (Gal k).inv_mem hi'
      simpa using this
  refine Fintype.sum_bijective e hb _ _ fun i' => ?_
  have := hG _ (hx.1 (e i')) _ (he i')
  rw [mul_inv_cancel_left] at this
  exact this

theorem ind_iff (B : Basic) (a : W.RankFunctorialityLaw) (L : W.Laws) (hk : Nice k) (hF : Nice F) (hFk : F ≤ k) {ι : Ql p ≃+* ℂ}
    {A : W.I k} {C : W.I F} {w : ℤ} {ρ : Rep p n} {r : Rep p m} {J : Type} [Fintype J] {x : J → AbsGaloisRat}
    (hρ : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (hr : IsRep F r) (hi : IsInd F k x ρ r) (hm : FrobeniusSatakeMatch ι A w ρ) :
    IsAutomorphicInduction A C ↔ FrobeniusSatakeMatch ι C w r := by
  have hind := (B.ind p n F k J x ρ (fin_of_nice hk) hFk hρ).2 m r hr hi
  have ht := hind.2.1
  obtain ⟨b, hb⟩ := hu
  obtain ⟨c, hc⟩ := hind.2.2.2.1.1 ⟨b, hb⟩
  have hU : AEv fun P => UnrAt k P ρ := ⟨b, hb⟩
  have hV : AEv fun P => UnrAt F P r := ⟨c, hc⟩
  have hGal : Gal k ≤ Gal F := gal_le B hFk
  have hA : AEv (AbsoluteFrobeniusMatch ι A w ρ) := almostAll_mono (almostEvery_inter ((ps_iff B a hk ι A w hρ).2 hm) (almostEvery_inter hU (almostEvery_frobeniusGenericAt B (fin_of_nice hk))))
    fun P hP H => (match_iff_absoluteFrobeniusMatch B (fin_of_nice hk) hρ hP H.2.1 H.2.2).1 H.1
  have hA' := almostEvery_galois_translate B hA
  have hgood := almostEvery_inter hA' (almostEvery_inter hV (almostEvery_frobeniusGenericAt B (fin_of_nice hF)))
  have hx : ∀ i, x i ∈ Gal F := hi.1.1
  constructor
  · intro h
    refine (ps_iff B a hF ι C w hr).1 (almostAll_mono (almostEvery_inter (h J x hi.1) hgood) fun P hP H => ?_)
    exact (match_iff_absoluteFrobeniusMatch B (fin_of_nice hF) hr hP H.2.2.1 H.2.2.2).2
      ((ind_pt B hGal hx ht hP fun i => H.2.1 _).1 H.1)
  · intro h J' _ y hy
    refine almostAll_mono (almostEvery_inter ((ps_iff B a hF ι C w hr).2 h) hgood) fun P hP H N hN => ?_
    have h1 := (match_iff_absoluteFrobeniusMatch B (fin_of_nice hF) hr hP H.2.2.1 H.2.2.2).1 H.1
    rw [(ind_pt B hGal hx ht hP fun i => H.2.1 _).2 h1 N hN]
    refine sum_reps (G := fun u => pw A (u⁻¹ • P) N) hy hi.1 fun u hu h hh => ?_
    rw [mul_inv_rev, mul_smul]
    exact pw_smul_of_mem_gal B L hk A ((Gal k).inv_mem hh) (max_move B hP _) N

end AlmostEverywherePowerSumMatching
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace AlmostEverywherePowerSumMatching

variable {W : World} {k K : Fld} {p n m : ℕ} [Fact p.Prime]

theorem eps_inv_pow (B : Basic) {f : AbsGaloisRat} (N : ℕ) : eps p (f⁻¹ ^ N) = ((eps p f)⁻¹) ^ N := by
  have hm := (B.ab.2 p).2.2.2.1
  have h1 : eps p (1 : AbsGaloisRat) = 1 := by
    have := (hm 1 1).1
    rw [mul_one] at this
    exact (mul_eq_left₀ (hm 1 1).2).1 this.symm
  have h2 : eps p f⁻¹ = (eps p f)⁻¹ := by
    have := (hm f f⁻¹).1
    rw [mul_inv_cancel, h1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  induction N with
  | zero => simpa using h1
  | succ N ih => rw [pow_succ, (hm _ _).1, ih, h2, pow_succ]

theorem character_pow_of_mem_gal {η : AbsGaloisRat → ℂˣ} (hη : ∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b) {g : AbsGaloisRat} (hg : g ∈ Gal k) (N : ℕ) :
    η (g ^ N) = η g ^ N := by
  have h1 : η 1 = 1 := by
    have := hη 1 (Gal k).one_mem 1 (Gal k).one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this
  induction N with
  | zero => simpa using h1
  | succ N ih => rw [pow_succ, hη _ ((Gal k).pow_mem hg N) _ hg, ih, pow_succ]

theorem pow_mem_fin (B : Basic) {N : Fld} (hN : IsFiniteOverRat N) (h : k ≤ N) {g : AbsGaloisRat} (hg : g ∈ Gal k) :
    ∃ m : ℕ, 0 < m ∧ g ^ m ∈ Gal N := by
  obtain ⟨r, x, hx⟩ := (((B.gal.1 k N).2.2.2 hN h).2.1)
  have hex : ∀ i : ℕ, ∃ j, (x j)⁻¹ * g ^ i ∈ Gal N := fun i => (hx.2 _ ((Gal k).pow_mem hg i)).exists
  choose e he using hex
  obtain ⟨a, b, hab, hE⟩ := Finite.exists_ne_map_eq_of_infinite e
  have aux : ∀ a b : ℕ, a < b → e a = e b → ∃ m : ℕ, 0 < m ∧ g ^ m ∈ Gal N := by
    intro a b hlt hE
    refine ⟨b - a, by omega, ?_⟩
    have h1 := he a
    have h2 := he b
    rw [hE] at h1
    have := (Gal N).mul_mem ((Gal N).inv_mem h1) h2
    have e2 : g ^ b = g ^ a * g ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e2] at this
    simpa [mul_assoc] using this
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact aux a b h1 hE
  · exact aux b a h1 hE.symm

theorem norm_eq_one_of_isConstantSignCharacter (B : Basic) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter k η) {g : AbsGaloisRat} (hg : g ∈ Gal k) : ‖(η g : ℂ)‖ = 1 := by
  obtain ⟨N, hN, hkN, h1⟩ := hη.2.1
  obtain ⟨m, hm, hgm⟩ := pow_mem_fin B hN hkN hg
  have hle : Gal k ≤ GalP k := le_sup_left
  have e := character_pow_of_mem_gal (k := k) (fun a ha b hb => hη.1 a (hle ha) b (hle hb)) hg m
  rw [h1 _ hgm] at e
  have e' : (η g : ℂ) ^ m = 1 := by
    have := congrArg (Units.val) e.symm
    simpa using this
  exact Complex.norm_eq_one_of_pow_eq_one e' hm.ne'

theorem sq_sq {a : ℕ} : (a : ℂ) = (Real.sqrt a : ℂ) ^ (2 : ℕ) := by
  have : (Real.sqrt a) ^ 2 = (a : ℝ) := Real.sq_sqrt (by positivity)
  have h2 := congrArg (fun t : ℝ => (t : ℂ)) this
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast] at h2
  exact h2.symm

theorem pol_pt (B : Basic) (hk : IsFiniteOverRat k) {c : AbsGaloisRat} (hmv : Moves c k k) (hcc : c * c = 1) {ι : Ql p ≃+* ℂ} {A : W.I k}
    {w w' : ℤ} {ρ : Rep p n} {η : AbsGaloisRat → ℂˣ} (hρ : IsRep k ρ)
    (polarization_condition : ∀ g ∈ Gal k, trc ρ (c * g * c) = eps p g ^ (-w') * ι.symm (η g) * trc ρ g⁻¹)
    (hη : ∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P)
    (h1 : PS ι A w ρ P) (h2 : PS ι A w ρ (c • P)) (hA : 0 ∉ satI A P) (hA2 : 0 ∉ satI A (c • P))
    {f : AbsGaloisRat} (hf : IsFrob k P f) :
    (satI A (c • P)).map (((Real.sqrt (qN k P) : ℂ) ^ w) * ·) =
      ((satI A P).map fun z => (η f⁻¹ : ℂ) * z⁻¹).map (((Real.sqrt (qN k P) : ℂ) ^ (2 * w' - w)) * ·) := by
  have hq := q_gt B hk hP
  have hc := sq_ne hq
  have h0 : (0 : ℂ) ∉ (satI A P).map fun z => (η f⁻¹ : ℂ) * z⁻¹ := by
    intro h'
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h'
    rcases mul_eq_zero.1 e with e | e
    · exact (η f⁻¹).ne_zero e
    · exact hA (inv_eq_zero.1 e ▸ hz)
  refine B.ms.1 _ _ (zero_not_scale (zpow_ne_zero _ hc) hA2) (zero_not_scale (zpow_ne_zero _ hc) h0) fun N hN => ?_
  rw [sum_scale, sum_scale]
  have hfc := frob_move B hk hP hmv hf
  have e := h2 _ hfc N hN
  rw [q_move B hk hP hmv] at e
  rw [← e]
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_left hcc
  have e1 : (c * f * c⁻¹)⁻¹ ^ N = c * f⁻¹ ^ N * c := by
    have e0 : (c * f * c⁻¹)⁻¹ = c * f⁻¹ * c⁻¹ := by group
    rw [e0, conj_pow, hcinv]
  have gm : f⁻¹ ^ N ∈ Gal k := (Gal k).pow_mem ((Gal k).inv_mem hf.1) N
  have e2 : (f⁻¹ ^ N)⁻¹ = f ^ N := by rw [inv_pow, inv_inv]
  have e3 : ι (eps p (f⁻¹ ^ N) ^ (-w')) = ((Real.sqrt (qN k P) : ℂ) ^ (2 * w')) ^ N := by
    rw [eps_inv_pow B, eps_frob B hk hP hp hf, map_zpow₀, map_pow, map_inv₀, map_natCast, sq_sq (a := qN k P),
      inv_pow, inv_zpow, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  have e4 : (η (f⁻¹ ^ N) : ℂ) = (η f⁻¹ : ℂ) ^ N := by
    rw [character_pow_of_mem_gal hη ((Gal k).inv_mem hf.1) N]
    simp
  rw [e1, polarization_condition _ gm, map_mul, map_mul, ι.apply_symm_apply, e2, ps_neg B hρ hq hA h1 hf N, e3, e4, Multiset.map_map,
    ← mul_pow, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp]
  rw [← mul_pow, sub_eq_add_neg, zpow_add₀ hc]
  congr 1
  ring

theorem pol_all (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w w' : ℤ} {ρ : Rep p n} {η : AbsGaloisRat → ℂˣ}
    (hρ : IsRep k ρ) (hm : FrobeniusSatakeMatch ι A w ρ) (hn : 0 < n) (ht : IsTemperedAlmostEverywhere₂ A) (hη : IsConstantSignCharacter k η) (polarization_condition : PolTr k ι w' η ρ) :
    w' = w ∧ IsConjugateSelfDualTwist A η := by
  have hF := fin_of_nice hk
  have hle : Gal k ≤ GalP k := le_sup_left
  have hηk : ∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b := fun a ha b hb => hη.1 a (hle ha) b (hle hb)
  have cfacts : ∀ c, IsComplexConjugationElement c → Moves c k k ∧ c * c = 1 := fun c hc =>
    ⟨(((B.cm.2.2.2.2 k hF).2.2.2 hk).2 c hc).1, (B.cm.2.1 c hc).1⟩
  have g1 := (ps_iff B a hk ι A w hρ).2 hm
  have gall := almostEvery_inter (almostEvery_inter g1 (almostEvery_spherical_card_satake a hk A)) ht
  have gall' := almostEvery_inter (almostEvery_inter gall (almostEvery_galois_translate B gall)) (almostEvery_prime_notMem p)
  have main : ∀ c, IsComplexConjugationElement c → AEv fun P => ∀ f, IsFrob k P f →
      (satI A (c • P)).map (((Real.sqrt (qN k P) : ℂ) ^ w) * ·) =
      ((satI A P).map fun z => (η f⁻¹ : ℂ) * z⁻¹).map (((Real.sqrt (qN k P) : ℂ) ^ (2 * w' - w)) * ·) := fun c hc =>
    almostAll_mono gall' fun P hP H f hf => pol_pt B hF (cfacts c hc).1 (cfacts c hc).2 hρ (polarization_condition c hc) hηk hP H.2
      H.1.1.1.1 (H.1.2 c).1.1 H.1.1.1.2.2.2 (H.1.2 c).1.2.2.2 hf
  have hw : w' = w := by
    obtain ⟨c, hc⟩ := B.cm.1
    obtain ⟨P, hP, H, H'⟩ := almostEvery_exists_maximal B (almostEvery_inter (main c hc) gall')
    obtain ⟨f, hf⟩ := exists_frob B hF hP
    have e := H f hf
    have hcard : 0 < (satI A (c • P)).card := by
      rw [(H'.1.2 c).1.2.2.1, rank_eq_of_match B a hk hm]
      exact hn
    obtain ⟨z', hz'⟩ := Multiset.card_pos_iff_exists_mem.1 hcard
    have h1 : (Real.sqrt (qN k P) : ℂ) ^ w * z' ∈ (satI A (c • P)).map (((Real.sqrt (qN k P) : ℂ) ^ w) * ·) :=
      Multiset.mem_map_of_mem _ hz'
    rw [e] at h1
    obtain ⟨u, hu, e2⟩ := Multiset.mem_map.1 h1
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hu
    have hnz : ‖(η f⁻¹ : ℂ) * z⁻¹‖ = 1 := by
      rw [norm_mul, norm_eq_one_of_isConstantSignCharacter B hη ((Gal k).inv_mem hf.1), norm_inv, H'.1.1.2 z hz]
      simp
    have := zpow_cancel (q_gt B hF hP) hnz ((H'.1.2 c).2 z' hz') e2
    omega
  refine ⟨hw, fun c hc => almostAll_mono (main c hc) fun P hP H f hf => ?_⟩
  have e := H f hf
  have e' : 2 * w' - w = w := by omega
  rw [e'] at e
  exact Multiset.map_injective (mul_right_injective₀ (zpow_ne_zero _ (sq_ne (q_gt B hF hP)))) e

end AlmostEverywherePowerSumMatching
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St World
namespace AlmostEverywherePowerSumMatching

variable {W : World} {k K : Fld} {p n m : ℕ} [Fact p.Prime]

theorem sat_sum {J : Type} (s : Finset J) (A : J → W.I k) (P : Ideal Zb) :
    satI (∑ i ∈ s, A i) P = ∑ i ∈ s, satI (A i) P := by
  induction s using Finset.cons_induction with
  | empty => simp [satI]
  | cons a s h ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    simp [satI]

theorem multiset_sum_map_finset_sum₃ {J : Type} (s : Finset J) (u : J → Multiset ℂ) (g : ℂ → ℂ) :
    ((∑ i ∈ s, u i).map g).sum = ∑ i ∈ s, ((u i).map g).sum := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih]

theorem s_iff (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) {ι : Ql p ≃+* ℂ} {w : ℤ} {ρ : Rep p n} {J : Type} [Fintype J]
    {d : J → ℕ} {σ : ∀ i, Rep p (d i)} {A : J → W.I k} (hρ : IsRep k ρ)
    (hs : ∀ i, IsRep k (σ i) ∧ IsUnramifiedAlmostEverywhere k (σ i) ∧ FrobeniusSatakeMatch ι (A i) w (σ i)) :
    FrobeniusSatakeMatch ι (∑ i, A i) w ρ ↔ ∀ g ∈ Gal k, trc ρ g = ∑ i, trc (σ i) g := by
  have hall : AEv fun P => ∀ i, PS ι (A i) w (σ i) P :=
    almostAll_forall fun i => (ps_iff B a hk ι (A i) w (hs i).1).2 (hs i).2.2
  have base : ∀ P, (∀ i, PS ι (A i) w (σ i) P) → ∀ f, IsFrob k P f → ∀ N : ℕ, 0 < N →
      ι (∑ i, trc (σ i) (f⁻¹ ^ N)) =
      ((satI (∑ i, A i) P).map fun z => ((Real.sqrt (qN k P) : ℂ) ^ w * z) ^ N).sum := by
    intro P H f hf N hN
    rw [sat_sum, multiset_sum_map_finset_sum₃, map_sum]
    exact Finset.sum_congr rfl fun i _ => H i f hf N hN
  constructor
  · intro hm
    have hps := (ps_iff B a hk ι _ w hρ).2 hm
    refine tr_dense (ι := ι) B (fin_of_nice hk) (trc_continuousOn hρ)
      (continuousOn_finsetSum _ fun i _ => trc_continuousOn (hs i).1) (almostAll_mono (almostEvery_inter hps hall) fun P _ H f hf => ?_)
    have e1 := H.1 f hf 1 one_pos
    have e2 := base P H.2 f hf 1 one_pos
    rw [pow_one] at e1
    simp only [pow_one] at e2
    rw [e1, e2]
    simp only [pow_one]
  · intro ht
    refine (ps_iff B a hk ι _ w hρ).1 (almostAll_mono hall fun P _ H f hf N hN => ?_)
    rw [ht _ ((Gal k).pow_mem ((Gal k).inv_mem hf.1) N)]
    exact base P H f hf N hN

theorem pw_baseChange_eq_ite (B : Basic) (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) (h : k ≤ K) {A : W.I k} {A' : W.I K} {P : Ideal Zb}
    (hP : P.IsMaximal) (e : satI A' P = (satI A P).map (· ^ (resDeg K P / resDeg k P))) (N : ℕ) :
    pw A' P N = if resDeg K P ∣ N then pw A P N else 0 := by
  unfold pw
  by_cases hd : resDeg K P ∣ N
  · have hkd := (deg_dvd B hk hK h hP).trans hd
    rw [if_pos hd, if_pos hd, if_pos hkd, e, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    simp only [Function.comp]
    rw [← pow_mul]
    congr 1
    obtain ⟨d, hdd⟩ := deg_dvd B hk hK h hP
    obtain ⟨M, rfl⟩ := hd
    have h1 := deg_pos B hk hP
    have h2 := deg_pos B hK hP
    rw [Nat.mul_div_cancel_left _ h2, hdd, Nat.mul_div_cancel_left _ h1, mul_assoc, Nat.mul_div_cancel_left _ h1]
  · rw [if_neg hd, if_neg hd]

theorem deg_sup (B : Basic) {M : Fld} (hM : Gal M = Gal k ⊓ Gal K) {P : Ideal Zb} (hP : P.IsMaximal)
    (h1 : FrobeniusGenericAt k P) (h2 : FrobeniusGenericAt K P) (h3 : FrobeniusGenericAt M P) (N : ℕ) :
    resDeg M P ∣ N ↔ resDeg k P ∣ N ∧ resDeg K P ∣ N := by
  obtain ⟨f, hf⟩ := exists_frob B fin_bot hP
  rw [← (h1.2 f hf).2 N, ← (h2.2 f hf).2 N, ← (h3.2 f hf).2 N, hM]
  exact Subgroup.mem_inf

theorem reps_up (B : Basic) {Lf : Fld} (hkL : k ≤ Lf) (hsup : Gal (Lf ⊔ K) = Gal Lf ⊓ Gal K)
    (hsp : ∀ g ∈ Gal k, ∃ h ∈ Gal Lf, h⁻¹ * g ∈ Gal K) {J : Type} {y : J → AbsGaloisRat} (hy : Reps Lf (Lf ⊔ K) y) :
    Reps k K y := by
  refine ⟨fun i => gal_le B hkL (hy.1 i), fun g hg => ?_⟩
  obtain ⟨h, hh, hu⟩ := hsp g hg
  obtain ⟨i, hi, huniq⟩ := hy.2 h hh
  rw [hsup] at hi
  refine ⟨i, ?_, fun j hj => ?_⟩
  · have := (Gal K).mul_mem hi.2 hu
    simpa [mul_assoc] using this
  · refine huniq j ?_
    rw [hsup]
    refine ⟨(Gal Lf).mul_mem ((Gal Lf).inv_mem (hy.1 j)) hh, ?_⟩
    have := (Gal K).mul_mem hj ((Gal K).inv_mem hu)
    simpa [mul_assoc] using this

theorem k_one (B : Basic) (hk : Nice k) (hK : Nice K) (hkK : k ≤ K) {C : W.I K} {A : W.I k} (hai : IsAutomorphicInduction C A) {Lf : Fld}
    {C' : W.I (Lf ⊔ K)} {A' : W.I Lf} (hL : Nice Lf) (hkL : k ≤ Lf) (hsp : ∀ g ∈ Gal k, ∃ h ∈ Gal Lf, h⁻¹ * g ∈ Gal K)
    (hb : IsBC C C') (ha : IsBC A A') : IsAutomorphicInduction C' A' := by
  intro J _ y hy
  have hkF := fin_of_nice hk
  have hKF := fin_of_nice hK
  have hLF := fin_of_nice hL
  have hSF : IsFiniteOverRat (Lf ⊔ K) := (B.gal.1 Lf K).2.2.1 hLF hKF
  have hsup : Gal (Lf ⊔ K) = Gal Lf ⊓ Gal K := (B.gal.1 Lf K).2.1
  have hmain := hai J y (reps_up B hkL hsup hsp hy)
  have hfg := almostEvery_inter (almostEvery_frobeniusGenericAt B hLF) (almostEvery_inter (almostEvery_frobeniusGenericAt B hKF) (almostEvery_frobeniusGenericAt B hSF))
  refine almostAll_mono (almostEvery_inter (almostEvery_inter ha hmain) (almostEvery_galois_translate B (almostEvery_inter hb hfg))) fun P hP H N hN => ?_
  have hQ : ∀ i, ((y i)⁻¹ • P).IsMaximal := fun i => max_move B hP _
  have hdeg : ∀ i, resDeg Lf ((y i)⁻¹ • P) = resDeg Lf P := fun i =>
    deg_move B hLF hP (moves_mem ((Gal Lf).inv_mem (hy.1 i)))
  have hterm : ∀ i, pw C' ((y i)⁻¹ • P) N =
      if resDeg (Lf ⊔ K) ((y i)⁻¹ • P) ∣ N then pw C ((y i)⁻¹ • P) N else 0 := fun i =>
    pw_baseChange_eq_ite B hKF hSF le_sup_right (hQ i) (H.2 _).1 N
  have hds : ∀ i, resDeg (Lf ⊔ K) ((y i)⁻¹ • P) ∣ N ↔ resDeg Lf P ∣ N ∧ resDeg K ((y i)⁻¹ • P) ∣ N := fun i => by
    rw [← hdeg i]
    exact deg_sup B hsup (hQ i) (H.2 _).2.1 (H.2 _).2.2.1 (H.2 _).2.2.2 N
  rw [pw_baseChange_eq_ite B hkF hLF hkL hP H.1.1 N]
  by_cases hd : resDeg Lf P ∣ N
  · rw [if_pos hd, H.1.2 N hN]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm i]
    by_cases h2 : resDeg K ((y i)⁻¹ • P) ∣ N
    · rw [if_pos ((hds i).2 ⟨hd, h2⟩)]
    · rw [if_neg fun h => h2 ((hds i).1 h).2]
      unfold pw
      rw [if_neg h2]
  · rw [if_neg hd]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [hterm i, if_neg fun h => hd ((hds i).1 h).1]

theorem power_sum_finset_sum {J : Type} [Fintype J] (D : J → W.I K) (P : Ideal Zb) (N : ℕ) :
    pw (∑ i, D i) P N = ∑ i, pw (D i) P N := by
  unfold pw
  by_cases h : resDeg K P ∣ N
  · simp only [if_pos h]
    rw [sat_sum, multiset_sum_map_finset_sum₃]
  · simp only [if_neg h, Finset.sum_const_zero]

theorem k_two (B : Basic) (a : W.RankFunctorialityLaw) (hk : Nice k) (hK : Nice K) (hkK : k ≤ K) {C : W.I K} {A : W.I k} (hai : IsAutomorphicInduction C A)
    {J : Type} [Fintype J] {x : J → AbsGaloisRat} {D : J → W.I K} {A' : W.I K} (hst : Stable (Gal k) K) (hx : Reps k K x)
    (hc : ∀ i, IsGaloisConjugate₂ (x i) C (D i)) (ha : IsBC A A') : A' = ∑ i, D i := by
  have hkF := fin_of_nice hk
  have hKF := fin_of_nice hK
  have hmv : ∀ s ∈ Gal k, Moves s K K := ((B.gal.1 k K).2.2.2 hKF hkK).2.2.1.1 hst
  have hc' : AEv fun P => ∀ i, satI (D i) P = satI C ((x i)⁻¹ • P) := almostAll_forall fun i =>
    almostAll_mono ((aev_smul_iff B (x i)⁻¹).2 (hc i)) fun P _ H => by simpa using H
  refine ((a K hK).1 A').2.2.2.2.2.2.1 _ (almostAll_mono (almostEvery_inter ha (almostEvery_inter (hai J x hx) hc')) fun P hP H N hN => ?_)
  have hdeg : ∀ i, resDeg K ((x i)⁻¹ • P) = resDeg K P := fun i =>
    deg_move B hKF hP (hmv _ ((Gal k).inv_mem (hx.1 i)))
  have hD : ∀ i, pw (D i) P N = pw C ((x i)⁻¹ • P) N := fun i => by
    unfold pw
    rw [H.2.2 i, hdeg i]
  rw [pw_baseChange_eq_ite B hkF hKF hkK hP H.1 N, power_sum_finset_sum, Finset.sum_congr rfl fun i _ => hD i]
  by_cases h : resDeg K P ∣ N
  · rw [if_pos h]
    exact H.2.1 N hN
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    unfold pw
    rw [hdeg i, if_neg h]

end AlmostEverywherePowerSumMatching
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace World
open AlmostEverywherePowerSumMatching

theorem matchingUnderOperations_of_rankFunctoriality (W : World) (B : Basic) (L : W.Laws) (a : W.RankFunctorialityLaw) : W.MatchingUnderOperations := by
  intro k hk p _ ι n A w ρ hρ hu
  have hF := fin_of_nice hk
  refine ⟨ps_iff B a hk ι A w hρ, fun hm => ⟨rank_eq_of_match B a hk hm, fun m ρ' h1 _ => mt_iff_trace_eq B a hk hρ h1 hm,
    fun A' w' h' => ⟨fun e => ?_, fun hn t t' => matching_wt B a hk hρ hm h' hn t t'⟩,
    fun K A' hK hkK => isBC_iff_match B a hk hK hkK hρ hu hm, ?_, ?_, ?_, fun K s C hK hs => isCj_iff_match_conjugateRep B a hk hK hs hρ hm,
    fun F J _ x m r C hF' hFk hr hi => ind_iff B a L hk hF' hFk hρ hu hr hi hm,
    fun w' η hη hn ht hp => pol_all B a hk hρ hm hn ht hη hp⟩⟩
  · subst e
    exact eq_of_mt_of_mt B a L hk hρ hm h'
  · intro m C T w' σ τ hσ _ hms ht
    have o := ((B.ops p n k ρ hF hρ).1 m σ hσ).2 τ ht
    exact isTen_iff_match B a hk hρ hσ o.1 o.2.1 hm hms
  · intro C T w' χ h1 _ hms
    have o := (B.ops p n k ρ hF hρ).2.2.1 χ h1
    exact isTen_iff_match B a hk hρ h1 o.1 (fun g _ => by rw [o.2.2.1 g, trc_chRep, mul_comm]) hm hms
  · intro C τ hd
    have o := (B.ops p n k ρ hF hρ).2.1.2 τ hd
    exact isSatakeDual_iff_match B a hk hρ o.1 o.2.1 hm

theorem calS_of_rankFunctoriality (W : World) (B : Basic) (L : W.Laws) (a : W.RankFunctorialityLaw) : W.MatchingOfSums := by
  intro k hk p _ ι n w ρ J _ d σ A hρ _ hs
  exact s_iff B a hk hρ hs

theorem mackeyLaw_of_rankFunctoriality (W : World) (B : Basic) (L : W.Laws) (a : W.RankFunctorialityLaw) : W.MackeyLaw := by
  intro k K hk hK hkK C A hai
  exact ⟨fun Lf C' A' hL hkL hsp hb ha => k_one B hk hK hkK hai hL hkL hsp hb ha,
    fun J _ x D A' hst hx hc ha => k_two B a hk hK hkK hai hst hx hc ha⟩

end World
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AbelianExtensionDescent
open St World

theorem finD_of_nice {k : Fld} (h : Nice k) : IsFiniteOverRat k := by
  obtain ⟨h1, -⟩ := h
  exact h1.to_finiteDimensional

theorem infI_singleton_of_system {W : World} {k : Fld} (π : W.C k) (j : Qb →+* ℂ) : isobaricInfinityType (W := W) {π} j = W.inf π j := by
  simp [World.isobaricInfinityType]

theorem alg_mem {W : World} {k : Fld} {A : W.I k} {w : ℤ} (hA : Alg A w) {π : W.C k} (hπ : π ∈ A) :
    Alg (W := W) {π} w := by
  intro j z hz
  rw [infI_singleton_of_system] at hz
  exact hA j z (Multiset.mem_bind.mpr ⟨π, hπ, hz⟩)

theorem reg_mem {W : World} {k : Fld} {A : W.I k} (hA : Reg A) {π : W.C k} (hπ : π ∈ A) :
    Reg (W := W) {π} := by
  intro j
  rw [infI_singleton_of_system]
  have h := hA j
  unfold World.isobaricInfinityType at h
  rw [← Multiset.cons_erase hπ, Multiset.cons_bind] at h
  exact (Multiset.nodup_add.mp h).1

theorem sum_enum {α : Type} [DecidableEq α] (A : Multiset α) (hA : A.Nodup) :
    ∃ (r : ℕ) (s : Fin r → α), A = ∑ i, {s i} ∧ Function.Injective s ∧ ∀ i, s i ∈ A := by
  let e := A.toFinset.equivFin.symm
  refine ⟨A.toFinset.card, fun i => (e i).1, ?_, ?_, fun i => Multiset.mem_toFinset.mp (e i).2⟩
  · rw [Equiv.sum_comp e (fun x : A.toFinset => ({x.1} : Multiset α)), Finset.sum_coe_sort]
    rw [Finset.sum_eq_multiset_sum, Multiset.sum_map_singleton, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hA]
  · intro i i' h
    exact e.injective (Subtype.ext h)

theorem cusp_part1 (W : World) (L : W.Laws) (K : W.Calc) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (b : Prop)
    (hG : W.GaloisRepOfForms b) (k : Fld) (A : W.I k) (w : ℤ) (hk : Nice k) (hA : Alg A w) (hR : Reg A) (hP : IsPolarisedIf b A) :
    ∃ (r : ℕ) (s : Fin r → W.C k) (σ : ∀ i, Rep p (W.rk (s i))), A = ∑ i, {s i} ∧ Function.Injective s ∧
      ∀ i, IsPolarisedIf (W := W) b {s i} ∧ IsRep k (σ i) ∧ IsSemisimpleOver k (σ i) ∧ IsUnramifiedAlmostEverywhere k (σ i) ∧ FrobeniusSatakeMatch ι {s i} w (σ i) := by
  classical
  have hnd : A.Nodup := ((K.a k hk).1 A).2.2.2.1 hR |>.1
  obtain ⟨r, s, hAeq, hinj, hmem⟩ := sum_enum A hnd
  have polarization_condition : ∀ i, IsPolarisedIf (W := W) b {s i} := by
    intro i hb
    obtain ⟨η, hη, hF⟩ := hP hb
    exact ⟨η, hη, (K.t k hk).2 A w η hA hR hη hF (s i) (hmem i)⟩
  have key : ∀ i, ∃ σ : Rep p (W.rk (s i)), IsRep k σ ∧ IsSemisimpleOver k σ ∧ IsUnramifiedAlmostEverywhere k σ ∧ FrobeniusSatakeMatch ι {s i} w σ :=
    fun i => hG k hk p ι (s i) w _ rfl (alg_mem hA (hmem i)) (reg_mem hR (hmem i)) (polarization_condition i)
  choose σ hσ using key
  exact ⟨r, s, σ, hAeq, hinj, fun i => ⟨polarization_condition i, hσ i⟩⟩

theorem cusp (W : World) (B : Basic) (L : W.Laws) (K : W.Calc) : W.Cusp := by
  intro p _ ι b hG k A w hk hA hR hP
  obtain ⟨r, s, σ, hAeq, hinj, hσ⟩ := cusp_part1 W L K ι b hG k A w hk hA hR hP
  refine ⟨⟨r, s, σ, hAeq, hinj, hσ⟩, ?_⟩
  intro n ρ hn hρ hu hirr hM
  have hM' : FrobeniusSatakeMatch ι (∑ i, ({s i} : W.I k)) w ρ := hAeq ▸ hM
  have htr := (K.s k hk p ι n w ρ (Fin r) (fun i => W.rk (s i)) σ (fun i => {s i}) hρ hu
    (fun i => ⟨(hσ i).2.1, (hσ i).2.2.2.1, (hσ i).2.2.2.2⟩)).mp hM'
  have hj := B.jh p k (Fin r) Unit (fun i => W.rk (s i)) (fun _ => n) σ (fun _ => ρ) (finD_of_nice hk)
    (fun i => ⟨(L.bas k hk (s i)).1, (hσ i).2.1⟩) (fun _ => ⟨hn, hρ, hirr⟩)
    (fun g hg => by simp only [Finset.univ_unique, Finset.sum_singleton]; exact (htr g hg).symm)
  have hr1 : r ≤ 1 := by simpa using hj.1
  have hrank := ((K.m k hk p ι n A w ρ hρ hu).2 hM).1
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hAeq
    subst hAeq
    simp [World.rank] at hrank
    omega
  obtain rfl : r = 1 := by omega
  exact ⟨s 0, by rw [hAeq, Fin.sum_univ_one]⟩

end RegularReciprocity.AbelianExtensionDescent
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AbelianExtensionDescent
open St World

theorem emb_eq {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (j : Qb →+* ℂ) : ι.toRingHom.comp (ι.symm.toRingHom.comp j) = j := by
  ext x; simp

theorem alg_reg_of_wt {W : World} {k : Fld} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (π : W.C k) (w : ℤ) (μ : HTw p)
    (hW : WtI ι {π} w μ) (hμ : ∀ j, (μ j).Nodup) : Alg (W := W) {π} w ∧ Reg (W := W) {π} := by
  constructor
  · intro j z hz
    rw [← emb_eq ι j, hW] at hz
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.mp hz
    exact ⟨m, rfl⟩
  · intro j
    rw [← emb_eq ι j, hW]
    refine (hμ _).map ?_
    intro a b h
    simp only [sub_right_inj, Int.cast_inj] at h
    exact h

theorem aut_of_iso {W : World} (B : Basic) (K : W.Calc) {k : Fld} (hk : Nice k) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (μ : HTw p) (ρ ρ' : Rep p n) (hρ : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (hiso : Iso k ρ ρ') (ha : W.Aut k ι μ ρ') :
    W.Aut k ι μ ρ := by
  obtain ⟨π', w', hM', hW'⟩ := ha
  have hI := (B.ops p n k ρ (finD_of_nice hk) hρ).2.2.2.2.1 ρ' hiso
  refine ⟨π', w', ?_, hW'⟩
  exact ((K.m k hk p ι n {π'} w' ρ' hI.1 (hI.2.2.2.2.2.1 hu)).2 hM').2.1 n ρ hρ hu |>.mpr
    (fun g hg => ((hI.2.2.2.2.2.2 g hg).1).symm)

theorem pin (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) : W.Pin := by
  intro p _ ι b hG k K' n μ ρ s π w hk hK hkK hst hρ hu hirr hμ hM hW hBC hP
  have hkf := finD_of_nice hk
  have hKf := finD_of_nice hK
  have hres := (B.ops p n k ρ hkf hρ).2.2.2.2.2 K' hKf hkK
  have hρK := hres.1
  have huK := hres.2.2.2.mp hu
  have hinf : ∀ j, isobaricInfinityType (W := W) {π} j = isobaricInfinityType (W := W) {s} j := L.baseChangeInput k K' hk hK hkK {s} {π} hBC
  have hWs : WtI ι {s} w μ := fun j => by rw [← hinf]; exact hW j
  have hrk : W.rk s = n := by
    have h1 := ((K.m K' hK p ι n {π} w ρ hρK huK).2 hM).1
    have h2 := ((K.a k hk).2.2 K' hK hkK).1 {s} {π} hBC |>.1
    simp [World.rank] at h1 h2
    omega
  obtain ⟨halg, hreg⟩ := alg_reg_of_wt ι s w μ hWs hμ
  obtain ⟨r, hr, hss, hur, hMr⟩ := hG k hk p ι s w n hrk halg hreg hP
  have hMrK : FrobeniusSatakeMatch ι {π} w r := ((K.m k hk p ι n {s} w r hr hur).2 hMr).2.2.2.1 K' {π} hK hkK |>.mp hBC
  have hresr := (B.ops p n k r hkf hr).2.2.2.2.2 K' hKf hkK
  have htr := ((K.m K' hK p ι n {π} w ρ hρK huK).2 hM).2.1 n r hresr.1 (hresr.2.2.2.mp hur) |>.mp hMrK
  obtain ⟨η, hηm, hη1, hiso⟩ := (B.tw p n k ρ r hkf hρ hr).1 K' hKf hkK hst hirr (fun g hg => (htr g hg).symm)
  have hgeo0 : Geo .pcr k (fun _ => {-(0 : ℤ)}) (chRep η) :=
    (H.twist p).2 k K' 0 η hKf hkK hηm (fun g hg => by simp [hη1 g hg])
  have hgeo : Geo .dR k (fun _ => {(0 : ℤ)}) (chRep η) := by
    have := (H.kind p 1 .dR k _ _ hkf).1 hgeo0
    simpa using this
  have ht := (K.t k hk).1 p ι n μ (fun _ => 0) r η hr hur hgeo ⟨s, w, hMr, hWs⟩
  simp only [add_zero, Multiset.map_id'] at ht
  exact aut_of_iso B K hk ι μ ρ _ hρ hu hiso ht

end RegularReciprocity.AbelianExtensionDescent
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AbelianExtensionDescent
open St World

theorem gal_anti (B : Basic) {k E : Fld} (h : k ≤ E) : Gal E ≤ Gal k := (B.gal.1 k E).1.mpr h

theorem finD_of_le (B : Basic) {E K : Fld} (hK : IsFiniteOverRat K) (h : E ≤ K) : IsFiniteOverRat E := ((B.gal.1 E K).2.2.2 hK h).1

theorem nice_le (B : Basic) {E K : Fld} (hK : Nice K) (h : E ≤ K) : Nice E := by
  have hEf := finD_of_le B (finD_of_nice hK) h
  have hKf := finD_of_nice hK
  refine ((B.cm.2.2.2.2 E hEf).1).mpr fun c c' hc hc' => gal_anti B h ?_
  exact ((B.cm.2.2.2.2 K hKf).1).mp hK c c' hc hc'

theorem galP_anti (B : Basic) {k E : Fld} (h : k ≤ E) : GalP E ≤ GalP k :=
  sup_le_sup_right (gal_anti B h) _

theorem sgn_mono (B : Basic) {k E : Fld} (hE : IsFiniteOverRat E) (h : k ≤ E) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter k η) : IsConstantSignCharacter E η := by
  obtain ⟨h1, ⟨N, hN, hkN, hN1⟩, h3⟩ := hη
  refine ⟨fun a ha b hb => h1 a (galP_anti B h ha) b (galP_anti B h hb), ⟨N ⊔ E, (B.gal.1 N E).2.2.1 hN hE, le_sup_right, ?_⟩, h3⟩
  intro g hg
  rw [(B.gal.1 N E).2.1] at hg
  exact hN1 g hg.1

theorem polIf_mono (B : Basic) {b : Prop} {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {ρ : Rep p n} {k E : Fld}
    (hE : IsFiniteOverRat E) (h : k ≤ E) (hp : PolIf b k ι ρ) : PolIf b E ι ρ := by
  intro hb
  obtain ⟨w, η, hη, ht⟩ := hp hb
  exact ⟨w, η, sgn_mono B hE h hη, fun c hc g hg => ht c hc g (gal_anti B h hg)⟩

theorem rep_one {p n : ℕ} [Fact p.Prime] {k : Fld} {ρ : Rep p n} (hρ : IsRep k ρ) : ρ 1 = 1 := by
  have h := hρ.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact mul_eq_left.mp h.symm

theorem trc_conjugateRep {p n : ℕ} [Fact p.Prime] {k : Fld} {ρ : Rep p n} (hρ : IsRep k ρ) {g h : AbsGaloisRat} (hg : g ∈ Gal k)
    (hh : h ∈ Gal k) : trc (conjugateRep g ρ) h = trc ρ h := by
  have hgi : g⁻¹ ∈ Gal k := inv_mem hg
  have e1 : ρ (g⁻¹ * h * g) = ρ g⁻¹ * ρ h * ρ g := by
    rw [hρ.1 _ (mul_mem hgi hh) _ hg, hρ.1 _ hgi _ hh]
  have e2 : ρ g * ρ g⁻¹ = 1 := by rw [← hρ.1 _ hg _ hgi, mul_inv_cancel, rep_one hρ]
  unfold trc conjugateRep
  rw [e1, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, e2, Units.val_one, one_mul]

end RegularReciprocity.AbelianExtensionDescent
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AbelianExtensionDescent
open St World

theorem aev_mono_of_isMaximal {q r : Ideal Zb → Prop} (h : AEv q) (f : ∀ P, P.IsMaximal → q P → r P) : AEv r := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP ho => f P hP (hB P hP ho)⟩

theorem aev_and_of_aev {q r : Ideal Zb → Prop} (h : AEv q) (h' : AEv r) : AEv fun P => q P ∧ r P := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := h'
  exact ⟨B ∪ B', fun P hP ho => ⟨hB P hP fun p hp => ho p (Finset.mem_union_left _ hp),
    hB' P hP fun p hp => ho p (Finset.mem_union_right _ hp)⟩⟩

theorem satI_singleton_of_system {W : World} {k : Fld} (π : W.C k) (P : Ideal Zb) : satI (W := W) {π} P = W.sat π P := by
  simp [World.satI]

theorem mulM_twist (m : Multiset ℂ) (a : ℂ) (ha : a ≠ 0) :
    mulM (m.map (a * ·)) ((m.map (a * ·)).map (·⁻¹)) = mulM m (m.map (·⁻¹)) := by
  simp only [mulM, Multiset.map_map, Function.comp_def, Multiset.bind_map]
  congr 1; funext x; congr 1; funext y
  field_simp

theorem twist_dual (W : World) (B : Basic) (L : W.Laws) (K : W.Calc) {k : Fld} (hk : Nice k) (c0 : AbsGaloisRat)
    (hmv : Moves c0 k k) (hcc : c0 * c0 = 1) (s : W.C k) (η : AbsGaloisRat → ℂˣ)
    (hηm : ∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b) (N : Fld) (hN : IsFiniteOverRat N) (hkN : k ≤ N)
    (hN1 : ∀ g ∈ Gal N, η g = 1) :
    ∃ t : W.C k, AEv fun P => ∀ f, IsFrob k P f → W.sat t P = (W.sat s (c0 • P)).map (fun z => (η f⁻¹ : ℂ) * z⁻¹) := by
  have hkf := finD_of_nice hk
  obtain ⟨π', -, hπ'1, -⟩ := L.cj k k c0 hk hk hmv s
  obtain ⟨π'', -, hπ''1, -⟩ := L.du k hk π'
  obtain ⟨χ, hχr, hχi, hχs⟩ := L.fin k hk η N hN hkN hηm hN1
  have halg : Alg (W := W) {χ} 0 := by
    intro j z hz
    rw [infI_singleton_of_system, hχi] at hz
    exact ⟨0, by simp [Multiset.mem_singleton.mp hz]⟩
  have hisTempered : IsTemperedAlmostEverywhere₂ (W := W) {χ} := (((K.a k hk).1 {χ}).2.2.2.2.2.1 0 halg).1
  obtain ⟨T, hT⟩ := L.ten k hk {χ} {π''} hisTempered
  have hFN := (B.frob N hN).2.1
  have hFk := B.frob k hkf
  have hsph : AEv fun P => ∀ g : AbsGaloisRat, W.sph s (g • P) := (hFk.2.2 _ (L.bas k hk s).2.1).2
  have hgood : AEv fun P => satI (W := W) T P = mulM (satI (W := W) {χ} P) (satI (W := W) {π''} P) ∧
      Ine P ≤ Gal N ∧ ∀ g : AbsGaloisRat, W.sph s (g • P) := aev_and_of_aev hT (aev_and_of_aev (aev_mono_of_isMaximal hFN fun P _ h => h.1) hsph)
  have hpt : AEv fun P => ∀ f, IsFrob k P f →
      satI (W := W) T P = (W.sat π'' P).map ((η f⁻¹ : ℂ) * ·) ∧
      W.sat π'' P = (W.sat s (c0 • P)).map (·⁻¹) := by
    refine aev_mono_of_isMaximal hgood fun P hP ⟨h1, h2, h3⟩ f hf => ?_
    have hχP := hχs P hP (fun g hg => hN1 g (h2 hg.1))
    have hmP := ((hFk.1 P hP).2.2.2.2.2.1 c0 k hmv).1
    have hPP : c0 • c0 • P = P := by rw [smul_smul, hcc, one_smul]
    have e1 := (hπ'1 (c0 • P) hmP)
    rw [hPP] at e1
    have hsp' : W.sph π' P := e1.1.mpr (h3 c0)
    constructor
    · rw [h1, satI_singleton_of_system, satI_singleton_of_system, hχP.2 f hf]
      simp [mulM]
    · rw [((hπ''1 P hP).2 hsp'), e1.2 (h3 c0)]
  have hip : ip T T = 1 := by
    have := L.px1 k hk T T {π''} {π''} (by
      refine aev_mono_of_isMaximal hpt fun P hP h => ?_
      obtain ⟨f, hf⟩ := (hFk.1 P hP).2.2.2.1
      rw [(h f hf).1, satI_singleton_of_system]
      exact mulM_twist _ _ (Units.ne_zero _))
    rw [this]; simp [World.ip]
  have hT0 : T ≠ 0 := by rintro rfl; simp [World.ip] at hip
  obtain ⟨t, rfl⟩ := ((K.a k hk).1 T).2.2.1 hT0 hip
  refine ⟨t, aev_mono_of_isMaximal hpt fun P hP h f hf => ?_⟩
  obtain ⟨e1, e2⟩ := h f hf
  rw [satI_singleton_of_system] at e1
  rw [e1, e2, Multiset.map_map]
  rfl

end RegularReciprocity.AbelianExtensionDescent
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AbelianExtensionDescent
open St World

theorem map_one_of_mul_on_subgroup₂ {η : AbsGaloisRat → ℂˣ} {G : Subgroup AbsGaloisRat} (hm : ∀ a ∈ G, ∀ b ∈ G, η (a * b) = η a * η b) : η 1 = 1 := by
  have h := hm 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact mul_eq_left.mp h.symm

theorem map_pow_of_mul_on_subgroup {η : AbsGaloisRat → ℂˣ} {G : Subgroup AbsGaloisRat} (hm : ∀ a ∈ G, ∀ b ∈ G, η (a * b) = η a * η b) {x : AbsGaloisRat} (hx : x ∈ G) :
    ∀ d : ℕ, η (x ^ d) = η x ^ d
  | 0 => by simp [map_one_of_mul_on_subgroup₂ hm]
  | d + 1 => by rw [pow_succ, hm _ (pow_mem hx d) _ hx, map_pow_of_mul_on_subgroup hm hx d, pow_succ]

theorem resDeg_moves (B : Basic) {k : Fld} (hk : IsFiniteOverRat k) {c : AbsGaloisRat} (hmv : Moves c k k) {P : Ideal Zb} (hP : P.IsMaximal) :
    resDeg k (c • P) = resDeg k P := by
  have h := ((B.frob k hk).1 P hP).2.2.2.2.2.1 c k hmv
  unfold resDeg
  rw [h.2.1, h.2.2.1]

theorem invol_map (m : Multiset ℂ) (b : ℂ) (hb : b ≠ 0) :
    (m.map fun z => b * z⁻¹).map (fun z => b * z⁻¹) = m := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id m]
  congr 1; funext z
  simp only [Function.comp, id, mul_inv, inv_inv]
  field_simp

theorem baseChange_t (W : World) (B : Basic) {k K' N : Fld} (hk : Nice k) (hK : Nice K') (hkK : k ≤ K') (c0 : AbsGaloisRat) (hc0 : IsComplexConjugationElement c0)
    (hmv : Moves c0 k k) (hmv' : Moves c0 K' K') (hcc : c0 * c0 = 1) (s t : W.C k) (π : W.C K') (η : AbsGaloisRat → ℂˣ)
    (hηm : ∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b) (hN : IsFiniteOverRat N) (hkN : k ≤ N) (hN1 : ∀ g ∈ Gal N, η g = 1)
    (hBC : IsBC (W := W) {s} {π}) (hpπ : IsConjugateSelfDualTwist (W := W) {π} η)
    (ht : AEv fun P => ∀ f, IsFrob k P f → W.sat t P = (W.sat s (c0 • P)).map (fun z => (η f⁻¹ : ℂ) * z⁻¹)) :
    IsBC (W := W) {t} {π} := by
  have hkf := finD_of_nice hk
  have hKf := finD_of_nice hK
  have hFk := B.frob k hkf
  have hBC' := (hFk.2.2 _ hBC).2
  have hall := aev_and_of_aev ht (aev_and_of_aev hBC' (aev_and_of_aev (hpπ c0 hc0) (aev_mono_of_isMaximal (B.frob N hN).2.1 fun P _ h => h.1)))
  refine aev_mono_of_isMaximal hall fun P hP ⟨h1, h2, h3, h4⟩ => ?_
  obtain ⟨f, hf⟩ := (hFk.1 P hP).2.2.2.1
  obtain ⟨f', hf'⟩ := ((B.frob K' hKf).1 P hP).2.2.2.1
  have hin := ((hFk.1 P hP).2.2.2.2.1 K' hKf hkK).2 f f' hf hf'
  set d := resDeg K' P / resDeg k P with hd
  have hfk : f ∈ Gal k := hf.1
  have hf'k : f' ∈ Gal k := gal_anti B hkK hf'.1
  have hgN : f'⁻¹ * f ^ d ∈ Gal N := h4 hin
  have hgk : f'⁻¹ * f ^ d ∈ Gal k := gal_anti B hkN hgN
  have hab : (η f'⁻¹ : ℂ) = (η f⁻¹ : ℂ) ^ d := by
    have e : f'⁻¹ = (f'⁻¹ * f ^ d) * f⁻¹ ^ d := by group
    rw [e, hηm _ hgk _ (pow_mem (inv_mem hfk) d), hN1 _ hgN, one_mul, map_pow_of_mul_on_subgroup hηm (inv_mem hfk) d, Units.val_pow_eq_pow_val]
  have e2 := h2 (c0 : AbsGaloisRat)
  rw [resDeg_moves B hkf hmv hP, resDeg_moves B hKf hmv' hP, satI_singleton_of_system, satI_singleton_of_system] at e2
  have e3 := h3 f' hf'
  rw [satI_singleton_of_system, satI_singleton_of_system] at e3
  rw [satI_singleton_of_system, satI_singleton_of_system, h1 f hf, ← invol_map (W.sat π P) _ (Units.ne_zero (η f'⁻¹)), ← e3, e2, Multiset.map_map,
    Multiset.map_map]
  congr 1; funext z
  simp only [Function.comp, hab, mul_pow, inv_pow]
  rw [hd]

end RegularReciprocity.AbelianExtensionDescent
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AbelianExtensionDescent
open St World

def extC (k : Fld) (c0 : AbsGaloisRat) (η' : AbsGaloisRat → ℂˣ) (g : AbsGaloisRat) : ℂˣ := if g ∈ Gal k then η' g else η' (c0 * g)

theorem extC_mul (B : Basic) {k K' : Fld} (hk : Nice k) (hK : Nice K') (hkK : k ≤ K') (c0 : AbsGaloisRat) (hc0 : IsComplexConjugationElement c0)
    (hcc : c0 * c0 = 1) (hmv : Moves c0 k k) (η' : AbsGaloisRat → ℂˣ) (hm : ∀ a ∈ Gal k, ∀ b ∈ Gal k, η' (a * b) = η' a * η' b)
    (h1 : ∀ g ∈ Gal K', η' g = 1) : ∀ a ∈ GalP k, ∀ b ∈ GalP k, extC k c0 η' (a * b) = extC k c0 η' a * extC k c0 η' b := by
  have hkf := finD_of_nice hk
  have hKf := finD_of_nice hK
  have hinv : c0⁻¹ = c0 := inv_eq_of_mul_eq_one_right hcc
  have hn : ∀ g, g ∈ Gal k ↔ c0 * g * c0 ∈ Gal k := fun g => by rw [hmv g, hinv]
  have hcm : ∀ g ∈ Gal k, η' (c0 * g * c0) = η' g := by
    intro g hg
    have hcc' : IsComplexConjugationElement (g⁻¹ * c0 * g⁻¹⁻¹) := (B.cm.2.1 c0 hc0).2 g⁻¹
    have hx : g⁻¹ * c0 * g⁻¹⁻¹ * c0 ∈ Gal K' := ((B.cm.2.2.2.2 K' hKf).1).mp hK _ _ hcc' hc0
    have e : c0 * g * c0 = g * (g⁻¹ * c0 * g⁻¹⁻¹ * c0) := by group
    rw [e, hm _ hg _ (gal_anti B hkK hx), h1 _ hx, mul_one]
  have hor := fun a (ha : a ∈ GalP k) => ((B.cm.2.2.2.2 k hkf).2.2.2 hk).2 c0 hc0 |>.2 a ha
  intro a ha b hb
  unfold extC
  rcases hor a ha with ha' | ha' <;> rcases hor b hb with hb' | hb'
  · rw [if_pos (mul_mem ha' hb'), if_pos ha', if_pos hb', hm _ ha' _ hb']
  · by_cases hb3 : b ∈ Gal k
    · rw [if_pos (mul_mem ha' hb3), if_pos ha', if_pos hb3, hm _ ha' _ hb3]
    have hab : a * b ∉ Gal k := fun h => hb3 (by simpa using mul_mem (inv_mem ha') h)
    rw [if_neg hab, if_pos ha', if_neg hb3]
    have e : c0 * (a * b) = (c0 * a * c0) * (c0 * b) := by
      rw [show c0 * a * c0 * (c0 * b) = c0 * a * (c0 * c0) * b by group, hcc]; group
    rw [e, hm _ ((hn a).mp ha') _ hb', hcm a ha']
  · by_cases ha3 : a ∈ Gal k
    · rw [if_pos (mul_mem ha3 hb'), if_pos ha3, if_pos hb', hm _ ha3 _ hb']
    have hab : a * b ∉ Gal k := fun h => ha3 (by simpa using mul_mem h (inv_mem hb'))
    rw [if_neg hab, if_neg ha3, if_pos hb', ← mul_assoc, hm _ ha' _ hb']
  · by_cases ha3 : a ∈ Gal k
    · by_cases hb3 : b ∈ Gal k
      · rw [if_pos (mul_mem ha3 hb3), if_pos ha3, if_pos hb3, hm _ ha3 _ hb3]
      · have hab : a * b ∉ Gal k := fun h => hb3 (by simpa using mul_mem (inv_mem ha3) h)
        rw [if_neg hab, if_pos ha3, if_neg hb3]
        have e : c0 * (a * b) = (c0 * a * c0) * (c0 * b) := by
          rw [show c0 * a * c0 * (c0 * b) = c0 * a * (c0 * c0) * b by group, hcc]; group
        rw [e, hm _ ((hn a).mp ha3) _ hb', hcm a ha3]
    · by_cases hb3 : b ∈ Gal k
      · have hab : a * b ∉ Gal k := fun h => ha3 (by simpa using mul_mem h (inv_mem hb3))
        rw [if_neg hab, if_neg ha3, if_pos hb3, ← mul_assoc, hm _ ha' _ hb3]
      · have e : a * b = (c0 * (c0 * a) * c0) * (c0 * b) := by
          rw [show c0 * (c0 * a) * c0 * (c0 * b) = (c0 * c0) * a * (c0 * c0) * b by group, hcc]; group
        have hab : a * b ∈ Gal k := by rw [e]; exact mul_mem ((hn _).mp ha') hb'
        rw [if_pos hab, if_neg ha3, if_neg hb3, e, hm _ ((hn _).mp ha') _ hb', hcm _ ha']

theorem pol_desc (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    {k K' : Fld} (hk : Nice k) (hK : Nice K') (hstep : IsPrimeGaloisStep k K') (ρ : Rep p n) (hρ : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ)
    (hirr : Irr K' ρ) (π : W.C K') (s : W.C k) (w : ℤ) (hM : FrobeniusSatakeMatch ι {π} w ρ) {μ : HTw p} (hW : WtI ι {π} w μ)
    (hμ : ∀ j, (μ j).Nodup) (hBC : IsBC (W := W) {s} {π})
    (exists_place_above₆ : ∀ π₂ : W.C k, IsBC (W := W) {π₂} {π} → ∃ η : AbsGaloisRat → ℂˣ, (∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b) ∧
      (∀ g ∈ Gal K', η g = 1) ∧ AEv fun P => ∀ f, IsFrob k P f → W.sat π₂ P = (W.sat s P).map ((η f⁻¹ : ℂ) * ·))
    (polarization_condition : ∃ w' η, IsConstantSignCharacter k η ∧ PolTr k ι w' η ρ) : ∃ η, IsConstantSignCharacter k η ∧ IsConjugateSelfDualTwist (W := W) {s} η := by
  have hkf := finD_of_nice hk
  have hKf := finD_of_nice hK
  have hkK := hstep.1
  obtain ⟨w', η, hη, hPT⟩ := polarization_condition
  obtain ⟨hηP, ⟨N, hN, hkN, hN1⟩, hηc⟩ := hη
  have hηm : ∀ a ∈ Gal k, ∀ b ∈ Gal k, η (a * b) = η a * η b :=
    fun a ha b hb => hηP a (le_sup_left (a := Gal k) ha) b (le_sup_left (a := Gal k) hb)
  have hres := (B.ops p n k ρ hkf hρ).2.2.2.2.2 K' hKf hkK
  have hMc := (K.m K' hK p ι n {π} w ρ hres.1 (hres.2.2.2.mp hu)).2 hM
  have hn : 0 < n := by
    have := hMc.1
    simp [World.rank] at this
    rw [← this]; exact (L.bas K' hK π).1
  obtain ⟨halg, -⟩ := alg_reg_of_wt ι π w μ hW hμ
  have hisTempered : IsTemperedAlmostEverywhere₂ (W := W) {π} := (((K.a K' hK).1 {π}).2.2.2.2.2.1 w halg).1
  have hpπ : IsConjugateSelfDualTwist (W := W) {π} η := (hMc.2.2.2.2.2.2.2.2.2 w' η (sgn_mono B hKf hkK ⟨hηP, ⟨N, hN, hkN, hN1⟩, hηc⟩) hn hisTempered
    (fun c hc g hg => hPT c hc g (gal_anti B hkK hg))).2
  obtain ⟨c0, hc0⟩ := B.cm.1
  have hcc : c0 * c0 = 1 := (B.cm.2.1 c0 hc0).1
  have hmv : Moves c0 k k := (((B.cm.2.2.2.2 k hkf).2.2.2 hk).2 c0 hc0).1
  have hmv' : Moves c0 K' K' := (((B.cm.2.2.2.2 K' hKf).2.2.2 hK).2 c0 hc0).1
  obtain ⟨t, ht⟩ := twist_dual W B L K hk c0 hmv hcc s η hηm N hN hkN hN1
  have hBCt := baseChange_t W B hk hK hkK c0 hc0 hmv hmv' hcc s t π η hηm hN hkN hN1 hBC hpπ ht
  obtain ⟨η', hη'm, hη'1, hη'f⟩ := exists_place_above₆ t hBCt
  have hkey : AEv fun P => ∀ f, IsFrob k P f →
      W.sat s (c0 • P) = (W.sat s P).map (fun z => (η f⁻¹ : ℂ) * (η' f⁻¹ : ℂ)⁻¹ * z⁻¹) := by
    refine aev_mono_of_isMaximal (aev_and_of_aev ht hη'f) fun P hP ⟨h1, h2⟩ f hf => ?_
    rw [← invol_map (W.sat s (c0 • P)) _ (Units.ne_zero (η f⁻¹)), ← h1 f hf, h2 f hf, Multiset.map_map]
    congr 1; funext z
    simp only [Function.comp, mul_inv]
    ring
  have hnk : ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → c * c' ∈ Gal k := ((B.cm.2.2.2.2 k hkf).1).mp hk
  have hnK : ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → c * c' ∈ Gal K' := ((B.cm.2.2.2.2 K' hKf).1).mp hK
  have hEm := extC_mul B hk hK hkK c0 hc0 hcc hmv η' hη'm hη'1
  refine ⟨fun g => η g * (extC k c0 η' g)⁻¹, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb
    beta_reduce
    rw [hηP a ha b hb, hEm a ha b hb, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · refine ⟨N ⊔ K', (B.gal.1 N K').2.2.1 hN hKf, hkN.trans le_sup_left, fun g hg => ?_⟩
    rw [(B.gal.1 N K').2.1] at hg
    have hgk : g ∈ Gal k := gal_anti B hkK hg.2
    simp only [extC, if_pos hgk, hη'1 g hg.2, hN1 g hg.1, inv_one, mul_one]
  · intro c c' hc hc'
    have hcc1 : c * c = 1 := (B.cm.2.1 c hc).1
    have e : c' = c * (c * c') := by rw [← mul_assoc, hcc1, one_mul]
    have hE : extC k c0 η' c = extC k c0 η' c' := by
      unfold extC
      by_cases h : c ∈ Gal k
      · have h' : c' ∈ Gal k := by rw [e]; exact mul_mem h (hnk c c' hc hc')
        rw [if_pos h, if_pos h', e, hη'm _ h _ (hnk c c' hc hc'), hη'1 _ (hnK c c' hc hc'), mul_one]
      · have h' : c' ∉ Gal k := fun h' => h (by
          have e2 : c = c' * (c' * c) := by rw [← mul_assoc, (B.cm.2.1 c' hc').1, one_mul]
          rw [e2]; exact mul_mem h' (hnk c' c hc' hc))
        rw [if_neg h, if_neg h', e, ← mul_assoc, hη'm _ (hnk c0 c hc0 hc) _ (hnk c c' hc hc'),
          hη'1 _ (hnK c c' hc hc'), mul_one]
    beta_reduce
    rw [hηc c c' hc hc', hE]
  · intro c hc
    have hcc0 : c * c0 ∈ Gal k := hnk c c0 hc hc0
    have hbas := (L.bas k hk s).2.2.2.1
    refine aev_mono_of_isMaximal hkey fun P hP h f hf => ?_
    have hmP := (((B.frob k hkf).1 P hP).2.2.2.2.2.1 c0 k hmv).1
    have e : c • P = (c * c0) • c0 • P := by rw [smul_smul, mul_assoc, hcc, mul_one]
    have hfk : f⁻¹ ∈ Gal k := inv_mem hf.1
    rw [satI_singleton_of_system, satI_singleton_of_system, e, ((hbas (c0 • P) hmP) _ hcc0).2, h f hf]
    congr 1; funext z
    simp only [extC, if_pos hfk, Units.val_mul, Units.val_inv_eq_inv_val]

end RegularReciprocity.AbelianExtensionDescent
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.AbelianExtensionDescent
open St World

theorem inv_of_aut (W : World) (B : Basic) (K : W.Calc) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {k K' : Fld}
    (hk : Nice k) (hK : Nice K') (hkK : k ≤ K') (hst : Stable (Gal k) K') (ρ : Rep p n) (hρ : IsRep k ρ)
    (hu : IsUnramifiedAlmostEverywhere k ρ) (π : W.C K') (w : ℤ) (hM : FrobeniusSatakeMatch ι {π} w ρ) : ∀ g ∈ Gal k, IsGaloisConjugate₂ (W := W) g {π} {π} := by
  intro g hg
  have hkf := finD_of_nice hk
  have hKf := finD_of_nice hK
  have hres := (B.ops p n k ρ hkf hρ).2.2.2.2.2 K' hKf hkK
  have hmv : Moves g K' K' := ((B.gal.1 k K').2.2.2 hKf hkK).2.2.1.mp hst g hg
  have hcj := (B.ops p n K' ρ hKf hres.1).2.2.2.1 g K' hmv
  have hMc := (K.m K' hK p ι n {π} w ρ hres.1 (hres.2.2.2.mp hu)).2 hM
  refine (hMc.2.2.2.2.2.2.2.1 K' g {π} hK hmv).mpr ?_
  refine (hMc.2.1 n (conjugateRep g ρ) hcj.1 (hcj.2.2.2.2 (hres.2.2.2.mp hu))).mpr ?_
  intro h hh
  exact trc_conjugateRep hρ hg (gal_anti B hkK hh)

theorem cycStep (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (pn : W.Pin) : W.CycStep := by
  intro p _ ι b hG k K' n μ ρ hk hK hstep hρ hu hirr hμ polarization_condition haut
  obtain ⟨π, w, hM, hW⟩ := haut
  have hinv := inv_of_aut W B K ι hk hK hstep.1 hstep.2.1 ρ hρ hu π w hM
  obtain ⟨s, hBC, exists_place_above₆⟩ := L.cyc k K' hk hK hstep.1 hstep π hinv
  exact pn p ι b hG k K' n μ ρ s π w hk hK hstep.1 hstep.2.1 hρ hu hirr hμ hM hW hBC
    (fun hb => pol_desc W B H L K ι hk hK hstep ρ hρ hu hirr π s w hM hW hμ hBC exists_place_above₆ (polarization_condition hb))

theorem le_of_chain {E K' : Fld} (h : Relation.ReflTransGen IsPrimeGaloisStep E K') : E ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans h2.1

theorem abDesc (W : World) (B : Basic) (c : W.CycStep) : W.AbDesc := by
  intro p _ ι b hG k K' n μ ρ hk hK hkK hab hρ hu hirr hμ polarization_condition haut
  have hKf := finD_of_nice hK
  have hkf := finD_of_nice hk
  have hch : Relation.ReflTransGen IsPrimeGaloisStep k K' := B.ab.1 k K' hKf hkK hab
  suffices key : ∀ E (h : Relation.ReflTransGen IsPrimeGaloisStep E K'), k ≤ E → W.Aut E ι μ ρ from key k hch le_rfl
  intro E h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => haut
  | head h1 h2 ih =>
    rename_i E E'
    intro hkE
    have hE'K := le_of_chain h2
    have hEK := h1.1.trans hE'K
    have hEf := finD_of_le B hKf hEK
    have hE'f := finD_of_le B hKf hE'K
    have hresE := (B.ops p n k ρ hkf hρ).2.2.2.2.2 E hEf hkE
    have hresE' := (B.ops p n k ρ hkf hρ).2.2.2.2.2 E' hE'f (hkE.trans h1.1)
    have hirrE' := ((B.ops p n E' ρ hE'f hresE'.1).2.2.2.2.2 K' hKf hE'K).2.1 hirr
    exact c p ι b hG E E' n μ ρ (nice_le B hK hEK) (nice_le B hK hE'K) h1 hresE.1 (hresE.2.2.2.mp hu) hirrE' hμ
      (polIf_mono B hEf hkE polarization_condition) (ih (hkE.trans h1.1))

end RegularReciprocity.AbelianExtensionDescent
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.World

theorem cusp (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) : W.Cusp :=
  RegularReciprocity.AbelianExtensionDescent.cusp W B L K

theorem pin (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) : W.Pin :=
  RegularReciprocity.AbelianExtensionDescent.pin W B H L K

theorem cycStep (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (pn : W.Pin) : W.CycStep :=
  RegularReciprocity.AbelianExtensionDescent.cycStep W B H L K pn

theorem abDesc (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (c : W.CycStep) : W.AbDesc :=
  RegularReciprocity.AbelianExtensionDescent.abDesc W B c

end RegularReciprocity.World

end
end
