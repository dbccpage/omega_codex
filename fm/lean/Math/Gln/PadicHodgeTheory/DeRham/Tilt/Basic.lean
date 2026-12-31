import Gln.PadicHodgeTheory.DeRham.Tilt.Theta

noncomputable section

namespace DeRhamLocal

open Polynomial WittVector Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem nrm_nonneg (x : Flat p) : 0 ≤ nrm x := norm_nonneg _
theorem nrm_le_one (x : Flat p) : nrm x ≤ 1 := norm_theta_le _
theorem nrm_mul (x y : Flat p) : nrm (x * y) = nrm x * nrm y := by simp [nrm]
theorem nrm_pow (x : Flat p) (n : ℕ) : nrm (x ^ n) = nrm x ^ n := by simp [nrm]

namespace TiltAux

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 (zero_lt_one.trans one_lt_p)
theorem q_lt_one : 𝐪 < (1 : ℝ) := inv_lt_one_of_one_lt₀ one_lt_p
theorem pow_ne (n : ℕ) : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem exists_q_lt {η : ℝ} (pos : 0 < η) : ∃ n : ℕ, 𝐪 ^ p ^ n < η := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (q_lt_one (p := p))
  exact ⟨n, (pow_le_pow_of_le_one q_pos.le q_lt_one.le
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans_lt hn⟩

theorem norm_sub_trans {a b c : ℂ_[p]} {r : ℝ} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact this.trans (max_le h h')

theorem norm_pow_sub_pow {a b : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) : ‖a ^ k - b ^ k‖ ≤ ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine norm_sub_trans (b := a * b ^ k) ?_ ?_
    · rw [pow_succ', ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans ih
    · rw [pow_succ', ← sub_mul, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)

theorem mk_eq_mk {a b : PadicAlgClIntegers₃ p} :
    (Ideal.Quotient.mk _ a : ModP (PadicAlgClIntegers₃ p) p) = Ideal.Quotient.mk _ b ↔ ‖toC p a - toC p b‖ ≤ 𝐪 := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, padicAlgInt_dvd_iff_norm_le, map_natCast, norm_p_C, map_sub]

theorem root_zero₅ (x : Flat p) : rt 0 x = x := by simpa using root_pow₂ 0 x

theorem coeff_eq_mk {x : Flat p} {n : ℕ} {a : PadicAlgClIntegers₃ p} :
    PreTilt.coeff n x = Ideal.Quotient.mk _ a ↔ ‖sharp p (rt n x) - toC p a‖ ≤ 𝐪 := by
  have key : ∀ a : PadicAlgClIntegers₃ p, PreTilt.coeff n x = Ideal.Quotient.mk _ a → ‖sharp p (rt n x) - toC p a‖ ≤ 𝐪 := by
    intro a h
    have := norm_sharp_sub (x := rt n x) (n := 0) (a := a) (by rw [coeff_root₂, zero_add, h])
    simpa using this
  refine ⟨key a, fun h => ?_⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  rw [← hb, mk_eq_mk]
  exact norm_sub_trans (by rw [norm_sub_rev]; exact key b hb.symm) h

theorem coeff_eq_of_near {x y : Flat p} {n : ℕ} (h : ‖sharp p (rt n x) - sharp p (rt n y)‖ ≤ 𝐪) :
    PreTilt.coeff n x = PreTilt.coeff n y := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
  rw [← hb, coeff_eq_mk]
  exact norm_sub_trans h (coeff_eq_mk.1 hb.symm)

theorem flat_ext {x y : Flat p} (h : ∀ n, PreTilt.coeff n x = PreTilt.coeff n y) : x = y := Perfection.ext h

theorem tiltNorm_root_pow (n : ℕ) (x : Flat p) : nrm (rt n x) ^ p ^ n = nrm x := by rw [← nrm_pow, root_pow₂]

theorem nrm_zero : nrm (0 : Flat p) = 0 := by
  rw [nrm, ← theta_teichmuller, teichmuller_zero, map_zero, norm_zero]

theorem nrm_one : nrm (1 : Flat p) = 1 := by simp [nrm]

theorem nrm_eq_of_coeff {x : Flat p} {n : ℕ} {a : PadicAlgClIntegers₃ p} (h : PreTilt.coeff n x = Ideal.Quotient.mk _ a)
    (ha : 𝐪 < ‖toC p a‖) : nrm x = ‖toC p a‖ ^ p ^ n := by
  rw [← tiltNorm_root_pow n x, nrm]
  congr 1
  have h1 := (coeff_eq_mk.1 h).trans_lt ha
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rw [sub_add_cancel] at this
  rw [this, max_eq_right h1.le]

theorem exists_near_system (c : ℕ → ℂ_[p]) (le : ∀ n, ‖c n‖ ≤ 1) (h : ∀ n, c (n + 1) ^ p = c n) :
    ∃ z : Flat p, ∀ n, ‖sharp p (rt n z) - c n‖ ≤ 𝐪 := by
  choose a ha using fun n => exists_norm_sub_toPadicComplex_le (le n) (q_pos (p := p))
  refine ⟨(⟨fun n => Ideal.Quotient.mk _ (a n), fun n => ?_⟩ : Perfection (ModP (PadicAlgClIntegers₃ p) p) p), fun n => ?_⟩
  · rw [← map_pow, mk_eq_mk, map_pow]
    refine norm_sub_trans (b := c n) ?_ (ha n)
    rw [← h n]
    refine (norm_pow_sub_pow (norm_toPadicComplex_le_one _) (le _) p).trans ?_
    rw [norm_sub_rev]; exact ha _
  · exact norm_sub_trans (b := toC p (a n)) (coeff_eq_mk.1 rfl) (by rw [norm_sub_rev]; exact ha _)

theorem sharp_smul (g : PadicAbsoluteGaloisGroup₃ p) (x : Flat p) : sharp p (flatMap g x) = galoisPadicComplex g (sharp p x) := by
  rw [← theta_teichmuller, ← theta_teichmuller, ← theta_map_gal, map_teichmuller]

theorem sharp_pFlat : sharp p (pF p) = p := by
  have := sharp_root_flat (pRoots p) 0
  rwa [root_zero₅, pRoots_zero, map_natCast] at this

end TiltAux

open TiltAux

theorem nrm_le_iff_coeff {x : Flat p} {n : ℕ} : nrm x ≤ 𝐪 ^ p ^ n ↔ PreTilt.coeff n x = 0 := by
  have := coeff_eq_mk (x := x) (n := n) (a := 0)
  rw [map_zero, map_zero, sub_zero] at this
  rw [this, ← tiltNorm_root_pow n x]
  exact pow_le_pow_iff_left₀ (nrm_nonneg _) q_pos.le (pow_ne n)
theorem nrm_eq_zero {x : Flat p} : nrm x = 0 ↔ x = 0 := by
  refine ⟨fun h => flat_ext fun n => ?_, fun h => h ▸ nrm_zero⟩
  rw [map_zero, ← nrm_le_iff_coeff, h]
  exact (pow_pos q_pos _).le
theorem nrm_neg (x : Flat p) : nrm (-x) = nrm x := by
  have : nrm (-x) ^ 2 = nrm x ^ 2 := by rw [← nrm_pow, ← nrm_pow, neg_sq]
  exact (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 this
theorem flat_dvd_iff {x y : Flat p} : x ∣ y ↔ nrm y ≤ nrm x := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [nrm_mul]
    exact mul_le_of_le_one_right (nrm_nonneg _) (nrm_le_one _)
  · intro h
    by_cases hx : nrm x = 0
    · rw [nrm_eq_zero.1 (le_antisymm (h.trans hx.le) (nrm_nonneg y))]
      exact dvd_zero _
    have ne : ∀ n, sharp p (rt n x) ≠ 0 := fun n e => hx (by
      rw [← tiltNorm_root_pow n x, nrm, e, norm_zero, zero_pow (pow_ne n)])
    obtain ⟨z, hz⟩ := exists_near_system (fun n => sharp p (rt n y) / sharp p (rt n x)) (fun n => by
      rw [norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      rw [← tiltNorm_root_pow n x, ← tiltNorm_root_pow n y] at h
      exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) (pow_ne n)).1 h) (fun n => by
      rw [div_pow, ← map_pow (sharp p), ← map_pow (sharp p), root_succ_pow₃, root_succ_pow₃])
    refine ⟨z, flat_ext fun n => (coeff_eq_of_near ?_).symm⟩
    have e : sharp p (rt n (x * z)) - sharp p (rt n y) =
        sharp p (rt n x) * (sharp p (rt n z) - sharp p (rt n y) / sharp p (rt n x)) := by
      rw [map_mul, map_mul, mul_sub, mul_div_cancel₀ _ (ne n)]
    rw [e, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (nrm_le_one _)).trans (hz n)
theorem nrm_add_le (x y : Flat p) : nrm (x + y) ≤ max (nrm x) (nrm y) := by
  rcases le_total (nrm x) (nrm y) with h | h
  · exact le_max_of_le_right (flat_dvd_iff.1 (dvd_add (flat_dvd_iff.2 h) dvd_rfl))
  · exact le_max_of_le_left (flat_dvd_iff.1 (dvd_add dvd_rfl (flat_dvd_iff.2 h)))
theorem flat_isUnit_iff {x : Flat p} : IsUnit x ↔ nrm x = 1 := by
  rw [isUnit_iff_dvd_one, flat_dvd_iff, nrm_one]
  exact ⟨fun h => le_antisymm (nrm_le_one _) h, fun h => h.ge⟩
instance : IsDomain (Flat p) := by
  have : Nontrivial (Flat p) := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have : NoZeroDivisors (Flat p) := ⟨fun {a b} h => by
    rwa [← nrm_eq_zero, nrm_mul, mul_eq_zero, nrm_eq_zero, nrm_eq_zero] at h⟩
  exact NoZeroDivisors.to_isDomain _
theorem tiltNorm_pFlat : nrm (pF p) = 𝐪 := by rw [nrm, sharp_pFlat, norm_p_C]
theorem tiltNorm_root_eps_sub_one (n : ℕ) : nrm (rt n (epsF p) - 1) = 𝐪 ^ ((p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ n)) := by
  have h1 := one_lt_p (p := p)
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hn := norm_primitiveRoot_sub_one (eps_prim (p := p) (n + 1 + 1))
  have hc : PreTilt.coeff 2 (rt n (epsF p) - 1) = Ideal.Quotient.mk _ ((eps p).1 (n + 1 + 1) - 1) := by
    rw [map_sub, map_sub, map_one, map_one, coeff_root₂, epsF, coeff_flat, add_comm 2 n]
  have hp : (1 : ℝ) < (p : ℝ) ^ (n + 1) := one_lt_pow₀ h1 n.succ_ne_zero
  rw [nrm_eq_of_coeff hc, map_sub, map_one, hn, ← Real.rpow_natCast, ← Real.rpow_mul q_pos.le]
  · congr 1
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  · rw [map_sub, map_one, hn]
    refine lt_of_eq_of_lt (Real.rpow_one _).symm (Real.rpow_lt_rpow_of_exponent_gt q_pos q_lt_one ?_)
    rw [div_lt_one (by nlinarith)]
    nlinarith
theorem nrm_smul (g : PadicAbsoluteGaloisGroup₃ p) (x : Flat p) : nrm (g • x) = nrm x := by
  rw [nrm, smul_flat_def, sharp_smul, norm_galoisPadicComplex, nrm]
theorem smul_epsFlat_eq_iff {g : PadicAbsoluteGaloisGroup₃ p} : g • epsF p = epsF p ↔ g ∈ (chi p).ker := by
  have key : ∀ n, sharp p (rt n (g • epsF p)) = toC p (g • (eps p).1 n) := fun n => by
    rw [smul_flat_def, ← map_root₂ (flatMap g), sharp_smul, epsF, sharp_root_flat, galoisPadicComplex_toPadicComplex]
  rw [mem_ker_chi]
  refine ⟨fun h n => toPadicComplex_injective ?_, fun h => ext_sharp fun n => ?_⟩
  · rw [← key, h, epsF, sharp_root_flat]
  · rw [key, h, epsF, sharp_root_flat]
theorem norm_sharp_sub_sharp {x y : Flat p} {n : ℕ} (h : nrm (x - y) ≤ 𝐪 ^ p ^ n) :
    ‖sharp p x - sharp p y‖ ≤ 𝐪 ^ (n + 1) := by
  rw [nrm_le_iff_coeff, map_sub, sub_eq_zero] at h
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
  exact norm_sub_trans (norm_sharp_sub (h.trans hb.symm)) (by rw [norm_sub_rev]; exact norm_sharp_sub hb.symm)
theorem flat_complete {u : ℕ → Flat p} (h : Tendsto (fun n => nrm (u (n + 1) - u n)) atTop (𝓝 0)) :
    ∃ x, Tendsto (fun n => nrm (u n - x)) atTop (𝓝 0) := by
  have key : ∀ n, ∃ N, ∀ m, N ≤ m → PreTilt.coeff n (u m) = PreTilt.coeff n (u N) := fun n => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds (pow_pos (q_pos (p := p)) (p ^ n))))
    refine ⟨N, fun m hm => ?_⟩
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have := nrm_le_iff_coeff.1 (hN m hm)
      rw [map_sub, sub_eq_zero] at this
      exact this.trans ih
  choose N hN using key
  obtain ⟨x, hx⟩ : ∃ x : Flat p, ∀ n, PreTilt.coeff n x = PreTilt.coeff n (u (N n)) :=
    ⟨(⟨fun n => PreTilt.coeff n (u (N n)), fun n => by
      beta_reduce
      rw [← hN n _ (le_max_left _ (N (n + 1))), ← hN (n + 1) _ (le_max_right (N n) _),
        PreTilt.coeff_pow_p]⟩ : Perfection (ModP (PadicAlgClIntegers₃ p) p) p), fun _ => rfl⟩
  refine ⟨x, tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (nrm_nonneg _), fun η pos => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_q_lt (p := p) pos
  refine eventually_atTop.2 ⟨N n, fun m hm => lt_of_le_of_lt (nrm_le_iff_coeff.2 ?_) hn⟩
  rw [map_sub, hx, hN n m hm, sub_self]

namespace TiltAux

theorem coeff_surjective (n : ℕ) (a : PadicAlgClIntegers₃ p) : ∃ x : Flat p, PreTilt.coeff n x = Ideal.Quotient.mk _ a := by
  obtain ⟨e, he⟩ := exists_roots a
  refine ⟨flat e ^ p ^ n, ?_⟩
  have := coeff_root₂ n 0 (flat e ^ p ^ n)
  rw [zero_add, map_pow, root_pow₂, coeff_flat, he] at this
  exact this.symm

theorem nrm_le_of_sub {x y : Flat p} {r : ℝ} (h : nrm (x - y) ≤ r) (h' : nrm y ≤ r) : nrm x ≤ r := by
  have := nrm_add_le (x - y) y
  rw [sub_add_cancel] at this
  exact this.trans (max_le h h')

theorem exists_near_prod {P : (Flat p)[X]} (h : P.Monic) (n : ℕ) :
    ∃ s : Multiset (Flat p), s.card = P.natDegree ∧
      ∀ y, nrm (P.eval y - (s.map (y - ·)).prod) ≤ 𝐪 ^ p ^ n := by
  obtain ⟨Q, hQ, deg, mon⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (f := Ideal.Quotient.mk (Ideal.span {(p : PadicAlgClIntegers₃ p)})) Ideal.Quotient.mk_surjective
      (P.map (PreTilt.coeff n))) (h.map _)
  choose σ hσ using coeff_surjective (p := p) n
  refine ⟨Q.roots.map σ, ?_, fun y => ?_⟩
  · rw [Multiset.card_map, ← (padicAlgInt_splits_of_monic mon).natDegree_eq_card_roots, deg, h.natDegree_map]
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n y)
    rw [nrm_le_iff_coeff, map_sub, sub_eq_zero, ← eval_map_apply, ← hQ, ← hb, eval_map_apply,
      (padicAlgInt_splits_of_monic mon).eval_eq_prod_roots_of_monic mon, map_multiset_prod, map_multiset_prod,
      Multiset.map_map, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp_apply, map_sub, hσ, hb]

theorem exists_better_root {P : (Flat p)[X]} (h : P.Monic) (pos : P.natDegree ≠ 0) (n : ℕ) (y : Flat p) :
    ∃ z, nrm (P.eval z) ≤ 𝐪 ^ p ^ n ∧ nrm (z - y) ^ P.natDegree ≤ max (𝐪 ^ p ^ n) (nrm (P.eval y)) := by
  obtain ⟨s, card, hs⟩ := exists_near_prod h n
  obtain ⟨z, mem, hz⟩ := Multiset.exists_min_image (fun x => nrm (y - x)) (s := s) (by
    rintro rfl; exact pos card.symm)
  refine ⟨z, ?_, ?_⟩
  · have := hs z
    rwa [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, mem, sub_self z⟩), sub_zero] at this
  · have dvd : (s.map (y - ·)).prod ∣ (s.map fun _ => y - z).prod :=
      Multiset.prod_dvd_prod_of_dvd _ _ fun x hx => flat_dvd_iff.2 (hz x hx)
    rw [Multiset.map_const', Multiset.prod_replicate, card, flat_dvd_iff, nrm_pow, ← neg_sub, nrm_neg] at dvd
    refine dvd.trans (nrm_le_of_sub (y := P.eval y) ?_ (le_max_right _ _))
    rw [← neg_sub, nrm_neg]
    exact (hs y).trans (le_max_left _ _)

theorem q_anti {m n : ℕ} (h : m ≤ n) : 𝐪 ^ p ^ n ≤ 𝐪 ^ p ^ m :=
  pow_le_pow_of_le_one q_pos.le q_lt_one.le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)

theorem exists_root {P : (Flat p)[X]} (h : P.Monic) (pos : P.natDegree ≠ 0) : ∃ x, P.IsRoot x := by
  choose F hF hF' using exists_better_root h pos
  let u : ℕ → Flat p := fun n => Nat.rec (F 0 0) (fun n y => F (n + 1) y) n
  have hu : ∀ n, nrm (P.eval (u n)) ≤ 𝐪 ^ p ^ n := fun n => by cases n <;> exact hF _ _
  have hd : ∀ n, nrm (u (n + 1) - u n) ^ P.natDegree ≤ 𝐪 ^ p ^ n := fun n =>
    (hF' (n + 1) (u n)).trans (max_le (q_anti n.le_succ) (hu n))
  obtain ⟨x, hx⟩ := flat_complete (u := u) (tendsto_order.2
    ⟨fun a ha => .of_forall fun n => ha.trans_le (nrm_nonneg _), fun η hη => by
      obtain ⟨N, hN⟩ := exists_q_lt (p := p) (pow_pos hη P.natDegree)
      exact eventually_atTop.2 ⟨N, fun m hm =>
        lt_of_pow_lt_pow_left₀ _ hη.le (((hd m).trans (q_anti hm)).trans_lt hN)⟩⟩)
  refine ⟨x, flat_ext fun n => ?_⟩
  rw [map_zero, ← nrm_le_iff_coeff]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (ge_mem_nhds (pow_pos (q_pos (p := p)) (p ^ n))))
  refine nrm_le_of_sub (y := P.eval (u (max N n))) ?_ ((hu _).trans (q_anti (le_max_right _ _)))
  rw [← neg_sub, nrm_neg]
  exact (flat_dvd_iff.1 (sub_dvd_eval_sub _ _ P)).trans (hN _ (le_max_left _ _))

theorem dvd_of_step {R : Type*} [CommRing R] {π w : R} [IsAdicComplete (Ideal.span {π}) R] {K : R → Prop}
    (step : ∀ a, K a → ∃ b a', K a' ∧ a = w * b + π * a') {a : R} (ha : K a) : w ∣ a := by
  choose! B A hK hA using step
  have mod : ∀ (n : ℕ) (x y : R), x ≡ y [SMOD (Ideal.span {π} ^ n • ⊤ : Submodule R R)] ↔ π ^ n ∣ x - y := by
    intro n x y
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have K' : ∀ n, K (A^[n] a) := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih => rw [Function.iterate_succ_apply']; exact hK _ ih
  let s : ℕ → R := fun n => ∑ i ∈ Finset.range n, π ^ i * B (A^[i] a)
  have hs : ∀ n, a = w * s n + π ^ n * A^[n] a := fun n => by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have e := hA _ (K' n)
      simp only [s, Finset.sum_range_succ, Function.iterate_succ_apply'] at ih ⊢
      linear_combination ih + π ^ n * e
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {π}) inferInstance (f := s) (fun {m n} hmn => by
    rw [mod, dvd_sub_comm]
    simp only [s]
    rw [← Finset.sum_Ico_eq_sub _ hmn]
    exact Finset.dvd_sum fun i hi => (pow_dvd_pow π (Finset.mem_Ico.1 hi).1).mul_right _)
  refine ⟨L, (IsHausdorff.eq_iff_smodEq (I := Ideal.span {π})).2 fun n => (mod _ _ _).2 ?_⟩
  obtain ⟨c, hc⟩ := (mod _ _ _).1 (hL n)
  exact ⟨w * c + A^[n] a, by linear_combination hs n + w * hc⟩

theorem theta_omega : theta p (omega p) = 0 := by
  rw [omega, map_sub, theta_teichmuller, sharp_pFlat, map_natCast, sub_self]

end TiltAux

theorem flat_splits {P : (Flat p)[X]} (h : P.Monic) : P.Splits := by
  induction hd : P.natDegree generalizing P with
  | zero => exact .of_natDegree_eq_zero hd
  | succ d ih =>
    obtain ⟨x, hx⟩ := exists_root h (by omega)
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hx
    have hQ : Q.Monic := (monic_X_sub_C x).of_mul_monic_left h
    rw [(monic_X_sub_C x).natDegree_mul hQ, natDegree_X_sub_C] at hd
    exact (Splits.X_sub_C x).mul (ih hQ (by omega))
theorem exists_natCast_near {x : Flat p} (h : nrm (x ^ p - x) < 1) : ∃ a : ℕ, nrm (x - (a : Flat p)) < 1 := by
  by_contra! hc
  have h1 := (Fact.out : p.Prime).one_lt
  have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hr
  have mon : (X ^ p - X : (ZMod p)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq mon (by
    rw [hr, FiniteField.X_pow_card_sub_X_natDegree_eq _ h1, Finset.card_val, Finset.card_univ, ZMod.card])
  rw [hr, ← Finset.prod_eq_multiset_prod] at e
  have e' := congrArg (eval₂RingHom (ZMod.castHom (dvd_refl p) (Flat p)) x) e
  simp only [map_prod, map_sub, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C] at e'
  refine h.ne (flat_isUnit_iff.1 ?_)
  rw [← e', IsUnit.prod_univ_iff]
  intro a
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast]
  exact flat_isUnit_iff.2 (le_antisymm (nrm_le_one _) (hc k))
theorem theta_eq_zero_iff {a : Ainf p} : theta p a = 0 ↔ omega p ∣ a := by
  refine ⟨dvd_of_step (π := (p : Ainf p)) (K := fun a => theta p a = 0) fun a ha => ?_, ?_⟩
  · obtain ⟨c, hc, -⟩ := exists_eq_teichmuller_add a
    obtain ⟨z, hz⟩ : pF p ∣ a.coeff 0 := by
      rw [hc, map_add, map_mul, map_natCast, theta_teichmuller, add_eq_zero_iff_eq_neg] at ha
      rw [flat_dvd_iff, tiltNorm_pFlat, nrm, ha, norm_neg, norm_mul, norm_p_C]
      exact mul_le_of_le_one_right q_pos.le (norm_theta_le _)
    rw [hz, map_mul] at hc
    have e : a = omega p * teichmuller p z + p * (teichmuller p z + c) := by
      rw [omega]; linear_combination hc
    refine ⟨_, _, ?_, e⟩
    rw [e, map_add, map_mul, theta_omega, zero_mul, zero_add, map_mul, map_natCast] at ha
    exact (mul_eq_zero.1 ha).resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  · rintro ⟨b, rfl⟩
    rw [map_mul, theta_omega, zero_mul]
theorem associated_xi : Associated (∑ i ∈ Finset.range p, teichmuller p (rt 1 (epsF p)) ^ i) (omega p) := by
  obtain ⟨u, hu⟩ : omega p ∣ ∑ i ∈ Finset.range p, teichmuller p (rt 1 (epsF p)) ^ i := by
    rw [← theta_eq_zero_iff, map_sum]
    simp only [map_pow, theta_teichmuller, epsF, sharp_root_flat]
    have := (eps_prim (p := p) 1).map_of_injective toPadicComplex_injective
    rw [pow_one] at this
    exact this.geom_sum_eq_zero (Fact.out : p.Prime).one_lt
  have h0 := congrArg (constantCoeff : Ainf p →+* Flat p) hu
  rw [map_sum, map_mul, omega, map_sub, map_natCast, CharP.cast_eq_zero, sub_zero] at h0
  simp only [map_pow, WittVector.constantCoeff_apply, teichmuller_coeff_zero] at h0
  have h1 := geom_sum_mul (rt 1 (epsF p)) p
  rw [h0, root_succ_pow₃ 0] at h1
  have h2 := congrArg nrm h1
  rw [nrm_mul, nrm_mul, tiltNorm_pFlat, tiltNorm_root_eps_sub_one, tiltNorm_root_eps_sub_one] at h2
  have hp := one_lt_p (p := p)
  have h3 : (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ 0) = 1 + (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ 1) := by
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h3, Real.rpow_add q_pos, Real.rpow_one, mul_left_inj' (Real.rpow_pos_of_pos q_pos _).ne',
    mul_eq_left₀ q_pos.ne', ← flat_isUnit_iff] at h2
  rw [hu]
  exact associated_mul_unit_left _ _ (WittVector.mkUnit h2.unit_spec.symm).isUnit

variable (p) in
structure Isom where
  hom : Flat p →+* Flat p
  nrm_eq : ∀ x, nrm (hom x) = nrm x

def Isom.gal (g : PadicAbsoluteGaloisGroup₃ p) : Isom p := ⟨flatMap g, nrm_smul g⟩

theorem nrm_tiltMap {f : ModP (PadicAlgClIntegers₃ p) p →+* ModP (PadicAlgClIntegers₃ p) p}
    (h : f (Ideal.Quotient.mk _ ((pRoots p).1 1)) = Ideal.Quotient.mk _ ((pRoots p).1 1)) (x : Flat p) :
    nrm (tiltMap f x) = nrm x := by
  have hc : PreTilt.coeff 1 (pF p) = Ideal.Quotient.mk _ ((pRoots p).1 1) := coeff_flat _ _
  have lt : 𝐪 < ‖toC p ((pRoots p).1 1)‖ := by
    refine lt_of_pow_lt_pow_left₀ p (norm_nonneg _) ?_
    rw [← norm_pow, ← map_pow, (pRoots p).2 0, pRoots_zero, map_natCast, norm_p_C]
    exact pow_lt_self_of_lt_one₀ q_pos q_lt_one (Fact.out : p.Prime).one_lt
  have hp : nrm (tiltMap f (pF p)) = nrm (pF p) := by
    rw [nrm_eq_of_coeff hc lt, nrm_eq_of_coeff (n := 1) (by rw [coeff_tiltMap, hc, h]) lt]
  by_cases hx : x = 0
  · rw [hx, map_zero]
  obtain ⟨a, ha⟩ := exists_norm_eq_rpow (c := sharp p x) fun e => hx (nrm_eq_zero.1 (norm_eq_zero.2 e))
  have ha0 : 0 ≤ a := by
    by_contra! neg
    exact (Real.one_lt_rpow_of_pos_of_lt_one_of_neg q_pos q_lt_one (by exact_mod_cast neg)).not_ge
      (ha.symm.trans_le (nrm_le_one x))
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 ha0)
  have e : nrm (x ^ a.den) = nrm (pF p ^ k) := by
    rw [nrm_pow, nrm_pow, tiltNorm_pFlat, nrm, ha, ← Real.rpow_natCast, ← Real.rpow_mul q_pos.le, ← Real.rpow_natCast]
    congr 1
    have := Rat.mul_den_eq_num a
    rw [hk] at this
    exact_mod_cast this
  have e' := le_antisymm (flat_dvd_iff.1 (map_dvd (tiltMap f) (flat_dvd_iff.2 e.le)))
    (flat_dvd_iff.1 (map_dvd (tiltMap f) (flat_dvd_iff.2 e.ge)))
  rw [map_pow, map_pow, nrm_pow, nrm_pow, hp, ← nrm_pow (pF p), ← e, nrm_pow] at e'
  exact (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) a.den_nz).1 e'

def Isom.Fixes (e : Isom p) (S : Finset (PadicAlgClIntegers₃ p)) : Prop :=
  ∃ f : ModP (PadicAlgClIntegers₃ p) p →+* ModP (PadicAlgClIntegers₃ p) p, e.hom = tiltMap f ∧
    ∀ a ∈ S, f (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a

theorem Isom.gal_fixes {g : PadicAbsoluteGaloisGroup₃ p} {S : Finset (PadicAlgClIntegers₃ p)} (h : ∀ a ∈ S, g • a = a) : (Isom.gal g).Fixes S :=
  ⟨modMap p (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (PadicAlgClIntegers₃ p) g), rfl, fun a ha =>
    congrArg (Ideal.Quotient.mk (Ideal.span {(p : PadicAlgClIntegers₃ p)})) (h a ha)⟩
theorem Isom.Fixes.mono {e : Isom p} {S S' : Finset (PadicAlgClIntegers₃ p)} (h : e.Fixes S') (le : S ⊆ S') : e.Fixes S :=
  h.imp fun _ hf => ⟨hf.1, fun a ha => hf.2 a (le ha)⟩
theorem exists_fixes_nrm_le (x : Flat p) {η : ℝ} (pos : 0 < η) :
    ∃ S, ∀ e : Isom p, e.Fixes S → nrm (e.hom x - x) ≤ η := by
  obtain ⟨n, hn⟩ := exists_q_lt (p := p) pos
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  refine ⟨{b}, fun e ⟨f, he, hf⟩ => (nrm_le_iff_coeff.2 ?_).trans hn.le⟩
  rw [map_sub, he, coeff_tiltMap, ← hb, hf b (Finset.mem_singleton_self b), sub_self]

end DeRhamLocal
