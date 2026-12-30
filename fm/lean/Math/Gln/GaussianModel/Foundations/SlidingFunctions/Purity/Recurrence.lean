import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.SatoTateLaw
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Induced

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Topology Module Real Finset
open Integers (primesIn mem_primesIn eventually_primesIn)
open scoped Classical
variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {f : GalQ → ℂ} {w : ℤ}

theorem finrank_pow_le [FiniteDimensional ℂ (translates ⊤ f)] (m : ℕ) : finrank ℂ (translates ⊤ (f ^ m)) ≤ (m + 1) ^ finrank ℂ (translates ⊤ f) := by
  let b := finBasis ℂ (translates ⊤ f)
  let x (e : Fin (finrank ℂ (translates ⊤ f)) → Fin (m + 1)) : GalQ → ℂ := ∏ i, (b i).1 ^ (e i).1
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  refine (Submodule.finrank_mono (t := .span ℂ (Set.range x)) (translates_le.2 fun g i => ?_)).trans ((finrank_range_le_card x).trans (by simp))
  have e := congrArg Subtype.val (b.sum_repr ⟨_, translate_mem f i⟩)
  push_cast at e
  change (fun σ => f (σ * g)) ^ m ∈ _
  rw [← e, sum_pow_eq_sum_piAntidiag]
  refine sum_mem fun k h => ?_
  have le (i) : k i < m + 1 := Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (mem_piAntidiag.1 h).1.le)
  have : x (fun i => ⟨k i, le i⟩) ∈ Submodule.span ℂ (Set.range x) := Submodule.subset_span (Set.mem_range_self _)
  simp only [_root_.smul_pow, prod_smul, ← nsmul_eq_mul]
  exact nsmul_mem (Submodule.smul_mem _ _ this) _

variable [Calculus] [IntegerFacts] [Relations] [Cancellation ℓ] (s : IsSystem ι ⊤ f) (h : OfWeight f w)

section
include s h

theorem mean_pow (n : ℕ) : PrimeMean (fun p => (tr f p / radius p w) ^ n) (mult ⊤ (f ^ n) (cycloPow ι (n * w / 2))) := by
  have t : IsSystem ι ⊤ (f ^ n) := by simpa using s.pow_mul Operations.one le_rfl n
  have := (mean_char (ι := ι) t.isChar (fun _ m => ⟨_, t, m⟩) (h.pow n)).map Complex.reCLM
  rw [← t.isChar.mult_twist (cycloPow ι (-(n * w / 2))), show ⇑(cycloPow ι (-(n * w / 2))) * ⇑(cycloPow ι (n * w / 2)) = unit ⊤ from
    funext fun σ => by simp [zpow_ne_zero _ (cyclo_ne_zero (ι := ι) (σ := σ))]]
  obtain ⟨S, rfl⟩ := s.exists_rational
  refine this.congr ((eventually_good S).mono fun p g => ?_)
  rw [← one_mul (_ ^ n), induce_mul t.isChar.mem_classes, ← unit_top, induce_unit]
  simp [char_frob g (isFrobenius_frobOf p.2).mod, radius_nat_mul, div_pow, ← Complex.ofReal_pow]

theorem moment_ge (m : ℕ) : dim f ^ (2 * m) ≤ mult ⊤ (f ^ (2 * m)) (cycloPow ι ((2 * m : ℕ) * w / 2)) * (m + 1) ^ finrank ℂ (translates ⊤ f) := by
  have t : IsSystem ι ⊤ (f ^ m) := by simpa using s.pow_mul Operations.one le_rfl m
  have := (Characters.finrank_translates s.isChar le_rfl (by simp)).1
  grw [← finrank_pow_le, (Characters.finrank_translates t.isChar le_rfl (by simp)).2]
  rw [show (2 * m : ℕ) * w / 2 = m * w by simp [mul_assoc], pow_mul', pow_mul', sq (f ^ m), mult_cycloPow t.isChar t.isChar,
    Multiset.map_congr (g := mult ⊤ (f ^ m)) rfl fun u i => ?_, sum_multiset_map_count]
  swap; · rw [← mul_cyclo_zpow, (pureMotives ι).mult_dual t i ((h.pow m).of_mem t.isChar i)]
  have e : dim f ^ m = ∑ u ∈ parts ⊤ (f ^ m), mult ⊤ (f ^ m) u * dim u := Nat.cast_injective (R := ℂ) <| by
    push_cast
    rw [s.isChar.cast_dim, ← Pi.pow_apply, ← congrFun t.isChar.sum_parts 1, Finset.sum_apply]
    exact sum_congr rfl fun u i => by simp [(isIrr_of_mem (mem_parts.1 i)).isChar.cast_dim]
  rw [e]
  simpa [sq, parts, mult] using sum_mul_sq_le_sq_mul_sq (parts ⊤ (f ^ m)) (mult ⊤ (f ^ m)) dim

theorem often_large {a len : ℝ} (pos : 0 ≤ a) (lt : a < dim f) (l : 0 < len) :
    ∃ c > 0, ∀ᶠ P in atTop, c ≤ ∑ p ∈ primesIn len P with a < tr f p.1 / radius p.1 w, log p / p := by
  have r := pos.trans_lt lt
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one (finrank ℂ (translates ⊤ f)) (r := a / dim f) (by positivity) ((div_lt_one r).2 lt))
  obtain ⟨m, k⟩ := eventually_atTop.1 ((lim.eventually_lt_const one_half_pos).and (eventually_ge_atTop 1))
  have one := (k m le_rfl).2
  have k := (k (2 * m + 1) (by omega)).1
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at k
  have big := Nat.cast_le (α := ℝ) |>.2 <| (moment_ge s h (m + 1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _ ≤ 2 * m + 1 by omega) _))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at big
  have bound : ∀ᶠ p : Nat.Primes in cofinite, |tr f p / radius p w| ≤ dim f := by
    obtain ⟨S, rfl⟩ := s.exists_rational
    refine (eventually_good S).mono fun p g => ?_
    rw [abs_div, abs_of_pos (radius_pos p.2 w), div_le_iff₀ (radius_pos p.2 w)]
    exact (Complex.abs_re_le_norm _).trans (s.isChar.norm_le trivial fun z e => (norm_eigen h g (isFrobenius_frobOf p.2).mod z e).le)
  obtain ⟨c, cp, share⟩ := ((mean_pow s h (2 * (m + 1))).add ((mean_pow s h (2 * m + 1)).const_mul (dim f))).share
    (B := dim f ^ (2 * (m + 1)) + dim f * dim f ^ (2 * m + 1)) (t := a ^ (2 * m + 1) * (2 * dim f))
    (bound.mono fun p b => by grw [le_abs_self (_ ^ (2 * (m + 1))), le_abs_self ((_ / _) ^ (2 * m + 1)), abs_pow, abs_pow, b])
    (lt_add_of_lt_of_nonneg (lt_of_mul_lt_mul_right (lt_of_lt_of_le (by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ _ (2 * m + 1)]; nlinarith) big) (by positivity)) (by positivity)) l
  refine ⟨c, cp, ?_⟩
  filter_upwards [share, eventually_primesIn bound len] with P k b
  refine k.trans (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun p i => ?_) fun p _ _ => (Integers.weight_pos p).le)
  have b := abs_le.1 (b p i)
  generalize tr f p / radius p w = t at b
  contrapose!
  intro le
  calc _ = t ^ (2 * m + 1) * (t + dim f) := by ring
    _ ≤ _ := mul_le_mul ((odd_two_mul_add_one m).pow_le_pow.2 le) (by linarith) (by linarith) (by positivity)

theorem often_near (r : 0 < dim f) (N : Subgroup GalQ) [N.Normal] (o : IsOpen (N : Set GalQ)) {ε len : ℝ} (e : 0 < ε) (l : 0 < len) :
    ∃ c > 0, ∀ᶠ P in atTop, c ≤ ∑ p ∈ primesIn len P with
      frobOf p.1 ∈ N ∧ {z | z ∈ eigen f (frobOf p.1)} ⊆ {z : ℂ | dist (z / radius p.1 w) 1 < ε}, log p / p := by
  have := finiteIndex_of_isOpen o
  have n : (0 : ℝ) < N.index := mod_cast Nat.pos_of_ne_zero this.index_ne_zero
  have t := (s.restrict le_top o).induce le_top
  have eq : induce N ⊤ (unit N * f) = N.index • unit N * f := by rw [induce_mul s.isChar.mem_classes, induce_unit, N.relIndex_top_right]
  have d : dim (induce N ⊤ (unit N * f)) = N.index * dim f := Nat.cast_injective (R := ℂ) (by rw [t.isChar.cast_dim, eq]; simp [s.isChar.cast_dim])
  obtain ⟨c, cp, k⟩ := often_large t h.restrict.induce (a := N.index * max 0 (dim f - ε ^ 2 / 2)) (by positivity)
    (by rw [d]; push_cast; gcongr; exact max_lt (mod_cast r) (sub_lt_self _ (by positivity))) l
  refine ⟨c, cp, ?_⟩
  filter_upwards [k, eventually_primesIn (s.isChar.ofWeight_iff.1 h) len] with P k g
  refine k.trans (sum_le_sum_of_subset_of_nonneg (fun p i => ?_) fun p _ _ => (Integers.weight_pos p).le)
  rw [mem_filter] at i ⊢
  obtain ⟨i, lt⟩ := i
  rw [eq] at lt
  have m : frobOf p ∈ N := by_contra fun m => lt.not_ge (by simp [tr, m]; positivity)
  refine ⟨i, m, fun z (hz : z ∈ eigen f _) => show _ < ε from ?_⟩
  have norm (z) (hz : z ∈ eigen f (frobOf p)) : ‖z / radius p w‖ = 1 := by
    have := radius_pos p.2 w
    simp [g p i _ 1 (isFrobenius_frobOf p.2).mod trivial z (by simpa), abs_of_pos this, this.ne']
  have le := Multiset.single_le_sum (s := (eigen f (frobOf p)).map fun z : ℂ => 1 - (z / radius p w).re)
    (Multiset.forall_mem_map_iff.2 fun z hz => sub_nonneg.2 (norm z hz ▸ Complex.re_le_norm _)) _ (Multiset.mem_map_of_mem _ hz)
  have re : ((eigen f (frobOf p)).map Complex.re).sum = tr f p := (map_multiset_sum Complex.reCLM _).symm.trans (congrArg _ (s.isChar.sum_eigen trivial))
  simp only [Multiset.sum_map_sub, Complex.div_ofReal_re, Multiset.sum_map_div, re, Multiset.map_const', Multiset.sum_replicate,
    s.isChar.card_eigen trivial, nsmul_one] at le
  rw [show tr (N.index • unit N * f) p = N.index * tr f p by simp [tr, m], mul_div_assoc, mul_lt_mul_iff_right₀ n, max_lt_iff] at lt
  refine lt_of_pow_lt_pow_left₀ 2 e.le ?_
  rw [dist_eq_norm, Complex.norm_sub_one_sq_eq_of_norm_eq_one (norm z hz), Complex.div_ofReal_re]
  linarith [lt.2]

end

theorem recurs {S : System ⊥ ℓ} {M : Coefs ℓ} (of : M.IsModuleOfSystem S) (t : M.t = 0) (h : OfWeight (S.char ι) w) : ∃ Q, M.RecurrenceHypothesis S.r (w / 2) Q := by
  obtain ⟨Q, pure, roots⟩ := exists_pure of h
  have s := isSystem_top S ι
  rw [IntermediateField.fixingSubgroup_bot] at pure roots
  rw [← one_mul (S.char ι), induce_mul s.isChar.mem_classes, ← unit_top, induce_unit, Subgroup.relIndex_self, one_smul, unit_top, one_mul] at roots
  refine ⟨Q, by simpa using pure, Links.r_pos of, IntegerFacts.integral of t, fun {p σ} j g f => ?_, fun E _ ε e len l => ?_⟩
  · have g := (Links.coefs_good of).1 g
    obtain ⟨a, e, -⟩ := IntegerFacts.f_pow g f.mod j
    exact ⟨a, Subtype.ext ((of _).trans e), by rw [← roots p σ g f.mod, ← s.isChar.apply_pow trivial]; simp [System.char, e]⟩
  let N := E.fixingSubgroup.normalCore
  have := finiteIndex_of_isOpen E.fixingSubgroup_isOpen
  have o : IsOpen (N : Set GalQ) := N.isOpen_of_isClosed_of_finiteIndex (Subgroup.normalCore_isClosed _ E.fixingSubgroup_isClosed)
  obtain ⟨c, cp, k⟩ := often_near s h (by simpa using Links.r_pos of) N o e (half_pos l)
  refine ⟨c, cp, ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right _ (len / 2) tendsto_id).eventually
    (k.and (eventually_primesIn ((eventually_good S).and (eventually_primes_iff.2 (inertia_le_of_isOpen o))) (len / 2)))] with ξ ⟨k, g⟩
  refine le_of_le_of_eq ?_ (finsum_mem_eq_finite_toFinset_sum _ (s := {p | _})
    ((Set.finite_Iic ⌊exp (ξ + len)⌋₊).subset fun p m => by exact Nat.le_floor (le_exp_of_log_le m.2.1.2.le))).symm
  refine k.trans (sum_le_sum_of_injOn (↑) Nat.Primes.coe_nat_injective.injOn (image_subset_iff.2 fun p m => ?_) (fun _ _ => le_rfl) fun _ _ _ => by positivity)
  obtain ⟨i, n, near⟩ := mem_filter.1 m
  have f := (isFrobenius_frobOf p.2).mod
  refine (Set.Finite.mem_toFinset _).2 ⟨(Links.coefs_good of).2 (g p i).1, by have := mem_primesIn.1 i; grind, fun σ f' => ?_, 
    roots p _ (g p i).1 f ▸ fun _ m => near m⟩
  obtain ⟨γ, x⟩ := f.exists_conj p.2 f'.mod
  exact Subgroup.normalCore_le _ (by simpa only [mul_inv_cancel_left] using N.mul_mem (Subgroup.Normal.conj_mem inferInstance _ n γ) ((g p i).2 x))

end GaussianFoundations.SlidingFunctions.Rankin
