import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.WindowLaws

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

open Finset

variable {α β : Type} {f : Ω → ℤ} {T : ℤ} {p r r' n N : ℕ} {Z : Ω → α} {Z' : Ω → β}

theorem exists_deciding_carry (h : ∀ x, ∃ s : Finset β, #s ≤ r ∧ ∀ x', Z x' = Z x → Z' x' ∈ s) :
    ∃ c : Ω → Fin r, ∀ x x', c x = c x' → Z x = Z x' → Z' x = Z' x' := by
  classical
  have (a : α) : ∃ s : List β, s.length ≤ r ∧ ∀ x, Z x = a → Z' x ∈ s := by
    by_cases! ex : ∃ x, Z x = a
    · obtain ⟨x, rfl⟩ := ex
      obtain ⟨s, hs⟩ := h x
      exact ⟨s.toList, by simpa using hs⟩
    · exact ⟨[], by simpa using ex⟩
  choose s le mem using this
  refine ⟨fun x => ⟨(s (Z x)).idxOf (Z' x), (List.idxOf_lt_length_of_mem (mem _ x rfl)).trans_le (le _)⟩, fun x x' same eq => ?_⟩
  exact (List.idxOf_inj (mem _ x eq)).1 (by simpa only [eq, Fin.mk.injEq] using same)

structure CutsProgressions (f : Ω → ℤ) (T : ℤ) (p r : ℕ) (Z : Ω → α) : Prop where
  uniform : IsUniform Z
  inside : ∃ s : Finset ℤ, #s ≤ r ∧ ∀ x x', Z x = Z x' → ∃ e ∈ s, ∃ i, |i| ≤ T ∧ f x = f x' + e + p * i
  covers : ∀ z : ℤ, ∃ s : Finset α, #s ≤ r ∧ ∀ x i, |i| ≤ T → f x = z + p * i → Z x ∈ s

namespace CutsProgressions
variable (h : CutsProgressions f T p r Z)
include h

theorem exists_finset_card_le_fibre (h' : CutsProgressions f T p r' Z') (x) : ∃ s : Finset β, #s ≤ r * r' ∧ ∀ x', Z x' = Z x → Z' x' ∈ s := by
  classical
  obtain ⟨s, le, inside⟩ := h.inside
  choose t le' covers using h'.covers
  refine ⟨s.biUnion fun e => t (f x + e), (card_biUnion_le_card_mul _ _ r' fun _ _ => le' _).trans (by gcongr), fun x' eq => ?_⟩
  obtain ⟨e, mem, i, hi, eq⟩ := inside x' x eq
  exact mem_biUnion.2 ⟨e, mem, covers _ x' i hi eq⟩

theorem dist_sq_le (h' : CutsProgressions f T p r' Z') (Q : Points) : dist (Q.noise Z) (Q.noise Z') ^ 2 ≤ 8 * log (r * r') := by
  obtain ⟨c, hc⟩ := exists_deciding_carry (h.exists_finset_card_le_fibre h')
  obtain ⟨c', hc'⟩ := exists_deciding_carry (h'.exists_finset_card_le_fibre h)
  have bound := logRange_le_log_ncard (Z := fun x => (c x, c' x)) Set.finite_univ fun _ => trivial
  rw [Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin,
    show ((r * r' * (r' * r) : ℕ) : ℝ) = (r * r') ^ 2 by push_cast; ring, Real.log_pow, Nat.cast_ofNat] at bound
  rw [Q.noise_dist_infoSubWhole]
  linarith [Q.dist_info_sq_le h.uniform h'.uniform (fun x => (c x, c' x)) fun x y eq =>
    ⟨hc x y (congrArg Prod.fst eq), hc' x y (congrArg Prod.snd eq)⟩]

theorem residues : ∃ s : Finset (ZMod p), #s ≤ r ∧ ∀ x x', Z x = Z x' → (f x - f x' : ZMod p) ∈ s := by
  obtain ⟨s, le, inside⟩ := h.inside
  refine ⟨s.image Int.cast, card_image_le.trans le, fun x x' eq => ?_⟩
  obtain ⟨e, mem, i, -, eq⟩ := inside x x' eq
  exact mem_image.2 ⟨e, mem, by simp [eq]⟩

end CutsProgressions

theorem value_mem_range (x : Ball n) : 0 ≤ value n x ∧ value n x < 2 ^ n := ⟨Int.natCast_nonneg _, by unfold value; exact_mod_cast x.val_lt⟩

theorem intCast_value_eq (x : Ball n) : (value n x : Ball n) = x := by simp [value]

theorem digits_eq_add (x : Ball n × Ball N) : spaced n N (2 ^ n) x = value n x.1 + 2 ^ n * value N x.2 := by simp [spaced]

theorem abs_digits_sub_le {x x' : Ball n × Ball N} (eq : x.2 = x'.2) : |spaced n N (2 ^ n) x - spaced n N (2 ^ n) x'| ≤ 2 ^ n := by
  rw [digits_eq_add, digits_eq_add, eq]
  grind [value_mem_range x.1, value_mem_range x'.1]

theorem cutsProgressions_snd (pos : 0 < p) : CutsProgressions (spaced n N (2 ^ n)) (2 ^ n) p (5 * p) Prod.snd := by
  have T0 : (0 : ℤ) < 2 ^ n := by positivity
  refine ⟨isUniform_snd, ⟨Ico 0 p, by simp; omega, fun x x' eq => ?_⟩,
    fun z => ⟨(Icc (z / 2 ^ n - p - 1) (z / 2 ^ n + p + 1)).image Int.cast, card_image_le.trans (by rw [Int.card_Icc]; omega),
      fun x i hi eq => mem_image.2 ⟨_, ?_, intCast_value_eq x.2⟩⟩⟩
  · exact ⟨(spaced n N (2 ^ n) x - spaced n N (2 ^ n) x') % p,
      mem_Ico.2 ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩, _,
      (Int.abs_ediv_le_abs _ p).trans (abs_digits_sub_le eq), by rw [add_assoc, Int.emod_add_mul_ediv]; ring⟩
  rw [digits_eq_add] at eq
  rw [abs_le] at hi
  obtain ⟨h1, h2⟩ := value_mem_range x.1
  refine mem_Icc.2 ⟨le_of_mul_le_mul_left ?_ T0, le_of_mul_le_mul_left ?_ T0⟩
  · linarith [Int.ediv_mul_le z T0.ne', mul_le_mul_of_nonneg_left hi.1 (Int.natCast_nonneg p)]
  · linarith [Int.lt_ediv_add_one_mul_self z T0, mul_le_mul_of_nonneg_left hi.2 (Int.natCast_nonneg p)]

theorem cutsProgressions_of_modEq (odd : Odd p) (le : p ≤ 2 ^ r) (σ : Ω ≃ Ball n × Ball N)
    (h : ∀ x, 2 ^ (n + r) ∣ f x - p * spaced n N (2 ^ n) (σ x) ∧ |f x - spaced n N (2 ^ n) (σ x)| ≤ 2 ^ (n + r)) :
    CutsProgressions f (2 ^ n) p 100 fun x => (σ x).2 := by
  have short : (2 : ℤ) ^ n ≤ 2 ^ (n + r) := pow_le_pow_right₀ one_le_two (Nat.le_add_right ..)
  have step {i : ℤ} (hi : |i| ≤ 2 ^ n) : |p * i| ≤ 2 ^ (n + r) := by grw [abs_mul, hi, Nat.abs_cast, le]; simp [pow_add, mul_comm]
  have cancel {j : ℕ} {t k : ℤ} (le : |2 ^ j * t| ≤ 2 ^ j * k) : t ∈ Icc (-k) k := by simpa [abs_mul, abs_le] using le
  refine ⟨isUniform_snd.comp_equiv σ, ⟨(Icc (-4) 4).image (2 ^ (n + r) * ·), card_image_le.trans (by simp), fun x x' eq => ?_⟩, fun z => ?_⟩
  · obtain ⟨t, ht⟩ := (h x).1.sub (h x').1
    have hi := abs_digits_sub_le eq
    refine ⟨_, mem_image_of_mem _ (cancel (j := n + r) (t := t) ?_), _, hi, by linarith⟩
    have := step hi
    simp only [abs_le] at h hi this ⊢
    constructor <;> linarith [(h x).2.1, (h x).2.2, (h x').2.1, (h x').2.2]
  by_cases! ex : ∀ x i, |i| ≤ 2 ^ n → f x ≠ z + p * i
  · exact ⟨∅, by simpa using ex⟩
  obtain ⟨x', i', hi', eq'⟩ := ex
  refine ⟨(Icc (-6 : ℤ) 6 ×ˢ Icc (-3 : ℤ) 3).image fun w => ((value N (σ x').2 + 2 ^ r * w.1 + w.2 : ℤ) : Ball N),
    card_image_le.trans (by simp), fun x i hi eq => ?_⟩
  obtain ⟨t, ht⟩ : 2 ^ (n + r) ∣ spaced n N (2 ^ n) (σ x) - spaced n N (2 ^ n) (σ x') - (i - i') :=
    (Nat.isCoprime_iff_coprime.2 odd.coprime_two_left).pow_left.dvd_of_dvd_mul_left
      (((h x').1.sub (h x).1).trans (dvd_of_eq (by linarith)))
  have h1 := step hi
  have h2 := step hi'
  simp only [abs_le] at h hi hi' h1 h2
  refine mem_image.2 ⟨(t, value N (σ x).2 - (value N (σ x').2 + 2 ^ r * t)),
    mk_mem_product (cancel (j := n + r) (abs_le.2 ?_)) (cancel (j := n) (abs_le.2 ?_)), by rw [add_sub_cancel, intCast_value_eq]⟩
  · constructor <;> linarith [(h x).2.1, (h x).2.2, (h x').2.1, (h x').2.2]
  · rw [digits_eq_add, digits_eq_add, pow_add] at ht
    constructor <;> linarith [value_mem_range (σ x).1, value_mem_range (σ x').1]

open Classical in
def oddUnit (n p : ℕ) : (Ball n)ˣ := if h : Odd p then ZMod.unitOfCoprime p (h.coprime_two_right.pow_right n) else 1

theorem coe_oddUnit (odd : Odd p) (n : ℕ) : (oddUnit n p : Ball n) = p := by simp [oddUnit, odd]

theorem exists_action (n : ℕ) (le : r ≤ N) : ∃ act : (Ball (n + r))ˣ →* Equiv.Perm (Ball n × Ball N), ∀ p, Odd p → p ≤ 2 ^ r →
    CutsProgressions (spaced n N (2 ^ n)) (2 ^ n) p 100 fun x => ((act (oddUnit _ p)).symm x).2 := by
  obtain ⟨e, he⟩ : ∃ e : Ball (n + r) × Ball (N - r) ≃ Ball n × Ball N, ∀ x, spaced n N (2 ^ n) (e x) = spaced _ _ (2 ^ (n + r)) x := by
    obtain ⟨e, he⟩ := exists_digits (show n + r + (N - r) = n + N by omega)
    obtain ⟨e', he'⟩ := exists_digits (Eq.refl (n + N))
    exact ⟨e.trans e'.symm, fun x => by simp [← he, ← he']⟩
  refine ⟨.mk' (fun u => e.permCongr (u.mulLeft.prodCongr (.refl _))) fun u v => Equiv.ext fun x => by simp [Prod.map, mul_assoc],
    fun p odd le => cutsProgressions_of_modEq odd le _ fun x => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [MonoidHom.mk'_apply, Equiv.permCongr_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply, he]
  refine ⟨?_, abs_digits_sub_le rfl⟩
  refine (Int.natCast_pow 2 _).symm.dvd.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 ?_)
  simp only [spaced, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, intCast_value_eq]
  simp [← coe_oddUnit odd]

end FontaineMazurTheory.Local.Infinity.Legs
