import Gln.GaussianModel.RankTwo.Points.Levels.JointBlocks
import Gln.GaussianModel.RankTwo.Points.Levels.StandardColumn

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Lattices Planes Filter Topology MeasureTheory Real Finset
open Weight (IsFinite uniform)

structure IsShort (a : ∀ p : RayPrime, ZMod p.1 → FldInt) : Prop where
  injective (p) : (a p).Injective
  norm_le : ∃ C, ∀ p j, ‖(a p j : Adele)‖ ≤ C * fldRoot p.1 ^ 2

def shortLift (p : RayPrime) (j : ZMod p.1) : FldInt := (RayPrime.exists_short.choose_spec.2 p j).choose

@[simp] theorem residue_shortLift (p : RayPrime) (j) : p.residue (shortLift p j) = j := (RayPrime.exists_short.choose_spec.2 p j).choose_spec.1

theorem isShort_shortLift : IsShort shortLift :=
  ⟨fun p => Function.LeftInverse.injective (residue_shortLift p), _, fun p j => (RayPrime.exists_short.choose_spec.2 p j).choose_spec.2⟩

theorem IsShort.exists_ball {a} (h : IsShort a) : ∃ Z : ℝ → Finset FldInt, (∀ t, 0 ∈ Z t) ∧
    (∀ B, Admissible fun t => (#(Z t) : ENNReal)⁻¹ • ∑ k ∈ Z t, .dirac (B * slide (k : Adele))) ∧ (∃ C ≥ 1, ∀ t ≥ 0, ∀ k ∈ Z t, ‖(k : Adele)‖ ≤ C * exp t) ∧
    ∃ C > (0 : ℝ), ∀ t, ∀ p ∈ primesIn 1 t, univ.map ⟨_, h.injective p⟩ ⊆ Z t ∧ #(Z t) ≤ C * p := by
  obtain ⟨C, c, short⟩ : ∃ C ≥ 1, ∀ p j, ‖(a p j : Adele)‖ ≤ C * fldRoot p.1 ^ 2 :=
    h.norm_le.elim fun C h => ⟨max C 1, le_max_right .., fun p j => by grw [h, ← le_max_left]⟩
  obtain ⟨D, d, card⟩ := Adele.card_ball_le
  let R (t) := C * fldRoot (exp (t + 1)) ^ 2
  have pow t : R t ^ fldDeg = C ^ fldDeg * exp 1 * exp t := by rw [mul_pow, ← pow_mul, fldRoot_pow (exp_pos _), exp_add]; ring
  have one {t} (l : 0 ≤ t + 1) : 1 ≤ R t := one_le_mul_of_one_le_of_one_le c (one_le_pow₀ (one_le_fldRoot (one_le_exp l)))
  let Z (t) := (Adele.finite_ball 0 (R t)).toFinset
  have mem {t k} : k ∈ Z t ↔ ‖(k : Adele)‖ ≤ R t := by simp [Z]
  have sub {t p} (m : p ∈ primesIn 1 t) : univ.map ⟨_, h.injective p⟩ ⊆ Z t := forall_mem_map.2 fun j _ => mem.2 <| (short p j).trans <| by
    grw [fldRoot_le_fldRoot (prime_pos p) (le_exp_of_log_le (mem_primesIn.1 m).2.le)]
  refine ⟨Z, fun t => mem.2 (by rw [map_zero, norm_zero]; positivity), fun B => .column B Z (C := C ^ fldDeg * exp 1) ?_, ⟨C ^ fldDeg * exp 1, by grw [← c.le]; simp,
    fun t z k m => pow t ▸ (mem.1 m).trans (le_self_pow₀ (one (by linarith)) fldDeg_pos.ne')⟩, D * (C ^ fldDeg * exp 1), by positivity, fun t p m => ⟨sub m, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop firstWindow] with t l
    obtain ⟨p, m⟩ := primesIn_nonempty l
    refine ⟨R t, one (by linarith [firstWindow_nonneg]), fun _ => mem.1, ?_⟩
    grw [pow, ← card_le_card (sub m), (mem_primesIn.1 m).1, exp_log (prime_pos p)]; simp
  obtain ⟨lo, hi⟩ := mem_primesIn.1 m
  grw [← Set.ncard_eq_toFinset_card _ (Adele.finite_ball ..), card _ _ (one ((log_prime_pos p).trans hi).le), pow, lo, exp_log (prime_pos p), ← mul_assoc]

namespace Block
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [ValuedLimits] [HasCopies L] {W : AllFields τ L} {Y : Rules W} {Λ : Planes.Levels W}
  {α β κ : Type} [Finite α] [Finite β] [Finite κ] {n : ℕ} {l ε C : ℝ} (D : Block Y Λ α β κ) (m : α → Member) {Θ : Integers.Theta L} [Reciprocal Θ Y]

section
variable (B : α → G) (o : α → G ⊕ Fin n) (c : (Fin n → FldInt) → β → FldInt) (same : ∀ p, Θ.primes.div p = W.primes.div p) (pos : 0 < l)
  (slow : ∀ b, ∃ C, ∀ k : Fin n → FldInt, ∀ R ≥ 0, (∀ r, ‖(k r : Adele)‖ ≤ R) → ‖(c k b : Adele)‖ ≤ R + C)
include same pos slow

theorem eventually_fixed {Z : ℝ → Finset FldInt} (zero : ∀ t, 0 ∈ Z t) (fit : ∀ B, Admissible fun t => (#(Z t) : ENNReal)⁻¹ • ∑ k ∈ Z t, .dirac (B * slide (k : Adele)))
    (hC : 1 ≤ C) (short : ∀ t ≥ 0, ∀ k ∈ Z t, ‖(k : Adele)‖ ≤ C * exp t) (T) (e : 0 < ε) : ∀ᶠ t in atTop, (((uniform (Z t)).map Subtype.val).pow n fun k =>
      primeSum t fun p => D.apart m T l p (fun j => (o j).elim id fun r => B j * slide (k r : Adele)) (c k)) ≤ ε := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨δ, hδ, one, tiny⟩ := ((eventually_lt_nhds one_pos).and
    (((continuous_const_mul (1 + 9 * fldDeg * Nat.card T.κ * (Fintype.card α * n) : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const e)).exists_gt
  let g (j) : G := (o j).elim id 1
  choose E slow using slow
  have large (a b : ℝ) : ∀ᶠ t in atTop, ∀ x ≥ 0, x ≤ a * exp t + b → log x ≤ t ^ 2 := by
    filter_upwards [eventually_linear_le 1 (log (|a| + 1)), tendsto_exp_atTop.eventually_ge_atTop b] with t h k x z l
    obtain rfl | z := z.eq_or_lt; simp [sq_nonneg]
    grw [← h, log_le_iff_le_exp z, l, k, exp_add, exp_log (by positivity), one_mul, ← le_abs_self a]; linarith
  filter_upwards [D.exists_good m T same (.sum univ fun j => (fit (B j)).add (.fixed (g j))) pos 2 hδ, eventually_ge_atTop 0,
    eventually_all.2 fun j => large (size (B j) * ‖toAdele auxMu‖ * C) (size (B j) * 2), eventually_all.2 fun j => large 0 (size (g j)),
    eventually_all.2 fun b => large C (E b)] with t ⟨A, small, good⟩ ht sizes fixed ints
  have : Nonempty (Z t) := ⟨0, zero t⟩
  simp only [Pi.add_apply, Measure.add_apply, Measure.smul_apply, Finset.sum_apply, Measure.coe_finsetSum] at small
  replace small j := (single_le_sum (fun _ _ => zero_le) (mem_univ j)).trans small
  let χ (j) (k : Z t) : ℝ := if B j * slide (k.1 : Adele) ∈ A then 1 else 0
  have rare j : uniform (Z t) (χ j) ≤ δ := by
    rw [Weight.uniform_apply, sum_coe_sort (Z t) fun k => if B j * slide (k : Adele) ∈ A then 1 else 0, div_eq_inv_mul]
    simpa [Set.indicator_apply] using ENNReal.toReal_le_of_le_ofReal hδ.le (le_self_add.trans (small j))
  rw [Weight.map_pow, Weight.map_apply]
  refine (IsFinite.mono _ (g := fun k => δ + 9 * fldDeg * Nat.card T.κ * ∑ x : α × Fin n, χ x.1 (k x.2)) fun k => ?_).trans ?_
  · by_cases! h : ∃ j r, B j * slide ((k r).1 : Adele) ∈ A
    · obtain ⟨j, r, h⟩ := h
      refine le_add_of_nonneg_of_le hδ.le ((IsFinite.mono _ fun _ => T.apart_le ..).trans ?_)
      grw [Weight.const, mass_primeSum, ← single_le_sum (fun _ _ => by positivity) (mem_univ (j, r))]; simp [h, χ]
    refine le_add_of_le_of_nonneg ((primeSum_apply _).trans_le (good _ _ (fun j => ?_) fun b =>
      ints b _ (norm_nonneg _) (slow b _ _ (by positivity) fun r => short t ht _ (k r).2))) (by positivity)
    rcases eq : o j with a | a
    · have eq : g j = a := by simp [g, eq]
      refine ⟨fun (mem : a ∈ A) => one.not_ge ?_, fixed j _ (size_pos _).le (by simp [eq])⟩
      simpa [eq, mem] using le_add_self.trans (small j)
    · refine ⟨h j a, sizes j _ (size_pos _).le ((size_mul_le ..).trans ?_)⟩
      have := size_pos (B j)
      grw [size_slide_le, short t ht _ (k a).2]; linarith
  · simp only [Weight.map_add, Weight.const_mul, Weight.map_sum, Weight.pow_eval]
    grw [sum_le_sum fun x _ => rare (Prod.fst x), ← tiny]; apply le_of_eq; simp; ring

theorem rare_short {a} (h : IsShort a) (T) : Blocks.Rare fun p => (slopes p).pow n fun y =>
    D.apart m T l p (fun j => (o j).elim id fun r => B j * slide (a p (y r) : Adele)) (c fun r => a p (y r)) := by
  obtain ⟨Z, zero, fit, ⟨_, one, short⟩, C, hC, card⟩ := h.exists_ball
  refine (tendsto_zero_iff_le fun _ => sum_nonneg fun p _ => mul_nonneg (weight_pos p).le (le_max_right ..)).2 fun ε e => ?_
  let u (p) (k : Fin n → FldInt) := D.apart m T l p (fun j => (o j).elim id fun r => B j * slide (k r : Adele)) (c k)
  have z (p k) : 0 ≤ u p k := T.apart_nonneg ..
  let v (t : ℝ) := (uniform (Z t)).map Subtype.val
  have := primeSum_mono (f := fun _ p => max ((slopes p).pow n fun y => u p fun r => a p (y r)) 0) (g := fun t p => C ^ n * (v t).pow n (u p)) <| .of_forall fun p t mem => by
    rw [max_eq_left (IsFinite.nonneg _ fun _ => z ..), ← Weight.map_apply _ _ (u p), ← Weight.map_pow _ fun y : ℕ => a p y]
    refine pow_le_mul hC.le (fun f l => ?_) n _ (z p)
    obtain ⟨sub, card⟩ := card t p mem
    have := card_pos.2 ⟨0, zero t⟩; have := sum_nonneg fun k (_ : k ∈ Z t) => l k
    rw [Weight.map_apply, slopes_residue fun j => f (a p j)]
    simp only [v, Weight.map_apply, Weight.uniform_apply, ZMod.card, Fintype.card_coe, sum_coe_sort]
    grw [card, ← sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => l _, sum_map]; exact le_of_eq (by field_simp; rfl)
  filter_upwards [this, D.eventually_fixed m B o c same pos slow zero fit one short T (div_pos e (pow_pos hC n))] with t a b
  rw [Weight.const_mul, IsFinite.comm ((v t).pow n), primeSum_apply] at a
  exact a.trans ((le_div_iff₀' (by positivity)).1 b)

end

variable (B : G) (o : α → G ⊕ Fin n) (c : β → FldInt ⊕ Fin n) (same : ∀ p, Θ.primes.div p = W.primes.div p) (pos : 0 < l)
include same pos

theorem rare_fixed (T) : Blocks.Rare fun p => (slopes p).pow n fun y =>
    D.apart m T l p (fun j => (o j).elim id fun r => B * slide (shortLift p (y r) : Adele)) fun b => (c b).elim id fun r => shortLift p (y r) :=
  D.rare_short m (fun _ => B) o (fun k b => (c b).elim id k) same pos (fun b => by
    rcases c b with a | r; exacts [⟨‖(a : Adele)‖, by simp +contextual⟩, ⟨0, by simp +contextual⟩]) isShort_shortLift T

theorem typical_fixed : ∀ᶠ F in typicalFar W, ∀ᶠ y in (F.slope.pow n).ae,
    letI P (j i) : G := (o j).elim id fun r => B * slide (shortLift (F.p i) (y r i) : Adele)
    letI E (l : F.I → ℝ) (b) := F.limit.lim fun i => explicit Λ (l i) (D.s b) (intEmb ((c b).elim id fun r => shortLift (F.p i) (y r i)))
    SameBlocks (fun j => perm (D.c j) (F.member Y (fun i => .ofPoint (P j i) (F.p i).leg 1) (m j)))
      (fun j => perm (D.c j) (F.member Y (fun i => .ofPoint (P j i * fricke) (F.p i).leg 1) (m j).mirror)) (F.limit.lim fun _ => D.C)
      (E (F.p · * l)) (E fun _ => l) := by
  let P (p : RayPrime) (y : Fin n → ℕ) (j) : G := (o j).elim id fun r => B * slide (shortLift p (y r) : Adele)
  let e (p : RayPrime) (y : Fin n → ℕ) (b) := intEmb ((c b).elim id fun r => shortLift p (y r))
  let X (k : ℕ × ℕ) (p : RayPrime) (y) := (D.copies k.1 k.2).eval (m ·.2) (p * l) (fun j => .ofPoint (P p y j.2) p.leg 1) (e p y ·.2)
  let X' (k : ℕ × ℕ) (p : RayPrime) (y) := (D.copies k.1 k.2).eval (fun j => (m j.2).mirror) l (fun j => .ofPoint (P p y j.2 * fricke) p.leg 1) (e p y ·.2)
  filter_upwards [eventually_countable_forall.2 fun k => typical_alike_of_rare (W := W) (fun p => (slopes p).pow n) (X k) (X' k)
    (fun T p => measurable_from_prod_countable_left fun y => T.measurable_gap W p (X k p y) (X' k p y))
    ((D.copies k.1 k.2).rare_fixed (m ·.2) B (o ·.2) (c ·.2) same pos)] with F h
  have limit := (Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)).pow n
  have := limit.ae_forall (fun k => measurableSet_alike F (fun i => X k (F.p i)) fun i => X' k (F.p i)) fun k => h k _ limit
  rw [Weight.ae_map, eventually_map] at this
  refine this.mono fun y h => sameBlocks fun k => ?_
  have := @h k
  simp only [X, X', lim_eval] at this
  simp only [copies, ValuedLimit.lim_prod, ValuedLimit.lim_right, ValuedLimit.lim_top] at this; exact @this

end Block
end RankTwoForms.Points.Levels
