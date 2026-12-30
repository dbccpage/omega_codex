import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.ConvexTwistAngles
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section
namespace FormsAsCovers.Tests.Mods
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Finset

section
open MvPolynomial
variable (r : ℕ)

def segreDeg : ℤ × ℤ → Submodule ℤ (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) ℤ) := weightedHomogeneousSubmodule ℤ (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1))

instance : GradedRing (segreDeg r) := weightedGradedAlgebra ..

def pair : Fin (r * (r + 2) + 1) ≃ Fin (r + 1) × Fin (r + 1) := Fintype.equivOfCardEq (by simp; ring)

theorem mem_segre (i j) (a b : ℕ) : X (.inl i) ^ a * X (.inr j) ^ b ∈ segreDeg r (a, b) := by
  have := SetLike.mul_mem_graded (A := segreDeg r) (SetLike.pow_mem_graded a (isWeightedHomogeneous_X ℤ _ (Sum.inl i)))
    (SetLike.pow_mem_graded b (isWeightedHomogeneous_X ℤ _ (Sum.inr j)))
  simpa using this

def segre : Axes (segreDeg r) (r * (r + 2)) where
  h := (1, 1)
  x k := X (.inl (pair r k).1) * X (.inr (pair r k).2)
  mem _ := by simpa using mem_segre r _ _ 1 1
  central _ _ := .all ..
  strong g k := by
    obtain ⟨m, a, b, e⟩ : ∃ (m : ℤ) (a b : ℕ), g + m • ((1, 1) : ℤ × ℤ) = ((a : ℤ), (b : ℤ)) :=
      ⟨|g.1| + |g.2|, (g.1 + (|g.1| + |g.2|)).toNat, (g.2 + (|g.1| + |g.2|)).toNat, by ext <;> simp <;> grind⟩
    refine ⟨a + b, Ideal.mem_of_dvd _ ?_ (Ideal.subset_span (Set.mem_iUnion.2 ⟨m, e ▸ mem_segre r (pair r k).1 (pair r k).2 a b⟩))⟩
    rw [mul_pow]; exact mul_dvd_mul (pow_dvd_pow _ (by simp)) (pow_dvd_pow _ (by simp))

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {g g' a : G} {M N X Y : 𝔸.Mod R}

theorem noZero_mul {ι} [Fintype ι] {s t : ι → Form 𝒜} (h : 𝔸.NoZero (.range fun i => (s i).x)) (k : 𝔸.NoZero (.range fun i => (t i).x)) {T : Set B}
    (m : ∀ i j, (s i).x * (t j).x ∈ T) : 𝔸.NoZero T := fun i => by
  obtain ⟨a, h⟩ := h i
  obtain ⟨b, k⟩ := k i
  obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  obtain ⟨d, k⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 k
  refine ⟨a + b, ?_⟩
  rw [pow_add, ← h, ← k, sum_mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [smul_eq_mul, smul_eq_mul, ((s i).central _).mul_mul_mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (m i j))

open MvPolynomial in
theorem exists_segre [Module ℝ G] (A : Ample 𝔸) (h : g ∈ A.nef) (h' : g' ∈ A.nef) : ∃ f : Grand.AxesMap (segre r) 𝔸, ∀ p, f.deg p = p.1 • g + p.2 • g' := by
  obtain ⟨s, d, h⟩ := A.sections h
  obtain ⟨t, d', h'⟩ := A.sections h'
  let δ := (zmultiplesHom G g).coprod (zmultiplesHom G g')
  let φ := eval₂Hom (Int.castRingHom _) fun i => (Sum.elim s t i).cen
  refine ⟨⟨δ, (Subring.center B).subtype.comp φ, fun p x m => ?_, fun _ y => (Subring.mem_center_iff.1 (φ _).2 y).symm,
    noZero_mul h h' fun i j => ⟨(pair r).symm (i, j), by simp [segre, φ]⟩⟩, fun _ => rfl⟩
  induction m using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | monomial e c m =>
    subst m
    induction e using Finsupp.induction with
    | zero => simpa using SetLike.intCast_mem_graded 𝒜 c
    | single_add i n e _ _ ih =>
      rw [monomial_single_add, map_mul, map_add, map_add, Finsupp.weight_single, map_nsmul, map_pow]
      refine SetLike.mul_mem_graded (SetLike.pow_mem_graded n ?_) ih
      obtain i | i := i
      · simpa [δ, φ, d] using (s i).mem
      · simpa [δ, φ, d'] using (t i).mem

def row (M : 𝔸.Mod R) (a : G) : ℝ := (finiteSupportSum (M.obj.hl a)).toReal

theorem row_nonneg : 0 ≤ row M a := ENNReal.toReal_nonneg
@[simp] theorem row_tw : row ((tw g).obj M) a = row M (a + g) := congr((finiteSupportSum $(funext (cohomologyLength_twist₂ 𝔸 R g M.obj a))).toReal)
theorem row_iso (e : M ≅ N) : row M a = row N a := congr((finiteSupportSum $(funext (cohomologyLength_congr₂ ((isFin _).ι.mapIso e) a))).toReal)
theorem row_zero (h : IsZero M) : row M a = 0 := by simp [row, funext (Large.isZero_iff.1 (FinPart.isZero_iff.1 h) a)]

@[simp] theorem row_shift (n : ℤ) : row (M⟦n⟧) a = row M a := by
  rw [row, funext (cohomologyLength_congr₂ (FinPart.shiftIso M n) a), funext (cohomologyLength_shift₂ M.obj n a), finiteSupportSum_shift, row]

theorem row_ext (t : IsExt X M Y) (a) : row M a ≤ row X a + row Y a :=
  ENNReal.toReal_le_add ((finiteSupportSum_mono (cohomologyLength_le_add (FinPart.isExt_iff.1 t) a)).trans esum_add_le) (esum_cohomologyLength_lt_top X.property a).ne (esum_cohomologyLength_lt_top Y.property a).ne

theorem esize_le (E : 𝔸.Large R) : esize E ≤ ∑ n ∈ range (r + 1), finiteSupportSum (E.hl (n • 𝔸.h)) := by
  rw [esize_eq_esum_first]
  exact (finiteSupportSum_mono fun j => by simp [first]).trans (le_sum_of_subadditive finiteSupportSum finiteSupportSum_zero.le (fun _ _ => esum_add_le) _ _)

theorem norm_le_rows (M : 𝔸.Mod R) {c : ℝ} (h : ∀ n ≤ r, row M (n • 𝔸.h) ≤ c) : ‖M‖ ≤ (r + 1) * c := by
  have f (n : ℕ) (_ : n ∈ range (r + 1)) := (esum_cohomologyLength_lt_top M.property (n • 𝔸.h)).ne
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 f) (esize_le M.obj)).trans ?_
  rw [ENNReal.toReal_sum f]
  exact (sum_le_sum fun n m => h n (by grind)).trans (by simp)

theorem row_le_norm {n : ℕ} (h : n ≤ r) : row M (n • 𝔸.h) ≤ ‖M‖ := ENNReal.toReal_mono M.property.ne <| by
  rw [esize_eq_esum_first]
  exact finiteSupportSum_mono fun j => single_le_sum (f := fun n : ℕ => M.obj.hl (n • 𝔸.h) j) (by simp) (by grind)

def segreCostConstant (r : ℕ) : ℕ := ((segre r).controlled (1, 0)).esum_le_mul_esize.choose

theorem row_le_sum [Module ℝ G] (A : Ample 𝔸) (h : g ∈ A.nef) (h' : g' ∈ A.nef) {c : ℝ} (l : ∀ n ≤ r * (r + 2), row M (n • (g + g')) ≤ c) :
    row M g ≤ segreCostConstant r * ((r + 1) ^ 2 * c) := by
  obtain ⟨f, d⟩ := exists_segre A h h'
  obtain ⟨E, e, -⟩ := exists_push f M.obj
  have k : _ ≤ (segreCostConstant r : ENNReal) * _ := ((segre r).controlled (1, 0)).esum_le_mul_esize.choose_spec R E
  grw [esize_le] at k
  have f (n : ℕ) (_ : n ∈ range (r * (r + 2) + 1)) := (esum_cohomologyLength_lt_top M.property (f.deg (n • (segre r).h))).ne
  simp only [e] at k
  replace k := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 f)) k
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum f, d, one_smul, zero_smul, add_zero, ENNReal.toReal_natCast] at k
  refine k.trans (mul_le_mul_of_nonneg_left ((sum_le_sum (g := fun _ => c) fun n m => ?_).trans (le_of_eq ?_)) (by simp))
  · simpa [d, segre, row] using l n (by grind)
  · simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

theorem IsKoszul.row_le {n} {N : ℕ → 𝔸.Mod R} (h : IsKoszul g n N) {d : G} (e : d = g ∨ d = -g) {c : ℝ} (l : ∀ j < n, row (N 0) (a - (j + 1) • d) ≤ c) :
    row (N 0) a ≤ (2 ^ n - 1) * c := by
  induction n generalizing N a c with
  | zero => simp [row_zero (h.1 0 le_rfl)]
  | succ n ih =>
    obtain ⟨b, t⟩ : ∃ b, ∀ a, row (N 0) a ≤ row (N 0) (a - d) + row (N 1) (a + b) ∧ row (N 1) (a + b) ≤ row (N 0) a + row (N 0) (a - d) := by
      obtain rfl | rfl := e
      · exact ⟨0, fun a => by simpa only [row_shift, row_tw, add_zero, sub_eq_add_neg] using And.intro (row_ext (h.2 0) a) (row_ext (h.2 0).rot a)⟩
      · refine ⟨g, fun a => ?_⟩
        have := And.intro (row_ext (h.2 0).inv (a + g)) (row_ext (h.2 0).rot (a + g))
        simp only [row_shift, row_tw, add_neg_cancel_right, sub_neg_eq_add] at this ⊢
        grind
    have := ih (a := a + b) (c := 2 * c) h.tail fun j _ => by
      have := l (j + 1) (by omega)
      rw [succ_nsmul, ← sub_sub] at this
      rw [add_sub_right_comm]; linarith [(t (a - (j + 1) • d)).2, l j (by omega)]
    have k := l 0 n.succ_pos
    rw [zero_add, one_smul] at k
    rw [pow_succ]; linarith [(t a).1]

theorem exists_growth (r : ℕ) : ∃ C : ℕ, ∀ (f : ℕ → ℝ) (c : ℝ), 0 ≤ c → (∀ n ≤ r, f n ≤ c) →
    (∀ n s b, (∀ j ≤ r, f (n + j * s) ≤ b) → f (n + (r + 1) * s) ≤ (2 ^ (r + 1) - 1) * b) → ∀ n : ℕ, f n ≤ (n + 1) ^ C * c := by
  obtain ⟨C, h⟩ := exists_pow_lt_of_lt_one (x := (2 ^ (r + 1) : ℝ)⁻¹) (y := (2 * r + 1) / (2 * r + 2)) (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
  refine ⟨C, fun f c p base step n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih =>
  obtain l | l := le_or_gt n r
  · exact (base n l).trans (le_mul_of_one_le_left p (one_le_pow₀ (by simp)))
  obtain ⟨m, s, lm, ls, rfl⟩ : ∃ m s, m ≤ r ∧ 1 ≤ s ∧ m + (r + 1) * s = n :=
    ⟨_, _, Nat.le_of_lt_succ (n.mod_lt r.succ_pos), Nat.div_pos l r.succ_pos, n.mod_add_div _⟩
  refine (step m s (((2 * r + 1) / (2 * r + 2) * (↑(m + (r + 1) * s) + 1)) ^ C * c) fun j lj => (ih _ (by nlinarith)).trans ?_).trans ?_
  · gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    norm_cast; grw [lj]; nlinarith
  · grw [sub_le_self _ zero_le_one, mul_pow, h]
    apply le_of_eq; field_simp

def growth (r : ℕ) : ℕ := (exists_growth r).choose

theorem row_zsmul [Module ℝ G] (A : Ample 𝔸) (M : 𝔸.Mod R) (n : ℤ) : row M (n • 𝔸.h) ≤ (|(n : ℝ)| + r + 1) ^ growth r * ‖M‖ := by
  have key (a d) (e : d = 𝔸.h ∨ d = -𝔸.h) (h) := (exists_growth r).choose_spec (fun n => row M (a + n • d)) ‖M‖ (by simp) h fun n s b l => by
    obtain ⟨N, rfl, k⟩ := A.koszul (nsmul_mem A.mem s) M
    refine k.row_le (d := s • d) (by rcases e with rfl | rfl <;> simp) fun j lj => ?_
    obtain ⟨i, e⟩ := exists_add_of_le (Nat.le_of_lt_succ lj)
    convert l i (by omega) using 2
    rw [show (r + 1) * s = (j + i + 1) * s by rw [e]]; module
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · have := key 0 _ (.inl rfl) (fun _ l => by simpa using row_le_norm l) m
    simp only [zero_add, natCast_zsmul] at this ⊢
    exact this.trans (by unfold growth; gcongr <;> simp)
  · have := key (r • 𝔸.h) _ (.inr rfl) (fun j l => by simpa [sub_nsmul _ l] using row_le_norm (M := M) (r.sub_le j)) (m + r)
    rw [show (-m : ℤ) • 𝔸.h = r • 𝔸.h + (m + r) • -𝔸.h by module]
    exact this.trans (by simp [growth])

theorem exists_twistCostConstant (r : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    (r + 1) * (segreCostConstant r * ((r + 1) ^ 2 * ((2 * (r + 2) ^ 2) * n) ^ growth r)) ≤ (2 * n) ^ C := by
  refine ⟨(r + 1) * (segreCostConstant r * ((r + 1) ^ 2 * (2 * (r + 2) ^ 2) ^ growth r)) + growth r, fun n l => ?_⟩
  rw [mul_pow _ n, pow_add (2 * n)]
  simp only [← mul_assoc]
  exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (by gcongr; omega)

def twistCostConstant (r : ℕ) : ℕ := (exists_twistCostConstant r).choose

theorem norm_tw_le [Module ℝ G] (A : Ample 𝔸) {n : ℕ} (p : 1 ≤ n) {u v : G} (h : n • 𝔸.h + u ∈ A.nef) (h' : n • 𝔸.h - v ∈ A.nef)
    (e : (tw u).obj M ≅ (tw v).obj M) : ‖(tw u).obj M‖ ≤ (2 * n) ^ twistCostConstant r * ‖M‖ := by
  have per : Function.Periodic (row M) (u - v) := fun a => by
    have := row_iso (a := a - v) e
    rwa [row_tw, row_tw, sub_add_cancel, sub_add_eq_add_sub, add_sub_assoc] at this
  have k : _ ≤ (2 * n) ^ twistCostConstant r := (exists_twistCostConstant r).choose_spec n p
  rify at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k (FinPart.norm_nonneg M))
  simp only [mul_assoc _ _ ‖M‖]
  refine norm_le_rows _ fun i li => ?_
  convert row_le_sum (M := (tw (i • 𝔸.h - n • 𝔸.h)).obj M) A h h' fun j lj => ?_ using 1
  · rw [row_tw, row_tw]; congr 1; abel
  rw [row_tw, ← per.sub_nsmul_eq j, show _ - j • (u - v) = (2 * j * n + i - n : ℤ) • 𝔸.h by module]
  refine (row_zsmul A M _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by simp))
  push_cast
  grw [abs_sub, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  norm_cast; grw [li, lj]; nlinarith

end FormsAsCovers.Tests.Mods
