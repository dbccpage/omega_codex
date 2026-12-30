import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorAlongGraph
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open Half Casimir Finset Submodule
open scoped NNReal Pointwise

variable [Datum] {J : Type} [Fintype J] [DecidableEq J] {𝕜 : Coef} {y : Hs} {n : ℕ}

variable (𝕜) in
def polys (n : ℕ) : Submodule 𝕜.int (Hs → Cl) := span _ (.range fun (e : TernaryMonomialExponent n) z => ∏ a, z.vec a ^ e.1 a)

instance : SetLike.GradedMonoid (polys 𝕜) where
  one_mem := subset_span ⟨⟨0, by simp⟩, by simp [Pi.one_def]⟩
  mul_mem m n f g a b := by
    refine span_mono ?_ ((span_mul_span ..).le (mul_mem_mul a b))
    rintro _ ⟨_, ⟨d, rfl⟩, _, ⟨e, rfl⟩, rfl⟩
    exact ⟨⟨d.1 + e.1, by simp [sum_add_distrib, d.2, e.2]⟩, by ext; simp [pow_add, prod_mul_distrib]⟩

theorem monomialAt_mem (m : y ∈ region Hs 0) (k : 𝕜.Has y) (d : Jet Hs n) : monomialAt y d.1 ∈ polys 𝕜 n := by
  have v (a) : (·.vec a) ∈ polys 𝕜 1 := subset_span ⟨⟨Pi.single a 1, by simp⟩, by simp [Pi.single_apply]⟩
  have c (a : Fin 2) := SetLike.pow_mem_graded (d.1 a) (sub_mem (v a.castSucc) (smul_mem _ (⟨_, k a, by simpa using m.1 a⟩ : 𝕜.int) (v 2)))
  convert SetLike.mul_mem_graded (SetLike.mul_mem_graded (c 0) (c 1)) (SetLike.pow_mem_graded (n - d.1.degree) (v 2))
  · have := d.2; simp [Finsupp.degree_eq_sum] at this ⊢; omega
  · ext; simp [monomialAt, Subring.smul_def, Hs.coord_eq]

theorem card_exponent_le_card_jet (n : ℕ) : Fintype.card (TernaryMonomialExponent n) ≤ Fintype.card (Jet Hs (n + 1)) := by
  have s (e : TernaryMonomialExponent n) := (Fin.sum_univ_three _).symm.trans e.2
  refine Fintype.card_le_of_injective (fun e => ⟨Finsupp.equivFunOnFinite.symm ![e.1 0, e.1 1], ?_⟩) fun d e h => Subtype.ext (funext fun a => ?_)
  · have := s e; simp [Finsupp.degree_eq_sum]; omega
  · have := s d; have := s e
    have : d.1 0 = e.1 0 ∧ d.1 1 = e.1 1 := ⟨congr(($h).1 0), congr(($h).1 1)⟩
    fin_cases a <;> simp <;> omega

def growth (d q : ℕ) (z : Hs) (y : J → Hs) : ℝ≥0 := height z ^ q * ∏ j, (spread z (y j) ^ 3 / canon (y j)) ^ d

variable (𝕜 y) in
structure Rows (d q : ℕ) (h : ℝ) (Q : (J → Jet Hs n) → (J → Hs) → Cl) : Prop where
  mem (e z) : Q e ∈ Sec 𝕜 .univ (growth d q z)
  bad : ∃ B : Finset (J → Hs → Cl), #B ≤ h * Fintype.card (Jet Hs (n + 1)) ^ Fintype.card J ∧ (∀ b ∈ B, ∀ j, IsFn ⊥ (b j)) ∧
    ∀ e, (outer fun j => monomialAt y (e j).1) - Q e ∈ span 𝕜.int (outer '' (B : Set (J → Hs → Cl)))

theorem exists_rows {d q : ℕ} {h t : ℝ} {A : Echelon (Mono fun _ : J => n)} (p : 0 ≤ h) (c : #A.bad ≤ h * Fintype.card (Mono fun _ : J => n))
    (s : SlowRows A t) (l : t ≤ 3 * q) (e : n = 3 * d) (m : y ∈ region Hs 0) (k : 𝕜.Has y) : ∃ Q, Rows (J := J) (n := n) 𝕜 y d q h Q := by
  classical
  let B := A.bad.image fun e j (z : Hs) => ∏ a, z.vec a ^ (e j).1 a
  let M := (⨅ z, Sec 𝕜 .univ (growth (J := J) d q z)) ⊔ span 𝕜.int (outer '' (B : Set (J → Hs → Cl)))
  have one (i : Mono fun _ : J => n) : mono i ∈ M := by
    have r : (∑ e, A.row i e • mono e) ∈ M := mem_sup_left <| (mem_iInf _).2 fun z => ⟨by
      simp only [sum_fn, Pi.smul_apply, mono, Algebra.smul_def]
      exact .sum fun e _ => (isFn_algebraMap _).mul (.prod fun j _ => .prod fun a _ => ((Hs.isFn_vec a).comp (isFn_apply j)).pow _), fun y _ => by
      refine le_of_pow_le_pow_left₀ three_ne_zero zero_le (le_of_mul_le_mul_right ?_ (prod_pos (s := univ) fun j _ => pow_pos (canon_pos (y j)) n))
      simp only [Finset.sum_apply, Pi.smul_apply]
      grw [s i z y, NNReal.rpow_le_rpow_of_exponent_le (one_le_height z) l, growth, mul_pow, mul_assoc, ← prod_pow, ← prod_mul_distrib]
      refine le_of_eq (congrArg₂ _ (by norm_cast; ring) (prod_congr rfl fun j _ => ?_))
      rw [← pow_mul' _ 3, ← e, ← mul_pow, div_mul_cancel₀ _ (canon_pos _).ne', pow_mul]⟩
    have b : ∑ e ∈ A.bad, A.row i e • mono e ∈ M := mem_sup_right <| sum_mem fun e m => by
      rw [← algebraMap_smul Cl]
      exact smul_mem _ (⟨_, 𝕜.algebraMap_mem (A.row i e), by simpa using A.integral i e⟩ : 𝕜.int) (subset_span ⟨_, mem_image_of_mem _ m, rfl⟩)
    by_cases m : i ∈ A.bad
    · exact mem_sup_right (subset_span ⟨_, mem_image_of_mem _ m, rfl⟩)
    rw [← sum_add_sum_compl A.bad, add_mem_cancel_left b, sum_congr rfl fun e m => by rw [A.row_good i e (mem_compl.1 m)]] at r
    simpa [m] using r
  have all (e : J → Jet Hs n) : (outer fun j => monomialAt y (e j).1) ∈ M := by
    choose c k using fun j => (mem_span_range_iff_exists_fun _).1 (monomialAt_mem m k (e j))
    convert sum_mem (t := univ) fun i _ => M.smul_mem (∏ j, c j (i j)) (one i)
    ext; simp [outer, ← k, prod_univ_sum, Subring.smul_def, prod_mul_distrib, mono]
  choose Q a R b e using fun e => mem_sup.1 (all e)
  refine ⟨Q, fun e => (mem_iInf _).1 (a e), B, ?_, forall_mem_image.2 fun e _ j => .prod fun a _ => (Hs.isFn_vec a).pow _, fun i => by simpa [← e] using b i⟩
  grw [card_image_le, c, ← card_exponent_le_card_jet]; simp

end SteinbergRankThree.Lam.Wronskian
