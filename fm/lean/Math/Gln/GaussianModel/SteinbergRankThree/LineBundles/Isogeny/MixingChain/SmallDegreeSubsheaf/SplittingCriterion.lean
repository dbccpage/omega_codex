import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SmallDegreeSubsheaf.AdditionCircuit
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SmallDegreeSubsheaf.PolynomialMatrixGerms
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Place
open GaussianFoundations Lin.Sub Fintype MvPolynomial
open Maass.HardSubspace₂ (moved)
open scoped UpperHalfPlane

theorem Test.size_le {b n s : ℕ} (hb : 2 ≤ b) (hn : n ≤ 2 * b) (hs : s ≤ 13 * b) : 2 * 2 ^ n * (s * b ^ 14 + b ^ 14 + 1) ^ s ≤ b ^ (250 * b) := by
  have p : 1 ≤ b := by omega
  have l : s * b ^ 14 + b ^ 14 + 1 ≤ b ^ 19 := calc
    _ ≤ (s + 2) * b ^ 14 := by linarith [Nat.one_le_pow 14 b p]
    _ ≤ 2 ^ 4 * b * b ^ 14 := by gcongr; omega
    _ ≤ b ^ 4 * b * b ^ 14 := by gcongr
    _ = _ := by ring
  calc _ ≤ b ^ 1 * b ^ n * (b ^ 19) ^ s := by gcongr; simpa
    _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right p (by omega)

theorem Test.exists_depth {b : ℕ} (hb : 2 ≤ b) : ∃ k, 2 * b ≤ 2 ^ k ∧ 2 * b * 9 ^ k ≤ b ^ 14 := by
  refine ⟨Nat.log 2 b + 1 + 1, by have := Nat.lt_pow_succ_log_self one_lt_two b; grind, ?_⟩
  have := Nat.pow_log_le_self 2 (x := b) (by omega)
  calc _ ≤ 2 * b * (2 ^ 4) ^ (Nat.log 2 b + 1 + 1) := by gcongr; simp
    _ = 2 * b * (2 ^ Nat.log 2 b * 2 * 2) ^ 4 := by rw [pow_right_comm]; rfl
    _ ≤ b * b * (b * b * b) ^ 4 := by gcongr
    _ = _ := by ring

theorem exists_test (K : Lin) [Ranked K] [Scalars K] (τ : Bool → ℍ) : ∃ C : ℕ, ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {b n : ℕ}
    (f : Fin n → Bool) (u : Fin n → A → Fin b ⊕ Fin b → ℤ), 2 ≤ b → n ≤ 2 * b → (∀ p a, ∑ i, (u p a i).natAbs ≤ 2 * b) →
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (g g' : Mat (κ × A) (κ × A)), card κ ≤ b ^ (C * b) ∧ g'.comp g = 1 ∧
      (∀ S : Set A, g.comp (signs (Prod.snd ⁻¹' S)) = (signs (Prod.snd ⁻¹' S)).comp g) ∧
      ∀ᶠ x in generic (Bool → Fin b ⊕ Fin b → ℂ), ∃ c : A → ℂ, (∀ a, c a ≠ 0) ∧ ∀ X : K.Sub A,
        lag (fun a => c a • splitting fun p => (jacobi (τ (f p)) (∑ i, u p a i * x (f p) i)).x) X X ≤ 6 * 2 ^ n * card A * moved X g := by
  refine ⟨250, fun {A} _ _ _ b n f u hb hn hu => ?_⟩
  obtain ⟨k, deep, small⟩ := Test.exists_depth hb
  choose P low e using fun p a => Test.exists_circuit τ (f p) k (u p a) ((hu p a).trans deep)
  have deg a r c : (splitting (fun p => (P p a).x) r c).totalDegree ≤ b ^ 14 := by
    grw [← small, ← hn, splitting, Matrix.of_apply, totalDegree_finsetProd]
    refine (Finset.sum_le_card_nsmul _ _ (9 ^ k) fun p _ => ?_).trans (by simp)
    generalize r p = i, c p = j
    fin_cases i <;> fin_cases j <;> simp [(low p a).1, (low p a).2.1]
  obtain ⟨κ, _, _, g, g', size, inv, comm, l⟩ := Test.exists_germs K _ _ deg
  refine ⟨κ, ‹_›, ‹_›, g, g', ?_, inv, comm, ?_⟩
  · rw [size, card_pi_const, Fintype.card_fin]; exact Test.size_le hb hn (by simp; omega)
  filter_upwards [Filter.eventually_all.2 fun p => Filter.eventually_all.2 (e p)] with x e
  choose c c0 e using e
  refine ⟨fun a => ∏ p, c p a, fun a => Finset.prod_ne_zero_iff.2 fun p _ => c0 p a, fun U => ?_⟩
  convert l (Test.coords τ x) U using 2
  · ext a r s
    simp only [splitting, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply, _root_.map_prod, smul_eq_mul, ← Finset.prod_mul_distrib]
    congr! 1 with p
    have := e p a
    simp only [Pt.ext_iff, Pt.map, Pt.scale] at this
    generalize r p = i, s p = j
    fin_cases i <;> fin_cases j <;> simp [this]
  · simp
