import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SmallDegreeSubsheaf.SubsheafPieces
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SmallDegreeSubsheaf.SplittingCriterion
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SmallDegreeSubsheaf.PencilTwists
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Lin.Sub Sheaf Fintype
open Maass.HardSubspace₂ (moved)
open scoped UpperHalfPlane

structure Placing (K : Lin) [Ranked K] [Scalars K] (τ : Bool → ℍ) {A : Type} [Fintype A] {b : ℕ} (ω : A → Matrix (Fin b) (Fin b) ℤ) (Λ C : ℕ) where
  (κ E : Type)
  [fintype : Fintype κ]
  [fintype' : Fintype E]
  [nonempty : Nonempty κ]
  [nonempty' : Nonempty E]
  card_le : card κ ≤ b ^ (C * b)
  (g g' : Mat (κ × A) (κ × A))
  inverse : g'.comp g = 1
  comm (S : Set A) : g.comp (signs (Prod.snd ⁻¹' S)) = (signs (Prod.snd ⁻¹' S)).comp g
  V : E × A → Twist τ (Fin b ⊕ Fin b)
  spells (i) : Spells Λ (ω i.2) (V i)
  place : K.Sub A →o Subsheaf K (Fin b ⊕ Fin b) (E × A)
  rk_place (X) : rk (place X) = card E * rk X
  place_signs (X : K.Sub A) (S) : place (X.map (signs S)) = (place X).map (signs (Prod.snd ⁻¹' S))
  algebraic (X) : Algebraic V (place X)
  le_deg (X) {η : ℝ} : 0 < η → -(C * (Λ ^ 2 + b) * √b * card (E × A) * (η + moved X g / η)) ≤ (cls V (place X)).deg 1
  le_width (X S) : card E * (width S X - C * card A * moved X g) ≤ width (Prod.snd ⁻¹' S) (place X)

attribute [instance] Placing.fintype Placing.fintype' Placing.nonempty Placing.nonempty'

theorem Place.covariance_le {n : ℕ} (t : (Fin n → ℤˣ) → ℝ) {r a δ : ℝ} (p : 0 < δ) (h : ∀ ε, |t ε - r| ≤ a) :
    ∑ ε, t ε * ∑ p, ((ε p : ℤ) : ℝ) ≤ a * δ * (2 ^ n * n) + (∑ ε, |t ε - r|) / δ := by
  have moments (n : ℕ) : ∑ ε : Fin n → ℤˣ, ∑ p, ((ε p : ℤ) : ℝ) = 0 ∧ ∑ ε : Fin n → ℤˣ, (∑ p, ((ε p : ℤ) : ℝ)) ^ 2 = 2 ^ n * n := by
    induction n with
    | zero => simp
    | succ n ih => simp [sum_cons, Fin.sum_univ_succ, add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ih]; ring
  have l (ε) (s : ℝ) : t ε * s ≤ r * s + a * δ * s ^ 2 + |t ε - r| / δ := by
    have k : |s| ≤ δ * s ^ 2 + 1 / δ := by rw [← sq_abs s]; field_simp; nlinarith [sq_nonneg (|s| * δ - 1)]
    have : (t ε - r) * s ≤ a * (δ * s ^ 2) + |t ε - r| * (1 / δ) := by
      grw [le_abs_self (_ * s), abs_mul, k, mul_add]; gcongr; exact h ε
    linear_combination this
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, moments] using
    Finset.sum_le_sum (s := .univ) fun ε _ => l ε (∑ p, ((ε p : ℤ) : ℝ))

open Place in
theorem exists_placing (K : Lin) [Ranked K] [Scalars K] [Complete K] (τ : Bool → ℍ) : ∃ C, ∀ {A : Type} [Fintype A] [Nonempty A] {b Λ : ℕ}
    (ω : A → Matrix (Fin b) (Fin b) ℤ), (∀ a i j, ω a i j ^ 2 = 1) → 2 ≤ b → 0 < Λ → Λ ≤ b → Nonempty (Placing K τ ω Λ C) := by
  obtain ⟨C, tests⟩ := exists_test K τ
  refine ⟨C + 24, fun {A} _ _ b Λ ω sq two _ small => ?_⟩
  classical
  let e : Fin (2 * b) ≃ Bool × Fin b := equivOfCardEq (by simp)
  let u p a := vector Λ (ω a) (e p).2
  obtain ⟨κ, _, _, g, g', size, inverse, comm, test⟩ := tests (e · |>.1) u two le_rfl fun p a => by
    have (j : Fin b) : (ω a (e p).2 j).natAbs = 1 := Int.natAbs_eq_iff_sq_eq (b := 1).2 (sq ..)
    simp [u, vector, this, Pi.single_apply, apply_ite]; omega
  clear tests
  let y p (x : Point _) a := (jacobi (τ (e p).1) (∑ i, u p a i * x (e p).1 i)).x
  have h (p) : IsPencil (fun a => square τ (e p).1 (u p a)) (y p) := ⟨fun a k => has_square τ _ _ (jacobi_x_mem _ k), fun _ _ => jacobi_ne_zero ..⟩
  let P ε (X : K.Sub A) := piece y ε (const K _ X)
  have near (X) : ∑ ε, |rk (P ε X) - rk X| ≤ 2 * (6 * 2 ^ (2 * b) * card A * moved X g) ∧
      ∀ S, ∑ ε, (width S X - width S (P ε X)) ≤ 2 * (6 * 2 ^ (2 * b) * card A * moved X g) := by
    have ne : ∀ᶠ x in generic _, ∀ p a, y p x a 0 ≠ 0 := Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun a =>
      generic_ne_zero ((h p).has a 0).1 fun z => by simpa [y, jacobi_zero] using congrFun z 0
    obtain ⟨x, ne, e, c, hc, l⟩ := (ne.and ((piece_const h X).and test)).exists
    have k := pieces_near (y · x) X c hc ne
    simp only [e] at k
    exact ⟨k.1.trans (by grw [← l X]), fun S => (k.2 S).trans (by grw [← l X])⟩
  have flat (X : K.Sub A) := algebraic_const (0 : Twist τ (Fin b ⊕ Fin b)) X
  have alg (ε X) := algebraic_piece h (flat X) ε
  let T (ε : Fin (2 * b) → ℤˣ) := correction τ Λ (ε ∘ e.symm)
  let φ (ε : Fin (2 * b) → ℤˣ) := reflect (turning (ε ∘ e.symm))
  let ψ ε : Emb (Fn K _) _ := pull (φ ε) (differentiable_reflect _) (surjective_reflect _)
  let V (ε : Fin (2 * b) → ℤˣ) a := (0 + ∑ p, (ε p : ℤ) • square τ (e p).1 (u p a) + T ε).comp (φ ε)
  have alg' (X ε) : Algebraic (V ε) (ψ ε (P ε X)) := ((alg ε X).twist (T ε)).pull (φ ε) _ _
  have pos (X : K.Sub A) : 0 ≤ moved X g := div_nonneg (exc_nonneg ..) (by positivity)
  have large : (24 : ℝ) ≤ (C + 24 : ℕ) := by simp
  obtain ⟨place, eq⟩ : ∃ place : K.Sub A →o _, ∀ X, place X = pi fun ε => ψ ε (P ε X) :=
    ⟨⟨fun X => pi fun ε => ψ ε (P ε X),
      fun X Y l v m => mem_pi.2 fun ε => (ψ ε).mono (piece_mono h ε ((const K _).mono l)) (mem_pi.1 m ε)⟩, fun _ => rfl⟩
  refine ⟨{
    κ, E := Fin (2 * b) → ℤˣ, g, g', inverse, comm, place, V := V.uncurry
    card_le := size.trans (by gcongr <;> omega)
    spells i := by simpa [← e.sum_comp, Function.uncurry, V, u] using spells τ Λ (ω i.2) (i.1 ∘ e.symm) (sq _)
    rk_place X := by simpa [eq, P] using sum_rk_piece h X
    place_signs X S := ?_
    algebraic X := by rw [eq]; exact .pi (alg' X)
    le_deg X η p := ?_
    le_width X S := ?_ }⟩
  · simp only [eq, pi_signs, P, Hom.map_map, piece_signs h]
  · have each (ε) : (cls (V ε) (ψ ε (P ε X))).deg 1 = (cls (fun a => 0 + ∑ p, (ε p : ℤ) • square τ (e p).1 (u p a)) (P ε X)).deg 1 -
        2 * (Λ ^ 2 + b) * (rk (P ε X) * ∑ p, ((ε p : ℤ) : ℝ)) := by
      have add (M N : Cls (Fin b ⊕ Fin b)) (r : ℝ) : (M + r • N).deg 1 = M.deg 1 + r * N.deg 1 := by simp [Cls.deg]; ring
      rw [((alg ε X).twist (T ε)).cls_pull, deg_reflect, (alg ε X).cls_twist, add, deg_correction, ← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, P]; ring
    have sum (M : (Fin (2 * b) → ℤˣ) → Cls (Fin b ⊕ Fin b)) : (∑ ε, M ε).deg 1 = ∑ ε, (M ε).deg 1 := by simp [Cls.deg, Finset.sum_add_distrib]
    have l := le_deg_piece h (flat X) (Z := 1) fun _ => Matrix.PosSemidef.one
    rw [cls_const, show (rk X • (0 : Twist τ _).cls).deg 1 = 0 by simp [Cls.deg, Twist.cls, show (0 : Twist τ (Fin b ⊕ Fin b)).M = 0 from rfl]] at l
    have k := covariance_le (fun ε => rk (P ε X)) (r := rk X) (a := card A) (δ := η / √b) (by positivity) fun ε =>
      abs_sub_le_of_nonneg_of_le (rk_nonneg _) (by simpa using rk_le_card (P ε X)) (rk_nonneg _) (by simpa using rk_le_card X)
    have := pos X
    simp only [eq, Algebraic.cls_pi (alg' X), sum, each, Finset.sum_sub_distrib, ← Finset.mul_sum]
    grw [← l, k, (near X).1, ← large]
    have e : card A * (η / √b) * (2 ^ (2 * b) * (2 * b : ℕ)) = 2 * card A * η * 2 ^ (2 * b) * (b / √b) := by push_cast; ring
    have slack : 0 ≤ (Λ ^ 2 + b) * card A * η * 2 ^ (2 * b) * √b := by positivity
    rw [e, Real.div_sqrt, div_div_eq_mul_div, card_prod, card_fun, card_units_int, card_fin]; push_cast; linear_combination 20 * slack
  · have l := (near X).2 S
    have slack : 0 ≤ 2 ^ (2 * b) * card A * moved X g := by have := pos X; positivity
    have same (ε : Fin (2 * b) → ℤˣ) (W : Subsheaf K _ A) : width S (ψ ε W) = width S W := by rw [width, ← Hom.map_map, Emb.excess_hom_eq, width]
    have := pos X
    grw [← large]
    simp [width_pi, eq, same] at l ⊢; linarith
