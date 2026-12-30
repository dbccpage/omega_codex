import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower
import Gln.GaussianModel.AllRanks.Variety.AmbientSpace

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent Filter Topology


variable {S K R : Type} [Ring S] [OpField K] [OpField R] {v : S →+* K} {r : S →+* R} {C : ℝ}

theorem rank_hom (φ : K →+* R) (x) : ‖φ x‖ = ‖x‖ := Grand.Variety.norm_hom φ x

def HasRatios (v : S →+* K) : Prop := ∀ x, ∀ ε > 0, ∃ p p' q, 1 - ε ≤ ‖v q‖ ∧ ‖x * v q - v p‖ ≤ ε ∧ ‖v q * x - v p'‖ ≤ ε

namespace HasRatios
variable (h : HasRatios v)
include h

theorem norm_le (pos : 0 < C) (le : ∀ a, 1 - ‖r a‖ ≤ C * (1 - ‖v a‖)) (x) {z : R} {b} (k : ∀ p q, ‖z * r q‖ ≤ 2 * C * ‖x * v q - v p‖ + b) : ‖z‖ ≤ b :=
  le_of_forall_pos_le_add fun δ d => by
    obtain ⟨ε, e, l⟩ := exists_pos_mul_lt d (3 * C)
    obtain ⟨p, -, q, a, b, -⟩ := h x ε e
    nlinarith [k p q, le q, rank_sylvester z (r q)]

theorem hom_ext {φ ψ : K →+* R} (e : ∀ a, φ (v a) = ψ (v a)) (x) : φ x = ψ x :=
  eq_of_norm_sub_le_zero <| h.norm_le (r := φ.comp v) one_pos (by simp [rank_hom]) x fun p q => by
    have := norm_sub_le (φ (x * v q - v p)) (ψ (x * v q - v p))
    simp only [rank_hom] at this
    simpa [e, sub_mul, two_mul] using this

theorem exists_hom (pos : 0 < C) (le : ∀ a, ‖r a‖ ≤ C * ‖v a‖ ∧ 1 - ‖r a‖ ≤ C * (1 - ‖v a‖)) : ∃ φ : K →+* R, ∀ a, φ (v a) = r a := by
  have zero := @h.norm_le _ _ _ _ _ _ _ _ _ pos fun a => (le a).2
  let Good δ x y := ∀ p q, ‖y * r q - r p‖ ≤ C * ‖x * v q - v p‖ + δ
  have near {δ δ' x x' y y'} (a : Good δ x y) (b : Good δ' x' y') : ‖y - y'‖ ≤ C * ‖x - x'‖ + δ + δ' := zero x' fun p q => by
    have u := norm_sub_le (y * r q - r p) (y' * r q - r p); have w := norm_sub_le_norm_sub_add_norm_sub (x * v q) (x' * v q) (v p)
    rw [sub_sub_sub_cancel_right, ← sub_mul] at u; grw [← sub_mul, rank_mul_le_left] at w
    nlinarith [a p q, b p q]
  have some x (n : ℕ) : ∃ y, Good (1 / (n + 1)) x y := by
    obtain ⟨ε, e, l⟩ := exists_pos_mul_lt (n.one_div_pos_of_nat (α := ℝ)) (2 * C)
    obtain ⟨-, a, b, big, -, small⟩ := h x ε e
    obtain ⟨u, reg⟩ := OpField.regular (r b)
    refine ⟨u * r a, fun p q => ?_⟩
    have s := rank_sylvester (r b) (u * r b - 1)
    rw [mul_sub, ← mul_assoc, reg, mul_one, sub_self, norm_zero] at s
    rw [show u * r a * r q - r p = u * r (a * q - b * p) + (u * r b - 1) * r p by simp only [map_sub, map_mul]; noncomm_ring]
    grw [norm_add_le, rank_mul_le_right, rank_mul_le_left, (le _).1,
      show v (a * q - b * p) = v b * (x * v q - v p) - (v b * x - v a) * v q by simp only [map_sub, map_mul]; noncomm_ring, norm_sub_le, rank_mul_le_right, rank_mul_le_left]
    nlinarith [(le b).2]
  have all x : ∃ y, Good 0 x y := by
    choose y k using some x
    have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := OpField.complete (R := R)
    obtain ⟨z, l⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := y) _ (fun n m l => by
      rw [dist_eq_norm]; grw [near (k n) (k m), ← l]; simp) (add_zero (0 : ℝ) ▸ t.add t)
    exact ⟨z, fun p q => le_of_tendsto_of_tendsto' ((l.mul_const _).sub_const _).norm (t.const_add _) (k · p q)⟩
  choose φ good using all
  have lip x x' : ‖φ x - φ x'‖ ≤ C * ‖x - x'‖ := by simpa using near (good x) (good x')
  have lin x a b : φ (x * v a + v b) = φ x * r a + r b := eq_of_norm_sub_le_zero <| (near (δ' := 0) (x' := x * v a + v b) (good _) fun p q => by
    convert good x (p - b * q) (a * q) using 2 <;> simp only [map_sub, map_mul] <;> noncomm_ring).trans (by simp)
  have mul x a : φ (x * v a) = φ x * r a := by simpa using lin x a 0
  have base a : φ (v a) = r a := by simpa using lin 0 0 a
  have key {z : R} x (k : ∀ p q, ∃ a b c d, a - b = c * (x * v q - v p) ∧ z * r q = φ a - φ b - d * (φ x * r q - r p)) : ‖z‖ ≤ 0 := zero x fun p q => by
    obtain ⟨a, b, c, d, e, f⟩ := k p q
    grw [f, norm_sub_le, lip, e, rank_mul_le_right, rank_mul_le_right d, good x p q]; linarith
  exact ⟨.mk' ⟨⟨φ, by simpa using base 1⟩, fun x y => eq_of_norm_sub_le_zero <| key y fun p q =>
    ⟨x * y * v q, x * v p, x, φ x, by noncomm_ring, by simp only [mul]; noncomm_ring⟩⟩ fun x y => eq_of_norm_sub_le_zero <| key y fun p q =>
    ⟨(x + y) * v q, x * v q + v p, 1, 1, by noncomm_ring, by simp only [mul, lin, MonoidHom.coe_mk, OneHom.coe_mk]; noncomm_ring⟩, base⟩

end HasRatios

theorem exists_ultraMap {I J : Type} [Countable I] [Countable J] {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {π} (h : 𝒰.map π = 𝒮) (f : I → K →ₒ R) :
    ∃ φ : UltraPower K 𝒮 →ₒ UltraPower R 𝒰, ∀ a, φ (UltraPower.mk 𝒮 a) = UltraPower.mk 𝒰 fun i => f i (a (π i)) := by
  let ψ : (J → K) →+* UltraPower R 𝒰 := (UltraPower.mk 𝒰).comp (RingHom.pi fun i => (f i).toRingHom.comp (Pi.evalRingHom (fun _ => K) (π i)))
  have e a : ψ a = UltraPower.mk 𝒰 fun i => f i (a (π i)) := rfl
  simp only [← e]
  refine OpHom.exists_extension (i := UltraPower.mk 𝒮) (UltraPower.denseRange_mk 𝒮) (fun _ _ => (UltraPower.smul_mk ..).symm) ψ (by simp [e]) fun a => ?_
  rw [e]
  exact tendsto_nhds_unique (UltraPower.tendsto_rank 𝒰 _) (by subst h; simpa [Function.comp_def] using tendsto_map'_iff.1 (UltraPower.tendsto_rank (𝒰.map π) a))

end FormsAsCovers.Summit.Prime
