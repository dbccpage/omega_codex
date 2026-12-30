import Mathlib

noncomputable section
namespace QuaternionForms.Walls.Circles
open scoped Quaternion

class Traced (D : Type*) [Ring D] [Algebra ℝ D] [StarRing D] where
  τ : D →ₗ[ℝ] ℝ
  τ_one : τ 1 = 1
  star_eq (a : D) : star a = (2 * τ a) • 1 - a

export Traced (τ τ_one star_eq)
attribute [simp] τ_one

variable {D : Type*} [Ring D] [Algebra ℝ D] [StarRing D] [Traced D] {a b i j : D}

instance instStarModuleReal_gaussianModel : StarModule ℝ D := ⟨fun r a => by simp only [star_eq a, star_eq (r • a), map_smul, star_trivial, smul_eq_mul]; module⟩

@[simp] theorem τ_star (a : D) : τ (star a) = τ a := by simp [star_eq a]; ring

theorem cayley (a b : D) : a * b + b * a = (2 * τ a) • b + (2 * τ b) • a + (2 * τ (a * b) - 4 * τ a * τ b) • 1 := by
  have := star_mul a b
  simp only [star_eq (D := D), sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at this
  linear_combination (norm := module) -this

theorem τ_comm (a b : D) : τ (a * b) = τ (b * a) := by
  have := congrArg τ (cayley a b)
  simp at this
  linarith

theorem eq_real (h : star a = a) : a = τ a • 1 := by
  rw [star_eq] at h
  linear_combination (norm := module) (-1 / 2 : ℝ) • h

theorem anticomm (p : τ a = 0) (q : τ b = 0) (r : τ (a * b) = 0) : b * a = -(a * b) :=
  eq_neg_of_add_eq_zero_right (by simpa [p, q, r] using cayley a b)

theorem linear_eq_zero {x y : ℝ} (h : ∀ t : ℝ, 0 ≤ t * x + y) : x = 0 := by
  by_contra n
  have := h ((-y - 1) / x)
  rw [div_mul_cancel₀ _ n] at this
  linarith

structure Definite (A : Submodule ℝ D) : Prop where
  one : 1 ∈ A
  nonneg : ∀ a ∈ A, 0 ≤ τ (star a * a)
  separates (x : D) : (∀ a ∈ A, τ (x * a) = 0) → x = 0

structure Frame (i j : D) : Prop where
  τi : τ i = 0
  τj : τ j = 0
  τk : τ (i * j) = 0
  cases : i = 0 ∧ j = 0 ∨ i * i = -1 ∧ j = 0 ∨ i * i = -1 ∧ j * j = -1
  span (x : D) : ∃ a b c d : ℝ, x = a • 1 + b • i + c • j + d • (i * j)

variable {A : Submodule ℝ D}

theorem Definite.unit (h : Definite A) (m : a ∈ A) (z : τ a = 0) (n : a ≠ 0) : ∃ r : ℝ, r • a * r • a = -1 := by
  have s : star a = -a := by simp [star_eq a, z]
  have e := eq_real (a := a * a) (by simp [s])
  have p : τ (a * a) < 0 := by
    refine lt_of_le_of_ne (by simpa [s] using h.nonneg a m) fun k => n (h.separates a fun b mb => ?_)
    refine linear_eq_zero (y := τ (star b * b) / 2) fun t => ?_
    have := h.nonneg _ (A.sub_mem mb (A.smul_mem t m))
    have u : τ (star b * a) = -τ (a * b) := by rw [← τ_star]; simp [s]
    simp [s, mul_sub, add_mul, k, u] at this
    linarith
  refine ⟨√(-τ (a * a))⁻¹, ?_⟩
  rw [smul_mul_smul_comm, Real.mul_self_sqrt (inv_nonneg.2 (by linarith))]
  nth_rw 2 [e]
  simp [smul_smul, inv_neg, p.ne]

theorem Definite.frame (h : Definite A) : ∃ i j : D, Frame i j := by
  by_cases! hi : ∀ a ∈ A, τ a = 0 → a = 0
  · refine ⟨0, 0, by simp, by simp, by simp, by simp, fun x => ⟨τ x, 0, 0, 0, sub_eq_zero.1 (h.separates _ fun a m => ?_)⟩⟩
    rw [sub_eq_zero.1 (hi (a - τ a • 1) (A.sub_mem m (A.smul_mem _ h.one)) (by simp))]
    simp
  obtain ⟨i, mi, τi, ii⟩ : ∃ i ∈ A, τ i = 0 ∧ i * i = -1 := by
    obtain ⟨a, m, z, n⟩ := hi
    obtain ⟨r, e⟩ := h.unit m z n
    exact ⟨r • a, A.smul_mem r m, by simp [z], e⟩
  by_cases! hj : ∀ a ∈ A, τ a = 0 → τ (i * a) = 0 → a = 0
  · refine ⟨i, 0, τi, by simp, by simp, by simp [ii], fun x => ⟨τ x, -τ (x * i), 0, 0, sub_eq_zero.1 (h.separates _ fun a m => ?_)⟩⟩
    rw [sub_eq_zero.1 (hj (a - (τ a • 1 - τ (i * a) • i)) (A.sub_mem m (A.sub_mem (A.smul_mem _ h.one) (A.smul_mem _ mi))) (by simp [τi])
      (by simp [mul_sub, τi, ii]))]
    simp [mul_sub, sub_mul, add_mul, τi, ii]
  obtain ⟨j, τj, τk, jj⟩ : ∃ j, τ j = 0 ∧ τ (i * j) = 0 ∧ j * j = -1 := by
    obtain ⟨a, m, z, w, n⟩ := hj
    obtain ⟨r, e⟩ := h.unit m z n
    exact ⟨r • a, by simp [z], by simp [w], e⟩
  have ji := anticomm τi τj τk
  have ki : i * j * i = j := by rw [mul_assoc, ji, mul_neg, ← mul_assoc, ii]; simp
  have kj : i * j * j = -i := by simp [mul_assoc, jj]
  have kk : i * j * (i * j) = -1 := by rw [← mul_assoc, ki, jj]
  have key (x : D) (p : τ x = 0) (q : τ (x * i) = 0) (r : τ (x * j) = 0) (s : τ (x * (i * j)) = 0) : x = 0 := by
    have e := anticomm p τk s
    rw [mul_assoc, anticomm p τj r, mul_neg, ← mul_assoc, anticomm p τi q, neg_mul, mul_assoc] at e
    have : x * (i * j) = 0 := by linear_combination (norm := module) (1 / 2 : ℝ) • e
    have := congrArg (· * (i * j)) this
    simpa only [mul_assoc x, kk, mul_neg_one, zero_mul, neg_eq_zero] using this
  refine ⟨i, j, τi, τj, τk, by simp [ii, jj], fun x => ⟨τ x, -τ (x * i), -τ (x * j), -τ (x * (i * j)), sub_eq_zero.1 (key _ ?_ ?_ ?_ ?_)⟩⟩ <;>
    simp [sub_mul, add_mul, τi, τj, τk, ii, jj, ji, ki, kj, kk, τ_comm i (i * j), τ_comm j (i * j)]

theorem Frame.embed (F : Frame i j) : ∃ e : D →ₐ[ℝ] ℍ, ∀ x, (e x).re = τ x := by
  obtain ⟨e, e0, e1, e2, e3⟩ : ∃ e : D →ₗ[ℝ] ℍ, (∀ x, (e x).re = τ x) ∧ (∀ x, (e x).imI = -τ (x * i)) ∧ (∀ x, (e x).imJ = -τ (x * j)) ∧
      ∀ x, (e x).imK = -τ (x * (i * j)) :=
    ⟨(QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm.toLinearMap ∘ₗ
      .pi ![τ, -τ ∘ₗ .mulRight ℝ i, -τ ∘ₗ .mulRight ℝ j, -τ ∘ₗ .mulRight ℝ (i * j)], fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨τi, τj, τk, c, s⟩ := F
  have ji := anticomm τi τj τk
  have one : e 1 = 1 := by ext <;> simp [*]
  have key (x) : e (x * i) = e x * e i ∧ e (x * j) = e x * e j := by
    rcases c with ⟨rfl, rfl⟩ | ⟨ii, rfl⟩ | ⟨ii, jj⟩
    · simp
    · constructor <;> ext <;> simp [e0, e1, e2, e3, mul_assoc, ii, τi]
    · have ik : i * (i * j) = -j := by simp [← mul_assoc, ii]
      have jk : j * (i * j) = i := by rw [← mul_assoc, ji]; simp [mul_assoc, jj]
      constructor <;> ext <;> simp [e0, e1, e2, e3, mul_assoc, ii, jj, ji, ik, jk, τi, τj, τk]
  refine ⟨.ofLinearMap e one fun x y => ?_, e0⟩
  obtain ⟨a, b, c, d, rfl⟩ := s y
  simp [mul_add, one, ← mul_assoc, key]

theorem map_star_of_re {e : D →ₐ[ℝ] ℍ} (r : ∀ x, (e x).re = τ x) (x : D) : e (star x) = star (e x) := by
  ext <;> simp [star_eq x, r]
  ring

theorem Definite.embed (h : Definite A) : ∃ e : D →ₐ[ℝ] ℍ, (∀ x, (e x).re = τ x) ∧ Function.Injective e ∧ A = ⊤ := by
  obtain ⟨i, j, F⟩ := h.frame
  obtain ⟨e, r⟩ := F.embed
  have key (q : ℍ) : ∃ a ∈ A, ∀ x ∈ A, (e x * q).re = τ (x * a) := by
    obtain ⟨_, ⟨a, m, rfl⟩, z, o, rfl⟩ := (A.map e.toLinearMap).exists_add_mem_mem_orthogonal q
    refine ⟨a, m, fun x mx => ?_⟩
    have := o (e (star x)) ⟨star x, star_eq x ▸ A.sub_mem (A.smul_mem _ h.one) mx, rfl⟩
    rw [← r, map_mul]
    simp [map_star_of_re r, Quaternion.inner_def] at this ⊢
    linarith
  have top : A = ⊤ := Submodule.eq_top_iff'.2 fun x => by
    obtain ⟨a, m, k⟩ := key (e x)
    rwa [sub_eq_zero.1 (h.separates (x - a) fun b mb => by rw [τ_comm, mul_sub, map_sub, ← k b mb, ← map_mul, r, sub_self])]
  exact ⟨e, r, (injective_iff_map_eq_zero e).2 fun x z => h.separates x fun a _ => by simp [← r, z], top⟩

theorem Frame.conj (F : Frame i j) (e e' : D →ₐ[ℝ] ℍ) (r : ∀ x, (e x).re = τ x) : ∃ θ : ℍ ≃ₐ[ℝ] ℍ, ∀ x, θ (e x) = e' x := by
  obtain ⟨τi, τj, τk, c, s⟩ := F
  have ji := anticomm τi τj τk
  obtain ⟨u, n⟩ : ∃ u, u - e' i * u * e i - e' j * u * e j - e' (i * j) * u * e (i * j) ≠ 0 := by
    obtain ⟨b, b0, b1⟩ : ∃ b : Fin 4 → ℍ, ∑ s, b s * star (b s) ≠ 0 ∧ ∀ x : ℍ, x.re = 0 → ∑ s, b s * (x * star (b s)) = 0 := by
      obtain ⟨b, h⟩ : ∃ b : Fin 4 → ℍ, ∀ s, (b s).re = ![1, 0, 0, 0] s ∧ (b s).imI = ![0, 1, 0, 0] s ∧ (b s).imJ = ![0, 0, 1, 0] s ∧
        (b s).imK = ![0, 0, 0, 1] s := ⟨fun _ => ⟨_, _, _, _⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      refine ⟨b, fun z => ?_, fun x z => by ext <;> simp [Fin.sum_univ_four, h, z]⟩
      have := congrArg (fun x : ℍ => x.re) z
      simp [Fin.sum_univ_four, h] at this
      norm_num at this
    by_contra! z
    have := Finset.sum_eq_zero (s := .univ) fun s _ => mul_eq_zero_of_left (z (b s)) (star (b s))
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
    rw [b1 _ (by rwa [r]), b1 _ (by rwa [r]), b1 _ (by rwa [r])] at this
    exact b0 (by simpa using this)
  generalize hq : u - e' i * u * e i - e' j * u * e j - e' (i * j) * u * e (i * j) = q at n
  have key : q * e i = e' i * q ∧ q * e j = e' j * q := by
    have l (a b x : D) : e' x * (e' a * u * e b) = e' (x * a) * u * e b := by simp [mul_assoc]
    have m (a b x : D) : e' a * u * e b * e x = e' a * u * e (b * x) := by simp [mul_assoc]
    simp only [← hq, sub_mul, mul_sub, l, m]
    rcases c with ⟨rfl, rfl⟩ | ⟨ii, rfl⟩ | ⟨ii, jj⟩
    · simp
    · simp [ii, add_comm]
    · have ik : i * (i * j) = -j := by simp [← mul_assoc, ii]
      have jk : j * (i * j) = i := by rw [← mul_assoc, ji]; simp [mul_assoc, jj]
      simp only [mul_assoc i, ii, jj, ji, ik, jk, mul_neg, neg_neg, mul_one, map_neg, map_one, neg_mul, one_mul]
      constructor <;> abel
  let θ : ℍ ≃ₐ[ℝ] ℍ := MulSemiringAction.toAlgEquiv ℝ ℍ (ConjAct.toConjAct (Units.mk0 q n))
  have t (x y) (h : q * x = y * q) : θ x = y := (mul_inv_eq_iff_eq_mul₀ n).2 h
  refine ⟨θ, fun x => ?_⟩
  obtain ⟨a, b, c, d, rfl⟩ := s x
  simp only [map_add, map_smul, map_mul, map_one, t _ _ key.1, t _ _ key.2]

theorem exists_automorphism (S : Set (ℍ × ℍ)) (mul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) (re : ∀ p ∈ S, p.1.re = p.2.re) :
    ∃ θ : ℍ ≃ₐ[ℝ] ℍ, ∀ p ∈ S, θ p.1 = p.2 := by
  have r (p) (m : p ∈ Algebra.adjoin ℝ S) : p.1.re = p.2.re := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at m
    induction m using Submodule.span_induction with
    | mem p m =>
      have : p = 1 ∨ p ∈ S := by
        induction m using Submonoid.closure_induction with
        | mul x y _ _ a b => rcases a with rfl | a <;> rcases b with rfl | b <;> (try simp only [one_mul, mul_one]) <;> tauto
        | _ => simp [*]
      exact this.elim (by rintro rfl; rfl) (re p)
    | _ => simp [*]
  have s (p) (m : p ∈ Algebra.adjoin ℝ S) : star p = (2 * p.1.re) • 1 - p := by ext <;> simp [r p m] <;> ring
  have : StarModule ℝ ℍ := ⟨fun r q => by simp⟩
  let G : StarSubalgebra ℝ (ℍ × ℍ) := ⟨Algebra.adjoin ℝ S, fun {p} m => s p m ▸ Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (one_mem _) _) m⟩
  let e : G →ₐ[ℝ] ℍ := (AlgHom.fst ℝ ℍ ℍ).comp G.subtype.toAlgHom
  let _ : Traced G := ⟨⟨⟨fun p => p.1.1.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, fun p => Subtype.ext (s p p.2)⟩
  have h : Definite (⊤ : Submodule ℝ G) := by
    refine ⟨trivial, fun p _ => ?_, fun p h => ?_⟩
    · rw [τ_comm]
      exact Quaternion.normSq_nonneg (a := p.1.1)
    · have z := h (star p) trivial
      exact Subtype.ext (Prod.ext (Quaternion.normSq_eq_zero.1 z) (Quaternion.normSq_eq_zero.1 ((r _ (p * star p).2).symm.trans z)))
  obtain ⟨i, j, F⟩ := h.frame
  obtain ⟨θ, h⟩ := F.conj e ((AlgHom.snd ℝ ℍ ℍ).comp G.subtype.toAlgHom) fun _ => rfl
  exact ⟨θ, fun p m => h ⟨p, Algebra.subset_adjoin m⟩⟩

end QuaternionForms.Walls.Circles
