import Gln.GaussianModel.RankTwo.TameSystems.Defs
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X : ∀ n, Sys (Ω n)} {α β ξ η ξ' η' : 𝓕.Cl} {t δ ε : ℝ}

omit [∀ n, Complete (Ω n)] in
theorem OnSurface.dot_comm (ξ η : 𝓕.Cl) : 𝓕.dot ξ η = 𝓕.dot η ξ := by rw [dot_apply, dot_apply, mul_comm]
export OnSurface (dot_comm)

omit [∀ n, Complete (Ω n)] in
theorem vol_eq_dot (ξ : 𝓕.Cl) : 𝓕.vol ξ = 𝓕.dot ξ ξ / 2 := by simp [vol, dot_apply, sq]

omit [∀ n, Complete (Ω n)] in
theorem dot_ruling (i : Fin 2) (ξ : 𝓕.Cl) : 𝓕.dot (𝓕.ruling i) ξ = 𝓕.degree (i + 1) ξ := by
  rw [degree_apply, dot_comm, dot_apply, show ({i + 1}ᶜ : Finset (Fin 2)) = {i} by revert i; decide, Finset.prod_singleton]

omit [∀ n, Complete (Ω n)] in
theorem dot_rulings (ξ : 𝓕.Cl) : 𝓕.dot 𝓕.rulings ξ = 𝓕.degree 0 ξ + 𝓕.degree 1 ξ := by simp [rulings, dot_ruling, add_comm]

theorem dot_rulings_cls (x : 𝓕.Rational X) : 𝓕.dot 𝓕.rulings (𝓕.cls X) = 𝓕.deg X 0 + 𝓕.deg X 1 := by
  rw [dot_rulings, degree_cls x, degree_cls x]

@[simp] theorem degree_rulings_eq (i) : 𝓕.degree i 𝓕.rulings = 1 := by simp only [rulings, map_sum, degree_ruling, Finset.sum_ite_eq]; simp

@[simp] theorem dot_rulings_self : 𝓕.dot 𝓕.rulings 𝓕.rulings = 2 := by norm_num [dot_rulings]

theorem NumLe.of_le (h : ξ ≤ η) : ξ ≼ η := fun α a => by
  rw [dot_comm, dot_comm α, dot_apply, dot_apply]; exact inter_mul_mono h (.of a)

theorem Nef.dot_mono (a : Nef α) (h : ξ ≤ η) : 𝓕.dot α ξ ≤ 𝓕.dot α η := NumLe.of_le h a

theorem Nef.dot_nonneg (a : Nef α) (b : Nef β) : 0 ≤ 𝓕.dot α β := by simpa using a.dot_mono b.nonneg

theorem Nef.total_nonneg (a : Nef α) : 0 ≤ 𝓕.dot 𝓕.rulings α := 𝓕.nef_rulings.dot_nonneg a

section
omit [∀ n, Complete (Ω n)]

@[refl, simp] theorem NumLe.refl (ξ : 𝓕.Cl) : ξ ≼ ξ := fun _ _ => le_rfl
@[trans] theorem NumLe.trans (h : ξ ≼ η) (k : η ≼ η') : ξ ≼ η' := fun _ a => (h a).trans (k a)
instance : Trans (α := 𝓕.Cl) NumLe NumLe NumLe := ⟨NumLe.trans⟩
theorem NumLe.add (h : ξ ≼ η) (k : ξ' ≼ η') : ξ + ξ' ≼ η + η' := fun _ a => by simpa using add_le_add (h a) (k a)
theorem NumLe.smul (h : ξ ≼ η) (p : 0 ≤ t) : t • ξ ≼ t • η := fun _ a => by simpa using mul_le_mul_of_nonneg_left (h a) p

theorem NumLe.congr (h : ξ ≼ η) (e : η - ξ = η' - ξ') : ξ' ≼ η' := fun α a => by
  have := congrArg (𝓕.dot α) e
  simp only [map_sub] at this
  linarith [h a]

theorem NumLe.of_forall (ρ : 𝓕.Cl) (h : ∀ ε > (0 : ℝ), ξ ≼ η + ε • ρ) : ξ ≼ η := fun α a =>
  Degree.le_of_small (fun ε => 𝓕.dot α η + ε * 𝓕.dot α ρ) fun ε e => by simpa using h ε e a

theorem numLe_add_rulings : ξ ≼ η + t • 𝓕.rulings ↔ ∀ α, Nef α → 𝓕.dot α ξ ≤ 𝓕.dot α η + t * 𝓕.dot 𝓕.rulings α := by
  simp [NumLe, dot_comm 𝓕.rulings]

end

theorem NumLe.weaken (h : ξ ≼ η + δ • 𝓕.rulings) (l : δ ≤ ε) : ξ ≼ η + ε • 𝓕.rulings :=
  h.trans (.of_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right l 𝓕.nef_rulings.nonneg)))

theorem dot_hodge (p : 0 ≤ 𝓕.dot ξ ξ) (η) : 𝓕.dot ξ ξ * 𝓕.dot η η ≤ 𝓕.dot ξ η ^ 2 := by
  simpa [dot_apply] using hodge (c := 1) (Nef.zero (𝓕 := 𝓕)) 0 ∅ (by simp) ξ η (by simpa [dot_apply] using p)

theorem two_mul_dot_self_le (ξ : 𝓕.Cl) : 2 * 𝓕.dot ξ ξ ≤ 𝓕.dot 𝓕.rulings ξ ^ 2 := by simpa using dot_hodge (ξ := 𝓕.rulings) (by simp) ξ

theorem dot_self_le_degrees (ξ : 𝓕.Cl) : 𝓕.dot ξ ξ ≤ 2 * (𝓕.degree 0 ξ * 𝓕.degree 1 ξ) := by
  have := two_mul_dot_self_le (ξ - 𝓕.degree 0 ξ • 𝓕.ruling 0 - 𝓕.degree 1 ξ • 𝓕.ruling 1)
  simp [dot_rulings, dot_comm ξ (𝓕.ruling _), dot_ruling, degree_ruling] at this
  linarith

variable (𝓕) in
@[reducible] def lengthCore : PreInnerProductSpace.Core ℝ 𝓕.Cl where
  inner ξ η := 𝓕.dot 𝓕.rulings ξ * 𝓕.dot 𝓕.rulings η - 𝓕.dot ξ η
  conj_inner_symm ξ η := by simp [dot_comm ξ, mul_comm]
  re_inner_nonneg ξ := by simp only [RCLike.re_to_real]; nlinarith [two_mul_dot_self_le ξ, sq_nonneg (𝓕.dot 𝓕.rulings ξ)]
  add_left _ _ _ := by simp; ring
  smul_left _ _ _ := by simp; ring

instance instSeminormedAddCommGroupClFinOfNatNat : SeminormedAddCommGroup 𝓕.Cl := letI := 𝓕.lengthCore; InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance instInnerProductSpaceRealClFinOfNatNat : InnerProductSpace ℝ 𝓕.Cl := .ofCore 𝓕.lengthCore

theorem inner_eq_dot (ξ η : 𝓕.Cl) : inner ℝ ξ η = 𝓕.dot 𝓕.rulings ξ * 𝓕.dot 𝓕.rulings η - 𝓕.dot ξ η := rfl

theorem length_sq (ξ : 𝓕.Cl) : ‖ξ‖ ^ 2 = 𝓕.dot 𝓕.rulings ξ ^ 2 - 𝓕.dot ξ ξ := by rw [← real_inner_self_eq_norm_sq, inner_eq_dot, sq]

@[simp] theorem length_rulings : ‖𝓕.rulings‖ = √2 := by rw [← Real.sqrt_sq (norm_nonneg _), length_sq]; norm_num

theorem abs_dot_le (ξ η : 𝓕.Cl) : |𝓕.dot ξ η| ≤ ‖ξ‖ * ‖η‖ := by
  have e : ‖𝓕.dot 𝓕.rulings η • 𝓕.rulings - η‖ = ‖η‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    simp [length_sq, dot_comm η 𝓕.rulings]; ring)
  convert abs_real_inner_le_norm ξ (𝓕.dot 𝓕.rulings η • 𝓕.rulings - η) using 2
  exacts [by simp [inner_eq_dot, dot_comm ξ 𝓕.rulings]; ring, e.symm]

theorem Nef.length_le (a : Nef α) : ‖α‖ ≤ 𝓕.dot 𝓕.rulings α :=
  abs_le_of_sq_le_sq' (by linarith [length_sq α, a.dot_nonneg a]) a.total_nonneg |>.2

theorem numLe_add_length (ξ η : 𝓕.Cl) : ξ ≼ η + ‖ξ - η‖ • 𝓕.rulings := numLe_add_rulings.2 fun α a => by
  have := (le_abs_self _).trans (abs_dot_le α (ξ - η))
  rw [map_sub] at this
  nlinarith [a.length_le, norm_nonneg (ξ - η)]

theorem NumLe.of_length (h : ‖ξ - η‖ = 0) : ξ ≼ η := by simpa [h] using numLe_add_length ξ η

theorem Nef.numLe_rulings (a : Nef α) : α ≼ 𝓕.dot 𝓕.rulings α • 𝓕.rulings := by
  simpa using (numLe_add_length α 0).weaken (by simpa using a.length_le)

theorem NumLe.dot_eq (h : ξ ≼ η) (k : η ≼ ξ) (ρ) : 𝓕.dot ρ ξ = 𝓕.dot ρ η := by
  obtain ⟨α, β, a, b, rfl⟩ := ρ.exists_sub
  simp [(h a).antisymm (k a), (h b).antisymm (k b)]

theorem NumLe.antisymm (h : ξ ≼ η) (k : η ≼ ξ) : ‖ξ - η‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
  rw [length_sq, map_sub (𝓕.dot _), map_sub (𝓕.dot _), h.dot_eq k, h.dot_eq k]; simp)

theorem dot_eq_of_length (h : ‖ξ - η‖ = 0) (ρ) : 𝓕.dot ρ ξ = 𝓕.dot ρ η := (NumLe.of_length h).dot_eq (.of_length (by rwa [norm_sub_rev])) ρ

theorem continuous_dot : Continuous fun p : 𝓕.Cl × 𝓕.Cl => 𝓕.dot p.1 p.2 :=
  (𝓕.dot.mkContinuous₂ 1 fun ξ η => by simpa using abs_dot_le ξ η).continuous₂

theorem _root_.Filter.Tendsto.dot_cl {J : Type*} {l : Filter J} {f g : J → 𝓕.Cl} (a : Tendsto f l (𝓝 ξ)) (b : Tendsto g l (𝓝 η)) :
    Tendsto (fun j => 𝓕.dot (f j) (g j)) l (𝓝 (𝓕.dot ξ η)) := ((continuous_dot (𝓕 := 𝓕)).tendsto (ξ, η)).comp (a.prodMk_nhds b) |>.congr fun _ => rfl

theorem Nef.length_sq_le (a : Nef α) (b : Nef β) (h : α ≼ β + ε • 𝓕.rulings) (k : β ≼ α + ε • 𝓕.rulings) :
    ‖α - β‖ ^ 2 ≤ 4 * ε ^ 2 + ε * (𝓕.dot 𝓕.rulings α + 𝓕.dot 𝓕.rulings β) := by
  rw [numLe_add_rulings] at h k
  have p := h _ 𝓕.nef_rulings
  have q := k _ 𝓕.nef_rulings
  simp only [length_sq, map_sub, LinearMap.sub_apply, dot_rulings_self] at p q ⊢
  nlinarith [k α a, h β b]

theorem Nef.length_sq_le_of_vol (a : Nef α) (b : Nef β) (h : α ≼ β) (p : 0 < 𝓕.vol β) (v : (1 - δ) * 𝓕.vol β ≤ 𝓕.vol α) :
    ‖β - α‖ ^ 2 ≤ 4 * δ * 𝓕.dot 𝓕.rulings β ^ 2 := by
  simp only [vol_eq_dot] at p v
  replace p : 0 < 𝓕.dot β β := by linarith
  obtain ⟨x, d, rfl, o⟩ : ∃ (x : ℝ) (d : 𝓕.Cl), α = (1 - x) • β - d ∧ 𝓕.dot β d = 0 :=
    ⟨1 - 𝓕.dot β α / 𝓕.dot β β, (𝓕.dot β α / 𝓕.dot β β) • β - α, by simp, by simp [p.ne']⟩
  have x0 : 0 ≤ x := by have := h b; simp [o] at this; nlinarith
  have x1 : x ≤ 1 := by have := b.dot_nonneg a; simp [o] at this; nlinarith
  have neg (z) (e : 𝓕.dot β z = 0) : 𝓕.dot z z ≤ 0 := by have := dot_hodge p.le z; rw [e] at this; nlinarith
  have c := discrim_le_zero (a := -𝓕.dot d d) (b := -2 * 𝓕.dot β β * 𝓕.dot 𝓕.rulings d)
    (c := 𝓕.dot β β * (𝓕.dot 𝓕.rulings β ^ 2 - 2 * 𝓕.dot β β)) fun s => by
      have := neg (𝓕.dot β β • 𝓕.rulings - 𝓕.dot 𝓕.rulings β • β + s • d) (by simp [o, dot_comm β 𝓕.rulings, mul_comm])
      simp [o, dot_comm β 𝓕.rulings, dot_comm d 𝓕.rulings, dot_comm d β] at this
      linarith
  have c : 𝓕.dot β β * 𝓕.dot 𝓕.rulings d ^ 2 ≤ -𝓕.dot d d * (𝓕.dot 𝓕.rulings β ^ 2 - 2 * 𝓕.dot β β) :=
    le_of_mul_le_mul_left (by rw [discrim] at c; linarith) p
  simp [o, dot_comm d β] at v
  simp [length_sq, o, dot_comm d β]
  have w : x ^ 2 * 𝓕.dot β β - 𝓕.dot d d ≤ δ * 𝓕.dot β β := by nlinarith [mul_nonneg (mul_nonneg x0 (sub_nonneg.2 x1)) p.le]
  refine le_of_mul_le_mul_left ?_ p
  linarith [mul_le_mul_of_nonneg_right w (sq_nonneg (𝓕.dot 𝓕.rulings β)), mul_nonneg p.le (sq_nonneg (x * 𝓕.dot 𝓕.rulings β - 𝓕.dot 𝓕.rulings d)),
    mul_nonneg p.le (neg_nonneg.2 (neg d o)), sq_nonneg (x * 𝓕.dot β β), mul_nonneg p.le (sq_nonneg (x * 𝓕.dot 𝓕.rulings β)),
    mul_nonneg (sq_nonneg (𝓕.dot 𝓕.rulings β)) (neg_nonneg.2 (neg d o))]

end
end Maass.Varieties
