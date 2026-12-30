import Gln.GaussianModel.LanglandsGroup.SplitPrimes.LatticeMixing
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.MeanWidthBound
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Width

namespace LanglandsGroupTheory.Split
open GaussianFoundations Maass Finset Hard Equiv
open GaussianFoundations.Probe (Separate)
open scoped BigOperators

variable {L : Lin} [World L] {R n : ℕ}

abbrev Letter (R n : ℕ) := (Fin R × Fin n) × Bool

variable (Q : Partition L (Perm (Fin R))) (y : Fin R → Fin n → Bool) (U : L.Sub Unit)

noncomputable def halves : Letter R n → L.Sub Unit := against Q fun π k => y (π k.1) k.2

noncomputable def spaces (k : Option (Letter R n)) : L.Sub Unit := k.elim U (halves Q y)

noncomputable def correctedLatticeDegree (J : Option (Letter R n) → L.Div) (X : L.Sub Unit) : ℝ :=
  latDeg (spaces Q y U) J X + (R + √(R / n)) * rk X - √(R / n) * rk U

variable {Q y U} {J J' : Option (Letter R n) → L.Div} {X : L.Sub Unit}

theorem spaces_mem {P : Class L} (q : Q.In P) (u : P U) : ∀ k, P (spaces Q y U k)
  | none => u
  | some _ => P.finsetSup fun a _ => q a

theorem correctedLatticeDegree_eq (p : PosDiv (J none)) (d : ddeg (J none) = 2 * √(R / n)) : correctedLatticeDegree Q y U J X =
    latDeg (halves Q y) (fun k => J (some k)) X + R * rk X - √(R / n) * distAt (J none) X U := by
  simp only [correctedLatticeDegree, latDeg, Fintype.sum_option, spaces, Option.elim]
  rw [excessLength_eq_red p.nonneg, distAt_eq p, dist_eq_two_mul_excess, d, Spec.rk_eq, Spec.rk_eq]; ring

theorem wd_eq (c : Perm (Fin R) → ℝ) : wd Q X c = ∫ τ, rk X - rk (X ⊓ event Q (τ < c ·)) - rk (X ⊓ event Q (c · ≤ τ)) := by
  simp [wd, cutWidth, summands, event]

structure Differ (Δ Δ' : Letter R n → L.Div) (ρ : ℝ) : Prop where
  separate : Separate (Δ ⊔ Δ')
  nonneg (k) : 0 ≤ Δ k
  nonneg' (k) : 0 ≤ Δ' k
  degree (k) : ddeg (Δ k) = 1 / n
  degree' (k) : ddeg (Δ' k) = 1 / n
  inf (k) : ddeg (Δ k ⊓ Δ' k) = (1 - ρ) * (1 / n)

variable {Δ Δ' : Letter R n → L.Div} {C ρ : ℝ} (q : Q.In Neutral) (r : 0 < R) (hn : 0 < n)
include q r hn

theorem Differ.meanWidth_le (h : Differ Δ Δ' ρ) (pos : 0 ≤ ρ) (x : Bdl X) :
    ρ * √(R / n) * meanWidth Q y X ≤ -(latDeg (halves Q y) Δ X + latDeg (halves Q y) Δ' X + 2 * R * rk X) := by
  have n' : (0 : ℝ) < n := mod_cast hn
  have r' : (0 : ℝ) < R := mod_cast r
  have e (s : ℝ) : ρ * √(R / n) * (s / √(R * n)) = ρ * (1 / n) * s := by
    rw [Real.sqrt_div r'.le, Real.sqrt_mul r'.le]; field_simp; rw [Real.sq_sqrt n'.le]; ring
  rw [meanWidth, mul_expect]
  refine expect_le univ_nonempty fun y' _ => ?_
  have := latDeg_add_le q (sign := fun π (k : Fin R × Fin n) => y (π k.1) k.2) (κ := ρ * √(R / n)) (c := charge y y') h.separate h.nonneg
    h.nonneg' h.degree h.degree' h.inf (fun k => y' k.1 k.2) (by positivity) (fun π => ?_) x
  · rw [← wd_eq, show (Fintype.card (Fin R × Fin n) * (1 / n) : ℝ) = R by simp [n'.ne']] at this
    exact le_neg_iff_add_nonpos_left.2 this
  · rw [charge, e, Fintype.sum_prod_type]; simp only [eq_comm (a := y' _ _)]

theorem Differ.correctedLatticeDegree_le (h : Differ (fun k => J (some k)) Δ' ρ) (u : Neutral U) (c : 1 ≤ C) (wide : 1 / C ≤ meanWidth Q y U) (p : 0 ≤ J none)
    (d : ddeg (J none) = 2 * √(R / n)) (pos : 0 ≤ ρ) (x : Bdl X) (same : latDeg (halves Q y) Δ' X = latDeg (halves Q y) (fun k => J (some k)) X) :
    correctedLatticeDegree Q y U J X ≤ -(ρ / (64 * C ^ 2) * √(R / n)) := by
  have Λ : 0 < √(R / n : ℝ) := by positivity
  have P : PosDiv (J none) := ⟨p, by linarith⟩
  have one : ρ ≤ 1 := by
    have := (divisor_degree_nonneg (le_inf (h.nonneg _) (h.nonneg' _))).trans_eq (h.inf ((⟨0, r⟩, ⟨0, hn⟩), true))
    linarith [nonneg_of_mul_nonneg_left this (by positivity)]
  have mean := h.meanWidth_le (y := y) q r hn pos x
  have near := meanWidth_le_distAt q u P.nonneg P.pos y X
  have w0 : 0 ≤ meanWidth Q y X := meanWidth_nonneg ..
  have δ0 := distAt_nonneg P X U
  rw [same] at mean
  rw [correctedLatticeDegree_eq P d]
  replace near := wide.trans near
  generalize meanWidth Q y X = w, distAt (J none) X U = δ at mean near w0 δ0
  have big : 1 / (64 * C ^ 2) ≤ w / 2 + δ := by
    by_contra! h
    have l : √δ ≤ 1 / C / 8 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [show (1 / C / 8) ^ 2 = 1 / (64 * C ^ 2) by ring]; linarith only [h, w0]⟩
    have : 1 / (64 * C ^ 2) ≤ 1 / C / 4 := by rw [div_div]; gcongr 1; nlinarith only [c]
    linarith only [near, l, this, h, δ0]
  have h₁ := mul_le_mul_of_nonneg_left big (mul_nonneg pos Λ.le)
  have h₂ := mul_le_mul_of_nonneg_right one (mul_nonneg Λ.le δ0)
  rw [div_eq_mul_one_div ρ]; linarith only [h₁, h₂, mean]

end LanglandsGroupTheory.Split
