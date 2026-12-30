import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.NefCriterion
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.Ultralimits

namespace SteinbergRankThree.Descent.Ultra
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Variety Base Riemann

variable {G : HaarGroup} {A A' : Base G} {B C : A.Over} {I : Type} {y ζ : A.SurfaceClass}

theorem eq_zero_of_nef (t : A.IsTrue y) {z : A'.SurfaceClass} (h : ∀ r : ℝ, Nef (A.H + r • y) → A'.H + r • z ≤ A'.H) : z = 0 := by
  obtain ⟨c, a, b⟩ := t.nef
  obtain ⟨d, p, l⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop c)).exists
  have (r : ℝ) (n : Nef (c • A.H + r • y)) : r • z ≤ 0 := by
    have := h (d⁻¹ * r) (by convert (n.add (A.v.tower.nef_H.smul (sub_nonneg.2 l))).smul (inv_pos.2 p).le using 1; match_scalars <;> field)
    rwa [add_le_iff_nonpos_right, mul_smul, inv_smul_le_iff_of_pos p, smul_zero] at this
  exact le_antisymm (by simpa using this 1 (by simpa)) (by simpa using this (-1) (by simpa [← sub_eq_add_neg]))

theorem le_H {s : Submonoid (Sys A.Ω)} (often : ∀ η > 0, ∃ᶠ p in A.V.pads η, p.1 ∈ s) : Nef ζ → A.H ⬝ ζ = 1 → (∀ X ∈ s, Chain A.H ζ X) → ζ ≤ A.H :=
  le_of_chain often A.v.tower.nef_H A.v.tower.H_dot_H fun _ => A.v.tower.tendsto_pads

theorem degree_add_le {X S L} (h : Splits A.v.const X S L) (x : A.V.Finite X) : A.H ⬝ A.V.chern S + A.H ⬝ A.V.chern L ≤ A.H ⬝ A.V.chern X := by
  obtain ⟨N, K, C, c, l, rfl, rfl, rfl⟩ := h
  simpa using A.v.tower.nef_H.dot_le (chern_add_le x c l)

theorem chern_mul_const {X Q} (x : A.V.Finite X) (q : Sys.Over Q A.v.const A.v.const) : A.V.chern (X * Q) = (X * Q).rank • A.V.cls X := by
  rw [chern, cls_mul x (.const q), cls_const (V := A.V) q, add_zero]

theorem proj_H (f : B.Hom C) : f.proj C.H = B.H := f.cl_H ▸ f.proj_cl _

theorem chain_inequality_ultrapower (f : B.Hom C) (𝒰 : Ultrafilter I) {ζ : C.SurfaceClass} (n : Nef ζ) (e : f.proj ζ = B.H) {X} (x : B.V.Finite X) :
    Chain (B.upow 𝒰).H ((f.upow 𝒰).proj ((C.diag 𝒰).cl ζ)) ((B.diag 𝒰).sys X) := fun Q' S' L' o s => by
  obtain ⟨Q, q, const⟩ := exists_isLim o
  replace q := (isLim_fixed x.over).mul q
  obtain ⟨S, L, a, b, h⟩ := q.splits s
  rw [chern_mul_const ((B.diag 𝒰).finite x) o, dot_smul, ← Over.Hom.cl_cls _ x]
  refine add_le_of_forall_lt fun c lo d hi => ?_
  rw [← (B.diag 𝒰).cl_H, Over.Hom.dot_cl]
  refine ge_of_tendsto (q.rank.mul_const _) ?_
  filter_upwards [a.le_chern (c := c) f x (const.mono fun i o => ⟨_, _, o, .inl (h i)⟩) C.v.tower.nef_H (by rwa [Over.Hom.cl_H, proj_H]),
    b.le_chern f x (const.mono fun i o => ⟨_, _, o, .inr (h i)⟩) n hi, const] with i a b o
  grw [a, b, e, proj_H, degree_add_le (h i) (x.mul (.const o)), Pi.mul_apply, chern_mul_const x o, dot_smul]

theorem proj_ultrapower_le_of_nef (f : B.Hom C) (𝒰 : Ultrafilter I) {ζ : C.SurfaceClass} (n : Nef ζ) (e : f.proj ζ = B.H) :
    (f.upow 𝒰).proj ((C.diag 𝒰).cl ζ) ≤ (B.upow 𝒰).H := by
  let s : Submonoid (Sys (B.upow 𝒰).Ω) := ⟨⟨(B.diag 𝒰).sys '' {X | B.V.Finite X}, by
    rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; exact ⟨_, x.mul y, Sys.map_mul _ B.v.const_le x.over y.over⟩⟩, _, .one, Sys.map_one _⟩
  refine le_H (s := s) (fun η w => ?_) (Over.Hom.nef_proj _ (Over.Hom.nef _ n)) ?_ fun _ ⟨X, x, eq⟩ => eq ▸ chain_inequality_ultrapower f 𝒰 n e x
  · have := B.V.pads_neBot w
    rw [← map_pads (B.diag 𝒰)]
    exact frequently_map.2 ((B.V.pad_width.choose_spec η w).mono fun p h => ⟨_, .of_width h.1, rfl⟩).frequently
  rw [dot_comm, Over.Hom.proj_dot, Over.Hom.cl_H, ← (C.diag 𝒰).cl_H, Over.Hom.dot_cl, ← f.cl_H, ← f.proj_dot, e, B.v.tower.H_dot_H]

end SteinbergRankThree.Descent.Ultra
