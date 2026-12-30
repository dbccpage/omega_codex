import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ChangeOfOrigin
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ValuationDetermination

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Strong.Defect

open Products (GradedSubmodules power Shifted)
open Products.Rough hiding Valuation Valued exists_carry exists_tiny
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Transport GenericFibreTheory.Rational Filter
open Transport.Frame (rowModuleFunctor rowsOf irreg)
open Robustness.Ranks (cohMap IsWindow)
open Language.Thick (coh)

theorem exists_near (r n : ℕ) [NeZero r] : ∃ a > r, ∀ (b N : ℕ) (C : ℝ), 1 ≤ C → ∃ q : ℕ, ∃ D ≥ 0, ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B]
    [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} (𝔸) [Same 𝔹 𝔸]
    {σ : Stability (𝔹.Mod Kᵐᵒᵖ)} {F} {Z : GradedSubmodules (rowsOf F)} (z : Spanned σ (a • 𝔸.h) Z) {δ}, IsWindow A 𝔸.h a b N C σ → (∀ c ∈ A.nef, irreg F c = 0) →
    (∀ j ∈ Icc 1 q, submoduleKoszulLength 𝔸.cen 𝔸.h Z (j • 𝔸.h) ≤ δ) → σ.mass (σ.lo (-(1 / 2)) z.T.Z) ≤ D * δ ∧ z.escape (b • 𝔸.h) ≤ D * δ ∧
      ∀ c ∈ A.nef, n • 𝔸.h - c ∈ A.nef → (∀ j ≤ q, submoduleKoszulLength 𝔸.cen 𝔸.h Z (c + j • 𝔸.h) ≤ δ) → z.Near c (D * δ) := by
  obtain ⟨a, big, le, main⟩ := ((eventually_gt_atTop r).and ((eventually_ge_atTop n).and (Robustness.Ranks.exists_spanned r n))).exists
  refine ⟨a, big, fun b N C one => ?_⟩
  obtain ⟨q, D, D0, main⟩ := main N C one
  refine ⟨q + b + 1, 2 * D + (r + 2) ^ b, by positivity, ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔹 A 𝔸 _ σ F Z z δ w reg near
  have δ0 := (submoduleKoszulLength_nonneg (z := 𝔸.cen) 𝔸.mem Z _).trans (near 1 (by simp))
  have : 0 ≤ D * δ ∧ 0 ≤ (r + 2) ^ b * δ := ⟨by positivity, by positivity⟩
  have _ := z.s.mono
  have ray {k} (l : k ≤ q + b) (j) (m : j ∈ Icc 1 k) := (z.s.koszulLength_span_le 𝔸 _).trans (near j (Icc_subset_Icc_right (by omega) m))
  obtain ⟨lo, main⟩ := main ⟨A, ⟨Kᵐᵒᵖ⟩⟩ 𝔸 w z.s.φ (fun j _ => reg _ (nsmul_mem w.ample.nef j)) z.T z.spans δ (ray (by omega))
  refine ⟨lo.trans (by linarith), ?_, fun c nef l k => ?_⟩
  · exact (z.s.rank ..).trans_le ((Robustness.Ranks.rank_up (z.s.φ ≫ cohMap z.T.q) big (ray (k := b) (by omega)) (((z.s.rank ..).symm.trans z.escape_self).trans_le δ0)
      w.order.2.1 le_rfl).trans (by linarith))
  obtain ⟨u, v⟩ : irreg z.T.A c ≤ D * δ ∧ RamanujanBound.len ((coh 0 z.T.A).obj c) ≤ RamanujanBound.len (z.s.N.obj c) + D * δ := main c nef l fun j _ => (z.s.koszulLength_span_le 𝔸 _).trans (k j (by omega))
  have e := w.zero_earlier (z.s.φ ≫ cohMap z.T.q) z.T.above.mono (Robustness.Ranks.nef_sub w.ample.nef w.order.2.1) z.T.kill
    (Robustness.Ranks.nef_trans (Robustness.Ranks.nef_sub w.ample.nef le) l)
  rw [sub_sub_cancel] at e
  replace e := (z.s.rank z.T.q c).trans ((congrArg RamanujanBound.rank e).trans RamanujanBound.rank_zero)
  obtain ⟨-, -, mid, -⟩ := rows_tri z.T.tri c
  have sum : ex (((rows K 𝔹).map z.T.q).app c).hom.ker (Z.1 c) + kerLen ((rows K 𝔹).map z.T.i) c ≤ D * δ := by
    rw [ex_eq, inf_comm] at e
    linarith [ex_eq (((rows K 𝔹).map z.T.q).app c).hom.ker (Z.1 c), ex_triangle (((rows K 𝔹).map z.T.q).app c).hom.ker (((rows K 𝔹).map z.T.i).app c).hom.range ⊥,
      dim_range_eq_sub_dim_ker (((rows K 𝔹).map z.T.i).app c).hom, length_top_rowModule (coh 0 z.T.A) c, z.s.len c]
  have := ex_nonneg (((rows K 𝔹).map z.T.q).app c).hom.ker (Z.1 c); have := ex_nonneg (((rows K 𝔹).map z.T.i).app c).hom.ker ⊥
  refine ⟨e, by linarith, by linarith, by linarith [(irreg_cone z.T.tri c).1, reg c nef], abs_le.2 ⟨?_, ?_⟩⟩ <;>
    linarith [abs_le.1 (Transport.Frame.abs_chi_le z.T.A c), z.s.len c, ex_triangle (Z.1 c) (((rows K 𝔹).map z.T.q).app c).hom.ker ⊥,
      ex_triangle (((rows K 𝔹).map z.T.q).app c).hom.ker (((rows K 𝔹).map z.T.i).app c).hom.range ⊥, dim_range_eq_sub_dim_ker (((rows K 𝔹).map z.T.i).app c).hom, length_top_rowModule (coh 0 z.T.A) c]

set_option maxHeartbeats 800000 in
theorem exists_nested (r n : ℕ) [NeZero r] : ∃ q : ℕ, ∃ D ≥ (0 : ℝ),
    ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ]
    {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} (𝔸) [Same 𝔹 𝔸] {F : 𝔹.Mod Kᵐᵒᵖ} {X Y : GradedSubmodules (rowsOf F)} {δ}, Rate.Moves 𝒜 .univ → IsAmple A 𝔸.h → (∀ c ∈ A.nef, irreg F c = 0) → X ≤ Y →
    (∀ j ∈ Icc 1 q, submoduleKoszulLength 𝔸.cen 𝔸.h Y (j • 𝔸.h) ≤ δ ∧ submoduleKoszulLength 𝔸.cen 𝔸.h X (j • 𝔸.h) ≤ δ) → 0 ≤ δ →
    ∃ (P O Z Q : 𝔹.Mod Kᵐᵒᵖ) (i : rowsOf O ⟶ rowsOf F) (φ : rowsOf O ⟶ rowsOf Q), IsExt O F Z ∧ IsExt P O Q ∧ ∀ j ∈ Icc 1 n, letI a := j • 𝔸.h
      ((∀ T ∈ [P, O, Z, Q], irreg T a ≤ D * δ) ∧ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules (rowsOf O)) a ≤ D * δ ∧ kerLen i a ≤ D * δ ∧ cokerLen φ a ≤ D * δ) ∧
        (ex (Y.1 a) ((GradedSubmodules.map i ⊤).1 a) ≤ 0 ∧ ex ((GradedSubmodules.map i ⊤).1 a) (Y.1 a) ≤ D * δ) ∧
          ex (X.1 a) ((GradedSubmodules.map i (Products.Rough.pre φ ⊥)).1 a) ≤ 0 ∧ ex ((GradedSubmodules.map i (Products.Rough.pre φ ⊥)).1 a) (X.1 a) ≤ D * δ := by
  obtain ⟨a, big, near⟩ := exists_near r (n + (r + 1))
  obtain ⟨b, o, N, -, -, w⟩ := Robustness.Ranks.exists_window r big
  obtain ⟨C₀, _, -, -, sharp⟩ := Transport.Frame.exists_sharp r
  obtain ⟨C, one, w⟩ := ((eventually_ge_atTop 1).and (w C₀)).exists
  obtain ⟨q, D, D0, near⟩ := near b N C one
  refine ⟨n + (r + 1) + q, (2 ^ (r + 1) * (r + 2) + 3) * D, by positivity, ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔹 A 𝔸 _ F X Y δ moves am reg le flaws δ0
  obtain ⟨σ, w⟩ : ∃ σ : Stability (𝔹.Mod Kᵐᵒᵖ), IsWindow A 𝔸.h a b N C σ := ⟨_, w ⟨A, ⟨Kᵐᵒᵖ⟩⟩ moves (sharp ⟨A, ⟨Kᵐᵒᵖ⟩⟩ _ am).choose_spec⟩
  have ray (k : ℕ) := reg _ (nsmul_mem am.nef k)
  have f : σ.Between (-(1 / 5)) (1 / 5) F := ⟨w.above_of fun k _ _ l => Robustness.Ranks.homologyLength_eq_zero_of_irreg_eq_zero (ray k) l.ne,
    σ.mass_hi_eq_zero.1 ((σ.mass_nonneg _).antisymm' ((w.hi_le fun k _ => Robustness.Ranks.pos_le_irreg.trans_eq (ray k)).trans_eq (mul_zero _)))⟩
  have each (Z : GradedSubmodules (rowsOf F)) (h : ∀ j ∈ Icc 1 (n + (r + 1) + q), submoduleKoszulLength 𝔸.cen 𝔸.h Z (j • 𝔸.h) ≤ δ) : ∃ z : Spanned σ (a • 𝔸.h) Z, ∀ j ∈ Icc 1 (n + (r + 1)),
      letI U := (((rows K 𝔹).map z.T.i).app (j • 𝔸.h)).hom.range; z.Near (j • 𝔸.h) (D * δ) ∧ ex (Z.1 _) U ≤ 0 ∧ ex U (Z.1 _) ≤ D * δ := by
    obtain ⟨z⟩ := nonempty_spanned w ⟨f.1.mono, f.2.mono⟩ Z
    refine ⟨z, fun j m => ?_⟩
    rw [mem_Icc] at m
    have k := (near 𝔸 z w reg fun j m => h j (Icc_subset_Icc_right le_add_self m)).2.2 _ (nsmul_mem am.nef j) (Robustness.Ranks.nef_sub am.nef m.2)
      fun i _ => add_smul j i 𝔸.h ▸ h _ (mem_Icc.2 (by omega))
    obtain ⟨zero, -, mid, -⟩ := rows_tri z.T.tri (j • 𝔸.h)
    exact ⟨k, (ex_triangle ..).trans (add_nonpos k.escape.le mid.le), (ex_mono (LinearMap.range_le_ker_iff.2 (LinearMap.ext zero)) le_rfl).trans k.fill⟩
  obtain ⟨⟨y, hy⟩, x, hx⟩ := And.intro (each Y (flaws · · |>.1)) (each X (flaws · · |>.2))
  obtain ⟨u, e⟩ := x.exists_hom y (𝟙 F) (by rw [CategoryTheory.Functor.map_id]; exact le)
  obtain ⟨Q, g, t⟩ := IsTri.cone u
  refine ⟨_, _, _, _, (rows K 𝔹).map y.T.i, (rows K 𝔹).map g, y.T.tri.isExt, t.isExt, fun j m => ?_⟩
  rw [mem_Icc] at m
  have flat := submoduleKoszulLength_rowsOf_le (𝔸' := 𝔸) (X := y.T.A) (a := j • 𝔸.h) fun k _ => add_smul j k 𝔸.h ▸ (hy _ (mem_Icc.2 (by omega))).1.sub
  obtain ⟨⟨p, p₁, p₂⟩, q, q₁, q₂⟩ := And.intro (hx j (mem_Icc.2 (by omega))) (hy j (mem_Icc.2 (by omega)))
  generalize j • 𝔸.h = c at flat p p₁ p₂ q q₁ q₂ ⊢
  have z : 0 ≤ D * δ := by positivity
  have z' : 0 ≤ 2 ^ (r + 1) * (r + 2) * (D * δ) := by positivity
  have less : D * δ ≤ (2 ^ (r + 1) * (r + 2) + 3) * D * δ := by linarith only [z, z']
  replace e : (((rows K 𝔹).map x.T.i).app c).hom = (((rows K 𝔹).map y.T.i).app c).hom ∘ₗ (((rows K 𝔹).map u).app c).hom := by rw [← Category.comp_id x.T.i, ← e, Functor.map_comp]; rfl
  obtain ⟨zero, -, mid, onto⟩ := rows_tri t c
  have ker := (rows_tri x.T.tri c).2.1
  rw [e] at ker p₁ p₂; rw [LinearMap.range_comp] at p₁ p₂; rw [← Submodule.map_top] at q₁ q₂
  simp only [List.forall_mem_cons]
  exact ⟨⟨⟨p.sub.trans less, q.sub.trans less, q.quot.trans less, by linarith only [(irreg_cone t c).1, (dim_submodule_mono (LinearMap.ker_le_ker_comp ..)).trans ker, p.sub, p.quot, q.sub, z'], nofun⟩,
    by linarith only [flat, z], (rows_tri y.T.tri c).2.1.trans (q.quot.trans less), onto.trans (p.sub.trans less)⟩, ⟨q₁, q₂.trans less⟩,
    (ex_mono le_rfl (Submodule.map_mono (LinearMap.range_le_ker_iff.2 (LinearMap.ext zero)))).trans p₁,
    (ex_triangle ..).trans ((add_le_of_nonpos_left ((ex_map_le ..).trans mid.le)).trans (p₂.trans less))⟩

end FormsAsCovers.Summit.Strong.Defect
