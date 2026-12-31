import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SectionCone

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X Y Z F O : 𝔸.Mod R}

theorem len_near (t : IsExt X Y Z) (a) : |len ((coh 0 X).obj a) - len ((coh 0 Y).obj a)| ≤ 2 * Tests.Mods.row Z a :=
  let ⟨_, _, t⟩ := t; (abs_len_sub_le _).trans (isoError_le_row t a)

variable [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸} {h : G} {a b N : ℕ} {C η : ℝ} {σ : Stability (𝔸.Mod R)}

theorem IsWindow.span_near (w : IsWindow A h a b N C σ) {V} {v : V ⟶ (coh 0 F).obj (a • h)} (T : Sub σ (At 𝔸 R (a • h)) (Q := F) v) (s : Spans σ (At 𝔸 R (a • h)) T.w) (j : O ⟶ F)
    (z : v ≫ (cohMap (toCone j)).app _ = 0) (o : σ.above (-2) O) (q : σ.above (-(1 / 5)) (cone j)) (reg : ∀ n ∈ Icc 1 N, irreg O (n • h) ≤ η)
    (small : len ((coh 0 O).obj (a • h)) ≤ rank v + η) :
    ∃ (P : _) (x : P ⟶ O) (y : P ⟶ T.A), σ.mass (cone x) ≤ C * η ∧ σ.mass (cone y) + σ.mass (σ.lo (-(1 / 2)) T.Z) ≤ 4000 * (C * η) := by
  have row := w.isRow (nef_sub w.ample.nef w.order.2.1)
  obtain ⟨u, (e : u ≫ (cohMap j).app _ = v)⟩ := row.lift (tri_cone j) q.mono z
  have z : u ≫ (cohMap (j ≫ T.q)).app _ = 0 := by simpa [reassoc_of% e] using T.kill
  have l : rank ((cohMap (j ≫ T.q)).app (a • h)) ≤ η := by linarith [rank_add_rank_le z, e ▸ rank_comp_le_left u ((cohMap j).app _)]
  obtain ⟨K, i, t⟩ := IsTri.cocone (j ≫ T.q)
  have : Mono ((cohMap i).app (b • h)) := (w.isRow (by simp)).mono t T.above.mono
  obtain ⟨P, k, onto, low, near⟩ := (w.key (𝟙 _) i reg (by rw [len_tri t]; simpa using l)).2 (t.isExt.above₁ o T.above) o
    (le_add_of_le_of_nonneg (len_le_of_mono ((cohMap i).app _)) ((rank_nonneg _).trans l))
  obtain ⟨y, fac⟩ := T.tri.lift ((k ≫ i) ≫ j) (by simp [t.zero])
  have below : σ.below (-(7 / 4)) (cone y) := s.below (tri_cone y) low.mono <| by
    obtain ⟨u, rfl⟩ := row.lift t T.above.mono z
    have : Epi ((cohMap k).app (a • h)) := (exact_tri (tri_cone k) _).epi_f (by simpa using onto)
    obtain ⟨_, ε, _, x, d⟩ := surjective_up_to_refinements_of_epi ((cohMap k).app (a • h)) u
    have : ε ≫ T.w = x ≫ (cohMap y).app _ := (row.mono T.tri T.above.mono).1 _ _ <| by
      rw [Category.assoc, T.fac.trans e.symm]; simpa [reassoc_of% d] using congr(x ≫ (cohMap $fac).app _).symm
    exact zero_of_epi_comp ε (by rw [reassoc_of% this]; simp [app_comp_app (tri_cone y)])
  have c : σ.Cuts _ _ _ _ := ⟨(ext_comp fac).iso₃ T.tri.coneIso, below, T.above⟩
  refine ⟨P, k ≫ i, y, near, ?_⟩
  linarith [σ.mass_cuts (c.lo (-(1 / 2))), σ.mass_iso (below.mono (θ := -(1 / 2))).loIso, lo_ext σ (ext_comp (rfl : (k ≫ i) ≫ j = _)) (-(1 / 5)) (-(1 / 2)), σ.mass_lo_eq_zero.2 q,
    σ.mass_lo_le (-(1 / 5)) (cone (k ≫ i))]

theorem exists_spanned (r K : ℕ) [NeZero r] : ∀ᶠ a : ℕ in atTop, ∀ (N : ℕ) (C : ℝ), 1 ≤ C → ∃ q, ∃ D ≥ 0, ∀ (i : Frame.Case r) (𝔸) [Same i.𝔸 𝔸] {b} {σ : Stability (i.𝔸.Mod i.c.R)},
    IsWindow i.A 𝔸.h a b N C σ → ∀ {F M} (φ : M ⟶ coh 0 F) [Mono φ], (∀ n ∈ Icc 1 q, irreg F (n • 𝔸.h) = 0) →
    ∀ T : Sub σ (At _ _ (a • 𝔸.h)) (Q := F) (φ.app (a • 𝔸.h)), Spans σ (At _ _ (a • 𝔸.h)) T.w → ∀ η, (∀ n ∈ Icc 1 q, koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ η) →
      σ.mass (σ.lo (-(1 / 2)) T.Z) ≤ D * η ∧ ∀ c ∈ i.A.nef, K • 𝔸.h - c ∈ i.A.nef → (∀ n ≤ q, koszulHomologyLength₃ 𝔸 M (c + n • 𝔸.h) ≤ η) →
        irreg T.A c ≤ D * η ∧ len ((coh 0 T.A).obj c) ≤ len (M.obj c) + D * η := by
  obtain ⟨p, C₂, one₂, convex⟩ := exists_convex r K
  filter_upwards [eventually_ge_atTop (K + p + r + 2)] with a big N C one
  obtain ⟨_, -, q₁, C₁, one₁, near⟩ := exists_near r N.succ_pos
  obtain ⟨q₂, clean⟩ := exists_clean r q₁
  have := cost_twist_constant_pos r N
  obtain ⟨E, hE⟩ : ∃ E, E = 8002 * (cost r N * C * (C * C₁)) + C₁ := ⟨_, rfl⟩
  have E1 : 1 ≤ E := hE ▸ le_add_of_nonneg_of_le (by positivity) one₁
  refine ⟨q₁ + q₂ + p + 1, max (4000 * (C * C₁)) (C₂ * E), by positivity, fun i 𝔸 _ b σ w F M φ _ f T s η reg => ?_⟩
  have nef := w.ample.nef; have := w.order; have pos := koszulHomologyLength_nonneg₂.trans (reg 1 (by simp))
  obtain ⟨O, j, o, q, inside, -, near⟩ := near i 𝔸 w.ample φ (clean i w.ample fun n m j l => homologyLength_eq_zero_of_irreg_eq_zero (f n (Icc_subset_Icc_right (by omega) m)) l.ne)
  replace near n (m : n ∈ Icc 1 N) := near η (fun n m => ⟨reg n (Icc_subset_Icc_right (by omega) m), by simpa [rank_of_mono]⟩) n (Icc_subset_Icc_right N.le_succ m)
  have above {X : i.𝔸.Mod i.c.R} (x : Clean i.A (N.succ • 𝔸.h) 0 X.obj) := w.above_of fun n m => x (nef_sub nef ((mem_Icc.1 m).2.trans N.le_succ))
  obtain ⟨P, x, y, first, second⟩ := w.span_near T s j (inside _ (nef_sub nef)) (above o).mono (above q) (fun n m => (near n m).1) (near a (mem_Icc.2 (by omega))).2
  refine ⟨by grw [← le_max_left]; linarith only [second, σ.mass_nonneg (cone y)], fun c u v ray => ?_⟩
  obtain ⟨M', ι, ψ, -, part⟩ := exists_part T.tri φ
  replace part {c} (m : a • 𝔸.h - c ∈ i.A.nef) := part c (w.clean T.above.mono (nef_trans (by
    rw [smul_smul]; exact nef_sub nef (this.2.1.trans (Nat.le_mul_of_pos_left _ (by omega)))) m) _ (by simp))
    ((w.clean T.above.mono).zero_earlier w.ample (by omega) (φ ≫ cohMap T.q) (nef_sub nef this.2.1) T.kill m)
  have le {k} (l : K + k ≤ a) : a • 𝔸.h - (c + k • 𝔸.h) ∈ i.A.nef := by convert add_mem v (nef_sub nef l) using 1; module
  have k := convex i 𝔸 w.ample (η := E * η) ψ ((w.clean (T.tri.isExt.above₁ ((ext_cone j).above₂ (above o) (above q)).mono T.above)).mono (by
    rw [smul_smul]; exact nef_sub nef (le_trans (by omega) (Nat.le_mul_of_pos_left b (by omega))))) u v (fun n m => ?_) fun n l => ⟨?_, ?_⟩
  · rw [(part (nef_trans (nef_sub nef) v)).2, rank_of_mono] at k
    exact ⟨by grw [← le_max_right, k.1, mul_assoc], by grw [← le_max_right, k.2, mul_assoc]⟩
  · rw [mem_Icc] at m
    have h₁ := w.row_le (n := n) (by omega) (cone x); have h₂ := w.row_le (n := n) (by omega) (cone y)
    grw [first] at h₁; grw [(le_add_of_nonneg_right (σ.mass_nonneg _)).trans second] at h₂
    obtain ⟨k₁, k₂⟩ := near n (mem_Icc.2 (by omega))
    rw [(part (nef_sub nef)).2, hE]
    exact ⟨by linarith only [h₁, h₂, k₁, (irreg_near (ext_cone x) (n • 𝔸.h)).2, (irreg_near (ext_cone y) (n • 𝔸.h)).1, show 0 ≤ cost r N * C * (C * (C₁ * η)) by positivity],
      by linarith only [h₁, h₂, k₂, (abs_le.1 (len_near (ext_cone x) (n • 𝔸.h))).2, (abs_le.1 (len_near (ext_cone y) (n • 𝔸.h))).1]⟩
  · grw [(defect_le_add_of_isoError_le (η := 0) ι fun k _ => by rw [add_assoc, ← add_smul]; have := (part (le (k := n + k) (by omega))).1; exact (isoError_of_isIso _).le).1, 
      ray n (by omega), ← E1]; simp
  · obtain ⟨_, e⟩ := part (le (k := n) (by omega))
    rw [e, rank_of_mono, len_congr (asIso (ι.app (c + n • 𝔸.h)))]; exact le_add_of_nonneg_right (by positivity)

end FormsAsCovers.Summit.Robustness.Ranks
