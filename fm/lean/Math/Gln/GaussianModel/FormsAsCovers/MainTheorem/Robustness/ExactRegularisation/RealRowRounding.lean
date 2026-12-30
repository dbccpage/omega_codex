import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.IntervalRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.CoveredModuleRounding

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter Topology Transport Transport.Frame Ranks
open GenericFibreTheory.Rational hiding pre
open Language.Thick (coh)
open Products.Rough (ex dm)
open Values (irreg_third)

variable {G B S K : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [GaussianFoundations.Laurent.OpField K] {d : ℕ}

theorem escape_le (𝔸 : Axes 𝒜 d) {M M' : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (f : M ⟶ M') {η x : ℝ} {N : ℕ} {u} {Γ : AddSubgroup ℝ} (whole : ∀ n : ℕ, ↑n ∈ Γ) (grid : x ∈ Γ)
    (pos : 0 ≤ η) (zero : ∀ x ≤ (d + 2 : ℝ), f.app (x • 𝔸.h + u) = 0)
    (reg : ∀ x ∈ Set.Icc (1 : ℝ) N, x ∈ Γ → koszulHomologyLength₃ 𝔸 M (x • 𝔸.h + u) ≤ η) (l : x ≤ N) : rank (f.app (x • 𝔸.h + u)) ≤ (d + 2) ^ N * η := by
  have d0 := d.cast_nonneg (α := ℝ)
  induction N generalizing x with
  | zero => rw [zero x (l.trans (by norm_cast; omega))]; simpa
  | succ N ih =>
  obtain le | le := le_total x (d + 2)
  · rw [zero x le, rank_zero]; positivity
  push_cast at l reg
  let I := Products.Rough.pre ((rowModuleFunctor _ _).map f) ⊥
  have e a : ex ⊤ (I.1 a) = rank (f.app a) := (Products.Rough.ex_map _ ⊤ ⊥).symm.trans ((congrArg dm (Submodule.map_top _)).trans (Products.Rough.length_range_rowModule_map f a))
  specialize ih (x := x - 1) (sub_mem grid (mod_cast whole 1)) (fun x m => reg x ⟨m.1, by linarith [m.2]⟩) (by linarith)
  rw [show (x - 1) • 𝔸.h + u = (x - (d + 1)) • 𝔸.h + u + d • 𝔸.h by module, ← e] at ih
  rw [show x • 𝔸.h + u = (x - (d + 1)) • 𝔸.h + u + (d + 1) • 𝔸.h by module, ← e]
  refine (Products.Rough.top_le (z := 𝔸.cen) 𝔸.mem ⊤ _ _).trans ((add_le_add (Products.Rough.koszulDefect_top_rowModule.trans_le (reg _ ⟨by linarith, by linarith⟩ (sub_mem grid (mod_cast whole (d + 1)))))
    (sum_le_card_nsmul _ _ _ fun j _ => (Products.Rough.ex_mono le_rfl (I.2 ..)).trans ih)).trans ?_)
  have := le_mul_of_one_le_left pos (one_le_pow₀ (n := N) (show (1 : ℝ) ≤ d + 2 by linarith))
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; push_cast; linarith only [this]

theorem exists_third (d N₀ K : ℕ) [NeZero d] {C : ℝ} (one : 1 ≤ C) : ∃ (q : ℕ) (D : ℝ), ∀ (l : Case d) (𝔸) [Same l.𝔸 𝔸] {a b ε} {σ : Stability (l.𝔸.Mod l.c.R)} {A F W : l.𝔸.Mod l.c.R} {M}
    (φ : M ⟶ coh 0 F) [Mono φ], IsWindow l.A 𝔸.h a b N₀ C σ → (∀ n : ℕ, irreg F (n • 𝔸.h) = 0) → ∀ T : Ranks.Sub σ (At _ _ (a • 𝔸.h)) (Q := F) (φ.app (a • 𝔸.h)),
    Spans σ (At _ _ (a • 𝔸.h)) T.w → IsExt T.A A W → σ.mass W ≤ σ.mass (σ.lo (-(1 / 2)) T.Z) → 0 ≤ ε → (∀ n ∈ Icc 1 q, koszulHomologyLength₃ 𝔸 M ((n : ℝ) • 𝔸.h) ≤ ε) →
      ∀ c ∈ l.A.nef, K • 𝔸.h - c ∈ l.A.nef → (∀ n ≤ q, koszulHomologyLength₃ 𝔸 M (c + n • 𝔸.h) ≤ ε) → irreg A c ≤ D * ε ∧ len ((coh 0 A).obj c) ≤ rank (φ.app c) + D * ε := by
  obtain ⟨p, C₂, -, convex⟩ := exists_convex d K
  obtain ⟨P, big⟩ := exists_gt (N₀ + K + p + d + 2)
  obtain ⟨_, -, q₁, C₁, one₁, near⟩ := Ranks.exists_near d (p := P) (by omega)
  obtain ⟨q₂, clean⟩ := exists_clean d q₁
  have := cost_twist_constant_pos d K
  refine ⟨max q₁ (K + p), 16002 * (cost d K * C * (C * C₁)) + C₂ * C₁, fun l 𝔸 _ a b ε σ A F W M φ _ w ray T s third light ε0 flaws c u v late => ?_⟩
  have nef := w.ample.nef; have order := w.order
  obtain ⟨O, j, o, q, inside, -, near⟩ := near l 𝔸 w.ample φ (clean l w.ample fun n _ _ l => homologyLength_eq_zero_of_irreg_eq_zero (ray n) l.ne)
  specialize near ε fun n m => ⟨Nat.cast_smul_eq_nsmul ℝ n 𝔸.h ▸ flaws n (Icc_subset_Icc_right le_sup_left m), (rank_of_mono (φ.app _)).ge.trans (le_add_of_nonneg_right ε0)⟩
  have above {W : l.𝔸.Mod l.c.R} (x : Clean l.A (P • 𝔸.h) 0 W.obj) := w.above_of fun n m => x (have := (mem_Icc.1 m).2; nef_sub nef)
  obtain ⟨_, x, y, first, second⟩ := w.span_near T s j (inside _ (nef_sub nef)) (above o).mono (above q) (fun n m => (near n (Icc_subset_Icc_right (by omega) m)).1)
    (near _ (mem_Icc.2 (by omega))).2
  obtain ⟨M', ι, ψ, -, part⟩ := exists_part (RamanujanBound.Descent.tri_cone j) φ
  replace part {c} (m : P • 𝔸.h - c ∈ l.A.nef) := part c (q m _ (by simp)) (inside c m)
  have le {k} (_ : K + k ≤ P) : P • 𝔸.h - (c + k • 𝔸.h) ∈ l.A.nef := by convert add_mem v (nef_sub (m := K + k) (n := P) nef) using 1; module
  obtain ⟨k₁, k₂⟩ := convex l 𝔸 w.ample (η := C₁ * ε) ψ (o.mono (nef_sub nef)) u v
    (fun n m => by have := (mem_Icc.1 m).2; rw [(part (nef_sub nef)).2]; exact near n (Icc_subset_Icc_right (by omega) m)) fun n _ => ⟨by
      grw [(defect_le_add_of_isoError_le (η := 0) ι fun k _ => by rw [add_assoc, ← add_smul]; have := (part (le (k := n + k) (by omega))).1; exact (isoError_of_isIso _).le).1,
        late n (by omega)]
      simpa using le_mul_of_one_le_left ε0 one₁, by
      obtain ⟨_, e⟩ := part (le (k := n) (by omega))
      rw [e, rank_of_mono, len_congr (asIso (ι.app (c + n • 𝔸.h)))]; exact le_add_of_nonneg_right (by positivity)⟩
  rw [(part (nef_trans (nef_sub nef) v)).2] at k₂
  have row (X : l.𝔸.Mod l.c.R) := (row_le nef (K := K) ((Dom.of_nef u v).congr (e' := rfl)) X).trans (mul_le_mul_of_nonneg_left (w.le_mass X) this.le)
  have h₁ := row (RamanujanBound.Descent.cone x); have h₂ := row (RamanujanBound.Descent.cone y); have h₃ := row W
  grw [first] at h₁; grw [(le_add_of_nonneg_right (σ.mass_nonneg _)).trans second] at h₂; grw [light, (le_add_of_nonneg_left (σ.mass_nonneg _)).trans second] at h₃
  constructor
  · linarith only [h₁, h₂, h₃, k₁, (irreg_near (RamanujanBound.Descent.ext_cone x) (c)).2, (irreg_near (RamanujanBound.Descent.ext_cone y) (c)).1,
      (irreg_near third (c)).1, show 0 ≤ cost d K * C * (C * (C₁ * ε)) by positivity]
  · linarith only [h₁, h₂, h₃, k₂, (abs_le.1 (len_near (RamanujanBound.Descent.ext_cone x) (c))).2, (abs_le.1 (len_near (RamanujanBound.Descent.ext_cone y) (c))).1,
      (abs_le.1 (len_near third (c))).1]

set_option maxHeartbeats 800000 in
theorem exists_real (d N₀ L : ℕ) [NeZero d] {C : ℝ} (one : 1 ≤ C) : ∀ᶠ N : ℕ in atTop, ∀
    {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [GaussianFoundations.Laurent.OpField K]
    [Module ℝ G] [Algebra ℚ Kᵐᵒᵖ] {𝔹 : Axes 𝒜 d} {R : Language.Rich 𝔹} (𝔸) [Same 𝔹 𝔸] {b η}
    {σ : Stability (𝔹.Mod Kᵐᵒᵖ)} {F : 𝔹.Mod Kᵐᵒᵖ} {M} (p : coh 0 F ⟶ M), IsWindow R 𝔸.h (3 * d + 2 + 2) b N₀ C σ → (∀ a, Epi (p.app a)) → (∀ c ∈ R.nef, irreg F c = 0) →
    ∀ Γ : AddSubgroup ℝ, (∀ n : ℕ, ↑n ∈ Γ) → (∀ x ∈ Set.Icc (1 : ℝ) N, x ∈ Γ → koszulHomologyLength₃ 𝔸 M (x • 𝔸.h) ≤ η) →
    ∃ (A Q : _) (g : F ⟶ Q), IsExt A F Q ∧ σ.Between (-(2 * Real.pi / 3)) (1 / 5) A ∧ σ.Between (-(1 / 2)) (1 / 5) Q ∧
      (∀ y : Axes.Form 𝒜, Dom R ((2 * C)⁻¹ • 𝔸.h) y.g → M.act ((3 * d + 2) • 𝔸.h) ((3 * d + 2) • 𝔸.h + y.g) y.x = 0 → FormsAsCovers.Shear.sec y.cen y.g Q = 0) ∧
      ∀ u ∈ R.nef, 𝔸.h - u ∈ R.nef → (∀ x ∈ Set.Icc (1 : ℝ) N, x ∈ Γ → koszulHomologyLength₃ 𝔸 M (x • 𝔸.h + u) ≤ η) → ∀ x ∈ Set.Icc (1 : ℝ) L, x ∈ Γ → letI c := x • 𝔸.h + u
        irreg Q c ≤ N * η ∧ len ((coh 0 Q).obj c) ≤ rank ((cohMap g).app c) + N * η ∧
        len (M.obj c) ≤ rank ((cohMap g).app c) + N * η ∧ ∀ {W} (k : W ⟶ _), k ≫ p = 0 → rank ((k ≫ cohMap g).app c) ≤ N * η := by
  obtain ⟨q₁, D, near⟩ := exists_third d N₀ (L + 1) one
  have := weight_pos d
  obtain ⟨E, e₁, e₂⟩ := exists_ge_ge D ((d + 2) ^ L)
  filter_upwards [eventually_ge_atTop (q₁ + L + 1), tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 * (E * (1 + weight d)))] with N l₀ l₁ G B S K _ _ _ _ _ 𝒜 _ _ _ _ 𝔹 R 𝔸 _ b η σ F M p w onto reg Γ whole flaws
  have nef := w.ample.nef; have order := w.order
  have ray (k : ℕ) := reg (k • 𝔸.h) (nsmul_mem nef k)
  have f : σ.Between (-(1 / 5)) (1 / 5) F := ⟨w.above_of fun k _ _ l => homologyLength_eq_zero_of_irreg_eq_zero (ray k) l.ne,
    σ.mass_hi_eq_zero.1 ((σ.mass_nonneg _).antisymm' ((w.hi_le fun k _ => pos_le_irreg.trans_eq (ray k)).trans_eq (mul_zero _)))⟩
  have short := shortExact_kernel (factorThruImage p)
  have pos := Ranks.koszulHomologyLength_nonneg₂.trans (flaws 1 ⟨le_rfl, by norm_cast; omega⟩ (mod_cast whole 1))
  obtain ⟨ε, ε0, total, under⟩ : ∃ ε ≥ 0, 3 * (E * ε) ≤ N * η ∧ ∀ c ∈ R.nef, koszulHomologyLength₃ 𝔸 M c ≤ η → koszulHomologyLength₃ 𝔸 (kernel (factorThruImage p)) c ≤ ε :=
    ⟨(1 + weight d) * η, by positivity, by grw [← l₁]; linarith only, fun c u m => (koszulHomologyLength_shortExact_le short).2.2.trans <| by
      grw [defect_coh_le_of_irreg_le (η := 0) fun j _ => (reg _ (add_mem u (nsmul_mem nef j))).le, (defect_le_add_of_isoError_le (η := 0) (image.ι p) fun j _ => by rw [isoError_eq, rank_of_mono, len_image_obj, rank_of_epi]; linarith only).1,
        m]
      linarith only [mul_nonneg this.le pos]⟩
  let φ := kernel.ι (factorThruImage p)
  obtain ⟨T, s⟩ := (w.isRow (nef_sub nef order.2.1)).exists_span w.complete f.mono (φ.app ((3 * d + 2 + 2) • 𝔸.h))
  have cut := σ.isCut (-(1 / 2)) T.Z
  let g := T.q ≫ σ.hiπ (-(1 / 2)) T.Z
  have zero {c} (m : (3 * d + 2 + 2) • 𝔸.h - c ∈ R.nef) : φ.app c ≫ (cohMap g).app c = 0 := by
    have : φ.app c ≫ (cohMap T.q).app c = 0 := (w.clean T.above.mono).zero_earlier w.ample (by omega) (φ ≫ cohMap T.q) (nef_sub nef order.2.1) T.kill m
    rw [cohMap_comp, GrMod.comp_app, reassoc_of% this, zero_comp]
  obtain ⟨A, i, t⟩ := IsTri.cocone g
  have third := (T.tri.octahedral_cocone cut.1 t).choose_spec.choose_spec.1.isExt
  have low : σ.below (1 / 5) A := third.below₂ T.below cut.2.mono
  have band := (T.inPhaseInterval_sub_and_quotient f.mono).2.2.between_hi (-(1 / 2))
  have := Real.pi_gt_three
  refine ⟨A, _, g, t.isExt, ⟨t.isExt.above₁ f.1.mono band.1.mono, low⟩, band, fun y dom z => w.kill_quot (p := p) (by omega) (fun c m => reg c (sub_add_cancel c 𝔸.h ▸ add_mem m.1 nef)) t low band
    (fun c m => have := (shortExact_app short c).epi_g; (shortExact_app short c).exact.desc' _ (zero m)) dom (by rw [z, comp_zero]),
    fun u cu cv late n m grid => ?_⟩
  have convex {x : ℝ} (l : 1 ≤ x) := R.nef.smul_mem (zero_le_one.trans l) nef
  replace late x (m : x ∈ Set.Icc (1 : ℝ) N) g := under _ (add_mem (convex m.1) cu) (late x m g)
  obtain ⟨a₁, a₂⟩ : irreg A (n • 𝔸.h + u) ≤ D * ε ∧ len ((coh 0 A).obj (n • 𝔸.h + u)) ≤ rank (φ.app (n • 𝔸.h + u)) + D * ε :=
    near ⟨R, ⟨Kᵐᵒᵖ⟩⟩ 𝔸 φ w ray T s third le_rfl ε0 
      (fun n m => have := mem_Icc.1 m; under _ (convex (mod_cast this.1)) (flaws n ⟨mod_cast this.1, by norm_cast; omega⟩ (whole n))) _ (add_mem (convex m.1) cu)
      (show _ ∈ R.nef by convert add_mem (R.nef.smul_mem (sub_nonneg.2 m.2) nef) cv using 1; module) fun k _ => by
        convert late (n + k) ⟨le_add_of_le_of_nonneg m.1 k.cast_nonneg, by grw [m.2]; norm_cast; omega⟩ (add_mem grid (whole k)) using 2; module
  grw [e₁] at a₁ a₂
  have a₃ : rank (φ.app (n • 𝔸.h + u) ≫ (cohMap g).app _) ≤ E * ε := (escape_le 𝔸 (φ ≫ cohMap g) whole grid ε0 (fun x l => zero (by
    convert add_mem (R.nef.smul_mem (show 0 ≤ 3 * d + 3 - x by linarith only [l, d.cast_nonneg (α := ℝ)]) nef) cv using 1; module))
    (fun n m => late n ⟨m.1, m.2.trans (by norm_cast; omega)⟩) m.2).trans (mul_le_mul_of_nonneg_right e₂ ε0)
  have fc := reg _ (add_mem (convex m.1) cu)
  generalize n • 𝔸.h + u = c at fc a₁ a₂ a₃ ⊢
  have l := len_short short c
  rw [len_image_obj, rank_of_epi, ← rank_of_mono (φ.app c)] at l
  have last {W} (k : W ⟶ _) (z : k ≫ p = 0) : rank ((k ≫ cohMap g).app c) ≤ rank (φ.app c ≫ (cohMap g).app c) := by
    rw [← kernel.lift_ι (factorThruImage p) k (zero_of_comp_mono (image.ι p) (by simpa)), Category.assoc]; exact rank_comp_le_right ..
  refine ⟨?_, ?_, ?_, fun k z => (last k z).trans ?_⟩ <;> linarith only [total, a₁, a₂, a₃, l, len_tri t c, coker_le t c, irreg_third t fc, rank_le_src ((cohMap i).app c), irreg_nonneg A c,
    len_le_irreg (X := A) (a := c) one_ne_zero, rank_sylvester (φ.app c) ((cohMap g).app c)]

end FormsAsCovers.Summit.Robustness.Exact
