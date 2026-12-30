import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexRows

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset Filter Topology Transport Transport.Frame Products
open GenericFibreTheory.Rational hiding pre
open Language.Thick (coh)
open Products.Rough (HasLengths ex dm)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [GaussianFoundations.Laurent.OpField K] {d : ℕ} {𝔹 : Axes 𝒜 d} {a : G}

variable {N : ℕ} {η : ℝ}

theorem excess_generated_le_pow_mul {F : Type} [GaussianFoundations.Laurent.OpField F] {M : GrMod 𝒜 (ModuleCat.{0} Fᵐᵒᵖ)} [HasLengths M] (𝔸 : Axes 𝒜 d) (I : Products.GradedSubmodules M)
    (l : ex ⊤ (I.1 ((d + 1) • 𝔸.h)) ≤ η) (reg : ∀ n ∈ Set.Icc 1 N, Rough.submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) (n • 𝔸.h) ≤ η) {n a} (m : n ≤ N) (e : n • 𝔸.h + (d + 1) • 𝔸.h = a) :
    ex ⊤ (I.1 a) ≤ (d + 2) ^ n * η := by
  induction n generalizing a with
  | zero => obtain rfl := (by module : (d + 1) • 𝔸.h = _).trans e; simpa
  | succ n ih =>
  subst e
  refine (Products.Rough.top_le (z := 𝔸.cen) 𝔸.mem ⊤ _ _).trans ((add_le_add (reg _ ⟨by omega, m⟩) (sum_le_card_nsmul _ _ _ fun j _ =>
    (Rough.ex_mono le_rfl (I.2 ..)).trans (ih (a := (n + 1) • 𝔸.h + d • 𝔸.h) (by omega) (by module)))).trans ?_)
  have := le_mul_of_one_le_left ((Products.Rough.ex_nonneg ..).trans l) (one_le_pow₀ (n := n) (show (1 : ℝ) ≤ d + 2 by linarith))
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; push_cast; linarith only [this]

open Ranks in
theorem irreg_third {A F Q : 𝔹.Mod Kᵐᵒᵖ} {i : A ⟶ F} {q : F ⟶ Q} (t : IsTri i q) (y : irreg F a = 0) : irreg Q a ≤ irreg A a + (len ((coh 0 A).obj a) - rank ((cohMap i).app a)) := by
  have : irreg Q a ≤ irreg A a + len ((coh (-1) Q).obj a) := by
    refine hasSum_le (fun j => ?_) (hasSum_irreg ..) (((Equiv.addRight 1).hasSum_iff.2 (hasSum_irreg A a)).add (hasSum_ite_eq (-1 : ℤ) _))
    obtain rfl | p := eq_or_ne j 0
    · simp [len_nonneg]
    obtain rfl | q := eq_or_ne j (-1)
    · simp
    simpa [p, q, show j + 1 ≠ 0 by omega, Language.Thick.len_coh] using ENNReal.toReal_mono (Large.cohomologyLength_ne_top₂ A.2 a (j + 1))
      (by simpa [homologyLength_eq_zero_of_irreg_eq_zero y p] using Large.cohomologyLength_le_add (FinPart.isExt_iff.1 t.isExt).rot a j : Q.obj.hl a j ≤ _)
  obtain ⟨u, k⟩ := t.inv
  obtain ⟨v, l⟩ := k.inv
  linarith only [this, len_tri k a, len_tri l a, len_shift (X := Q) (a := a) (-1), (rank_le_src ((cohMap v).app a)).trans_eq ((len_shift _).trans (len_eq_zero (homologyLength_eq_zero_of_irreg_eq_zero y (by simp))))]

theorem escape_le (𝔸 : Axes 𝒜 d) {M M' : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (f : M ⟶ M') (pos : 0 ≤ η) (zero : ∀ n ≤ d + 1, f.app (n • 𝔸.h) = 0)
    (reg : ∀ n ∈ Icc 1 N, Ranks.koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ η) {n} (l : n ≤ N) : rank (f.app (n • 𝔸.h)) ≤ (d + 2) ^ N * η := by
  obtain le | le := le_total n (d + 1)
  · rw [zero n le, rank_zero]; positivity
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  have e a : ex ⊤ ((Rough.pre ((rowModuleFunctor _ _).map f) ⊥).1 a) = rank (f.app a) := (Rough.ex_map _ ⊤ ⊥).symm.trans ((congrArg dm (Submodule.map_top _)).trans (Rough.length_range_rowModule_map f a))
  rw [← e]
  exact (excess_generated_le_pow_mul (N := N) (n := n) 𝔸 _ (by rwa [e, zero _ le_rfl, rank_zero]) (fun n m => Rough.koszulDefect_top_rowModule.trans_le (reg n (mem_Icc.2 m))) (by omega) (add_smul ..).symm).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) pos)

theorem exists_cospan {A F M M' : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (p : F ⟶ M) [Epi p] (g : F ⟶ M') (φ : A ⟶ F) (k) (e : k ≫ φ = kernel.ι p) : ∃ (T : _) (u : M ⟶ T) (v : M' ⟶ T), p ≫ u = g ≫ v ∧ ∀ a,
    isoError (u.app a) ≤ len (M.obj a) + len (M'.obj a) - 2 * rank (g.app a) + rank (φ.app a ≫ g.app a) ∧ isoError (v.app a) ≤ rank (φ.app a ≫ g.app a) := by
  obtain ⟨u, comm⟩ : ∃ u, p ≫ u = g ≫ cokernel.π (φ ≫ g) := ⟨_, Abelian.comp_epiDesc _ _ (by rw [← e, Category.assoc, ← Category.assoc φ, cokernel.condition, comp_zero])⟩
  refine ⟨_, u, cokernel.π _, comm, fun a => ?_⟩
  have h₁ : rank (g.app a ≫ (cokernel.π (φ ≫ g)).app a) ≤ rank (u.app a) := by rw [← GrMod.comp_app, ← comm]; exact rank_comp_le_right ..
  have h₂ : len ((cokernel (φ ≫ g)).obj a) = len (cokernel (φ.app a ≫ g.app a)) := len_congr (PreservesCokernel.iso (GrMod.eval _ _ a) (φ ≫ g))
  have h₃ := rank_sylvester (g.app a) ((cokernel.π (φ ≫ g)).app a)
  rw [isoError_eq, isoError_eq]
  constructor <;> linarith only [h₁, h₂, h₃, rank_of_epi ((cokernel.π (φ ≫ g)).app a), len_cokernel (φ.app a ≫ g.app a)]

open Ranks RamanujanBound.Descent Real in
open FormsAsCovers.Shear (sec) in
theorem kill_part [NeZero d] [Module ℝ G] [Algebra ℚ Kᵐᵒᵖ] {R : Language.Rich 𝔹} {h n b C} {σ : Stability (𝔹.Mod Kᵐᵒᵖ)} (w : IsWindow R h (n + 1) b N C σ) (big : d ≤ n) {A F Q : 𝔹.Mod Kᵐᵒᵖ}
    (ray : ∀ k : ℕ, irreg F (k • h) = 0) {i : A ⟶ F} {q : F ⟶ Q} (t : IsTri i q) (low : σ.below (1 / 5) A) (band : σ.Between (-(1 / 2)) (1 / 5) Q) {M} {p : coh 0 F ⟶ M}
    (fac : ∀ c, (n + 1) • h - c ∈ R.nef → ∃ u, (factorThruImage p).app c ≫ u = (cohMap q).app c) {y : Axes.Form 𝒜} (dom : Dom R ((2 * C)⁻¹ • h) y.g)
    (z : p.app (n • h) ≫ M.act _ (n • h + y.g) y.x = 0) : sec y.cen y.g Q = 0 := by
  have := pi_gt_three; have := w.one_le; have := w.order; have nef := w.ample.nef
  have above := (((w.turns (by positivity) dom).mono (ε' := 1 / 2) (by field_simp; rfl)).above band.1).mono (θ := -2)
  obtain ⟨k, e⟩ := fac (n • h + y.g) (by convert (dom.of_le nef (inv_le_one_of_one_le₀ (by linarith))).2 using 1; module)
  obtain ⟨ι, act⟩ := exists_twist Q (rfl : n • h + y.g = _)
  have z : (coh 0 F).act (n • h) (n • h + y.g) y.x ≫ (factorThruImage p).app _ = 0 :=
    zero_of_comp_mono ((image.ι p).app _) (by rw [Category.assoc, ← GrMod.comp_app, image.fac, p.comm, z])
  have z : (cohMap (q ≫ sec y.cen y.g Q)).app (n • h) = 0 := zero_of_comp_mono ι.hom <| by
    rw [cohMap_comp, GrMod.comp_app, Category.assoc, act, ← (cohMap q).comm, ← e]; exact ((reassoc_of% z) k).trans zero_comp
  obtain ⟨O, j, z, -, small⟩ := w.factor (η := 0) (q ≫ sec y.cen y.g Q) (w.above_of fun k _ _ l => homologyLength_eq_zero_of_irreg_eq_zero (ray k) l.ne).mono above (fun k _ => (ray k).le) <| by
    have eq a : ex ⊤ ((Rough.pre ((rowModuleFunctor _ _).map (cohMap (q ≫ sec y.cen y.g Q))) ⊥).1 a) = rank ((cohMap (q ≫ sec y.cen y.g Q)).app a) :=
      (Rough.ex_map _ ⊤ ⊥).symm.trans ((congrArg dm (Submodule.map_top _)).trans (Rough.length_range_rowModule_map _ a))
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' big
    rw [← eq, add_assoc, add_smul]
    refine (Rough.top_le (z := w.ample.axes.cen) w.ample.axes.mem ⊤ _ _).trans (add_nonpos (Rough.koszulDefect_top_rowModule.trans_le ((defect_coh_le_of_irreg_le (η := 0) fun j _ => by
      rw [w.ample.axes_h, ← add_smul, ray]).trans_eq (mul_zero _))) (sum_nonpos fun j _ => (Rough.ex_mono le_rfl ((Rough.pre _ ⊥).2 ..)).trans ((eq _).trans_le ?_)))
    rw [w.ample.axes_h, ← add_smul, add_tsub_cancel_right, z, rank_zero]
  have := (tri_cone j).isIso_left.2 (σ.isZero_of_mass (small.trans_eq (mul_zero _)))
  exact t.cancel_right ((low.shift 1 (θ := -2)).perp above) ((zero_of_epi_comp j z).trans comp_zero.symm)

open Ranks in
theorem exists_third (d N₀ : ℕ) [NeZero d] {C : ℝ} (one : 1 ≤ C) : ∃ (q : ℕ) (D : ℝ), ∀ (l : Case d) (𝔸) [Same l.𝔸 𝔸] {a b ε} {σ : Stability (l.𝔸.Mod l.c.R)} {A F W : l.𝔸.Mod l.c.R} {M}
    (φ : M ⟶ coh 0 F) [Mono φ], IsWindow l.A 𝔸.h a b N₀ C σ → (∀ n : ℕ, irreg F (n • 𝔸.h) = 0) → ∀ T : Ranks.Sub σ (At _ _ (a • 𝔸.h)) (Q := F) (φ.app (a • 𝔸.h)),
    Spans σ (At _ _ (a • 𝔸.h)) T.w → IsExt T.A A W → σ.mass W ≤ σ.mass (σ.lo (-(1 / 2)) T.Z) → 0 ≤ ε → (∀ n ∈ Icc 1 q, Ranks.koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ ε) → ∀ n ∈ Icc 1 N₀,
      irreg A (n • 𝔸.h) ≤ D * ε ∧ len ((coh 0 A).obj (n • 𝔸.h)) ≤ rank (φ.app (n • 𝔸.h)) + D * ε := by
  obtain ⟨_, -, q₁, C₁, one₁, near⟩ := Ranks.exists_near d N₀.succ_pos
  obtain ⟨q₂, clean⟩ := exists_clean d q₁
  have := cost_twist_constant_pos d N₀
  refine ⟨q₁, 16002 * (cost d N₀ * C * (C * C₁)) + C₁, fun l 𝔸 _ a b ε σ A F W M φ _ w ray T s third light ε0 flaws n m => ?_⟩
  have nef := w.ample.nef; have order := w.order
  obtain ⟨O, j, o, q, inside, -, near⟩ := near l 𝔸 w.ample φ (clean l w.ample fun n _ _ l => homologyLength_eq_zero_of_irreg_eq_zero (ray n) l.ne)
  replace near n (m : n ∈ Icc 1 N₀) := near ε (fun n m => ⟨flaws n m, (rank_of_mono (φ.app _)).ge.trans (le_add_of_nonneg_right ε0)⟩) n (Icc_subset_Icc_right N₀.le_succ m)
  have above {W : l.𝔸.Mod l.c.R} (x : Clean l.A (N₀.succ • 𝔸.h) 0 W.obj) := w.above_of fun n m => x (nef_sub nef ((mem_Icc.1 m).2.trans N₀.le_succ))
  obtain ⟨_, x, y, first, second⟩ := w.span_near T s j (inside _ (nef_sub nef)) (above o).mono (above q) (fun n m => (near n m).1) (near _ (mem_Icc.2 (by omega))).2
  have le := (mem_Icc.1 m).2
  have h₁ := w.row_le le (RamanujanBound.Descent.cone x); have h₂ := w.row_le le (RamanujanBound.Descent.cone y); have h₃ := w.row_le le W
  grw [first] at h₁; grw [(le_add_of_nonneg_right (σ.mass_nonneg _)).trans second] at h₂; grw [light, (le_add_of_nonneg_left (σ.mass_nonneg _)).trans second] at h₃
  obtain ⟨k₁, k₂⟩ : irreg O (n • 𝔸.h) ≤ C₁ * ε ∧ len ((coh 0 O).obj (n • 𝔸.h)) ≤ rank (φ.app (n • 𝔸.h)) + C₁ * ε := near n m
  constructor
  · linarith only [h₁, h₂, h₃, k₁, (irreg_near (RamanujanBound.Descent.ext_cone x) (n • 𝔸.h)).2, (irreg_near (RamanujanBound.Descent.ext_cone y) (n • 𝔸.h)).1,
      (irreg_near third (n • 𝔸.h)).1, show 0 ≤ cost d N₀ * C * (C * (C₁ * ε)) by positivity]
  · linarith only [h₁, h₂, h₃, k₂, (abs_le.1 (len_near (RamanujanBound.Descent.ext_cone x) (n • 𝔸.h))).2, (abs_le.1 (len_near (RamanujanBound.Descent.ext_cone y) (n • 𝔸.h))).1,
      (abs_le.1 (len_near third (n • 𝔸.h))).1]

open Ranks in
set_option maxHeartbeats 400000 in
theorem exists_rounded (d N₀ : ℕ) [NeZero d] {n₀} (big : d ≤ n₀) {C : ℝ} (one : 1 ≤ C) : ∀ᶠ N : ℕ in atTop, ∀ 
    {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [GaussianFoundations.Laurent.OpField K]
    [Module ℝ G] [Algebra ℚ Kᵐᵒᵖ] {𝔹 : Axes 𝒜 d} {R : Language.Rich 𝔹} (𝔸) [Same 𝔹 𝔸] {b η}
    {σ : Stability (𝔹.Mod Kᵐᵒᵖ)} {F : 𝔹.Mod Kᵐᵒᵖ} {M} (p : coh 0 F ⟶ M), IsWindow R 𝔸.h (n₀ + 1) b N₀ C σ → (∀ a, Epi (p.app a)) → (∀ c ∈ R.nef, irreg F c = 0) →
    (∀ n ∈ Icc 1 N, Ranks.koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ η) → ∃ A Q, IsExt A F Q ∧ σ.below (1 / 5) A ∧ σ.Between (-(1 / 2)) (1 / 5) Q ∧
      (∀ y : Axes.Form 𝒜, Dom R ((2 * C)⁻¹ • 𝔸.h) y.g → M.act (n₀ • 𝔸.h) (n₀ • 𝔸.h + y.g) y.x = 0 → FormsAsCovers.Shear.sec y.cen y.g Q = 0) ∧
      ∃ (T : _) (u : M ⟶ T) (v : coh 0 Q ⟶ T), (∃ g, p ≫ u = g ≫ v) ∧
        ∀ n ∈ Icc 1 N₀, isoError (u.app (n • 𝔸.h)) ≤ N * η ∧ isoError (v.app (n • 𝔸.h)) ≤ N * η ∧ irreg Q (n • 𝔸.h) ≤ N * η := by
  obtain ⟨q₁, D, near⟩ := exists_third d N₀ one
  have := weight_pos d
  obtain ⟨E, e₁, e₂⟩ := exists_ge_ge D ((d + 2) ^ N₀)
  filter_upwards [eventually_ge_atTop (q₁ + N₀ + d + 2), tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 * (E * (1 + weight d)))] with N l₀ l₁ G B S K _ _ _ _ _ 𝒜 _ _ _ _ 𝔹 R 𝔸 _ b η σ F M p w onto reg flaws
  have nef := w.ample.nef; have order := w.order
  have ray (k : ℕ) := reg (k • 𝔸.h) (nsmul_mem nef k)
  have f : σ.Between (-(1 / 5)) (1 / 5) F := ⟨w.above_of fun k _ _ l => homologyLength_eq_zero_of_irreg_eq_zero (ray k) l.ne,
    σ.mass_hi_eq_zero.1 ((σ.mass_nonneg _).antisymm' ((w.hi_le fun k _ => pos_le_irreg.trans_eq (ray k)).trans_eq (mul_zero _)))⟩
  have short := shortExact_kernel (factorThruImage p)
  have pos := Ranks.koszulHomologyLength_nonneg₂.trans (flaws 1 (mem_Icc.2 (by omega)))
  obtain ⟨ε, ε0, total, flaws⟩ : ∃ ε ≥ 0, 3 * (E * ε) ≤ N * η ∧ ∀ n ∈ Icc 1 (q₁ + N₀), Ranks.koszulHomologyLength₃ 𝔸 (kernel (factorThruImage p)) (n • 𝔸.h) ≤ ε :=
    ⟨(1 + weight d) * η, by positivity, by grw [← l₁]; linarith only, fun n m => (koszulHomologyLength_shortExact_le short).2.2.trans <| by
      grw [defect_coh_le_of_irreg_le (η := 0) fun j _ => by rw [← add_smul, ray], (defect_le_add_of_isoError_le (η := 0) (image.ι p) fun j _ => by rw [isoError_eq, rank_of_mono, len_image_obj, rank_of_epi]; linarith only).1,
        flaws n (Icc_subset_Icc_right (by omega) m)]
      linarith only [mul_nonneg this.le pos]⟩
  let φ := kernel.ι (factorThruImage p)
  obtain ⟨T, s⟩ := (w.isRow (nef_sub nef order.2.1)).exists_span w.complete f.mono (φ.app ((n₀ + 1) • 𝔸.h))
  have cut := σ.isCut (-(1 / 2)) T.Z
  let g := T.q ≫ σ.hiπ (-(1 / 2)) T.Z
  have zero {c} (m : (n₀ + 1) • 𝔸.h - c ∈ R.nef) : φ.app c ≫ (cohMap g).app c = 0 := by
    have : φ.app c ≫ (cohMap T.q).app c = 0 := (w.clean T.above.mono).zero_earlier w.ample (by omega) (φ ≫ cohMap T.q) (nef_sub nef order.2.1) T.kill m
    rw [cohMap_comp, GrMod.comp_app, reassoc_of% this, zero_comp]
  obtain ⟨A, i, t⟩ := IsTri.cocone g
  have third := (T.tri.octahedral_cocone cut.1 t).choose_spec.choose_spec.1.isExt
  have low : σ.below (1 / 5) A := third.below₂ T.below cut.2.mono
  have band := (T.inPhaseInterval_sub_and_quotient f.mono).2.2.between_hi (-(1 / 2))
  have : Epi p := ⟨fun _ _ e => GrMod.hom_ext fun a => (cancel_epi (p.app a)).1 (congrArg (·.app a) e)⟩
  obtain ⟨_, u, v, comm, k⟩ := exists_cospan p (cohMap g) φ _ (kernelFactorThruImage_inv_comp_ι p)
  refine ⟨A, _, t.isExt, low, band, fun y dom z => kill_part w (p := p) big ray t low band
    (fun c m => have := (shortExact_app short c).epi_g; (shortExact_app short c).exact.desc' _ (zero m)) dom (by rw [z, comp_zero]),
    _, u, v, ⟨_, comm⟩, fun n m => ?_⟩
  obtain ⟨a₁, a₂⟩ : irreg A (n • 𝔸.h) ≤ D * ε ∧ len ((coh 0 A).obj (n • 𝔸.h)) ≤ rank (φ.app (n • 𝔸.h)) + D * ε :=
    near ⟨R, ⟨Kᵐᵒᵖ⟩⟩ 𝔸 φ w ray T s third le_rfl ε0 (fun n m => flaws n (Icc_subset_Icc_right le_self_add m)) n m
  grw [e₁] at a₁ a₂
  have a₃ : rank (φ.app (n • 𝔸.h) ≫ (cohMap g).app _) ≤ E * ε :=
    (escape_le 𝔸 (φ ≫ cohMap g) ε0 (fun _ _ => zero (nef_sub nef)) (fun n m => flaws n (Icc_subset_Icc_right le_add_self m)) (mem_Icc.1 m).2).trans (mul_le_mul_of_nonneg_right e₂ ε0)
  have fc := ray n
  generalize n • 𝔸.h = c at fc a₁ a₂ a₃ ⊢
  specialize k c
  have l := len_short short c
  rw [len_image_obj, rank_of_epi, ← rank_of_mono (φ.app c)] at l
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [total, a₁, a₂, a₃, k.1, k.2, l, len_tri t c, coker_le t c, irreg_third t fc, rank_le_src ((cohMap i).app c), irreg_nonneg A c,
    len_le_irreg (X := A) (a := c) one_ne_zero, rank_sylvester (φ.app c) ((cohMap g).app c)]

end FormsAsCovers.Summit.Robustness.Values
