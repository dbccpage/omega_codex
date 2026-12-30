import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.StandardConditionCuts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.KoszulHomologyLength

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp coneObj)
open Rate.Roof (Rows Row toRows isIso_toRows serreQuotientRank serreQuotientRank_eq serreQuotientRank_map serreQuotientRank_le_tgt serreQuotientRank_comp_mono free exists_desc ofCycles homologyMap_ofCycles good_free exists_kill)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {a b : G}

section
variable {U V W : Serre.Quot (BigLength.null R)} {M N : ModuleCat.{0} R}

theorem serreQuotientRank_mono {f : U ⟶ W} {g : V ⟶ W} (h : f ≫ cokernel.π g = 0) : serreQuotientRank f ≤ serreQuotientRank g := by
  rw [← kernel.lift_ι _ f h, serreQuotientRank_comp_mono, serreQuotientRank_eq _ _ (Abelian.image.fac g)]; exact serreQuotientRank_le_tgt _

theorem exists_map (φ : (toQuot R).obj M ⟶ V) : ∃ (N : _) (f : M ⟶ N) (e : V ≅ (toQuot R).obj N), φ ≫ e.hom = (toQuot R).map f := by
  obtain ⟨N, rfl⟩ := toQuot_surjective V
  obtain ⟨Z, f, s, _, e⟩ := exists_fraction φ
  exact ⟨Z, f, asIso ((toQuot R).map s), e⟩

theorem toQuot_eq_zero {f : M ⟶ N} : (toQuot R).map f = 0 ↔ erank f = 0 := by
  rw [← serreQuotientRank_map]; generalize (toQuot R).map f = f
  obtain ⟨I, e⟩ := toQuot_surjective (image f)
  rw [serreQuotientRank, ← e]; refine .trans ?_ (Serre.isZero_q (BigLength.null R))
  rw [show (Serre.q _).obj I = _ from e]
  exact ⟨fun h => .of_mono_eq_zero (image.ι f) (image.ι_zero' h), fun h => eq_zero_of_image_eq_zero (h.eq_of_src ..)⟩

theorem exists_cover [Algebra ℚ R] {X : 𝔸.Large R} {V} (γ : V ⟶ (Row 𝔸 R a 0).obj X) : ∃ (P : _) (u : P ⟶ X),
    (∀ {W} (π : _ ⟶ W), (Row 𝔸 R a 0).map u ≫ π = 0 → γ ≫ π = 0) ∧
    ∀ {b}, (∀ n : ℕ, 𝔸.Good (Grand.selfMod 𝒜) (b - a + n • 𝔸.h)) →
      ∀ {W} (π : _ ⟶ W), (∀ s ∈ 𝒜 (b - a), γ ≫ ((Rows 𝔸 R 0).obj X).act a b s ≫ π = 0) → (Row 𝔸 R b 0).map u ≫ π = 0 := by
  obtain ⟨K, sat, ⟨i⟩⟩ := X.exists_saturated
  let θ := toRows 𝔸 R 0
  obtain ⟨q, _, com⟩ : ∃ q : (K.cycles 0).map (toQuot R) ⟶ (Rows 𝔸 R 0).obj X, Epi (q.app a) ∧ ∀ {M} (f : M ⟶ _),
      θ.app _ ≫ (Rows 𝔸 R 0).map ((𝔸.Q R).map (ofCycles f) ≫ i.inv) =
        (GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map (HomologicalComplex.singleObjHomologySelfIso _ 0 M).hom ≫ (GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map f ≫ q := by
    refine ⟨(GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map (K.homologyπ 0) ≫ θ.app K ≫ (Rows 𝔸 R 0).map i.inv, ?_, fun f => ?_⟩
    · have := isIso_toRows (sat a) 0
      exact epi_comp ((toQuot R).map ((GrMod.eval 𝒜 _ a).map (K.homologyπ 0))) ((θ.app K).app a ≫ (Row 𝔸 R a 0).map i.inv)
    rw [Functor.map_comp]; refine (θ.naturality_assoc (ofCycles f) _).symm.trans ?_
    simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map, homologyMap_ofCycles]
    exact GrMod.hom_ext fun _ => by simp only [GrMod.comp_app, Functor.map_comp, Category.assoc]
  obtain ⟨N, φ, e, eq⟩ := exists_map (q.app a ≫ cokernel.π γ)
  obtain ⟨f, ef⟩ := exists_desc (M := K.cycles 0) (kernel.ι φ)
  let ι {b} (s : 𝒜 (b + -a)) : kernel φ ⟶ (free 𝒜 (kernel φ) a).obj b := ModuleCat.ofHom
    { toFun v := v ⊗ₜ s, map_add' _ _ := TensorProduct.add_tmul .., map_smul' _ _ := rfl }
  have act {b} (s : 𝒜 (b + -a)) : (toQuot R).map (ι s) ≫ (toQuot R).map (f.app b) ≫ q.app b = (toQuot R).map (kernel.ι φ) ≫ q.app a ≫ ((Rows 𝔸 R 0).obj X).act a b s := by
    rw [← q.comm, ← Functor.map_comp_assoc]
    exact ((toQuot R).congr_map (g := kernel.ι φ ≫ (K.cycles 0).act a b s) (ConcreteCategory.hom_ext _ _ (ef b · s)) =≫ _).trans (Functor.map_comp_assoc ..)
  refine ⟨_, (𝔸.Q R).map (ofCycles f) ≫ i.inv, fun π h => ?_, fun {b} good _ π h => ?_⟩
  · have z : ((toQuot R).map (f.app a) ≫ q.app a) ≫ π = 0 := zero_of_epi_comp ((GrMod.mapCoefficientsFunctor 𝒜 (toQuot R) ⋙ GrMod.eval 𝒜 _ a).map
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (free 𝒜 (kernel φ) a)).hom) <|
        (Category.assoc ..).symm.trans ((GrMod.congr_app (com f) a =≫ π).symm.trans ((Category.assoc ..).trans ((_ ≫= h).trans comp_zero)))
    have one := act (b := a) ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩ =≫ π
    rw [Category.assoc, z, comp_zero, GrMod.act_one, Category.comp_id, Category.assoc] at one
    have : Epi ((ShortComplex.mk _ _ (kernel.condition φ)).map (toQuot R)).g := by change Epi ((toQuot R).map φ); rw [← eq]; infer_instance
    obtain ⟨d, k⟩ := ((ShortComplex.exact_kernel φ).map (toQuot R)).desc' _ one.symm
    rw [← (cancel_epi (q.app a)).1 (Eq.trans (b := (toQuot R).map φ ≫ d) (by rw [← eq, Category.assoc, Category.assoc]) k), cokernel.condition_assoc, zero_comp]
  have := isIso_toRows (good_free (kernel φ) good) 0
  obtain ⟨N', ψ, e', eq'⟩ := exists_map (((toQuot R).map (f.app b) ≫ q.app b) ≫ π)
  have null (s : 𝒜 (b + -a)) : erank (ι s ≫ ψ) = 0 := toQuot_eq_zero.1 <| by
    rw [Functor.map_comp, ← eq', ← Category.assoc, ← Category.assoc _ _ π, act, Category.assoc _ _ π, Category.assoc _ _ π,
      ← cokernel.π_desc _ _ (h s (by simpa [sub_eq_add_neg] using s.2)), ← Category.assoc (q.app a), (Iso.eq_comp_inv _).2 eq]
    simp only [Category.assoc]; rw [← Functor.map_comp_assoc, kernel.condition, Functor.map_zero, zero_comp]
  have z : erank ψ = 0 := le_zero_iff.1 <| le_trans (moduleLength_mono (show ψ.hom.range ≤ ⨆ s, (ι s ≫ ψ).hom.range by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul v s => exact Submodule.mem_iSup_of_mem s ⟨v, rfl⟩
    | add x y h k => exact ψ.hom.map_add x y ▸ add_mem h k)) ((moduleLength_iSup_le _).trans (ENNReal.tsum_eq_zero.2 null).le)
  exact zero_of_epi_comp ((θ.app _).app b) ((Category.assoc ..).symm.trans ((GrMod.congr_app (com f) b =≫ π).trans ((Category.assoc ..).trans
    ((_ ≫= zero_of_comp_mono _ (eq'.trans (toQuot_eq_zero.2 z))).trans comp_zero))))

theorem exists_free [Algebra ℚ R] (good : ∀ n : ℕ, 𝔸.Good (Grand.selfMod 𝒜) (b - a + n • 𝔸.h)) {X : 𝔸.Large R} {V} (γ : V ⟶ (Row 𝔸 R a 0).obj X) : ∃ (P : _) (u : P ⟶ X),
    (∀ {W} (π : _ ⟶ W), (Row 𝔸 R a 0).map u ≫ π = 0 → γ ≫ π = 0) ∧
    ∀ {W} (π : _ ⟶ W), (∀ s ∈ 𝒜 (b - a), γ ≫ ((Rows 𝔸 R 0).obj X).act a b s ≫ π = 0) → (Row 𝔸 R b 0).map u ≫ π = 0 :=
  let ⟨P, u, first, last⟩ := exists_cover γ; ⟨P, u, first, last good⟩

theorem desc_zero {X Y Z : 𝔸.Large R} {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) {v : V ⟶ (Row 𝔸 R a 0).obj Y} {p : _ ⟶ W} (x : v ≫ (Row 𝔸 R a 0).map g = 0)
    (y : (Row 𝔸 R a 0).map f ≫ p = 0) : v ≫ p = 0 :=
  let ⟨_, ε, _, w, k⟩ := ((Ordinary.operation 𝔸 R []).exact_rows 0 t a).exact_up_to_refinements v x
  zero_of_epi_comp ε ((Category.assoc ..).symm.trans ((k =≫ _).trans ((Category.assoc ..).trans ((w ≫= y).trans comp_zero))))

theorem hrank_eq_zero {X Y : 𝔸.Large R} {f : X ⟶ Y} {j} : hrank f a j = 0 ↔ (Row 𝔸 R a j).map f = 0 := by
  rw [Rate.Roof.hrank_eq]
  generalize (Row 𝔸 R a j).map f = φ; generalize (Row 𝔸 R a j).obj X = U at φ
  obtain ⟨M, rfl⟩ := toQuot_surjective U
  obtain ⟨N, g, e, k⟩ := exists_map φ
  rw [← serreQuotientRank_comp_mono φ e.hom, k, serreQuotientRank_map, ← toQuot_eq_zero, ← k, Preadditive.IsIso.comp_right_eq_zero]

end

section
variable [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸} {h c d : G} {b : ℕ}

theorem Clean.zero_large {X : 𝔸.Large R} (x : Clean A ((r + 2) • b • h) 0 X) (ample : IsAmple A h) (one : 1 ≤ b) {M} (v : M ⟶ (Rows 𝔸 R 0).obj X) (l : b • h - c ∈ A.nef)
    (z : v.app c = 0) (m : c - d ∈ A.nef) : v.app d = 0 := by
  have step {c g} (l : b • h - (c + g) ∈ A.nef) (z : v.app (c + g) = 0) (m : g ∈ A.nef) (d : h - g ∈ A.nef) : v.app c = 0 := by
    obtain ⟨P, u, first, last⟩ := exists_free (X := X) (b := c + g) (fun n => A.good (by simpa using add_mem m (nsmul_mem A.mem n))) (v.app c)
    obtain ⟨s, e, no⟩ := A.sections m
    have k := hrank_eq_zero.2 <| (Category.comp_id _).symm.trans <| last (𝟙 _) fun s _ => by rw [← reassoc_of% v.comm, z]; simp
    have := hrank_earlier (a := c) (Tests.Mods.covers_ofFn no X) (List.forall_mem_ofFn_iff.2 e) (fun k p => x <| by
      convert add_mem (add_mem l (nef_sub (n := r + 2) m (p.trans (by simp)))) (nsmul_mem (add_mem d (nef_sub ample.nef one)) (r + 1)) using 1; module) u
      (η := 0) fun _ _ => by grw [comp_times, hrank_comp_le_right (P.times ..), hrank_twist, k]
    exact (Category.comp_id _).symm.trans (first _ ((Category.comp_id _).trans (hrank_eq_zero.1 (by simpa using this))))
  obtain ⟨n, dom, pos⟩ := (tendsto_natCast_atTop_atTop.eventually ((ample.eventually (c - d)).and (eventually_gt_atTop 0))).exists
  obtain ⟨k, u, small, e⟩ : ∃ k ∈ A.nef, h - k ∈ A.nef ∧ n • k = c - d := ⟨(n : ℝ)⁻¹ • (c - d), A.nef.smul_mem (by positivity) m,
    inv_smul_smul₀ pos.ne' h ▸ (dom.smul (inv_pos.2 pos).le).2, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ pos.ne']⟩
  rw [← sub_sub_cancel c d, ← e]; clear e dom pos
  induction n with
  | zero => rwa [zero_smul, sub_zero]
  | succ n ih =>
    have e : c - (n + 1) • k + k = c - n • k := by module
    exact step (by rw [e, ← sub_add]; exact add_mem l (nsmul_mem u n)) (by rwa [e]) u small

theorem Clean.zero_earlier {X : 𝔸.Mod R} (x : Clean A ((r + 2) • b • h) 0 X.obj) (ample : IsAmple A h) (one : 1 ≤ b) {M} (v : M ⟶ coh 0 X) (l : b • h - c ∈ A.nef)
    (z : v.app c = 0) (m : c - d ∈ A.nef) : v.app d = 0 :=
  ObjectProperty.hom_ext _ (x.zero_large ample one ((GrMod.mapCoefficientsFunctor 𝒜 (isFinite R).ι).map v) l (congrArg (·.hom) z) m)

end

variable {M N : GrMod 𝒜 (Spaces R)} {η : ℝ} {p q n : ℕ}

theorem rank_le_of_zero {U V W : Spaces R} {f : U ⟶ W} {g : V ⟶ W} (e : f ≫ cokernel.π g = 0) : rank f ≤ rank g := by
  linarith [rank_add_rank_le e, rank_of_epi (cokernel.π g), len_cokernel g]

theorem rank_cokernel (f : M ⟶ N) (a) : rank ((cokernel.π f).app a) = len (N.obj a) - rank (f.app a) :=
  eq_sub_of_add_eq' (len_of_exact ((GrMod.exact_iff _).1 (ShortComplex.exact_cokernel f) a)).symm

theorem defect_coh_le_of_irreg_le {𝔸' : Axes 𝒜 r} [Same 𝔸' 𝔸] {X : 𝔸'.Mod R} (l : ∀ k < r + 2, irreg X (a + k • 𝔸.h) ≤ η) : koszulHomologyLength₃ 𝔸 (coh 0 X) a ≤ 2 ^ (r + 1) * (r + 2) * η := by
  grw [defect_coh_le_sum_irreg, sum_le_card_nsmul _ _ η fun k m => l k (mem_range.1 m)]; simp [mul_assoc]

theorem rank_up (f : M ⟶ N) (big : r < p) (reg : ∀ k ∈ Icc 1 q, koszulHomologyLength₃ 𝔸 M (k • 𝔸.h) ≤ η) (l : rank (f.app (p • 𝔸.h)) ≤ η) (u : p ≤ n) (v : n ≤ q) :
    rank (f.app (n • 𝔸.h)) ≤ (r + 2) ^ q * η := by
  have pos := (rank_nonneg _).trans l
  have one : (1 : ℝ) ≤ r + 2 := by norm_cast; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one v) pos)
  induction n, u using Nat.le_induction with
  | base => exact l.trans (le_mul_of_one_le_left pos (one_le_pow₀ one))
  | succ n u ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (big.le.trans u)
    have := rank_app_le_mul_add_koszulHomologyLength (𝔸 := 𝔸) (c := k • 𝔸.h) f
    rw [← add_smul, ← add_smul, ← add_assoc] at this
    grw [this, ih (by omega), reg k (mem_Icc.2 (by omega)), pow_succ]
    linarith [le_mul_of_one_le_left pos (one_le_pow₀ one (n := k + r))]

theorem rank_down (f : N ⟶ M) (reg : ∀ k < q, koszulHomologyLength₃ 𝔸 M (a + k • 𝔸.h) ≤ η) (l : rank (f.app (a + n • 𝔸.h)) ≤ η) (v : n ≤ q) : rank (f.app a) ≤ (r + 2) ^ q * η := by
  have pos := (rank_nonneg _).trans l
  have one : (1 : ℝ) ≤ r + 2 := by norm_cast; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one v) pos)
  replace reg k (l : k < n) := reg k (l.trans_le v); clear v
  induction n generalizing a with
  | zero => rw [zero_smul, add_zero] at l; simpa
  | succ n ih =>
    grw [rank_earlier (𝔸 := 𝔸), ih (by rwa [add_assoc, ← succ_nsmul']) fun k l => by rw [add_assoc, ← succ_nsmul']; exact reg _ (by omega),
      show koszulHomologyLength₃ 𝔸 M a ≤ η by simpa using reg 0, pow_succ]
    linarith [le_mul_of_one_le_left pos (one_le_pow₀ one (n := n))]

theorem exists_large_hull (r : ℕ) [NeZero r] {a p : ℕ} (le : a ≤ p) : ∃ b ≥ p, ∀ (i : Frame.Case r) {h}, IsAmple i.A h → ∀ {X : i.𝔸.Large i.c.R} {Z} (φ : Z ⟶ (Rows _ _ 0).obj X),
    Clean i.A ((r + 2) • b • h) 0 X → serreQuotientRank (φ.app (b • h)) ≠ ∞ → ∃ (O : i.𝔸.Mod i.c.R) (j : O.obj ⟶ X), Clean i.A (p • h) 0 O.obj ∧
      (∀ n ≤ p, ∀ {T} (w : T ⟶ O.obj), hrank w (n • h) 0 ≤ hrank (w ≫ j) (n • h) 0) ∧
      (∀ {W} (q : X ⟶ W), j ≫ q = 0 → φ.app (a • h) ≫ (Row _ _ (a • h) 0).map q = 0) ∧ (Row _ _ (b • h) 0).map j ≫ cokernel.π (φ.app (b • h)) = 0 := by
  obtain ⟨b, pb, _, -, range⟩ := exists_range r p
  refine ⟨b, pb, fun i h ample X Z φ clean fin => ?_⟩
  obtain ⟨τ, k⟩ := range i ample
  have good {g} (m : g ∈ i.A.nef) (n : ℕ) := i.A.good (add_mem m (nsmul_mem i.A.mem n))
  obtain ⟨P, u, first, last⟩ := exists_free (X := X) (good (nef_sub ample.nef (le.trans pb))) (φ.app (a • h))
  obtain ⟨W, q, zero, same⟩ := exists_kill (Γ := {c | b • h - c ∈ i.A.nef}) (b := b • h) (fun _ m => good m) (cone u)
  obtain ⟨Y, f, t⟩ := IsTri.cocone (toCone u ≫ q)
  obtain ⟨v, e⟩ := t.lift u (by rw [← Category.assoc, (tri_cone u).zero, zero_comp])
  obtain ⟨δ, t₁⟩ := t.inv
  have inj {n} (l : n ≤ b) {T} (w : T ⟶ Y) : hrank w (n • h) 0 ≤ hrank (w ≫ f) (n • h) 0 := by
    grw [hrank_le_comp_add t₁ w, hrank_le_src δ, cohomologyLength_shift₂, zero _ (nef_sub ample.nef l) _ (by omega), add_zero]
  replace last : (Row _ _ (b • h) 0).map f ≫ cokernel.π (φ.app (b • h)) = 0 := desc_zero (tri_cone u)
    ((Functor.map_comp ..).symm.trans (hrank_eq_zero.1 (by rw [← same, Category.assoc, t.zero, hrank_zero])))
    (last _ fun s _ => by rw [← reassoc_of% φ.comm, cokernel.condition, comp_zero])
  obtain ⟨O, j, above, near⟩ := k.low (Y := Y) fun n m => have l := (mem_Icc.1 m).2
    ⟨ne_top_of_le_ne_top (by have := ne_top_of_le_ne_top fin ((Rate.Roof.hrank_eq f ..).trans_le (serreQuotientRank_mono last)); rw [Category.id_comp]; finiteness)
      ((inj l (𝟙 _)).trans (clean.earlier (nsmul_mem ample.nef n) (nef_sub ample.nef l) _)), fun j p => zero₁ t.isExt
      (clean (by rw [smul_smul]; exact nef_sub ample.nef (l.trans (Nat.le_mul_of_pos_left _ (by omega)))) j p) (zero _ (nef_sub ample.nef l) _ (by omega))⟩
  refine ⟨O, j ≫ f, k.clean above.mono, fun n l _ w => ?_, fun q z => first _ ?_, by rw [Functor.map_comp, Category.assoc, last, comp_zero]⟩
  · obtain ⟨d, t⟩ := (tri_cone j).inv
    grw [hrank_le_comp_add t w, hrank_le_src d, cohomologyLength_shift₂, near n l _ (by omega), inj (l.trans pb) (w ≫ j), add_zero, Category.assoc]
  · rw [← Functor.map_comp, ← hrank_eq_zero, ← le_zero_iff, ← e, Category.assoc]
    grw [hrank_comp_le_add (tri_cone j), hrank_le_tgt, near a le 0 one_pos, ← Category.assoc, z]; simp

theorem exists_hull (r : ℕ) [NeZero r] {a p : ℕ} (le : a ≤ p) : ∃ b ≥ p, ∀ (i : Frame.Case r) {h}, IsAmple i.A h → ∀ {X : i.𝔸.Mod i.c.R} {Z} (φ : Z ⟶ coh 0 X),
    Clean i.A ((r + 2) • b • h) 0 X.obj → ∃ (O : _) (j : O ⟶ X), Clean i.A (p • h) 0 O.obj ∧ (∀ n ≤ p, Mono ((cohMap j).app (n • h))) ∧
      φ.app (a • h) ≫ (cohMap (toCone j)).app _ = 0 ∧ (cohMap j).app (b • h) ≫ cokernel.π (φ.app _) = 0 := by
  obtain ⟨b, pb, hull⟩ := exists_large_hull r le
  refine ⟨b, pb, fun i h ample X Z φ clean => ?_⟩
  obtain ⟨O, j, o, inj, first, last⟩ := hull i ample (X := X.obj) ((GrMod.mapCoefficientsFunctor _ (isFinite _).ι).map φ) clean
    ((Rate.Roof.ofReal_rank (φ.app (b • h))).symm.trans_ne ENNReal.ofReal_ne_top)
  let J : O ⟶ X := ObjectProperty.homMk j
  refine ⟨O, J, o, fun n l => (mono_iff_rank _).2 ((rank_le_src _).antisymm ?_), ObjectProperty.hom_ext _ (first _ (FinPart.isTri_iff.1 (tri_cone J)).zero), ?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff (rank_nonneg _), ← hrank_eq, ← cohomologyLength_eq]; exact (inj n l (𝟙 _)).trans_eq (by rw [Category.id_comp]; rfl)
  obtain ⟨d, e⟩ := cokernel.desc' (φ.app (b • h)).hom (cokernel.π (φ.app (b • h))).hom (congrArg (·.hom) (cokernel.condition (φ.app (b • h))))
  exact ObjectProperty.hom_ext _ ((_ ≫= e.symm).trans (((reassoc_of% last) d).trans zero_comp))

theorem zero_of_onto {O O' X : 𝔸.Mod R} {V} {v : V ⟶ (coh 0 X).obj a} {j : O ⟶ X} (i : O' ⟶ O) [Epi ((cohMap i).app a)] (z : v ≫ (cohMap (toCone j)).app a = 0) :
    v ≫ (cohMap (toCone (i ≫ j))).app a = 0 := by
  obtain ⟨T, ε, _, w, k⟩ := (exact_tri (tri_cone j) a).exact_up_to_refinements v z
  refine zero_of_epi_comp ε ?_
  rw [reassoc_of% k, zero_of_epi_comp ((cohMap i).app a) (g := (cohMap j).app a ≫ _) (by simpa using app_comp_app (tri_cone (i ≫ j)) a), comp_zero]

theorem exists_key (r : ℕ) [NeZero r] {a : ℕ} (big : r < a) : ∃ b ≥ a, ∃ ℓ ≥ b, ∃ C : ℝ, ∀ (i : Frame.Case r) {h}, IsAmple i.A h →
    ∀ {X Q : i.𝔸.Mod i.c.R} {Z η} (φ : Z ⟶ coh 0 X) (f : X ⟶ Q), (∀ n ∈ Icc 1 ℓ, irreg Q (n • h) ≤ η) →
    len ((coh 0 Q).obj (a • h)) ≤ rank (φ.app (a • h) ≫ (cohMap f).app _) + η → len ((coh 0 Q).obj (b • h)) ≤ len (Z.obj (b • h)) + C * η ∧
      (Clean i.A (ℓ • h) 0 X.obj → Clean i.A (ℓ • h) 0 Q.obj → len (Z.obj (b • h)) ≤ len ((coh 0 Q).obj (b • h)) + η → ∃ (O : _) (j : O ⟶ X),
        φ.app (a • h) ≫ (cohMap (toCone j)).app _ = 0 ∧ (∀ c, c - ℓ • h ∈ i.A.nef → ∀ n > 0, O.obj.hl c n = 0) ∧ size h (cone (j ≫ f)) ≤ C * η) := by
  obtain ⟨p, ap, C, C1, range⟩ := exists_range r a
  obtain ⟨b, pb, hull⟩ := exists_hull r ap
  obtain ⟨c, c1, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧ 2 ^ (r + 1) * (r + 2) ≤ c := ⟨_, le_max_left .., le_max_right ..⟩
  have bb : b ≤ (r + 2) * b := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨b, by omega, (r + 2) * b + r + 2, by omega, max ((r + 2) ^ b * c) (C * C * ((r + 2) * ((r + 2) ^ b * c + 1))), fun i h ample X Q Z η φ f reg onto => ?_⟩
  have pos := (Frame.irreg_nonneg ..).trans (reg 1 (mem_Icc.2 (by omega)))
  have later {Y} (ψ : Y ⟶ coh 0 Q) (l : len ((coh 0 Q).obj (a • h)) ≤ rank (ψ.app (a • h)) + η) {n} (u : a ≤ n) (v : n ≤ b) :
      len ((coh 0 Q).obj (n • h)) - rank (ψ.app (n • h)) ≤ (r + 2) ^ b * (c * η) := (rank_cokernel ψ _).ge.trans <|
    rank_up (𝔸 := ample.axes) (cokernel.π ψ) big (fun k m => (defect_coh_le_of_irreg_le (η := η) fun n l => by
      rw [← add_smul]; exact reg _ (by rw [mem_Icc] at m ⊢; omega)).trans (mul_le_mul_of_nonneg_right hc pos))
      ((rank_cokernel ψ (a • h)).trans_le (by nlinarith only [l, c1, pos])) u v
  refine ⟨by grw [← le_max_left]; linarith [later (φ ≫ cohMap f) onto (ap.trans pb) le_rfl, rank_le_src ((φ ≫ cohMap f).app (b • h))], fun x q small => ?_⟩
  obtain ⟨τ, k⟩ := range i ample
  have x' : Clean i.A ((r + 2) • b • h) 0 X.obj := x.mono (by rw [smul_smul]; exact nef_sub ample.nef)
  obtain ⟨O, j, clean, mono, first, last⟩ := hull i ample φ x'
  replace later {n} := @later _ (cohMap (j ≫ f)) (by
    have := mono a ap
    obtain ⟨w, e⟩ := (exact_tri (tri_cone j) _).lift' _ first
    grw [onto, ← e, Category.assoc, rank_comp_le_right w]; simp) n
  obtain ⟨t, m, near⟩ := k.near (η := (r + 1) * η + (r + 2) * ((r + 2) ^ b * (c * η))) (j ≫ f) fun n m => by
    rw [mem_Icc] at m
    refine ⟨?_, fun j l => ⟨clean (nef_sub ample.nef) j l, q (nef_sub ample.nef) j l⟩⟩
    obtain ⟨K, z, t⟩ := IsTri.cocone (j ≫ f)
    have := mono n m.2
    have h₁ := x'.rank_le (nsmul_mem ample.nef n) (nef_sub ample.nef) (z ≫ j)
    have h₂ := rank_frobenius ((cohMap z).app (b • h)) ((cohMap j).app _) ((cohMap f).app _)
    have h₃ := later (ap.trans pb) le_rfl
    have h₄ := app_comp_app t (b • h)
    simp only [cohMap_comp, GrMod.comp_app] at h₁ h₃ h₄
    rw [rank_comp_mono] at h₁; rw [h₄, RamanujanBound.rank_zero] at h₂
    grw [show rank ((cohMap z).app (b • h) ≫ (cohMap j).app _) ≤ η + (r + 2) ^ b * (c * η) by linarith [rank_le_of_zero last, rank_le_src (φ.app (b • h))]] at h₁
    linarith [isoError_eq ((cohMap (j ≫ f)).app (n • h)), len_tri t (n • h), later m.1 (m.2.trans pb)]
  have : Epi ((cohMap (τ.loι t O)).app (a • h)) := (exact_tri (τ.isTri t O) _).epi_f <|
    (len_eq_zero_iff.1 (len_eq_zero (k.left ((τ.above_hi t O).mono (by linarith [m.1])) (nef_sub ample.nef) 0 one_pos))).eq_of_tgt ..
  refine ⟨_, τ.loι t O ≫ j, zero_of_onto _ first, fun c l n => k.no_pos ((τ.below_lo ..).mono (by linarith [m.2])) (nef_trans l (nef_sub ample.nef)), ?_⟩
  grw [k.le_mass, Category.assoc, near, k.hi_le fun n m => pos_le_irreg.trans (reg n (by rw [mem_Icc] at m ⊢; omega)), ← le_max_right]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Robustness.Ranks
