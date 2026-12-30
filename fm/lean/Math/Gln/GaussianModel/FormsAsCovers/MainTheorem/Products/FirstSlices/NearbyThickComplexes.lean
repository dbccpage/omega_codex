import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.PolynomialLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RankExtension

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes FormsAsCovers.Language FormsAsCovers.GenericFibreTheory.Rational Finset Filter FormsAsCovers.Summit.Transport Rough
open Transport.Frame (rowsOf irreg Below)
open Robustness.Ranks (IsWindow Clean At nef_sub cohMap)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone)
open Language.Thick (coh)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r : ℕ}
  {𝔹 : Axes 𝒜 r} (A : Language.Rich 𝔹) {X Y Z : 𝔹.Mod Kᵐᵒᵖ} {T : 𝔹.Mod Kᵐᵒᵖ → Prop} {h c : G} {η : ℝ}

structure IsKept (T : 𝔹.Mod Kᵐᵒᵖ → Prop) : Prop extends Tests.IsTriClass T where
  below {h : G} {C : ℝ} {X Y : 𝔹.Mod Kᵐᵒᵖ} : IsAmple A h → Below A h C 1 X Y → T Y → T X

variable {A}

theorem IsKept.cut (k : IsKept A T) {a b N C σ θ} (w : IsWindow A h a b N C σ) (y : T Y) : T (σ.lo θ Y) ∧ T (σ.hi θ Y) :=
  have x := k.below w.ample (w.cut (σ.isExt θ Y) ((σ.below_lo ..).mono (by linarith)) (σ.above_hi ..)) y
  ⟨x, k.ext₃ (σ.isExt θ Y) x y⟩

omit [Module ℝ G] in
theorem rowLen_add (X : 𝔹.Mod Kᵐᵒᵖ) (c) : rowLen (rowsOf X) c + irreg X c = Tests.Mods.row X c := by rw [rowLen, length_top_rowModule, irreg, add_sub_cancel]

omit [Module ℝ G] in
theorem lens_tri {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) (c) : kerLen ((rows K 𝔹).map g) c ≤ rowLen (rowsOf X) c ∧ cokerLen ((rows K 𝔹).map f) c ≤ rowLen (rowsOf Z) c ∧
    Tests.Mods.row Z c ≤ irreg Y c + 2 * irreg X c + kerLen ((rows K 𝔹).map f) c + cokerLen ((rows K 𝔹).map f) c := by
  obtain ⟨zero, -, mid, last⟩ := rows_tri t c
  have a := dim_submodule_mono (U := (((rows K 𝔹).map f).app c).hom.range) (U' := (((rows K 𝔹).map g).app c).hom.ker) (by rintro _ ⟨v, rfl⟩; exact zero v)
  refine ⟨?_, ?_, ?_⟩ <;> linarith [ex_triangle (((rows K 𝔹).map g).app c).hom.ker (((rows K 𝔹).map f).app c).hom.range ⊥, dim_range_eq_sub_dim_ker (((rows K 𝔹).map f).app c).hom,
    ex_nonneg (((rows K 𝔹).map f).app c).hom.ker ⊥, ex_nonneg ⊤ (((rows K 𝔹).map g).app c).hom.range, rowLen_eq ((rows K 𝔹).map f) c, rowLen_eq ((rows K 𝔹).map g) c,
    (irreg_cone t c).1, rowLen_add Z c]

variable [Algebra ℚ Kᵐᵒᵖ]

theorem IsKept.exists_sub (k : IsKept A T) {a b N C σ} (w : IsWindow A h a b N C σ) {j : X ⟶ Y} {p : Y ⟶ Z} (t : IsTri j p) (y : T Y) (narrow : σ.Between (-(1 / 5)) (1 / 5) Y)
    (z : σ.above (-(1 / 5)) Z) (reg : ∀ n ∈ Icc 1 N, irreg X (n • h) ≤ η) : ∃ (P : _) (i : P ⟶ Y), T P ∧ ∀ n ∈ Icc 1 a, letI e := 8002 * (cost r N * C * (C * η))
      irreg P (n • h) ≤ η + e ∧ rowLen (rowsOf P) (n • h) ≤ rowLen (rowsOf X) (n • h) + e ∧
        Rough.ex (((rows K 𝔹).map p).app (n • h)).hom.ker (((rows K 𝔹).map i).app _).hom.range ≤ 0 := by
  obtain ⟨U, s⟩ := (w.isRow (nef_sub w.ample.nef w.order.2.1)).exists_span w.complete (Q := Y) ⟨narrow.1.mono, narrow.2⟩ ((cohMap j).app (a • h))
  have := (w.isRow (nef_sub w.ample.nef w.order.2.1)).mono t z.mono
  obtain ⟨P, u, v, first, second⟩ := w.span_near U s j (Robustness.Ranks.app_comp_app (tri_cone j) _) (t.isExt.above₁ narrow.1 z).mono
    ((σ.above_congr t.coneIso).2 z) reg ((rank_of_mono (f := (At 𝔹 _ (a • h)).map j)).ge.trans
      (le_add_of_nonneg_right ((Frame.irreg_nonneg ..).trans (reg a (mem_Icc.2 ⟨w.order.1, w.order.2.1.trans w.order.2.2⟩)))))
  refine ⟨_, U.i, k.below w.ample (w.cut U.tri.isExt U.below.mono U.above) y, fun n m => ?_⟩
  have l := (mem_Icc.1 m).2.trans (w.order.2.1.trans w.order.2.2)
  have h₁ := w.row_le l (cone u); have h₂ := w.row_le l (cone v); have := cost_twist_constant_pos r N; have := w.one_le
  grw [first] at h₁; grw [(le_add_of_nonneg_right (σ.mass_nonneg _)).trans second] at h₂
  have e := (ex_pt ..).trans ((congrArg RamanujanBound.rank ((w.clean U.above.mono).zero_earlier w.ample (w.order.1.trans w.order.2.1) (cohMap j ≫ cohMap U.q)
    (nef_sub w.ample.nef w.order.2.1) U.kill (nef_sub w.ample.nef (mem_Icc.1 m).2))).trans RamanujanBound.rank_zero)
  rw [rowLen, rowLen, length_top_rowModule, length_top_rowModule]
  exact ⟨by linarith only [h₁, h₂, reg n (mem_Icc.2 ⟨(mem_Icc.1 m).1, l⟩), (Robustness.Ranks.irreg_near (ext_cone u) (n • h)).2, (Robustness.Ranks.irreg_near (ext_cone v) (n • h)).1,
      show 0 ≤ Tests.Mods.row (cone u) (n • h) from Tests.Mods.row_nonneg],
    by linarith only [h₁, h₂, (abs_le.1 (Robustness.Ranks.len_near (ext_cone u) (n • h))).2, (abs_le.1 (Robustness.Ranks.len_near (ext_cone v) (n • h))).1],
    (ex_triangle ..).trans (add_nonpos (rows_tri t _).2.2.1.le ((ex_triangle ..).trans (add_nonpos e.le (rows_tri U.tri _).2.2.1.le)))⟩

def Joins {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {W : Bool → 𝔹.Mod Kᵐᵒᵖ} (f : ∀ i, M ⟶ rowsOf (W i)) (c : G) (η : ℝ) : Prop :=
  ∀ i, irreg (W i) c ≤ η ∧ cokerLen (f i) c ≤ η ∧ Rough.ex ⊤ (⨅ j, ((f j).app c).hom.ker) ≤ rowLen (rowsOf (W i)) c + η

section

omit [Module ℝ G] [Algebra ℚ Kᵐᵒᵖ]

theorem first_le {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) (c) : rowLen (rowsOf X) c ≤ kerLen ((rows K 𝔹).map f) c + kerLen ((rows K 𝔹).map g) c := by
  linarith [dim_submodule_mono (U := (((rows K 𝔹).map f).app c).hom.range) (U' := (((rows K 𝔹).map g).app c).hom.ker) (by rintro _ ⟨v, rfl⟩; exact (rows_tri t c).1 v),
    dim_range_eq_sub_dim_ker (((rows K 𝔹).map f).app c).hom]

theorem irreg_last {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) (z : Z.obj.hl c (-1) = 0) : irreg Z c ≤ irreg Y c + irreg X c := by
  have := Robustness.Ranks.mono_of_zero t z
  linarith [(irreg_cone t c).1, dim_range_eq_sub_dim_ker (((rows K 𝔹).map f).app c).hom, (length_range_rowModule_map (cohMap f) c).trans (rank_of_mono _), length_top_rowModule (coh 0 X) c]

theorem ex_through {U V V' Q : ModuleCat.{0} Kᵐᵒᵖ} [Finite' K V] [Finite' K V'] (i : U ⟶ V) (k : V ⟶ V') (p : V' ⟶ Q) (Γ : Submodule Kᵐᵒᵖ V') (a : Rough.ex Γ p.hom.ker ≤ 0)
    (b : Rough.ex (k ≫ p).hom.ker i.hom.range ≤ 0) : Rough.ex Γ (i ≫ k).hom.range ≤ Rough.ex ⊤ k.hom.range := by
  have c := (ex_map_le k.hom ..).trans b
  rw [ModuleCat.hom_comp, LinearMap.ker_comp, Submodule.map_comap_eq, ← LinearMap.range_comp, inf_comm] at c
  rw [ModuleCat.hom_comp]
  linarith [ex_triangle Γ p.hom.ker (k.hom ∘ₗ i.hom).range, ex_triangle p.hom.ker (p.hom.ker ⊓ k.hom.range) (k.hom ∘ₗ i.hom).range, Rough.ex_eq p.hom.ker k.hom.range,
    ex_of_le (inf_le_left (a := p.hom.ker) (b := k.hom.range)), Rough.ex_mono (le_top (a := p.hom.ker)) (le_refl k.hom.range)]

variable {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U V W : Bool → 𝔹.Mod Kᵐᵒᵖ}

theorem Joins.quot {f : ∀ i, M ⟶ rowsOf (W i)} {u : ∀ i, U i ⟶ W i} {v : ∀ i, W i ⟶ V i} {e} (h : Joins f c η) (t : ∀ i, IsTri (u i) (v i))
    (small : ∀ i, Tests.Mods.row (U i) c ≤ e) : Joins (fun i => f i ≫ (rows K 𝔹).map (v i)) c (η + e) := fun i => by
  have := Rough.ex_mono (le_refl ⊤) (iInf_mono fun j => LinearMap.ker_le_ker_comp ((f j).app c).hom (((rows K 𝔹).map (v j)).app c).hom)
  refine ⟨?_, (cokerLen_comp ..).trans ?_, this.trans ?_⟩ <;> linarith only [h i, small i, rowLen_add (U i) c, (irreg_cone (t i) c).1, (lens_tri (t i) c).1, (rows_tri (t i) c).2.2.2,
    rowLen_eq ((rows K 𝔹).map (v i)) c, ex_nonneg ⊤ (((rows K 𝔹).map (v i)).app c).hom.range, dim_submodule_mono (le_top (a := (((rows K 𝔹).map (u i)).app c).hom.ker)),
    Frame.irreg_nonneg (U i) c, Robustness.Ranks.irreg_le_row (U i) c]

def IsGraph (p : X ⟶ Y) (Γ : GradedSubmodules (rowsOf X)) (c : G) (η : ℝ) : Prop :=
  Rough.ex ⊤ ((Γ.1 c).map (((rows K 𝔹).map p).app c).hom) ≤ η ∧ dm (Γ.1 c) ≤ rowLen (rowsOf Y) c + η

theorem exists_graph (f : ∀ i, M ⟶ rowsOf (W i)) : ∃ (Γ : GradedSubmodules (rowsOf (W true ⊞ W false))) (p : ∀ i, _ ⟶ W i), ∀ ⦃c η⦄, Joins f c η → ∀ i, IsGraph (p i) Γ c η := by
  let g := f true ≫ (rows K 𝔹).map (biprod.inl (Y := W false)) + f false ≫ (rows K 𝔹).map biprod.inr
  let p (i) : W true ⊞ W false ⟶ W i := i.casesOn biprod.snd biprod.fst
  have e i : g ≫ (rows K 𝔹).map (p i) = f i := by
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    cases i
    · rw [biprod.inl_snd, biprod.inr_snd, Functor.map_zero, CategoryTheory.Functor.map_id, comp_zero, Category.comp_id, zero_add]
    · rw [biprod.inl_fst, biprod.inr_fst, Functor.map_zero, CategoryTheory.Functor.map_id, comp_zero, Category.comp_id, add_zero]
  refine ⟨GradedSubmodules.map g ⊤, p, fun c η h i => ⟨le_trans ?_ (h i).2.1, le_trans ?_ (h i).2.2⟩⟩ <;> rw [Rough.map_apply]
  · rw [← e i, GradedSubmodules.top_apply, Submodule.map_top, ← LinearMap.range_comp]; rfl
  · refine (ex_map ..).trans_le (Rough.ex_mono le_rfl fun v m => ?_)
    rw [Submodule.mem_iInf] at m
    exact congr($((congrArg _ (m true)).trans (map_zero (((rows K 𝔹).map _).app c).hom)) + $((congrArg _ (m false)).trans (map_zero (((rows K 𝔹).map _).app c).hom))).trans (add_zero 0)

theorem defect_graph_le (𝔸 : Axes 𝒜 r) [Same 𝔹 𝔸] (p : X ⟶ Y) (Γ) (h : ∀ k < r + 2, irreg Y (c + k • 𝔸.h) ≤ η ∧ IsGraph p Γ (c + k • 𝔸.h) η) :
    submoduleKoszulLength 𝔸.cen 𝔸.h Γ c ≤ 2 ^ (r + 1) * (r + 5) * η := by
  have row (T : Finset (Fin (r + 1))) := (h #T (Nat.lt_succ_of_le (card_finset_fin_le T))).2
  have a := (abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (le_top (a := GradedSubmodules.map ((rows K 𝔹).map p) Γ)) c).trans (sum_le_card_nsmul _ _ η fun T _ => (row T).1)
  have b := (abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (bot_le (a := Γ ⊓ pre ((rows K 𝔹).map p) ⊥)) c).trans (sum_le_card_nsmul _ _ (2 * η) fun T _ =>
    show dm (Γ.1 (c + #T • 𝔸.h) ⊓ (((rows K 𝔹).map p).app _).hom.ker) ≤ _ by
      linarith [(row T).1, (row T).2, dim_map_eq_sub_dim_inf_ker (((rows K 𝔹).map p).app _).hom (Γ.1 (c + #T • 𝔸.h)), ex_of_le (le_top (a := (Γ.1 (c + #T • 𝔸.h)).map (((rows K 𝔹).map p).app _).hom))])
  simp only [card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul (α := ℝ), Nat.cast_pow, Nat.cast_ofNat, submoduleKoszulLength_bot, abs_le] at a b
  linarith [(submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem ((rows K 𝔹).map p) Γ c).1, submoduleKoszulLength_rowsOf_le (𝔸' := 𝔸) (h · · |>.1)]

theorem row_graph (j : Z ⟶ X) (p : X ⟶ Y) (Γ) {e} (y : irreg Y c ≤ η) (g : IsGraph p Γ c η) (z : irreg Z c ≤ e) (size : rowLen (rowsOf Z) c ≤ dm (Γ.1 c) + e)
    (onto : Rough.ex (Γ.1 c) (((rows K 𝔹).map j).app c).hom.range ≤ e) : Tests.Mods.row (cone (j ≫ p)) c ≤ 4 * η + 5 * e := by
  have : cokerLen ((rows K 𝔹).map (j ≫ p)) c ≤ η + e := by
    rw [Functor.map_comp]; exact (ex_triangle ..).trans (add_le_add g.1 ((congrArg _ (LinearMap.range_comp ..)).trans_le ((ex_map_le ..).trans onto)))
  linarith [(lens_tri (tri_cone (j ≫ p)) c).2.2, rowLen_eq ((rows K 𝔹).map (j ≫ p)) c, g.2]

end

theorem exists_thick (r : ℕ) [NeZero r] : ∃ q > r, ∃ D : ℝ, ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} (𝔸) [Same 𝔹 𝔸] {T} {F : 𝔹.Mod Kᵐᵒᵖ} (Γ : GradedSubmodules (rowsOf F)) {η},
    Rate.Moves 𝒜 .univ → IsAmple A 𝔸.h → IsKept A T → T F → Clean A (q • 𝔸.h) 0 F.obj → (∀ n ∈ Icc 1 q, irreg F (n • 𝔸.h) ≤ η ∧ submoduleKoszulLength 𝔸.cen 𝔸.h Γ (n • 𝔸.h) ≤ η) →
    ∃ (P : _) (i : P ⟶ F), T P ∧ ∀ n ∈ Icc 1 (r + 1), irreg P (n • 𝔸.h) ≤ D * η ∧ rowLen (rowsOf P) (n • 𝔸.h) ≤ dm (Γ.1 (n • 𝔸.h)) + D * η ∧
      Rough.ex (Γ.1 (n • 𝔸.h)) (((rows K 𝔹).map i).app _).hom.range ≤ D * η := by
  obtain ⟨C₀, z, -, -, sharp⟩ := Frame.exists_sharp r
  obtain ⟨b, o, N, _, _, window⟩ := Robustness.Ranks.exists_window r r.lt_succ_self
  obtain ⟨C, window⟩ := (window C₀).exists
  obtain ⟨_, -, q, C₁, one, near⟩ := Robustness.Ranks.exists_near r (p := N) (by omega)
  obtain ⟨E, hE⟩ : ∃ E, E = cost r N * C * C := ⟨_, rfl⟩
  refine ⟨q + N, by omega, (8002 * E + 2) * (3 * C₁ + 2 * E + 2), ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔹 A 𝔸 _ T F Γ η moves amp kept thick clean reg
  obtain ⟨σ, w⟩ : ∃ σ : Stability (𝔹.Mod Kᵐᵒᵖ), IsWindow A 𝔸.h _ b N C σ := ⟨_, window ⟨A, ⟨Kᵐᵒᵖ⟩⟩ moves (sharp ⟨A, ⟨Kᵐᵒᵖ⟩⟩ _ amp).choose_spec⟩
  obtain ⟨s⟩ := nonempty_shadow Γ
  have := s.mono; have := cost_twist_constant_pos r N; have := w.one_le
  have pos := (Frame.irreg_nonneg ..).trans (reg 1 (mem_Icc.2 (by omega))).1
  obtain ⟨O, j, -, high, inside, -, near⟩ := near ⟨A, ⟨Kᵐᵒᵖ⟩⟩ 𝔸 amp s.φ (clean.mono (nef_sub amp.nef))
  replace near := near η fun n m => ⟨(s.koszulLength_span_le 𝔸 _).trans (reg n (Icc_subset_Icc_right le_self_add m)).2, by simpa [rank_of_mono]⟩
  replace reg n (m : n ∈ Icc 1 N) := (reg n (Icc_subset_Icc_right le_add_self m)).1
  have narrow := w.above_of (X := F) fun n m => clean (nef_sub amp.nef ((mem_Icc.1 m).2.trans le_add_self))
  obtain ⟨_, t⟩ := (tri_cone (σ.loι (1 / 5) F ≫ toCone j)).inv
  have facts n (m : n ∈ Icc 1 N) : cokerLen ((rows K 𝔹).map (σ.loι (1 / 5) F)) (n • 𝔸.h) ≤ E * η ∧
      irreg ((cone (σ.loι (1 / 5) F ≫ toCone j))⟦(-1 : ℤ)⟧) (n • 𝔸.h) ≤ (3 * C₁ + 2 * E + 2) * η ∧
      rowLen (rowsOf ((cone (σ.loι (1 / 5) F ≫ toCone j))⟦(-1 : ℤ)⟧)) (n • 𝔸.h) ≤ dm (Γ.1 (n • 𝔸.h)) + (3 * C₁ + 2 * E + 2) * η := by
    have small := w.row_le (mem_Icc.1 m).2 (σ.hi (1 / 5) F)
    grw [w.hi_le fun n m => Robustness.Ranks.pos_le_irreg.trans (reg n m), ← mul_assoc, ← hE] at small
    have x := (rows_tri t (n • 𝔸.h)).2.1
    have y := (irreg_cone (tri_cone (σ.loι (1 / 5) F ≫ toCone j)) (n • 𝔸.h)).2
    have u := first_le t (n • 𝔸.h)
    rw [Functor.map_comp] at y u; grw [cokerLen_comp] at y; grw [kerLen_comp] at u
    have v := irreg_last (tri_cone j) (high (nef_sub amp.nef (mem_Icc.1 m).2) (-1) (by simp))
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [small, x, y, u, v, reg n m, (near n m).1, (near n m).2.trans (add_le_add ((rank_of_mono _).trans (s.len _)).le le_rfl),
      length_top_rowModule (Language.Thick.coh 0 O) (n • 𝔸.h), (lens_tri (tri_cone j) (n • 𝔸.h)).1, (rows_tri (tri_cone j) (n • 𝔸.h)).2.2.2, (lens_tri (σ.isTri (1 / 5) F) (n • 𝔸.h)).2.1,
      (rows_tri (σ.isTri (1 / 5) F) (n • 𝔸.h)).2.1, rowLen_add (σ.hi (1 / 5) F) (n • 𝔸.h), Frame.irreg_nonneg (σ.hi (1 / 5) F) (n • 𝔸.h), pos,
      Robustness.Ranks.irreg_le_row (σ.hi (1 / 5) F) (n • 𝔸.h), (Robustness.Ranks.irreg_near (σ.isExt (1 / 5) F) (n • 𝔸.h)).2, mul_nonneg (zero_le_one.trans one) pos]
  obtain ⟨P, i, p, last⟩ := kept.exists_sub w t (kept.cut w thick).1 ⟨narrow.lo _, σ.below_lo ..⟩ (w.above_of fun n m => high (nef_sub amp.nef (mem_Icc.1 m).2)) (facts · · |>.2.1)
  refine ⟨P, i ≫ σ.loι _ F, p, fun n m => ?_⟩
  have l := Icc_subset_Icc_right (w.order.2.1.trans w.order.2.2) m
  obtain ⟨x, y, u⟩ := last n m
  obtain ⟨v, -, e⟩ := facts n l
  rw [← mul_assoc (cost r N * C), ← hE] at x y
  have : 0 ≤ E * η ∧ 0 ≤ C₁ * η ∧ 0 ≤ E * ((3 * C₁ + 2 * E + 2) * η) := by rw [hE]; exact ⟨by positivity, by positivity, by positivity⟩
  refine ⟨by linarith only [x, this, pos], by linarith only [y, e, this, pos], ?_⟩
  rw [Functor.map_comp] at u ⊢
  exact (ex_through _ _ _ _ ((s.rank (toCone j) _).trans ((congrArg RamanujanBound.rank (inside _ (nef_sub amp.nef (mem_Icc.1 l).2))).trans RamanujanBound.rank_zero)).le u).trans
    (v.trans (by linarith only [this, pos]))

theorem exists_close (r : ℕ) [NeZero r] : ∃ q > 0, ∃ D : ℝ, ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} {T h η M} [HasLengths M] {W : Bool → 𝔹.Mod Kᵐᵒᵖ}
    (f : ∀ i, M ⟶ rowsOf (W i)) {t : 𝔹.Mod Kᵐᵒᵖ → ℝ}, Rate.Moves 𝒜 .univ → IsAmple A h → IsKept A T → (∀ i, T (W i)) → (∀ n ∈ Icc 1 q, Joins f (n • h) η) →
    TriAdditive t → (∀ X e, T X → (∀ n ∈ Icc 1 (r + 1), Tests.Mods.row X (n • h) ≤ e) → |t X| ≤ e) → |t (W true) - t (W false)| ≤ D * η := by
  obtain ⟨q, big, D, thick⟩ := exists_thick r
  obtain ⟨C₀, z, -, -, sharp⟩ := Frame.exists_sharp r
  obtain ⟨b, o, N, _, _, window⟩ := Robustness.Ranks.exists_window r (a := q + (r + 1)) (by omega)
  obtain ⟨C, window⟩ := (window C₀).exists
  obtain ⟨E, hE⟩ : ∃ E, E = cost r N * C * C := ⟨_, rfl⟩
  refine ⟨N, by omega, 2 * (E + (4 + 5 * D * (2 ^ (r + 1) * (r + 5))) * (1 + E)), ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔹 A T h η M _ W f t moves amp kept mem joins add bound
  obtain ⟨σ, w⟩ : ∃ σ : Stability (𝔹.Mod Kᵐᵒᵖ), IsWindow A h _ b N C σ := ⟨_, window ⟨A, ⟨Kᵐᵒᵖ⟩⟩ moves (sharp ⟨A, ⟨Kᵐᵒᵖ⟩⟩ _ amp).choose_spec⟩
  have := cost_twist_constant_pos r N; have := w.one_le; have order := w.order
  have small i n (l : n ≤ N) : Tests.Mods.row (σ.lo (-(1 / 5)) (W i)) (n • h) ≤ E * η := by
    grw [w.row_le l, w.lo_le fun n m => Robustness.Ranks.neg_le_irreg.trans (joins n m i).1, ← mul_assoc, ← hE]
  have next n (m : n ∈ Icc 1 N) := (joins n m).quot (σ.isTri (-(1 / 5)) <| W ·) (small · n (mem_Icc.1 m).2)
  obtain ⟨Γ, p, graph⟩ := exists_graph fun i => f i ≫ (rows K 𝔹).map (σ.hiπ (-(1 / 5)) (W i))
  have pos := (Frame.irreg_nonneg ..).trans (next 1 (mem_Icc.2 (by omega)) true).1
  obtain ⟨P, j, k, near⟩ := thick amp.axes Γ (η := 2 ^ (r + 1) * (r + 5) * (η + E * η)) moves amp kept (kept.ext₂ (.biprod ..) (kept.cut w (mem _)).2 (kept.cut w (mem _)).2)
    ((w.clean ((IsExt.biprod ..).above₂ (σ.above_hi ..) (σ.above_hi ..)).mono).mono (by
      rw [smul_smul]; exact nef_sub amp.nef (le_trans (by omega) (Nat.le_mul_of_pos_left b (by omega))))) fun n m => by
    rw [mem_Icc] at m
    have row k (l : k < r + 2) := next (n + k) (mem_Icc.2 (by omega))
    exact ⟨(Robustness.Ranks.irreg_ext (.biprod ..) _).trans ((add_le_add (row 0 (by omega) true).1 (row 0 (by omega) false).1).trans (by
        grw [← one_le_pow₀ (one_le_two (α := ℝ)), ← r.cast_nonneg]; linarith only [pos])),
      defect_graph_le amp.axes (p true) Γ fun k l => add_smul n k h ▸ ⟨(row k l true).1, graph (row k l) true⟩⟩
  have each i : |t (W i) - t P| ≤ (E + (4 + 5 * D * (2 ^ (r + 1) * (r + 5))) * (1 + E)) * η := by
    rw [add (σ.isExt (-(1 / 5)) (W i)), add (ext_cone (j ≫ p i)), add_sub_assoc, add_sub_cancel_left, add_mul]
    refine (abs_add_le ..).trans (add_le_add (bound _ _ (kept.cut w (mem i)).1 fun n m => small i n (by rw [mem_Icc] at m; omega))
      (bound _ _ (kept.ext₃ (ext_cone _) k (kept.cut w (mem i)).2) fun n m => ?_))
    have row := next n (Icc_subset_Icc_right (by omega) m)
    obtain ⟨x, y, z⟩ := near n m
    exact (row_graph j (p i) Γ (row i).1 (graph row i) x y z).trans_eq (by ring)
  linarith only [each true, each false, abs_sub_le (t (W true)) (t P) (t (W false)), abs_sub_comm (t P) (t (W false))]

end FormsAsCovers.Summit.Products.First
