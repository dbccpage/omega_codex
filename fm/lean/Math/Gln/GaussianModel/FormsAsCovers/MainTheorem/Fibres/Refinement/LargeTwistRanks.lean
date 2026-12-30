import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ThickComplexApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Finset Robustness.Ranks Generic
open Transport.Frame (rowModuleFunctor points length_points_obj erank_points)
open scoped NNReal ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {W : Set G} {V M Z : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} {η : ℝ}

section
variable {α β : Type} [Fintype α] [Fintype β] (a : α → G) (b : β → G) (s : α → β → B)

def mrank (V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) : ℝ := rank (biproduct.matrix fun i j => V.act (a i) (b j) (s i j))

theorem gauge_range_eq_rank : Grand.ParametrisedFamilies.gauge R (matrix ((rowModuleFunctor R 𝒜).obj V) a b s).range ⊥ = .ofReal (mrank a b s V) := by
  let F := (GenericFibreTheory.Rational.isFinite R).ι ⋙ points R
  have e : F.map (biproduct.matrix fun i j => V.act (a i) (b j) (s i j)) ≫ (F.mapBiproduct _).hom =
      (F.mapBiproduct _).hom ≫ biproduct.matrix fun i j => F.map (V.act (a i) (b j) (s i j)) :=
    (Iso.inv_comp_eq _).1 (biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp [Functor.mapBiproduct_hom, Functor.mapBiproduct_inv, ← Functor.map_comp, Function.comp_def])
  rw [← erank_matrix, mrank, ← erank_points]
  exact (imageLength_epi_comp ..).symm.trans ((congrArg erank e.symm).trans (imageLength_comp_mono ..))

theorem mrank_unit (a b : Unit → G) (s) : mrank a b s V = rank (V.act (a ()) (b ()) (s () ())) :=
  .trans (congrArg rank (show _ = (biproductUniqueIso _).hom ≫ V.act (a ()) (b ()) (s () ()) ≫ (biproductUniqueIso fun j => V.obj (b j)).inv from
    biproduct.hom_ext' _ _ fun _ => biproduct.hom_ext _ _ fun _ => by simp)) ((rank_epi_comp ..).trans (rank_comp_mono ..))

theorem mrank_near (u : Z ⟶ V) : |mrank a b s Z - mrank a b s V| ≤ ∑ i, isoError (u.app (a i)) + ∑ j, isoError (u.app (b j)) := by
  have err {α : Type} [Fintype α] (a : α → G) : ∑ i, isoError (u.app (a i)) = isoError (biproduct.map fun i => u.app (a i)) := by
    simp only [isoError_eq, rank_biproduct_map, len_biproduct, sum_sub_distrib, sum_add_distrib, mul_sum]
  have e : (biproduct.matrix fun i j => Z.act (a i) (b j) (s i j)) ≫ biproduct.map (fun j => u.app (b j)) =
      biproduct.map (fun i => u.app (a i)) ≫ biproduct.matrix fun i j => V.act (a i) (b j) (s i j) :=
    biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp
  rw [err, err, mrank, mrank]
  generalize biproduct.map (fun j => u.app (b j)) = q, biproduct.map (fun i => u.app (a i)) = p, (biproduct.matrix fun i j => Z.act (a i) (b j) (s i j)) = f,
    (biproduct.matrix fun i j => V.act (a i) (b j) (s i j)) = g at e
  rw [abs_le, isoError_eq, isoError_eq]
  constructor <;> linarith [congrArg rank e, rank_sylvester f q, rank_sylvester p g, rank_comp_le_left f q, rank_comp_le_right p g, rank_le_src p, rank_le_tgt p, rank_le_src q, rank_le_tgt q]

end

theorem IsNearIsoOn.exists_span : IsNearIsoOn W V M η → ∃ (Z : _) (u : Z ⟶ V) (v : Z ⟶ M), ∀ a ∈ W, isoError (u.app a) = 0 ∧ isoError (v.app a) ≤ η := by
  rintro ⟨f, comm, near⟩
  let F := (GenericFibreTheory.Rational.isFinite R).ι ⋙ points R; let T := (rowModuleFunctor R 𝒜).obj (V ⊞ M)
  obtain ⟨γ, fst, snd, nat⟩ : ∃ γ : ∀ a : W, V.obj a ⟶ (V ⊞ M).obj a, (∀ a, γ a ≫ (biprod.fst : _ ⟶ V).app a = 𝟙 _) ∧ (∀ a, γ a ≫ (biprod.snd : _ ⟶ M).app a = f a) ∧
      ∀ (a b : W) s, s ∈ 𝒜 (b - a) → V.act a b s ≫ γ b = γ a ≫ (V ⊞ M).act a b s := by
    refine ⟨fun a => (biprod.inl : V ⟶ _).app a + f a ≫ (biprod.inr : M ⟶ _).app a, fun a => ?_, fun a => ?_, fun a b s m => ?_⟩
    iterate 2 simp only [Preadditive.add_comp, Category.assoc, ← GrMod.comp_app, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd]; simp
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, reassoc_of% comm a b m, GrMod.Hom.comm]
  have mul {a b c s t} (i : s ∈ 𝒜 (b - a)) (v) : T.act b c t (T.act a b s v) = T.act a c (t * s) v := congr($(T.act_comp (c := c) i t) v)
  let Y : Part T := ⟨fun c => .span R {y | ∃ a : W, ∃ s ∈ 𝒜 (c - a), ∃ v, T.act a c s (F.map (γ a) v) = y}, fun b c t m => Submodule.span_le.2 fun _ ⟨a, s, i, v, e⟩ =>
    Submodule.subset_span ⟨a, _, sub_add_sub_cancel c b a ▸ SetLike.mul_mem_graded m i, v, e ▸ (mul i _).symm⟩⟩
  have fin : Rate.Fast.HasRows Y.sub := fun a => ne_top_of_le_ne_top (hasRows_rowModule (V ⊞ M) a) (have := (ModuleCat.mono_iff_injective (Y.ι.app a)).2 Subtype.val_injective; objectLength_le_of_mono (Y.ι.app a))
  have le (a : W) : Y.row a ≤ (F.map (γ a)).hom.range := Submodule.span_le.2 fun _ ⟨b, s, m, v, e⟩ =>
    ⟨F.map (V.act b a s) v, e ▸ congr($((F.map_comp ..).symm.trans ((congrArg F.map (nat b a s m)).trans (F.map_comp ..))) v)⟩
  have split (a) := (F.map_comp ..).symm.trans ((congrArg F.map (fst a)).trans (F.map_id _))
  have err {N} (p : V ⊞ M ⟶ N) (a : W) :
      isoError ((spacesMap fin (hasRows_rowModule N) (Y.ι ≫ (rowModuleFunctor R 𝒜).map p) ≫ (pointRowsModuleIso N).inv).app a) = isoError (γ a ≫ p.app a) := by
    obtain ⟨e, k⟩ : ∃ e : F.obj (V.obj a) ≅ Y.sub.obj a, e.hom ≫ Y.ι.app a = F.map (γ a) :=
      ⟨((LinearEquiv.ofInjective _ ((ModuleCat.mono_iff_injective (F.map (γ a))).1 (mono_of_mono_fac (split a)))).trans (.ofEq _ (Y.row a) ((le a).antisymm'
        fun _ ⟨v, e⟩ => Submodule.subset_span ⟨a, 1, by simpa using SetLike.one_mem_graded 𝒜, v, by rw [T.act_one]; exact e⟩))).toModuleIso, rfl⟩
    have : erank ((Y.ι ≫ (rowModuleFunctor R 𝒜).map p).app a) = _ :=
      (imageLength_epi_comp e.hom _).symm.trans ((congrArg erank (((reassoc_of% k) _).trans (F.map_comp ..).symm)).trans (erank_points (γ a ≫ p.app a)))
    rw [isoError_eq, isoError_eq, GrMod.comp_app, show rank (_ ≫ (pointRowsModuleIso N).inv.app a) = _ from rank_comp_mono _ ((GrMod.eval 𝒜 _ a.1).mapIso (pointRowsModuleIso N)).inv]
    erw [Rate.Fast.rank_toSpaces, Rate.Fast.len_toSpaces, this, ← objectLength_congr e, length_points_obj]
    simp only [ENNReal.toReal_ofReal, len_nonneg, rank_nonneg]
  exact ⟨_, _, _, fun a m => ⟨(err biprod.fst ⟨a, m⟩).trans (by rw [fst, isoError_of_isIso]), (err biprod.snd ⟨a, m⟩).trans_le (snd _ ▸ near _)⟩⟩

theorem IsNearIsoOn.mono {W' η'} (sub : W' ⊆ W) (le : η ≤ η') : IsNearIsoOn W V M η → IsNearIsoOn W' V M η' := fun ⟨f, comm, l⟩ =>
  ⟨fun c => f ⟨c, sub c.2⟩, fun a b => comm ⟨a, sub a.2⟩ ⟨b, sub b.2⟩, fun _ => (l _).trans le⟩

theorem IsNearIsoOn.comp {δ} (u : Z ⟶ V) (k : ∀ a ∈ W, isoError (u.app a) ≤ δ) : IsNearIsoOn W V M η → IsNearIsoOn W Z M (δ + η) := fun ⟨f, comm, l⟩ =>
  ⟨fun c => u.app c ≫ f c, fun a b _ m => by rw [u.comm_assoc, comm a b m, Category.assoc], fun c => (isoError_comp_le ..).trans (add_le_add (k c c.2) (l c))⟩

theorem IsNearIsoOn.span_of_nearIso_on_window {κ : Kind 𝒜} {h L} (k : IsNearIsoOn (window κ h L) V M η) (inv : ∀ c, κ.Inverts V c ∧ κ.Inverts M c) : NearCommonModule κ h L V M η := by
  obtain ⟨Z, u, v, k⟩ := k.exists_span
  refine ⟨Z, u, v, fun n m => have l := k _ ⟨n, m, .inl rfl⟩; ⟨⟨fun y o => ?_, inv _⟩, l.1.trans_le ((isoError_nonneg _).trans l.2), l.2⟩⟩
  have := isoError_eq_zero_iff.1 l.1; have := isoError_eq_zero_iff.1 (k _ ⟨n, m, .inr ⟨y, o, rfl⟩⟩).1; have := (inv (n • h)).1 y o
  exact IsIso.of_isIso_fac_right (u.comm (_ - y.g) _ y.x)

theorem isoError_pushout {T A C P : GenericFibreTheory.Rational.Spaces R} {f : T ⟶ A} {g : T ⟶ C} {i : A ⟶ P} {j} (k : IsPushout f g i j) : isoError i ≤ isoError g := by
  have e : len (A ⊞ C) = rank (biprod.lift f (-g)) + rank (biprod.desc i j) := (exact_iff_len _).1 k.exact_shortComplex
  have : Epi (biprod.desc i j) := k.epi_shortComplex_g
  have l := rank_sylvester (biprod.map (𝟙 A) g) (biprod.desc i j)
  grw [show biprod.map (𝟙 A) g ≫ biprod.desc i j = biprod.desc (𝟙 A) f ≫ i from biprod.hom_ext' _ _ (by simp) (by simp [k.w]), rank_comp_le_right, rank_biprod_map, rank_of_mono (𝟙 A)] at l
  rw [isoError_eq, isoError_eq]; linarith [rank_of_epi (biprod.desc i j), len_biprod A C, rank_le_src (biprod.lift f (-g))]

theorem eventually_larger (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) {W : Set l.G} {V V' : l.Mod} {X : l.Cx} {η} (f : V ⟶ V'),
    letI W' := {a | ∃ c ∈ insert l.h W, ∃ n ≤ N, c + n • l.h = a}
    (∀ c ∈ W, c ∈ l.A.nef ∧ K • l.h - c ∈ l.A.nef) → Rounds W' V X η → (∀ c ∈ W', isoError (f.app c) ≤ η) →
    ∃ Y : l.Cx, IsNearIsoOn W V' (Language.Thick.coh 0 Y) (N * η) ∧ IsNearIsoOn W (Language.Thick.coh 0 X) (Language.Thick.coh 0 Y) (N * η) ∧ size l.h Y ≤ N * (size l.h X + η) ∧
      ∀ y : Axes.Form l.𝒜, Dom l.A ((N : ℝ)⁻¹ • l.h) y.g → Annihilates₂ y (Tests.Cox.ob X) → (∀ c, V'.act c (c + y.g) y.x = 0) → Annihilates₂ y (Tests.Cox.ob Y) := by
  obtain ⟨C, bare, C0⟩ := ((exists_bare r K).and (eventually_gt_atTop 0)).exists
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [eventually_ge_atTop (C + r + 2), large C, large (2 + 3 * C * weight r), large (C * (cost r C + 2))]
  rintro N l₀ l₁ l₂ l₃ l W V V' X η f sub ⟨shades, reg⟩ err
  obtain ⟨Z, u, v, k⟩ := shades.exists_span
  have p (a) := (IsPushout.of_hasPushout (u ≫ f) v).map (GrMod.eval l.𝒜 _ a)
  have left (a m) : isoError ((pushout.inl (u ≫ f) v).app a) ≤ η := (isoError_pushout (p a)).trans (k a m).2
  have right (a m) : isoError ((pushout.inr (u ≫ f) v).app a) ≤ η :=
    (isoError_pushout (p a).flip).trans ((isoError_comp_le (u.app a) (f.app a)).trans (by grw [(k a m).1, err a m, zero_add]))
  have pos := (isoError_nonneg _).trans (err _ ⟨_, .inl rfl, 0, by simp, rfl⟩); have nef := l.ample.nef
  have flaws {c} (m : c ∈ insert l.h W) (n) (le : n < C) : koszulHomologyLength₃ l.ample.axes (pushout (u ≫ f) v) (c + n • l.h) ≤ 2 * (weight r * η) := by
    have mem (j) (lt : j < r + 2) : ∃ b ∈ insert l.h W, ∃ i ≤ N, b + i • l.h = c + n • l.h + j • l.h := ⟨c, m, n + j, by omega, by module⟩
    grw [(defect_le_add_of_isoError_le (pushout.inr (u ≫ f) v) fun j m => right _ (mem j m)).2, defect_coh_le_sum_irreg, IsAmple.axes_h, sum_le_card_nsmul _ _ η fun j m => reg _ (mem j (mem_range.1 m))]
    simp [weight]; linarith only
  obtain ⟨Y, q⟩ := bare l l.ample.axes rfl (pushout (u ≫ f) v)
  obtain ⟨T, a, b, near⟩ := q.near
  replace near (c : W) := (near c (sub c c.2).1 (sub c c.2).2).imp_right (· _ fun n m => ⟨succ_nsmul' l.h n ▸ flaws (.inl rfl) n m, flaws (.inr c.2) n m⟩)
  have iso (c) := (near c).1
  have s : IsNearIsoOn W (pushout (u ≫ f) v) (Language.Thick.coh 0 Y) (C * (2 * (weight r * η))) := ⟨fun c => inv (a.app c) ≫ b.app c,
    fun x y s _ => by simp [← cancel_epi (a.app x), ← a.comm_assoc], fun c => by grw [isoError_comp_le, isoError_of_isIso (inv _)]; linarith [(near c).2, Frame.irreg_nonneg Y c.1]⟩
  have := weight_pos r; have := cost_twist_constant_pos r C; have := size_nonneg l.h X
  have le : η + C * (2 * (weight r * η)) ≤ N * η := by grw [← l₂, ← sub_nonneg]; ring_nf; positivity
  refine ⟨Y, (s.comp _ fun c m => left c ⟨c, .inr m, 0, by simp⟩).mono le_rfl le, (s.comp _ fun c m => right c ⟨c, .inr m, 0, by simp⟩).mono le_rfl le, ?_, fun y d x z => ?_⟩
  · grw [q.size_ray (m := cost r C * size l.h X + η) fun n m => ?_, ← l₃, ← sub_nonneg]
    · ring_nf; positivity
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (mem_Icc.1 m).1
    have := right ((n + 1) • l.h) ⟨_, .inl rfl, n, by rw [mem_Icc] at m; omega, (succ_nsmul' ..).symm⟩
    grw [← row_le nef (K := C) ((Dom.of_nef (nsmul_mem nef (n + 1)) (nef_sub nef (mem_Icc.1 m).2)).congr (e' := rfl)), ← len_le_row 0, ← this, isoError_eq, rank_le_src]
    linarith only
  suffices Shear.sec y.cen y.g Y = 0 from annihilates_ob_iff.2 (Grand.GradedComplexes.kills_id.2 congr(($this).hom))
  refine q.kill y (d.of_le nef (inv_anti₀ (by positivity) l₁)) fun n _ => (p _).hom_ext ?_ ?_
  exacts [(GrMod.Hom.comm ..).symm.trans (((z _ =≫ _).trans zero_comp).trans comp_zero.symm),
    (GrMod.Hom.comm ..).symm.trans (((mem_annihilated (annihilates_ob_iff.1 x) 0 _ _ =≫ _).trans zero_comp).trans comp_zero.symm)]

end FormsAsCovers.Summit.Fibres.Finer
