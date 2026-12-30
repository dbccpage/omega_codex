import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.TwistedModule
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Coding

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory MulOpposite
open scoped NNReal FinsetFamily

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {τ : Twist K} {T₀ : Framing K} {I : Finset (Curve T₀.source.sites)}

namespace Twist.Over.Coding

variable {P Γ H P₁ Γ₁ H₁ I : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁] [IsLamination P₁ Γ₁ H₁] [Fintype I]
  {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {X : τ.Over L I} {X₁ : τ.Over L₁ I} {j : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0} {j₁ : Cocycle σ P₁ Γ₁}
  {ρ₁ : σ → H₁ → P₁ → ℝ≥0} (C : X.Coding X₁ j ρ j₁ ρ₁) {N N₁ N₂ : twists σ P Γ H → Submodule (UnitBallSubring₆ K) L.Fun}
  {A A₁ A₂ : Pieces (M := weights I) ((restrictScalarsIntegral K _).comp X.act)} (h : X.IsTest j ρ N A) (h₁ : X.IsTest j ρ N₁ A₁) (h₂ : X.IsTest j ρ N₂ A₂)

theorem pieces_bot (e : A = ⊥) : C.pieces h = ⊥ := by subst e; exact Pieces.ext (funext fun _ => Submodule.map_bot C.code)
theorem pieces_sup (e : A = A₁ ⊔ A₂) : C.pieces h = C.pieces h₁ ⊔ C.pieces h₂ := by subst e; exact Pieces.ext (funext fun _ => Submodule.map_sup _ _ C.code)
theorem pieces_inf (e : A = A₁ ⊓ A₂) : C.pieces h = C.pieces h₁ ⊓ C.pieces h₂ := by subst e; ext; simp only [Pieces.obj_inf, Submodule.mem_inf, mem_pieces]
theorem pieces_mono (l : A₁.obj ≤ A₂.obj) : C.pieces h₁ ≤ C.pieces h₂ := fun a => Submodule.map_mono (l a)

theorem inf_span {p} {g : IsGood p j ρ} (e : A = X.pieces g) : C.pieces h ⊓ (C.pieces h₁).span ≤ C.pieces h₁ := by
  subst e; exact fun a _ m => C.saturated h₁ a ⟨(C.mem_pieces h).1 m.1, m.2⟩

end Twist.Over.Coding

theorem Twist.Stage.Row.isTest [τ.Sound] {I A κ : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [DecidableEq κ] {Z : τ.Stage I} (R : Z.Row A)
    {D : ThickGraphForest σ A κ} {w} (h : D.Wide w) (𝔉) : R.toOver.IsTest (Sheaf.cocycle _ w) (Sheaf.weight _ w (D.mono ∅)) (D.forestLattices R.pi w 𝔉) (R.sum h 𝔉) :=
  ⟨D.isFamily fun F => ((h F).isGood _).near, D.testLattices_le_singleton_empty.trans_eq Finset.sup_singleton, R.sum_obj h 𝔉, R.lattices h 𝔉, by
    have := (R.lattices h _).inf_span (R.saturates h 𝔉) (R.lattices h _); rwa [sum_singleton] at this⟩

variable (τ T₀ I) in
structure Stand extends τ.Stage I where
  separate : Curve.Apart I
  avoid : Disjoint toStage.sites (Curve.sites I)

namespace Stand

variable (Z : Stand τ T₀ I)

omit [TatePeriod] in theorem copy_subset (c : I) : (T₀.copy c.1.perm).source.sites ⊆ Curve.sites I := fun _ ⟨s, m, e⟩ =>
  ⟨c, c.2, ⟨s, m⟩, (c.1.perm_apply T₀.source.countable _).symm.trans e⟩

@[reducible] def framings : DisjointFramings K I := ⟨fun c => T₀.copy c.1.perm, fun c d n => Set.disjoint_image_image fun s m t k e => n <| Subtype.ext <|
  Z.separate _ c.2 _ d.2 ⟨s, m⟩ ⟨t, k⟩ (by simpa only [← Curve.perm_apply T₀.source.countable])⟩

variable [DecidableEq I]

@[reducible] def row : Z.Row I := ⟨fun c => (T₀.copy c.1.perm).label, id, Z.framings.apart, fun c =>
  Z.avoid.mono_right (subset_trans (Set.union_subset (Label.Source.label_subset _) (Label.Source.chart_subset _)) (copy_subset c))⟩

variable [τ.Sound]

abbrev toOver : τ.Over Z.row.pi I := Z.row.toOver

abbrev act : (weights I).S →+* Module.End (UnitBallSubring₆ K) Z.row.pi.Fun := (restrictScalarsIntegral K _).comp Z.toOver.act

omit [TatePeriod] [DecidableEq I] in theorem wide : Sheaf.Wide (1 : Sheaf σ I) fun _ => T₀.w :=
  ⟨0, fun _ => T₀.pos, fun _ => le_rfl, .const _, by simpa [piWeight] using IsNef.one⟩

@[reducible] def top : Pieces Z.act := Z.toOver.pieces ((wide (T₀ := T₀)).isGood _)

theorem lattices : Z.top.Lattices := Z.toOver.lattices _ (Z.row.slow _)

end Stand

namespace Grove

variable (D : Grove T₀ I)

abbrev NonCurveVertex : Type := ↥(Finset.univ.map D.active)ᶜ

@[reducible] def parts : I ⊕ D.NonCurveVertex ≃ D.A := .ofBijective (Sum.elim D.active (↑))
  ⟨D.active.injective.sumElim Subtype.val_injective fun a b e => Finset.mem_compl.1 b.2 (e ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a)), fun a =>
    if m : a ∈ Finset.univ.map D.active then (Finset.mem_map.1 m).elim fun c e => ⟨.inl c, e.2⟩ else ⟨.inr ⟨a, Finset.mem_compl.2 m⟩, rfl⟩⟩

@[reducible] def idle : DisjointFramings K D.NonCurveVertex := ⟨fun b => D.T b, D.T.disjoint.comp_of_injective Subtype.val_injective⟩

omit [TatePeriod] in theorem auxiliary_sites_subset_source_sites : D.idle.source.sites ⊆ D.T.source.sites := Set.iUnion_subset fun b => Set.subset_iUnion_of_subset b.1 subset_rfl

omit [TatePeriod] in theorem disjoint_auxiliary_sites_copy_sites (c : I) : Disjoint D.idle.source.sites (T₀.copy c.1.perm).source.sites :=
  D.eq_copy c ▸ Set.disjoint_iUnion_left.2 fun b => D.T.disjoint (D.parts.injective.ne (Sum.inr_ne_inl (b := b) (a := c)))

omit [TatePeriod] in theorem source_proj_eq_one : D.idle.source.proj = 1 := Bop.ext <| Lin.Map.ext fun x => by
  have : D.idle.source.space = ⊤ := (Label.Source.space_pi ..).trans (iInf_eq_top.2 fun b => D.full b fun ⟨c, e⟩ => Sum.inl_ne_inr (D.parts.injective e))
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 (this.ge (Set.mem_univ x))
  exact congr(Bop.val $(D.idle.source.proj_mul_proj) y)

abbrev factors := Pt.extra (I × Fin 2) D.parts

theorem w_active (c) : (D.T (D.parts (.inl c))).w = T₀.w := (congrArg Framing.w (D.eq_copy c) :)

theorem cocycle_eq : Sheaf.cocycle (I × Fin 2) (fun a => (D.T a).w) = D.factors.cocycle (Sheaf.cocycle (I × Fin 2) fun _ => T₀.w) D.idle.cocycle := by
  ext γ i z
  simp only [Factors.cocycle_apply, Sheaf.cocycle_apply, ← D.parts.prod_comp, Fintype.prod_sum_type, D.w_active]
  exact mul_right_comm ..

theorem weight_eq : Sheaf.weight (I × Fin 2) (fun a => (D.T a).w) 1 = D.factors.weight (Sheaf.weight (I × Fin 2) (fun _ => T₀.w) 1) D.idle.metric := by
  funext i g z
  simp only [Factors.weight, Sheaf.weight_apply, ← D.parts.prod_comp, Fintype.prod_sum_type, D.w_active, Pi.one_apply, mul_one]
  exact mul_right_comm ..

theorem exists_close : ∃ C, Close C (Sheaf.weight (I × Fin 2) (fun a => (D.T a).w) (D.woods.mono ∅))
    (D.factors.weight (Sheaf.weight (I × Fin 2) (fun _ => T₀.w) 1) D.idle.metric) := by rw [← weight_eq]; exact D.woods.close_weight ..

variable [DecidableEq I] {Z : Stand τ T₀ I} (d : Disjoint Z.sites D.T.source.sites)

theorem isProduct : IsProduct D.factors (D.row d).pi Z.row.pi D.idle.label :=
  isProduct_extra _ _ _ _ (fun c => congrArg Framing.label (D.eq_copy c).symm) (fun _ => rfl) fun _ => rfl

include d in theorem disjoint_auxiliary_sites_allSites : Disjoint D.idle.source.sites Z.row.pi.allSites := by
  rw [Z.row.apart_all.allSites_pi, Set.disjoint_iUnion_right]
  rintro (c | b)
  · exact (D.disjoint_auxiliary_sites_copy_sites c).mono_right (Set.union_subset (Label.Source.label_subset _) (Label.Source.chart_subset _))
  · exact d.symm.mono D.auxiliary_sites_subset_source_sites ((Z.torus_subset b).trans (Z.image_copy_siteSet_subset_sites _))

variable [τ.Sound]

theorem exists_coding : ∃ C : (D.row d).toOver.Coding Z.toOver (Sheaf.cocycle _ fun a => (D.T a).w) (Sheaf.weight _ (fun a => (D.T a).w) (D.woods.mono ∅))
    (Sheaf.cocycle _ fun _ => T₀.w) (Sheaf.weight _ (fun _ => T₀.w) 1),
      C.spread = (D.isProduct d).tens D.idle.source.sec ∧ ∀ x, C.code x = (D.isProduct d).encode D.idle.source x :=
  Twist.Over.exists_coding (X := (D.row d).toOver) (X₁ := Z.toOver) (ρ₂ := D.idle.metric) (D.isProduct d) D.idle.source (D.disjoint_auxiliary_sites_allSites d) D.source_proj_eq_one
    (Map.pull_extra D.parts) rfl (fun a => d.mono ((Set.image_mono τ.sites_subset).trans (Z.image_copy_siteSet_subset_sites a)) D.auxiliary_sites_subset_source_sites) (Stand.wide.isGood _).isNefApproximable_of_isGood
    (.pi fun _ => isNef_metric _) (.pi fun _ => isMetric_metric _) (.pi fun _ => keeps_metric _) D.cocycle_eq D.exists_close.choose_spec

@[irreducible] def coding := (D.exists_coding d).choose

theorem spread_eq : (D.coding d).spread = (D.isProduct d).tens D.idle.source.sec := by rw [coding]; exact (D.exists_coding d).choose_spec.1
theorem code_eq (x) : (D.coding d).code x = (D.isProduct d).encode D.idle.source x := by rw [coding]; exact (D.exists_coding d).choose_spec.2 x

variable (𝔉 𝔊 : Finset (Finset D.κ))

abbrev pieces : Pieces Z.act := (D.coding d).pieces ((D.row d).isTest D.wide 𝔉)

theorem lattices : (D.pieces d 𝔉).Lattices := (D.coding d).lattices _

theorem rank_pieces {e} (ρ : Curves.State _ _ e) : (D.pieces d 𝔉).rank ρ = ((D.row d).sum D.wide 𝔉).rank ρ := (D.coding d).rank_pieces _ ρ

theorem pieces_empty : D.pieces d ∅ = ⊥ := (D.coding d).pieces_bot _ ((D.row d).sum_empty D.wide)
theorem pieces_union : D.pieces d (𝔉 ∪ 𝔊) = D.pieces d 𝔉 ⊔ D.pieces d 𝔊 := (D.coding d).pieces_sup _ _ _ ((D.row d).sum_union D.wide 𝔉 𝔊)
theorem pieces_sups : D.pieces d (𝔉 ⊻ 𝔊) = D.pieces d 𝔉 ⊓ D.pieces d 𝔊 := (D.coding d).pieces_inf _ _ _ ((D.row d).sum_sups D.wide 𝔉 𝔊)
theorem pieces_le : D.pieces d 𝔉 ≤ D.pieces d {∅} := (D.coding d).pieces_mono _ _ ((D.row d).saturates D.wide 𝔉).le

theorem saturated : D.pieces d {∅} ⊓ (D.pieces d 𝔉).span ≤ D.pieces d 𝔉 := (D.coding d).inf_span _ _ ((D.row d).sum_singleton D.wide ∅)

theorem span_within : (Z.top ⊓ (D.pieces d 𝔉).span).Within (D.pieces d 𝔉) :=
  ((D.coding d).top_within ((D.row d).isTest D.wide {∅}) (Stand.wide.isGood _) Finset.sup_singleton).inf_span.trans (.of_le (D.saturated d 𝔉))

end Grove
end SteinbergRankThree.Bundles
