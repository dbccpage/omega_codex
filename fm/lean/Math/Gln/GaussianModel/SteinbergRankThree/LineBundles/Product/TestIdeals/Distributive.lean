import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Forest
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.WideSheaves
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Distributive.ForestLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Distributive.SaturatedLattice

noncomputable section
namespace SteinbergRankThree.Bundles.ThickGraphForest
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory
open scoped FinsetFamily

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A B κ : Type} [Fintype A] (D : ThickGraphForest σ A κ)

private theorem ends (e) : D.parent e ≠ D.child e := ne_of_apply_ne _ (D.acyclic.choose_spec e).ne

section

variable {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]

private theorem level (f : Map P Δ H (A → Hs) (A → Γ) (A → G)) (w : A → ℝ) : f.weight (piWeight (fun a => metric (w a)) * D.top) ∈ levelMetrics σ P Δ H := by
  rw [map_mul]
  refine mul_mem (mem_levelMetrics_of_sq ?_)
    ((Submonoid.closure_le (S := .comap f.weight (levelMetrics σ P Δ H))).2 (by rintro _ ⟨μ, t, rfl⟩; exact (f.line μ).weight_mem t) D.tropical)
  convert (levelMetrics σ P Δ H).prod_mem (t := .univ) fun a _ => ample_canon.pow_mem ((isFn_apply a).comp f.isFn) (w a)
  funext i g z; simp only [Finset.prod_apply, Pi.pow_apply, pow_right_comm _ 2, Finset.prod_pow]; rfl

private theorem isCutForest {p} (x : A → Map P Δ H Hs Γ G) (t : ∀ a, (x a).TameCanon p) (e : κ → Branch P Δ H)
    (h : ∀ c, (e c).a = x (D.parent c) ∧ (e c).b = x (D.child c) ∧ (e c).ψ = D.ψ c)
    (s : ∀ c, ∀ a ≠ D.child c, ∀ z y, (x a).leaf ((e c).slide.toFun z y) = (x a).leaf z) : IsCutForest p e fun c => D.acyclic.choose (D.child c) := by
  refine ⟨by simp [h, t], fun c k n l => ?_⟩
  obtain o | o := eq_or_ne (D.child k) (D.child c)
  · exact .inr (by simp [h, o, D.parts n o])
  · rw [(h k).1, (h k).2.1]
    exact .inl fun z y => ⟨s c _ (ne_of_apply_ne _ ((D.acyclic.choose_spec k).trans_le l).ne) z y, s c _ o z y⟩

end

namespace Wide

variable {D} [DecidableEq A] {w : A → ℝ} {T : DisjointFramings K A}

private theorem roomy (h : D.Wide fun a => (T a).w) : ∃ p ρ e d, Roomy p T.cocycle ρ e ∧ IsCutForest p e d ∧
    .span (Bop K)ᵐᵒᵖ (Branch.lat T.label T.cocycle ρ e ∅ : Set T.label.Fun) = T.label.sections T.cocycle ∧
    ∀ 𝔉, D.sections T 𝔉 = .span (Bop K)ᵐᵒᵖ ↑(𝔉.sup (Branch.lat T.label T.cocycle ρ e)) := by
  let e c := hsBranch (D.ends c) (D.isEdge c)
  have l := D.level .id fun a => (T a).w
  choose v o h using h
  have k : T.cocycle.Keeps (T.metric * D.top) := by simpa [mono] using! (h ∅).keeps_mul fun a => (T a).w
  refine ⟨.pi fun _ => polarisation, T.metric * D.top, e, _, fun δ p => ⟨T.metric * D.top, l, k, Akin.refl _ δ p, fun S => ?_⟩,
    D.isCutForest hsMap (fun a => ?_) e (fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ n _ _ => Function.update_of_ne n .., ?_, fun 𝔉 => ?_⟩
  · rw [mul_assoc]; exact (h S).isWide (o S)
  · have n (c : A) := (hsMap c).nef (nef_line polarisation)
    refine ⟨⟨_, 1, .sum (s := Finset.univ.erase a) fun c _ => n c, fun γ z => ?_⟩, _, 0, n a, by simp⟩
    rw [← Line.factor_add, Finset.add_sum_erase _ (fun c => (hsMap c).line (polarisation.line G)) (Finset.mem_univ a), Line.factor_sum, pow_one]; rfl
  · rw [Branch.lat, Label.span_lat, Branch.prod, Finset.prod_empty, mul_one]; exact Label.T_eq_sections l.1 k
  · induction 𝔉 using Finset.cons_induction with
    | empty => simp [sections]
    | cons F 𝔉 _ h =>
      rw [sections, Finset.sup_cons, ← sections, h, Finset.sup_cons, ← (Branch.lat _ _ _ e F).span_eq, ← Submodule.span_eq (𝔉.sup _),
        ← Submodule.span_union, Submodule.span_span_of_tower, Submodule.span_span_of_tower, Submodule.span_union, Branch.lat, Label.span_lat, mul_assoc]
      rfl

variable [DecidableEq κ]

theorem sections_inf (h : D.Wide fun a => (T a).w) (𝔉 𝔊) : D.sections T 𝔉 ⊓ D.sections T 𝔊 = D.sections T (𝔉 ⊻ 𝔊) := by
  obtain ⟨p, ρ, e, d, r, f, -, e⟩ := h.roomy
  ext x
  simp only [e, ← r.sup_inf _ f, Submodule.mem_inf, mem_span_iff_deep, deep_inf]
  exact ⟨fun ⟨⟨s, a⟩, t, b⟩ => ⟨s ⊓ t, deep_mono inf_le_left le_rfl a, deep_mono inf_le_right le_rfl b⟩, fun ⟨t, a, b⟩ => ⟨⟨t, a⟩, t, b⟩⟩

theorem full (h : D.Wide fun a => (T a).w) (𝔉) : Lam.Full (D.sections T 𝔉) := by
  obtain ⟨p, ρ, e, d, r, f, s, e⟩ := h.roomy
  have : Nonsingular K T.label.Fun := ⟨.ker .id⟩
  have l (S) := T.label.isLat_lat (r.isGood S).isNefApproximable_of_isGood
  exact e 𝔉 ▸ (l ∅).full (Finset.sup_induction .bot (fun _ a _ => a.sup) fun S _ => l S) (Finset.sup_le fun S _ => Branch.lat_anti _ S.empty_subset)
    (s ▸ T.label.full_sections _) (r.saturated _ f 𝔉)

variable [TatePeriod] [Fintype B] (h : D.Wide w) (L : Label K (Pt A B) (ProductGroup A B) (Tr A B))
include h

omit [DecidableEq κ] in
private theorem roomy_twist (x) : ∃ j ρ e d, Roomy (polar A B) j ρ e ∧ IsCutForest (polar A B) e d ∧ ∀ 𝔉, D.forestLattices L w 𝔉 x = 𝔉.sup (Branch.lat L j ρ e) := by
  let e c := xBranch B (D.ends c) (D.isEdge c)
  have m (S) : Sheaf.weight B w (D.mono S) = Sheaf.weight B w D.top * Branch.prod e S := by
    funext i g z
    simp only [Sheaf.weight_apply, mono, Branch.prod, Pi.mul_apply, Finset.prod_apply, ← mul_assoc]; exact mul_right_comm ..
  have r : Roomy (polar A B) (Sheaf.cocycle B w) (Sheaf.weight B w D.top) e := fun δ p => by
    refine ⟨Sheaf.weight B w D.top, mul_mem (D.level ⟨.mk' _ (Pt.kinds A B).fst_mul, _, _, (Pt.kinds A B).leaf.isFn_fst, (Pt.kinds A B).continuous_fst,
      measurable_pi_iff.2 Tr.measurable_x, fun _ _ => rfl, fun _ _ => rfl⟩ w) ?_, by simpa [mono] using (h ∅).keeps B, Akin.refl _ δ p, fun S => m S ▸ (h S).isWide B⟩
    convert (levelMetrics σ _ (ProductGroup A B) (Tr A B)).prod_mem (t := .univ) fun (b : B) _ => Torus.ample.pow_mem (Map.y A b).isFn 1
    simp only [Finset.prod_fn]; rfl
  exact ⟨_, _, e, _, r.twist x, D.isCutForest (.x B) (Map.tame_x B) e (fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ n _ _ => Function.update_of_ne n ..,
    fun 𝔉 => by simp only [forestLattices, Finset.sup_apply, Bundles.twistLattice, m, mul_right_comm _ _ x.1.2]; rfl⟩

theorem testLattices_inf (𝔉 𝔊) : D.forestLattices L w 𝔉 ⊓ D.forestLattices L w 𝔊 = D.forestLattices L w (𝔉 ⊻ 𝔊) := funext fun x => by
  obtain ⟨j, ρ, e, d, r, f, e⟩ := h.roomy_twist L x
  simp only [Pi.inf_apply, e, r.sup_inf L f]

theorem saturated (𝔉 x t) : deep t (D.forestLattices L w 𝔉 x) ⊓ D.forestLattices L w {∅} x ≤ D.forestLattices L w 𝔉 x := by
  obtain ⟨j, ρ, e, d, r, f, e⟩ := h.roomy_twist L x
  simpa only [e, Finset.sup_singleton] using r.saturated L f 𝔉 t

end SteinbergRankThree.Bundles.ThickGraphForest.Wide
