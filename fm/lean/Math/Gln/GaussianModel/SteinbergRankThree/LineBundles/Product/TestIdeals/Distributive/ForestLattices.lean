import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Distributive.JonssonCriterion
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Distributive.ChineseRemainder
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Distributive.LevelMetrics
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.LatticeGenerators

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Finset
open scoped NNReal FinsetFamily

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Δ H κ : Type} [Leaf P] [Group Δ] [MulAction Δ P]
  [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] [IsLamination P Δ H] (p : Polarisation P Δ) (L : Label K P Δ H) (j : Cocycle σ P Δ)
  (ρ : σ → H → P → ℝ≥0) (e : κ → Branch P Δ H) (d : κ → ℕ)

structure IsCutForest : Prop where
  tame (c) : (e c).a.TameCanon p ∧ (e c).b.TameCanon p
  out (c k) : k ≠ c → d k ≤ d c → (∀ z y, (e k).a.leaf ((e c).slide.toFun z y) = (e k).a.leaf z ∧ (e k).b.leaf ((e c).slide.toFun z y) = (e k).b.leaf z) ∨
    (e k).b = (e c).b ∧ (e k).a = (e c).a ∧ Disjoint (support (e k).ψ) (support (e c).ψ) ∧ Sparse logSpread (support (e k).ψ ∪ support (e c).ψ)

noncomputable def Branch.lat (S : Finset κ) : Submodule (UnitBallSubring₆ K) L.Fun := L.lat j (ρ * Branch.prod e S)

variable {p j ρ e d}

theorem Branch.lat_anti : Antitone (lat L j ρ e) := fun _ _ l => Label.lat_mono <| .of_forall fun i g z =>
  mul_le_mul_right (prod_le_prod_of_subset_of_le_one (f := fun c => (e c).weight) l (fun _ _ _ => logWeight_le_one _ _ _) i g z) _

namespace Roomy

variable [DecidableEq κ] (h : Roomy p j ρ e) (F : IsCutForest p e d) {S E : Finset κ}
include h F

theorem mem_sup (u : ∀ c ∈ S ∪ E, ∀ k ∈ S ∪ E, k ≠ c → ¬Exchange.Coprime (Branch.lat L j ρ e) c k) (o : ∀ c ∈ E, ∀ k ∈ S, k ≠ c ∧ d k ≤ d c) {x}
    (m : x ∈ Branch.lat L j ρ e S) (s : x ∈ Submodule.span (Bop K)ᵐᵒᵖ ↑(E.sup (Branch.lat L j ρ e {·}))) :
    x ∈ E.sup fun c => Branch.lat L j ρ e (insert c S) := by
  have f : IsForest (fun c : ↥(S ∪ E) => e c) (d ·) := fun ⟨c, x⟩ ⟨k, y⟩ n l =>
    have n : k ≠ c := by simpa using n
    (F.out c k n l).resolve_right fun ⟨b, a, d, s⟩ => u k y c x n.symm fun S => by
      have q := areCoprime_logWeight (σ := σ) (F.tame c).1 (F.tame c).2 (fun t => (e (cond t k c)).edge) d s
      by_cases i : k ∈ S; simp [i]
      by_cases o : c ∈ S; simp [o]
      have g := And.intro (h.isGood (insert k S)) (And.intro (h.isGood (insert c S)) (h.isGood (insert c (insert k S))))
      have w {c S} (n : c ∉ S) : ρ * Branch.prod e (insert c S) = ρ * Branch.prod e S * (e c).weight := by rw [Branch.prod, prod_insert n, mul_assoc, mul_comm (e c).weight]; rfl
      simp only [Branch.lat, w (show c ∉ insert k S by simp [o, n.symm]), w i, w o, Branch.weight, a, b] at g ⊢
      exact ⟨q.lat_le L (by simpa using ⟨h.isGood S, g⟩), (q.lat_inf L (h.isGood S).isNefApproximable_of_isGood).le⟩
  have div := h.divides (.subtype _) f F.tame L (S := S.subtype _) (E := E.subtype _) fun c a k b => mod_cast o c (mem_subtype.1 a) k (mem_subtype.1 b)
  rw [subtype_map_of_mem fun _ => mem_union_left _] at div
  have l : E.sup (Branch.lat L j ρ e {·}) ≤ (⨆ c ∈ E.subtype (· ∈ S ∪ E), L.T j (ρ * (e c).weight)).restrictScalars _ := Finset.sup_le fun c k x m =>
    (Submodule.restrictScalars_mem ..).2 <| Submodule.mem_iSup_of_mem ⟨c, mem_union_right _ k⟩ <| Submodule.mem_iSup_of_mem (mem_subtype.2 k) <|
      (L.span_lat _ _).le (Submodule.subset_span (by simpa [Branch.lat, Branch.prod] using m))
  refine SetLike.le_def.1 (iSup₂_le fun c k => le_sup_of_le (mem_subtype.1 k) ?_) (div x m ((Submodule.span_le (R := (Bop K)ᵐᵒᵖ)).2 (fun _ m => (Submodule.restrictScalars_mem ..).1 (l m)) s))
  simp only [Branch.lat, Branch.prod, prod_insert fun m => (o c (mem_subtype.1 k) c m).1 rfl, mul_assoc, mul_comm (e c).weight]; rfl

theorem spreads (S E) : Disjoint S E → Exchange.Spreads (Branch.lat L j ρ e) S E := Exchange.spreads (Branch.lat_anti L) d fun _ _ n u o _ m =>
  h.mem_sup L F u (fun c a k b => ⟨n.forall_ne_finset b a, o k b c a⟩) m.1 (Submodule.subset_span m.2)

theorem sup_inf (𝔉 𝔊 : Finset (Finset κ)) : 𝔉.sup (Branch.lat L j ρ e) ⊓ 𝔊.sup (Branch.lat L j ρ e) = (𝔉 ⊻ 𝔊).sup (Branch.lat L j ρ e) :=
  Exchange.sup_inf (Branch.lat_anti L) (h.spreads L F) 𝔉 𝔊

theorem saturated (𝔉 : Finset (Finset κ)) (t) : deep t (𝔉.sup (Branch.lat L j ρ e)) ⊓ Branch.lat L j ρ e ∅ ≤ 𝔉.sup (Branch.lat L j ρ e) := fun x m =>
  Exchange.mem_sup (Branch.lat_anti L) (h.spreads L F) m.2 fun E k => by
    by_cases! u : ∀ c ∈ E, ∀ k ∈ E, k ≠ c → ¬Exchange.Coprime (Branch.lat L j ρ e) c k
    · have s := deep_mono (le_refl t) (Exchange.sup_le_of_meets (Branch.lat_anti L) k) (Submodule.mem_inf.1 m).1
      simpa only [insert_empty] using h.mem_sup L F (S := ∅) (by rwa [empty_union]) (by simp) m.2 (mem_span_iff_deep.2 ⟨t, s⟩)
    obtain ⟨c, a, k, b, -, u⟩ := u
    have l := (u ∅).1
    simp only [insert_empty] at l
    exact SetLike.le_def.1 (l.trans (_root_.sup_le (le_sup_of_le a le_rfl) (le_sup_of_le b le_rfl))) m.2

end SteinbergRankThree.Bundles.Roomy
