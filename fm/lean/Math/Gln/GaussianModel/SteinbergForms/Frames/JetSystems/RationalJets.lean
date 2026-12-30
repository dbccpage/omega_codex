import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.Entropy
import Gln.GaussianModel.SteinbergForms.Frames.RationalTowers.PolynomialWidth

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

def Cell.IsBlock {G : DimGroup} (ψ : Cell G) : Prop := ∃ (t : Width) (f : _), t • cube f = ψ

namespace Variety.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)

def NoFiner (φ : Cell G) (B : Ω.Sub Unit) : Prop := ∀ {ψ E ρ}, S.IsCell ψ → S.IsCell E → φ.Margin ψ E → φ ≤ E → E.area / φ.area < ρ →
  exc ⊤ (v.shade ψ 0 B) ≤ ρ * exc ⊤ B

theorem thin_noFiner {ψ : Cell G} {δ : ℝ} (u : S.nhd ∈ 𝓝ˢ ψ.supp) (z : ψ ≠ 0) (p : 0 < δ) :
    ∀ᶠ φ : Cell G in G.thin, ∀ B, v.NoFiner φ B → φ.area * exc ⊤ (v.shade ψ 0 B) ≤ (1 + δ) * ψ.area * exc ⊤ B := by
  have q := half_pos (mul_pos p (area_pos.2 z))
  obtain ⟨E, i, s, -, big⟩ := ψ.exists_outside u q
  filter_upwards [i.margin_left, S.thin_isCell, Cell.tendsto_area_thin.eventually_lt_const q] with φ m e small B h
  have := e.pos
  grw [h (E := E ⊔ φ) (ρ := (1 + δ) * ψ.area / φ.area) ⟨subset_of_mem_nhdsSet u, z⟩
    ⟨supp_sup_eq .. ▸ Set.union_subset s e.1, area_pos.1 (e.pos.trans_le (area_mono le_sup_right))⟩ (m.mono le_rfl le_rfl le_sup_left) le_sup_right
    (by gcongr; linarith [area_sup_le E φ])]
  exact le_of_eq (by field)

end Variety.Var

namespace Functions.Realisation
open Variety.Var SteinbergRankThree.Pads
variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {ρ ρ' : 𝓕.Realisation} {τ : Scaling G} {ψ : Cell G}

theorem isEntropy_jetEnt (e : ρ.S.IsCell ψ) : 𝓕.IsEntropy fun X => ρ.v.jetEnt ψ (push ρ.emb X) := fun X M Λ ε l h => by
  let W : Weight ρ.v.const ρ.v.field := ⟨ρ.v.field, ρ.v.const_le, le_rfl, ρ.v.acts ψ, fun _ _ a b => ρ.v.acts_le_add e a b _ _,
    fun _ _ a b => ρ.v.acts_sup_add_inf e a b _ _, fun y a => ρ.v.acts_const_left e a y, fun g _ a => ρ.v.acts_perm e a g _,
    fun _ a n c y o p q => by simpa using ρ.v.acts_mul e a n c y o p q⟩
  have full (X : FullSys Fn) := push_full ρ.emb X.2 ρ.mem
  have same (X : FullSys Fn) : ρ.v.jetEnt ψ (push ρ.emb X) = W.ent (push ρ.emb X) := by
    obtain ⟨A, a, -, eq⟩ := full X
    rw [cost_jetEnt_eq_integral_jetShareBelow e (ρ.over_full X), ← eq, W.ent_sys a, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ⟨p, l⟩ => ?_
    have : W.flag t A = ρ.v.shade ψ t A := by unfold Variety.Var.shade; rfl
    rw [jetCostShareBelow_sys e (Class.top _) a, minExcessBelowCost_eq e (Class.top _) a ⟨p.le, l⟩, top_inf_eq, Weight.hull, this]
    change _ = (_ + ρ.v.acts ψ _ A / t) / _
    field
  have := W.ent_mul_le_hull (full X) (full M) l ((ρ.hull_push (over_of_full X.2 _) (by positivity)).trans_le h)
  rwa [← map_mul, ← Submonoid.coe_mul, ← same, ← same, rank_push] at this

namespace Agrees
variable (h : ρ.Agrees ρ' τ) (b : ψ.IsBlock) (e : ρ.S.IsCell ψ) (e' : ρ'.S.IsCell (τ.app ψ))
include h b e e'

theorem exists_shade (A : Fn.Sub Unit) (c) : ∃ Y, ρ.emb Y = ρ.v.shade ψ c (ρ.emb A) ∧ ρ'.emb Y = ρ'.v.shade (τ.app ψ) c (ρ'.emb A) := by
  have k := h b e.2 e.1 e'.1 A
  have a := ρ.mem A; have a' := ρ'.mem A
  obtain l | rfl | p := lt_trichotomy c 0
  · exact ⟨⊥, by simp [ρ.v.shade_of_neg e a l, ρ'.v.shade_of_neg e' a' l]⟩
  · have i : Isometry fun Y : Fn.Sub Unit => (ρ.emb Y, ρ'.emb Y) := .of_dist_eq fun _ _ => by simp [Prod.dist_eq]
    simpa using i.isClosedEmbedding.isClosed_range.mem_of_tendsto
      (((ρ.v.tendsto_shade e a 0).prodMk_nhds (ρ'.v.tendsto_shade e' a' 0)).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))
      (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun c m => by simpa using k c m)
  obtain l | l := lt_or_ge c 1
  · exact k c ⟨p, l⟩
  · exact ⟨⊤, by simp [ρ.v.shade_of_one_le e a l, ρ'.v.shade_of_one_le e' a' l]⟩

theorem jetEnt_eq (X : FullSys Fn) : ρ'.v.jetEnt (τ.app ψ) (push ρ'.emb X) = ρ.v.jetEnt ψ (push ρ.emb X) := by
  obtain ⟨A, -, -, eq⟩ := X.2
  rw [cost_jetEnt_eq_integral_jetShareBelow e (ρ.over_full X), cost_jetEnt_eq_integral_jetShareBelow e' (ρ'.over_full X), ← eq]
  have same c : rk (ρ'.v.shade (τ.app ψ) c (ρ'.emb A)) = rk (ρ.v.shade ψ c (ρ.emb A)) := by
    obtain ⟨Y, x, y⟩ := h.exists_shade b e e' A c
    simp [← x, ← y]
  simp [jetCostShareBelow_sys e (Class.top _) (ρ.mem A), jetCostShareBelow_sys e' (Class.top _) (ρ'.mem A), minExcessBelowCost, exc, same]

end Agrees

variable {I : Type} [Nonempty I] {σ : I → 𝓕.Realisation} {τ : I → Scaling G} (h : ∀ i, ρ.Agrees (σ i) (τ i)) (b : ψ.IsBlock) (e : ρ.S.IsCell ψ)
  (e' : ∀ i, (σ i).S.IsCell ((τ i).app ψ)) (A : Fn.Sub Unit)
include h b e e'

theorem exists_shades (c) : ∃ Y, ∀ i, (σ i).emb Y = (σ i).v.shade ((τ i).app ψ) c ((σ i).emb A) := by
  choose Y x y using fun i => Agrees.exists_shade (h i) b e (e' i) A c
  obtain ⟨j⟩ := ‹Nonempty I›
  exact ⟨Y j, fun i => ρ.emb.eq_iff.1 ((x i).trans (x j).symm) ▸ y i⟩

theorem exists_jets [IsRich E] : ∃ B, ∀ i, (σ i).v.IsJets ((τ i).app ψ) ((σ i).emb A) ((σ i).emb B) ∧ (σ i).v.NoFiner ((τ i).app ψ) ((σ i).emb B) := by
  choose Y y using exists_shades h b e e' A
  obtain ⟨R, r, o⟩ := exists_on A
  obtain ⟨u, Z, w, k, z, d, oU⟩ := SteinbergRankThree.IsEnergyMinimisingPair.exists_label 𝓕.const.rich_range r
  have oA i : On Zᶜ ((σ i).emb A) := by simpa using On.compl o d.symm
  obtain ⟨j⟩ := ‹Nonempty I›
  have int := u.hasIntegral_of_monotone (A := Y) (fun _ _ l => (σ j).emb.le_iff.1 (by rw [y, y]; exact (σ j).v.monotone_shade (e' j) ((σ j).mem A) l))
    fun c => oU.off (by simpa [← y] using (σ j).v.on_shade (e' j) ((σ j).mem A) (oA j) c)
  refine ⟨u.integral Y, fun i => ?_⟩
  have a := (σ i).mem A
  have o : (u.image (σ i).emb.toEmb).In (On Z) := fun V => show On Z ((σ i).emb _) by simpa using oU V
  have c : (u.image (σ i).emb.toEmb).In (σ i).v.const.toClass := fun V => (σ i).const_emb (k V)
  have jets := (σ i).v.isJets_stack (e' i) a (by exact w) c (o.off (oA i))
  rw [(int.image (σ i).emb).unique ((σ i).v.hasIntegral_stack (e' i) a (o.off (oA i))) (y · i)]
  refine ⟨jets, fun p q m l lt => ?_⟩
  obtain ⟨X, -, zero, few⟩ := (σ i).v.exists_acts_stack (by exact w) c z o (oA i) (e' i) q p m l a (Class.top _) le_top lt
  grw [← (σ i).v.le_shade_of_acts p (jets.field (e' i) a) zero le_rfl, few, jets.excess_eq_excess_of_const (e' i) a (Class.top _) le_top]

end Functions.Realisation
end SteinbergForms
