import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.RelationInverseImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.NarrowFractions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Covers (Cvx Respects Ultra)

variable {P P₀ V : Type} [Divisors P] [Divisors P₀] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {pull : (P₀ → ℝ) → P → ℝ} {Q : P → ℝ} {L : Compare.Level X pull Q} {M N : Y.Mod L.H}
  {B : ℝ → Set X.self.Fn} {w θ δ ν : ℝ} {R : ∀ a, Submodule Y.Cᵐᵒᵖ (N.obj a)} {a b : ℝ × ℝ}

variable (B w R) in
structure IsLinear : Prop where
  pos : 0 ≤ L.Q.1 ∧ 0 ≤ L.Z.1
  one : 1 ∈ B 0
  mem {e : ℝ} : B e ⊆ X.self.secs (e • L.Z.1)
  const (a : Deg L.H) (c) : R a ≤ (R a).comap (mul N a a (Y.const c)).hom
  base ⦃a b : ℝ × ℝ⦄ ⦃e : ℝ⦄ : 0 ≤ a → b ≤ (w, w) → 0 ≤ e → a.1 < b.1 → a.2 + e < b.2 → ∀ s ∈ B e, ∃ c, mk₂ c = s ∧
    ∀ δ > 0, ∃ θ > 0, ∀ᶠ q in iteratedPairUltrafilter, Respects L.p R θ δ (L.row a) (L.row b) (ev (c q))

theorem IsLinear.comap (h : IsLinear B w R) (i : M ⟶ N) : IsLinear B w fun a => (R a).comap (i.app a).hom :=
  ⟨h.pos, h.one, (h.mem ·), fun a c _ m => (congrArg (· ∈ R a) (map_mul_apply i ..)).mpr (h.const a c m), fun _ _ _ p q r s t u m =>
    (h.base p q r s t u m).imp fun _ => .imp_right fun k δ z => (k δ z).imp fun _ => .imp_right (·.mono fun _ => respects_comap i)⟩

theorem IsLinear.le (h : IsLinear B w R) {t e : ℝ} (x : a.1 + t ≤ b.1) (y : a.2 + e ≤ b.2) : t • L.Q.1 + e • L.Z.1 ≤ (L.row b - L.row a).1 :=
  (add_le_add (smul_le_smul_of_nonneg_right (le_sub_iff_add_le'.2 x) h.pos.1) (smul_le_smul_of_nonneg_right (le_sub_iff_add_le'.2 y) h.pos.2)).trans_eq (by push_cast; module)

namespace Lifts
variable {W : Deg L.H → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module Y.flat.Cᵐᵒᵖ (W a)] [AddCommGroup V] [Module Y.flat.Cᵐᵒᵖ V] {U : Ultra (fun _ => N) W}
  {y : X.self.Fn →+* Module.End Y.flat.Cᵐᵒᵖ V} (Λ : Lifts U y)

theorem maps {a b : Deg L.H} {s} (m : s ∈ X.self.secs ↑(b - a)) : (Λ.ι a).range.map (y s) ≤ (Λ.ι b).range := by
  obtain ⟨f, e, -⟩ := Λ.acts m
  rw [← LinearMap.range_comp, ← e]; exact LinearMap.range_comp_le_range ..

variable (w R) in
def family (a : ℝ × ℝ) := (Λ.ι (L.row a)).range ⊓ ⨅ b ∈ Set.Ioc a.1 w ×ˢ Set.Ioc a.2 w, Rk.closure (Λ.pre R (L.row b))

theorem family_le (x : a.1 < b.1) (y : a.2 < b.2) (top : b ≤ (w, w)) : Λ.family w R a ≤ Rk.closure (Λ.pre R (L.row b)) := inf_le_of_right_le (iInf₂_le b ⟨⟨x, top.1⟩, y, top.2⟩)

theorem map_family (x : a.1 < b.1) (y : a.2 < b.2) (top : b ≤ (w, w)) (f : Module.End _ V) (S) : Rk ((Λ.family w R a).map f) S ≤ Rk ((Λ.pre R (L.row b)).map f) S := by
  rw [Rk.map_left, Rk.map_left]; exact (Rk.mono_left (Λ.family_le x y top)).trans (Rk.closure_left ..).le

variable (h : IsLinear B w R)
include h

theorem mono : Monotone (Λ.family w R) := fun a b l => inf_le_inf
  (by simpa [Module.End.one_eq_id] using Λ.maps (a := L.row a) (b := L.row b) ⟨1, X.self.all.one (le_trans (by simp) (h.le (t := 0) (e := 0) (by simpa using l.1) (by simpa using l.2))), rfl⟩)
  (biInf_mono fun _ m => ⟨⟨l.1.trans_lt m.1.1, m.1.2⟩, l.2.trans_lt m.2.1, m.2.2⟩)

theorem full (c : X.self.C) : (Λ.family w R a).map (y (emb _ _ c)) ≤ Λ.family w R a :=
  le_inf ((Submodule.map_mono inf_le_left).trans (Λ.maps (by simpa using emb_const_mem_sections c))) <| le_iInf₂ fun _ m =>
    Rk.le_closure_iff.2 (le_zero_iff.1 ((Λ.map_family m.1.1 m.2.1 ⟨m.1.2, m.2.2⟩ ..).trans (Λ.const (h.const _) c).le))

variable (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => N)
include thick

theorem null {e s} (z : 0 ≤ a) (top : b ≤ (w, w)) (pos : 0 ≤ e) (p : a.1 < b.1) (q : a.2 + e < b.2) (m : s ∈ B e) : Rk ((Λ.pre R (L.row a)).map (y s)) (Λ.pre R (L.row b)) = 0 := by
  obtain ⟨c, rfl, k⟩ := h.base z top pos p q s m
  exact Λ.exact L.big thick L.ample (Compare.mem_sections_of_le₂ (le_trans (by simp) (h.le (t := 0) (by linarith) q.le)) (h.mem m)) k

theorem le_family (z : 0 ≤ a) : Λ.pre R (L.row a) ≤ Λ.family w R a := le_inf LinearMap.map_le_range <| le_iInf₂ fun b m => Rk.le_closure_iff.2 <| by
  simpa [Module.End.one_eq_id] using Λ.null h thick (b := b) z ⟨m.1.2, m.2.2⟩ le_rfl m.1.1 (by simpa using m.2.1) h.one

theorem base {a b c e : ℝ} {s} (x : 0 ≤ a) (z : 0 ≤ b) (pos : 0 ≤ e) (lt : b + e < c) (m : s ∈ B e) : (Λ.family w R (a, b)).map (y s) ≤ Λ.family w R (a, c) := by
  refine le_inf ((Submodule.map_mono inf_le_left).trans (Λ.maps (Compare.mem_sections_of_le₂ (le_trans (by simp) (h.le (a := (a, b)) (b := (a, c)) (t := 0) (add_zero a).le lt.le)) (h.mem m)))) (le_iInf₂ fun u k => ?_)
  obtain ⟨t, p, q⟩ := exists_between k.1.1
  exact Rk.le_closure_iff.2 (le_zero_iff.1 ((Λ.map_family (a := (a, b)) (b := (t, c - e)) p (lt_sub_iff_add_lt.2 lt) ⟨q.le.trans k.1.2, (sub_le_self _ pos).trans (k.2.1.le.trans k.2.2)⟩ ..).trans
    (Λ.null h thick ⟨x.trans p.le, show 0 ≤ c - e by linarith⟩ ⟨k.1.2, k.2.2⟩ pos q ((sub_add_cancel c e).trans_lt k.2.1) m).le))

theorem takes {u : ℝ × ℝ} {c τ β t} (p : u.1 < a.1) (q : u.2 < a.2) (top : a ≤ (w, w)) (z : 0 ≤ b) (le : a.1 + t ≤ b.1 ∧ a.2 ≤ b.2) (k : Respects L.p R θ δ (L.row a) (L.row b) (ev c))
    (cv : Cvx L.Z) (m : ν ∈ Set.Ico 0 θ) (unit : IsUnit τ) (den : τ ∈ X.self.secs (ν • L.Q.1)) (num : β ∈ X.self.secs (t • L.Q.1 + ν • L.Q.1)) (near : ‖X.self.embed c * τ - β‖ ≤ ν)
    (fin : Rk (Λ.ι (L.row a - ν • L.Q)).range ⊥ ≠ ∞) : Rk ((Λ.family w R u).map (y (X.self.embed c))) (Λ.family w R b ⊔ (y (X.self.embed c * τ - β)).range) ≤
      Rk (Λ.ι (L.row a)).range (Λ.ι (L.row a - ν • L.Q)).range + .ofReal δ := by
  refine (Λ.map_family p q top ..).trans ((Rk.anti_right (sup_le_sup_right (Λ.le_family h thick z) _)).trans (Λ.letter L.big thick L.ample k m.2
    ((Cvx.of (L.fixed.symm ▸ L.nef : IsConvex L.Q.1)).smul m.1).congr (cv.smul m.1).congr unit (by rwa [sub_sub_cancel]) (Compare.mem_sections_of_le₂ ?_ num) near fin))
  rw [← sub_add]; exact add_le_add (le_trans (by simp) (h.le (e := 0) le.1 (by simpa using le.2))) le_rfl

end Lifts
end FormsAsCovers.Summit.Robustness.RegularPairs
