import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PoleLengths
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace RankTwoForms.Integers.Cells
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open Maass.Reduction.ValuationRanks.Valuations (HasValue pol_eq)

variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t : ∀ i, Tests (F i)} (V : ValuedLimit 𝒰 F t)

theorem le_test_graph {K : Lin} [Tensor K] [ValuedField K] {g : K.Map ι κ} {θ} (h : g.act (ball 0) ≤ ball 0) (p : 0 < θ) : Nat.card ι ≤ test θ .fst g.graph :=
  (sub_nonpos.1 ((pol_eq _ g).ge.trans (pol_le_iff.2 h))).trans (rk_map_red_le_test _ _ p)

theorem graph_sub {L : Lin} (f g : L.Map ι κ) :
    (f - g).graph = (relOfMat (.fst - .snd)).relComp ((f.graph.relProd g.graph).relComp (relOfMat (.pair 1 1))) := by
  simp only [← Lin.Map.graph_ofMat, ← Lin.Map.graph_prod, ← Lin.Map.graph_comp]; congr 1; ext; simp

theorem ultralimitMap_sub (f g : ∀ i, (F i).Map ι κ) [HasLim fun i => (f i).graph] [HasLim fun i => (g i).graph] :
    ulim 𝒰 (fun i => (f i - g i).graph) = (ultralimitMap 𝒰 f - ultralimitMap 𝒰 g).graph := by simp only [graph_sub, ultralimit_relComp, ultralimit_relProd, ultralimit_relOfMat, ultralimit_graph]

theorem graph_inv {L : Lin} (u : (L.Map ι ι)ˣ) : u⁻¹.1.graph = u.1.graph.relSymm := rel_ext fun x y => by
  simp only [Lin.Map.rel_graph, rel_relSymm]
  constructor <;> rintro rfl; exacts [congr($u.mul_inv x), congr($u.inv_mul y)]

theorem hasMap_inv {L : Lin} {P : Class L} {u : (L.Map ι ι)ˣ} (h : P.HasMap u.1) : P.HasMap u⁻¹.1 := show P _ from graph_inv u ▸ P.relSymm h

structure Tends (f : ∀ i, (F i).Map ι κ) (g : V.K.Map ι κ) : Prop where
  hasLim : HasLim fun i => (f i).graph
  eq : V.lim (fun i => (f i).graph) = g.graph

theorem exists_tends (f : ∀ i, (F i).Map ι κ) (l : HasLim fun i => (f i).graph) (h : ∀ᶠ i in 𝒰, ∀ θ > 0, Nat.card ι ≤ t i θ .fst (f i).graph) :
    ∃ g, Tends V f g ∧ g.act (ball 0) ≤ ball 0 := by
  have r := (V.le_rk_map_red_iff (f := .fst) (X := fun i => (f i).graph)).2 fun θ p ε e => h.mono fun _ h => le_add_of_le_of_nonneg (h θ p) e.le
  obtain ⟨g, e⟩ := exists_graph_of_poleLen (X := V.lim fun i => (f i).graph) (by simp [poleLen_eq_zero.2 (eq_of_le_of_rk_le le_top (rk_top.trans_le r))])
    (V.rk_lim_le (by simp))
  exact ⟨g, ⟨l, e.symm⟩, by rwa [← pol_le_iff, pol_eq, sub_nonpos, e]⟩

namespace Tends
variable {V} {f f' : ∀ i, (F i).Map ι ι} {g g' : V.K.Map ι ι}

theorem one : Tends V (fun _ => 1) (1 : V.K.Map ι ι) := by constructor <;> simp only [← Lin.Map.ofMat_one, Lin.Map.graph_ofMat, V.lim_relOfMat]; infer_instance

theorem mul : Tends V f g → Tends V f' g' → Tends V (fun i => f i * f' i) (g * g') := fun ⟨_, a⟩ ⟨_, b⟩ => by
  rw [ValuedLimit.lim, ultralimit_graph] at a b
  exact ⟨HasLim.graph_comp f' f, by simp only [ValuedLimit.lim, Lin.Map.mul_eq_comp, ultralimit_graph, ultralimitMap_comp]; exact HasValue.comp (x := V.point.toSpec) a b⟩

protected theorem sub : Tends V f g → Tends V f' g' → Tends V (fun i => f i - f' i) (g - g') := fun ⟨_, a⟩ ⟨_, b⟩ => by
  rw [ValuedLimit.lim, ultralimit_graph] at a b
  exact ⟨by simp only [graph_sub]; infer_instance, by rw [ValuedLimit.lim, ultralimitMap_sub]; exact HasValue.sub (x := V.point.toSpec) a b⟩

theorem unique (h : Tends V f g) (k : Tends V f' g') (e : ∀ᶠ i in 𝒰, f i = f' i) : g = g' :=
  have := h.1; have := k.1
  Lin.Map.graph_injective (h.2.symm.trans ((V.lim_congr (e.mono fun _ => congrArg _)).trans k.2))

theorem «on» (h : Tends V f g) {S} (o : ∀ i, (On S).HasMap (f i)) : (On S).HasMap g := have := h.1; show On S _ from h.2 ▸ V.on_lim (.of_forall o)

end Tends

theorem exists_tends_unit {S : Set Site} (c : S.Countable) (f : ∀ i, ((F i).Map ι ι)ˣ) (o : ∀ i, (On S).HasMap (f i).1)
    (h : ∀ᶠ i in 𝒰, ∀ θ > 0, Nat.card ι ≤ t i θ .fst (f i).1.graph) (k : ∀ᶠ i in 𝒰, ∀ θ > 0, Nat.card ι ≤ t i θ .fst (f i)⁻¹.1.graph) :
    ∃ g : (V.K.Map ι ι)ˣ, Tends V (fun i => (f i).1) g.1 ∧ Tends V (fun i => (f i)⁻¹.1) g⁻¹.1 ∧ g.1.act (ball 0) ≤ ball 0 ∧ g⁻¹.1.act (ball 0) ≤ ball 0 := by
  obtain ⟨g, a, x⟩ := exists_tends V _ (.of_on c o) h; obtain ⟨g', b, y⟩ := exists_tends V _ (.of_on c fun i => hasMap_inv (o i)) k
  exact ⟨⟨g, g', (a.mul b).unique .one (by simp), (b.mul a).unique .one (by simp)⟩, a, b, x, y⟩

end RankTwoForms.Integers.Cells
