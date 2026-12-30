import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Germs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LineDifferences
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.NefTwist

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam Function Filter Bundles.Flat
open Bundles (logGap logSpread graphsOf)
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {e : Edge ι}

@[simps] def proj (a : ι) : Bundles.Map (ι → Hs) (ι → Γ) (ι → G) Hs Γ G :=
  ⟨Pi.evalMonoidHom _ a, (· a), (· a), isFn_apply a, continuous_apply a, measurable_pi_apply a, fun _ _ => rfl, fun _ _ => rfl⟩

structure IsLog (e : Edge ι) (μ ν : Lines ι) : Prop where
  positive : Positive ν
  like : Line.Like (μ.1 + .twist e) (.graph e + ν.1)
  ω (g z) : μ.1.ω g z = graphsOf (proj e.a) (proj e.b) e.U logGap g z * ν.1.ω g z

theorem exists_isLog (h : Sparse logSpread e.U) : ∃ μ ν, IsLog e μ ν := by
  classical
  obtain ⟨μ₀, m, ν₀, -, -, p, w⟩ := Relations.exists_of_isVertical
    (isVertical_graphsOf (proj e.a) (proj e.b) e.measurable e.bounded twist_pos twist_smul twist_eq_one isTrop_twist)
  simp only [Bundles.rpow_logb (graphsOf_pos _ _ twist_pos ..)] at w
  let κ : PiLine ι := 24 • (.canon e.a + .canon e.b) + μ₀
  have k : κ ∈ admissible ι := add_mem (nsmul_mem (add_mem (canon_mem _) (canon_mem _)) _) m
  let ν := .twist e + κ
  let μ : PiLine ι := { ν with
    ω g z := ν.ω g z * graphsOf (proj e.a) (proj e.b) e.U logGap g z
    keeps γ g z := by rw [← mul_assoc, ν.keeps, graphsOf, Bundles.graphProd_smul]; simp [Bundles.logGap_smul]
    step R := (ν.step R).map₂ (f' := fun g (z : region _ R) => graphsOf (proj e.a) (proj e.b) e.U logGap g z) (fun C c => by
      obtain ⟨F, f⟩ := exists_finset (proj e.a) (proj e.b) e.bounded c R
      refine (IsStep.pi (fun δ : F => isStep_mem (Lam.measurable_shift e.a e.b δ e.measurable)) C c).imp fun S ⟨m, k⟩ => ⟨m, fun g p g' q s => funext fun z => ?_⟩
      replace f := f (fun u y z => if u ∈ e.U then logGap y z else 1) (by simp +contextual) (by simp +contextual [logGap_of_far])
      exact (f g p z z.2).trans (.trans (Finset.prod_congr rfl fun δ m => by
        exact if_congr (iff_of_eq (congrFun (k g p g' q s) ⟨δ, m⟩)) rfl rfl) (f g' q z z.2).symm)) (· * ·)
    nef g := by
      convert ((nef_logGraphs h e.U (g e.a) (g e.b)).comp (φ := fun z : ι → Hs => (z e.a, z e.b)) (by is_fn)).semiample.mul (ν₀.nef g) using 2 with z
      obtain ⟨δ, n⟩ := exists_nearest (proj e.a) (proj e.b) h g z
      have := n.graphProd (F := fun u y z => if u ∈ e.U then twist y z * if u ∈ e.U then logGap y z else 1 else 1)
        (by simp +contextual) (by simp +contextual [twist_eq_one, logGap_of_far])
      simp only [Bundles.graphProd, proj_base, proj_leaf] at this
      simp only [Pi.mul_apply, Set.mem_preimage, finprod_eq_if, this, ν, κ, Line.twist, Line.add_ω, Line.nsmul_ω, Line.canon_ω, w,
        n.graphsOf le_rfl twist_eq_one, n.graphsOf le_rfl logGap_of_far, proj_base, proj_leaf]
      split_ifs <;> ring }
  have l : Line.Like μ (.graph e + κ) := by
    have this (g z) : graphGap e.a e.b e.U g z ≤ graphsOf (proj e.a) (proj e.b) e.U logGap g z ∧
        graphsOf (proj e.a) (proj e.b) e.U logGap g z ≤ ℓ ^ 37 * graphGap e.a e.b e.U g z := by
      obtain ⟨δ, n⟩ := exists_nearest (proj e.a) (proj e.b) h g z
      rw [show graphGap e.a e.b e.U g z = graphsOf (proj e.a) (proj e.b) e.U gap g z from finprod_congr fun _ => finprod_eq_if,
        n.graphsOf le_rfl logGap_of_far, n.graphsOf le_rfl gap_of_far]
      split_ifs; exacts [⟨Bundles.gap_le_logGap .., Bundles.logGap_le_gap ..⟩, by simpa using one_le_pow₀ one_lt_ell.le]
    have a (g z) : (Line.graph e + κ).ω g z = ν.ω g z * graphGap e.a e.b e.U g z := mul_right_comm ..
    exact ⟨⟨rfl, ℓ ^ 37, fun g z => by rw [a, mul_left_comm]; exact mul_le_mul_right (this g z).2 _⟩,
      .of_le rfl fun g z => a g z ▸ mul_le_mul_right (this g z).1 _⟩
  exact ⟨⟨μ, admissible_of_like l (add_mem (graph_mem e) k)⟩, ⟨ν, add_mem (twist_mem e) k⟩,
    fun g z => by simp [ν, κ, Line.twist, w, p, graphsOf_pos _ _ twist_pos],
    by convert Line.Like.add l (Line.Like.refl (.twist e)) using 1; simp only [ν]; abel, fun _ _ => mul_comm ..⟩

theorem Germ.exists_near (o : Germ ι) {B} (h : Sparse (B * B) e.U) : ∃ δ, ∀ᶠ g : ι → G in o.𝒰, ∀ ε ≠ δ, shift (g e.a) (g e.b) ε ∈ e.U →
    B ≤ spread (unitMat ε • (o.v e.a).pt) (o.v e.b).pt := by
  classical
  obtain ⟨C, m, c⟩ := o.bounded
  obtain ⟨R, l⟩ := pow_unbounded_of_one_lt (height (o.v e.a).pt ⊔ B * height (o.v e.b).pt) one_lt_ell
  obtain ⟨F, f⟩ := finite_graphs e.a e.b e.bounded c R
  refine ((Ultrafilter.eventually_exists_mem_iff (insert 1 F).finite_toSet).1 (Eventually.mono m fun g m => ?_)).imp fun _ => And.right
  by_cases! c : ∀ ε, shift (g e.a) (g e.b) ε ∈ e.U → B ≤ spread (unitMat ε • (o.v e.a).pt) (o.v e.b).pt
  · exact ⟨1, by simp, fun ε _ => c ε⟩
  obtain ⟨δ, a, b⟩ := c
  refine ⟨δ, Finset.mem_insert_of_mem <| f g m (update (fun _ => (o.v e.a).pt) e.b (unitMat δ • (o.v e.a).pt))
    (mem_region_pi.2 fun i => mem_region_iff_height.2 (le_trans ?_ l.le)) δ (subset_closure a) (by simp [e.ne]), fun ε n u => not_lt.1 fun s => ?_⟩
  · rw [update_apply]; split
    exacts [le_sup_of_le_right (by grw [height_le_spread (o.v e.b).pt, spread_comm, b]), le_sup_left]
  · exact ((h.shift _ _ u a n (o.v e.a).pt).trans (spread_triangle _ (o.v e.b).pt _)).not_gt (mul_lt_mul'' s (spread_comm .. ▸ b) zero_le zero_le)

end SteinbergRankThree.Picard.Minors
