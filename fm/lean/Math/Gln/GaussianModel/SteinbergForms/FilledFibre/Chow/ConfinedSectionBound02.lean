import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.SiegelLemma

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set SteinbergForms.Leaf.Potential MeasureTheory MulOpposite Cells
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Pt Setting pw)
open scoped MatrixGroups Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {Q : Problem K (m + 1) G} {O U : Set G} {𝒜 ℬ : Set (Set (Pt (m + 1)))} {Ψ : Pt (m + 1) → ℝ}
  {B C C₀ E F Θ θ κ r t y : ℝ} {Z : Set Site} {S : L.Fun} {Y : Set (Pt (m + 1))} {z : Pt (m + 1)}

namespace Fraction
variable (X : Fraction L Q O 𝒜 Ψ B Θ E)

def Reads (Z : Set Site) (S : L.Fun) (U : Set G) (r : ℝ) : Prop := ∀ g ∈ O, ∀ z ∈ ⋃₀ 𝒜, (X.J g z).On Z ∧
  ∀ (c : Bop K) t, c.On Zᶜ → Low (L.left c S) (g • U) {y | apart z y ≤ r} t → Deep t (c * X.b g z)

variable {X} in
theorem Reads.cost_colength_le_of_confined {g N} {P : Bop K} (h : X.Reads Z S U r) (d : Disjoint Q.sites Z) (i : g ∈ O) (j : z ∈ ⋃₀ 𝒜) (n : N ∈ Q.inst C θ g z) (o : P.On Zᶜ)
    (k : Deep (t - Ψ z) ((1 - P) * X.b g z)) (neg : y ≤ 0) (l : t ≤ θ + y) : X.cost θ y g z N ≤ cost N θ (Q.old ⊔ P.lattice) + (θ + y - t) := by
  have w (x : Bop K) := x.lattice_within
  have big := Q.ball_le n; have lies := Q.lies n; have oJ := (h g i z j).1; have oN := Q.on_new
  have le : twist (Ψ z - y) (X.b g z).lattice ≤ (X.J g z).val.act P.lattice ⊔ twist (Ψ z - y) ((1 - P) * X.b g z).lattice := by
    rw [← Bop.lattice_mul, (oJ.commute o disjoint_compl_right).eq, Bop.lattice_mul P]
    grw [← le_sup_right.trans (X.columns_le i j neg), act_twist, ← Bop.lattice_mul, ← Hom.map_sup, ← Bop.lattice_add_le, ← add_mul, add_sub_cancel, one_mul]
  have rank : ((1 - P) * X.b g z).rank ≤ X.rank := by
    grw [Bop.rank_mul_le_right, ← (X.proj i j).2]; simpa [Bop.rank] using rk_mono (span.mono (X.le i j).2)
  have bd : Q.old ⊔ P.lattice ≲ ball 0 := by rw [Problem.old]; within
  have := (X.J g z).act_within bd
  rw [Fraction.cost, div_le_iff₀' X.pos, mul_add]
  refine (len_mono_left (Y := (X.J g z).val.act (Q.old ⊔ P.lattice) ⊔ twist (Ψ z - y) ((1 - P) * X.b g z).lattice)
    (by rw [act_sup, sup_assoc]; exact sup_le_sup (X.auxiliary_comparison i j) le) _).trans ((len_sup_le ..).trans (add_le_add ?_ ?_))
  · rw [← cost, cost_latticeLength_proj (X.proj i j).1 oJ (by rw [Problem.old]; sites) (by sites), (X.proj i j).2]
  · refine (len_mono_right _ ((twist θ).mono big)).trans ?_
    rw [twist_ball, add_zero, ← Bop.lattice_power_mul, ← Bop.len, show θ = Ψ z - y + (θ + y - Ψ z) by ring, Bop.len_power_mul]
    exact (Bop.len_le_rank k (by linarith)).trans (by nlinarith)

end Fraction

end SteinbergForms.Filling.Chow
