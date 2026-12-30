import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.FormulaLimits
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.ThinBands

noncomputable section
namespace RankTwoForms.Integers.Frobenius.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Legs.Exact Polynomial
open scoped Kronecker
open Fintype (card)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} (S : Setting Ω W)

theorem disjoint : Disjoint S.P.sites (S.C.sites ∪ S.Z.sites) ∧ Disjoint S.C.sites S.Z.sites ∧
    Disjoint (S.P.sites ∪ S.C.sites ∪ S.Z.sites) (S.lines ∪ S.sources) ∧ Disjoint S.lines S.sources := by have := S.apart; simp_all

def κ (j : S.J) : ℝ := ((S.n j + 27 : ℕ) : ℝ)⁻¹

theorem κ_pos (j) : 0 < S.κ j := by unfold κ; positivity

theorem tendsto_κ : Tendsto S.κ S.𝒰 (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 27).comp S.tendsto_n)

theorem eventually_κ (f : ℝ → ℝ) {c} (l : f 0 < c) (h : Continuous f := by fun_prop) : ∀ᶠ j in S.𝒰, f (S.κ j) < c :=
  ((h.tendsto 0).comp S.tendsto_κ).eventually_lt_const l

theorem q_div_t (j) : (S.q j : ℕ) / S.t j ∈ integralSubring₃ (S.q j) := mem_integers_iff_abv_le_one.2 <| by
  rw [map_div₀, S.val_t]; simp [RayPrime.abv_apply, (S.q j).2.ne_zero]

abbrev room (n) (b a : Fld) (x : ℝ) (j i) := Frobenius.room (S.q j * (thinBandParameters S.M n i).e) (S.Mq j i) ((n + 27) ^ 3) ((S.Mq j).len x i) b a

theorem good (b a x) : ∀ᶠ j in S.𝒰, ∀ n i, (S.room n b a x j i).Good (S.q j) :=
  ((S.eventually_mem_integers_ultrafilter b).and (S.eventually_mem_integers_ultrafilter a)).mono fun _ h _ _ => ⟨h.1, pow_mem (sub_mem X_mem (C_mem h.2)) _⟩

theorem eventually_k (n j) : ∀ᶠ i in τ.𝒰, ∀ b a x, (S.room n b a x j i).k = (n + 27) ^ 3 :=
  (S.Λ.le (bands S.M n).copies j).mono fun _ l _ _ _ => room_k ((mul_left_comm ..).trans_le l)

theorem act_copies (n b a x j) : (act W (S.Q' j).chart fun i => cut _ ((S.room n b a x j i).k * (S.q j * (thinBandParameters S.M n i).e))) = 1 := by
  rw [← cut_eq_act (S.Q' j) (x := 1) ((S.Λ.ratio (ratio_copies S.M n) j).congr' ((S.eventually_k n j).mono fun i e => ?_)), cut_eq_act _ (S.Mq j).ratio_self]
  · simpa [cut_of_le] using (Factor.of (S.Q' j)).full
  · dsimp only; rw [e, mul_left_comm]

abbrev jetP := S.jet fun _ => S.P
abbrev jetQ := S.jet S.Q

theorem on_jetP (a x) : (On S.P.sites).HasMap (S.jetP a x) := (S.gives_jet ..).on fun _ => subset_rfl
theorem on_jetQ (a x) : (On S.lines).HasMap (S.jetQ a x) := (S.gives_jet ..).on S.Q_le

structure Rig where
  sites : Set Site
  countable : sites.Countable
  apart : Disjoint (S.P.sites ∪ S.C.sites ∪ S.Z.sites ∪ (S.lines ∪ S.sources)) sites
  N (n) : Factor W fun i => Fin (thinBandParameters S.M n i).n
  E (n) : Factor W fun i => Fin (thinBandParameters S.M n i).e
  N_le (n) : ↑(N n).chart.sites ⊆ sites
  E_le (n) : ↑(E n).chart.sites ⊆ sites
  N_E (n) : Disjoint ((N n).chart.sites : Set Site) (E n).chart.sites

theorem nonempty_rig : Nonempty S.Rig := by
  have c := ((S.P.finite.union S.C.finite).union S.Z.finite).countable.union (S.countable_lines.union S.countable_sources)
  choose N a using fun n => Factor.exists_fresh W (bandDegree S.M n) c
  choose E b using fun n => Factor.exists_fresh W (bandWidth S.M n) (c.union (N n).chart.sites.countable_toSet)
  replace b (n) := Set.disjoint_union_left.1 (b n)
  exact ⟨⋃ n, ↑(N n).chart.sites ∪ ↑(E n).chart.sites, Set.countable_iUnion fun _ => Set.to_countable _, Set.disjoint_iUnion_right.2 fun n => (a n).union_right (b n).1,
    N, E, fun n => Set.subset_iUnion_of_subset n Set.subset_union_left, fun n => Set.subset_iUnion_of_subset n Set.subset_union_right, fun n => (b n).2⟩

variable {α : τ → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

variable (α) in
structure Plain extends Factor W α where
  le : ↑chart.sites ⊆ S.P.sites ∪ S.C.sites ∪ S.Z.sites

variable {S} in
theorem Plain.disjoint (F : S.Plain α) (j) : Disjoint F.chart.sites (S.Q j).chart.sites :=
  Finset.disjoint_coe.1 (S.disjoint.2.2.1.mono F.le ((S.Q_le j).trans Set.subset_union_left))

abbrev plainP : S.Plain fun i => Fin (S.M i) := ⟨.of S.P, fun _ m => .inl (.inl m)⟩
abbrev plainC : S.Plain fun i => Fin (S.Mc i) := ⟨.of S.C, fun _ m => .inl (.inr m)⟩
abbrev plainZ : S.Plain fun i => Fin (S.Mz i) := ⟨.of S.Z, fun _ => .inr⟩

namespace Rig
variable {S} (G : S.Rig) (F : S.Plain α) (n : ℕ) (j : S.J)

abbrev all := S.P.sites ∪ S.C.sites ∪ S.Z.sites ∪ G.sites

theorem all_two {T : Set Site} (l : T ⊆ G.all) : Disjoint T (S.two j).chart.sites := by unfold all at l; sites [S.disjoint.2.2.1, G.apart, S.two_le j]

abbrev coords := (F.tens (G.N n) (by sites [F.le, G.apart, G.N_le n])).tens (G.E n) (by simpa using ⟨Finset.disjoint_coe.1 (by sites [F.le, G.apart, G.E_le n]), Finset.disjoint_coe.1 (G.N_E n)⟩)

theorem coords_le : ↑(G.coords F n).chart.sites ⊆ ↑F.chart.sites ∪ G.sites := by
  simp only [Factor.tens_chart, Chart.tens_sites, Finset.coe_union]; sites [G.N_le n, G.E_le n]

theorem coords_le_all : ↑(G.coords F n).chart.sites ⊆ G.all := (G.coords_le F n).trans (Set.union_subset_union_left _ F.le)

abbrev whole := (G.coords F n).tens (S.two j) (G.all_two j (G.coords_le_all F n))

theorem whole_le : ↑(G.whole F n j).chart.sites ⊆ ↑F.chart.sites ∪ G.sites ∪ S.lines :=
  (Finset.coe_union ..).trans_le (Set.union_subset_union (G.coords_le F n) (S.two_le j))

theorem whole_disjoint {β : τ → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (F' : S.Plain β) (d : Disjoint (F.chart.sites : Set Site) F'.chart.sites) :
    Disjoint ((G.whole F n j).chart.sites : Set Site) F'.chart.sites :=
  ((d.union_left (G.apart.symm.mono_right (F'.le.trans Set.subset_union_left))).union_left (S.disjoint.2.2.1.symm.mono Set.subset_union_left F'.le)).mono_left (G.whole_le ..)

theorem act_whole {A B C} (a : Adic.Admissible A) (b : Adic.Admissible B) (c : Adic.Admissible C) :
    (act W (G.whole F n j).chart fun i => A i ⊗ₖ 1 ⊗ₖ 1 ⊗ₖ (B i ⊗ₖ C i)) = act W F.chart A * (act W (S.Q' j).chart B * act W (S.Q j).chart C) := by
  rw [Factor.act_tens _ _ _ ((a.kronecker .one).kronecker .one) (b.kronecker c), Factor.act_left _ _ _ (a.kronecker .one), Factor.act_left _ _ _ a,
    Factor.act_tens _ _ _ b c]; rfl

theorem gives_jetQ (a x) : S.Gives (S.jetQ a x) (fun j => G.whole F (S.n j) j) fun j i => 1 ⊗ₖ (1 ⊗ₖ centre a (cut _ ((S.Mq j).len x i))) :=
  (S.gives_jet S.Q a x).right.right

end Rig
end RankTwoForms.Integers.Frobenius.Setting
