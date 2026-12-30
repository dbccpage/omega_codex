import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.PatternCoordinates
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Functions
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Sections.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.Main

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Maass Coordinates Filter Topology

variable [Datum] {Z : GaussianFoundations.Flow} {W : Weil Z} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] {ρ : Action Z M} {j : SitedFieldEmbedding M K}

theorem Seed.isPolynomial [Complete K] [IsRich K] [AdicAction σ K] (𝒮 : Seed W ρ j) : (𝒮.coords.map j).IsPolynomial := by
  obtain ⟨C, l, fibre, main⟩ := exists_fibres K
  choose g x e using CMPoint.exists_eq
  refine ⟨C, fun y => l (g y)⁻¹ (x y).pt, fun _ => fibre .., fun a η p => ?_⟩
  choose k pos V mem fn using fun i => main (𝒮.pattern.map j) (a.2 i).1 η p
  obtain ⟨m, le⟩ := Finite.exists_max k
  refine ⟨k m, pos m, _, iInter_mem.2 mem, fun y h s v => ?_⟩
  filter_upwards [eventually_all.2 fun i => fn i (g y)⁻¹ (x y).pt h s (addr (a.2 i).1 * v + (a.2 i).2),
    (fibre ..).fresh (𝒮.countable.image 𝒮.away)] with 𝒥 f d
  simp only [Partition.map_mix]
  refine .mix (fun i => ?_) (fun i => j.on (On.compl (𝒮.on_events _ i) (𝒮.disjoint.union_left d.symm))) 𝒮.countable fun _ _ => j.on (𝒮.on_value ..)
  have := pos i; have := modulus_pos h; have := le i
  convert (f i).mono (w' := k m * (Real.exp s / modulus h)) (s' := Real.exp s / k m) (V' := {x | x * h.1.1 ∈ ⋂ i, V i}) (by gcongr) (by gcongr)
    (fun _ m => Set.iInter_subset V i m) le_rfl using 2 with u
  conv_lhs => rw [← e y, ← mul_smul, map_value]
  simp [mul_add, add_assoc]

theorem exists_seed [RankTwoForms.ValuedField K] [AdicField σ K] (lines : W.HasLines ρ j) {p : Pattern M} (fixed : ∀ z, p.map (ρ z) = p) (b : (p.map j).Basic)
    (per : p.IsPeriodic) {l} (s : (p.map j).DistancesTendToGeneric l) {f : CMPoint → Lam.Point} (e : ∀ (g : Gt) (x : Special), f (g • x.point) = g • Lam.point x.pt) :
    ∃ 𝒮 : Seed W ρ j, 𝒮.pattern = p ∧ 𝒮.coords.Measures (l.comap f) := by
  obtain ⟨n, d, level, δ, pos, main⟩ := b.exists_ruler (per.imp fun _ => .imp_right fun h v m => congrArg (·.map j) (h v m)) s
  let 𝒮 : Seed W ρ j := ⟨lines, p, fixed, per, n, d, fun i v m => by
    have k := level i v m
    simp only [Pattern.pull, Pattern.map, Pattern.mk.injEq, heq_eq_eq, true_and, and_true] at k
    exact Pattern.ext rfl rfl rfl (congrFun₂ k) (fun _ => rfl) rfl⟩
  refine ⟨𝒮, rfl, (n + 1 : ℝ)⁻¹ * δ, by positivity, main.mono fun R h u v m => ((h u v m).comap f).mono fun y k => ?_⟩
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  grw [k, ← mean_const_mul]
  refine (congrArg (mean R) (funext fun t => ?_)).le
  rw [Partition.dist_mix _ (fun _ => 𝒮.off_events _ (𝒮.on_value ..)) fun _ => 𝒮.off_events _ (𝒮.on_value ..), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [𝒮.rk_events, ← j.dist_eq, 𝒮.map_value, 𝒮.map_value, Pattern.spread, e, Pattern.atPoint_smul_point, Pattern.atPoint_smul_point]
  simp only [add_zero, Pattern.scale_zero]; rfl

end SteinbergRankThree.Separation
