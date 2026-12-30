import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RealFiniteParts
import Gln.GaussianModel.SteinbergRankThree.Shimura.ReciprocityLaw
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Basic
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SturmLargeNumbers

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Coordinates Filter Topology

variable [Datum] {Z : GaussianFoundations.Flow} {W : Weil Z} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [Complete K] [IsRich K]
  [AdicAction σ K] {ρ : Action Z M} {j : SitedFieldEmbedding M K}

@[simps] def Coordinates.Pattern.scaled (p : Pattern K) : Scaled K Unit where
  toFun s g z := (p.scale s s).coord g z
  invariant _ _ _ _ := Pattern.coord_units ..
  continuous x := Metric.equicontinuousAt_iff_right.2 fun ε e => by
    have m := SteinbergRankThree.continuous_modulus
    have c : Continuous fun y : ℝ × Addrˣ => (x.2⁻¹ * y.2, (0 : Addr), y.1 - x.1 - Real.log (modulus y.2) + Real.log (modulus x.2), y.1 - x.1) := by
      fun_prop (disch := exact fun _ => (modulus_pos _).ne')
    refine ((c.tendsto' x _ (by simp)).eventually (p.eventually_dist_value (half_pos e))).mono fun y k ⟨g, z⟩ => ?_
    rw [dist_comm]
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ (k (g * x.2) 0 (-Real.log (modulus (g * x.2)) + x.1) x.1 z 0)) (half_lt_self e)
    simp only [Pattern.coord, Pattern.translate, Pattern.pull_scale, Pattern.scale_scale, log_modulus_mul, mul_assoc, mul_inv_cancel_left, zero_mul, zero_add]
    congr 3 <;> ring

theorem Weil.HasLines.isRational_pattern (h : W.HasLines ρ j) {p : Pattern M} (fixed : ∀ z, p.map (ρ z) = p) : (p.map j).scaled.IsRational W ρ j := by
  intro x s g
  obtain ⟨_, Q, m, C, 𝒰, eig, line, full, ample, carries⟩ := h x
  refine (x.exists_coord eig line full ample (p.scale s s) g).imp fun X k z t a => ?_
  refine (k _ _ _ (carries z t a) ((Units.map x.away.toMonoidHom t)⁻¹ * g) 1 (by simp) a.exp_mul).trans ?_
  rw [Pattern.translate_one, Pattern.map_scale, ← Pattern.map_map, fixed, Pattern.scale_scale, add_comm]; rfl

namespace Separation

variable (W ρ j) in
structure Seed where
  lines : W.HasLines ρ j
  pattern : Pattern M
  fixed (z) : pattern.map (ρ z) = pattern
  periodic : ∃ N ≠ 0, ∀ v ∈ Addr.lattice N, pattern.pull 1 v = pattern
  n : ℕ
  dilate : Fin (n + 1) → Dˣ
  level (i) : ∀ v ∈ Addr.lattice 1, pattern.pull 1 (addr (dilate i) * v) = pattern

namespace Seed
variable (𝒮 : Seed W ρ j)

theorem isRational (u) : ((𝒮.pattern.pull 1 u).map j).scaled.IsRational W ρ j :=
  𝒮.lines.isRational_pattern fun z => by rw [Pattern.map_pull, 𝒮.fixed]

@[irreducible] def value (y : CMPoint) (s : ℝ) (u : Addr) : M.Sub Unit := (𝒮.isRational u).val y (s, 1)

theorem map_value (g : Gt) (x : Special) (s u) : j (𝒮.value (g • x.point) s u) = (((𝒮.pattern.map j).pull 1 u).scale s s).coord g.1⁻¹ x.pt := by
  simp [value, Pattern.map_pull]

theorem value_add {v} (h : 𝒮.pattern.pull 1 v = 𝒮.pattern) (y s u) : 𝒮.value y s (u + v) = 𝒮.value y s u := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  have : 𝒮.pattern.pull 1 (u + v) = 𝒮.pattern.pull 1 u := by simpa [Pattern.pull_pull] using congr(($h).pull 1 u)
  rw [← j.eq_iff, map_value, map_value, ← Pattern.map_pull, this]; rfl

theorem continuous_value {ε : ℝ} (e : 0 < ε) : ∀ᶠ v in 𝓝 0, ∀ y s u, dist (𝒮.value y s (u + v)) (𝒮.value y s u) ≤ ε := by
  have c : Continuous fun v : Addr => ((1 : Addrˣ), v, (0 : ℝ × ℝ)) := by fun_prop
  refine ((c.tendsto 0).eventually ((𝒮.pattern.map j).eventually_dist_value e)).mono fun v k y s u => ?_
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  rw [← j.dist_eq, map_value, map_value]
  simpa [Pattern.coord, Pattern.translate, Pattern.pull_scale, Pattern.scale_scale, Pattern.pull_pull] using k g.1⁻¹ u _ s x.pt 0

theorem act_value {ε : ℝ} (e : 0 < ε) (v) : ∀ᶠ h : Addrˣ in 𝓝 1, ∀ z y y', W.Moves (z, h⁻¹) y y' →
    ∀ u, dist (ρ z (𝒮.value y 0 (u * h + v))) (𝒮.value y' (Z.pos z) (u + v)) ≤ ε := by
  have m := SteinbergRankThree.continuous_modulus
  have c : Continuous fun h : Addrˣ => (h, (0 : Addr), -Real.log (modulus h), (0 : ℝ)) := by fun_prop (disch := exact fun _ => (modulus_pos _).ne')
  refine ((c.tendsto' 1 _ (by simp)).eventually (((𝒮.pattern.map j).pull 1 v).eventually_dist_value e)).mono fun h k z y y' mov u => ?_
  obtain ⟨g, x, rfl⟩ := y'.exists_eq
  rw [← j.dist_eq, map_value, value, (𝒮.isRational _).act_val mov]
  refine le_of_eq_of_le ?_ (k g.1⁻¹ u (-Real.log (modulus g.1⁻¹) + Z.pos z) (Z.pos z) x.pt 0)
  simp only [Scaled.IsRational.map_val, Scaled.cm_point, Scaled.move, Pattern.scaled, Pattern.coord, Pattern.translate, Pattern.map_pull, Pattern.pull_scale,
    Pattern.scale_scale, Pattern.pull_pull, log_modulus_mul, inv_inv, Units.val_one, mul_one, zero_add, add_zero]
  congr 3; ring

def sites : Set Site := 𝒮.pattern.exists_on.choose

omit [Complete M] [IsRich M] [IsRich K] in
theorem countable : 𝒮.sites.Countable := 𝒮.pattern.exists_on.choose_spec.1

theorem on_value (y s u) : On 𝒮.sites (𝒮.value y s u) := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  rw [← j.on_iff, map_value]
  exact Pattern.on_coord _ (((𝒮.pattern.exists_on.choose_spec.2.map j fun _ => j.on).pull ..).scale ..) ..

def away : Equiv.Perm Site := (Site.exists_disjoint 𝒮.countable 𝒮.countable).choose

def events (n : ℕ) : Partition M (Fin (n + 1)) := (𝒮.pattern.slots _).image (perm 𝒮.away)

omit [Complete M] [IsRich M] [IsRich K] in
theorem disjoint : Disjoint 𝒮.sites (𝒮.away '' 𝒮.sites) := (Site.exists_disjoint 𝒮.countable 𝒮.countable).choose_spec

theorem on_events (n) : (𝒮.events n).In (On (𝒮.away '' 𝒮.sites)) := fun _ => On.image (𝒮.pattern.exists_on.choose_spec.2.label _) _

@[simp] theorem rk_events (n i) : rk (𝒮.events n i) = (n + 1 : ℝ)⁻¹ := by simp [events, Pattern.rk_slot]

theorem act_events (n z) : (𝒮.events n).image (ρ z).toEmb = 𝒮.events n :=
  Maass.Partition.ext fun _ => ((ρ z).map_perm ..).trans congr(perm 𝒮.away (($(𝒮.fixed z)).label _))

theorem off_events (n) {X : M.Sub Unit} (o : On 𝒮.sites X) : (𝒮.events n).Off X := (𝒮.on_events n).off_of_disjoint 𝒮.disjoint o

@[simps] abbrev coords : Coords M where
  A := Σ n : ℕ, Fin (n + 1) → Dˣ × Addr
  val a y s u := (𝒮.events a.1).mix fun i => 𝒮.value y s (addr (a.2 i).1 * u + (a.2 i).2)
  «on» a := ⟨_, 𝒮.countable.union (𝒮.countable.image _), fun _ _ _ =>
    Partition.In.mix (fun i => On.inr (𝒮.on_events _ i)) fun _ => On.inl (𝒮.on_value ..)⟩
  continuous a _ e := by
    filter_upwards [eventually_all.2 fun i => ((continuous_const_mul (addr (a.2 i).1)).tendsto' 0 0 (by simp)).eventually (𝒮.continuous_value e)] with v k y s u
    exact Partition.dist_mix_le _ (fun _ => 𝒮.off_events _ (𝒮.on_value ..)) (fun _ => 𝒮.off_events _ (𝒮.on_value ..)) fun i => by
      rw [mul_add, add_right_comm]; apply k
  periodic a := by
    obtain ⟨N, n, h⟩ := 𝒮.periodic
    choose L l k using fun i => exists_lattice_mul n (addr (a.2 i).1) 1
    refine ⟨∏ i, L i, Finset.prod_ne_zero_iff.2 fun i _ => l i, fun v m y s u => congrArg _ (funext fun i => ?_)⟩
    rw [mul_add, add_right_comm, 𝒮.value_add (h _ (by simpa using k i v (lattice_le (Finset.dvd_prod_of_mem L (by simp)) m)))]
  affine a d v := ⟨⟨a.1, fun i => ((a.2 i).1 * d, addr (a.2 i).1 * v + (a.2 i).2)⟩, by simp [mul_add, mul_assoc, add_assoc]⟩
  ruler := ⟨𝒮.n, fun i => (𝒮.dilate i, 0)⟩
  ruler_add v m y s u := by simp only [add_zero, mul_add, 𝒮.value_add (𝒮.level _ v m)]

theorem hasLaw : 𝒮.coords.HasLaw W ρ := fun a ε e => by
  filter_upwards [eventually_all.2 fun i => 𝒮.act_value e (a.2 i).2] with h k z y y' m u
  rw [Partition.map_mix, act_events]
  exact Partition.dist_mix_le _ (fun _ => 𝒮.off_events _ ((ρ z).on (𝒮.on_value ..))) (fun _ => 𝒮.off_events _ (𝒮.on_value ..)) fun i => by
    rw [← mul_assoc]; exact k i z y y' m _

end Seed
end Separation
end SteinbergRankThree
