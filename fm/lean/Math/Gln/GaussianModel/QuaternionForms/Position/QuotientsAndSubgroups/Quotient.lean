import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Places
import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Theorems

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory Quaternion Supplement
open scoped ENNReal

variable {F F' E D D' ι : Type} [VField F] [VComplete F] [VField F'] [VComplete F'] [VField E]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {φ : 𝒪 F →ᵣ 𝒪 F'} {π : ScaledHom D' D} {c : Const F →ᵣ 𝒪 E} {c' : Const F' →ᵣ 𝒪 E}
  {Δ : Disc S} {Δ' : Disc S'} {Z : Shape D} {Z' : Shape D'} {x : ι → Point c} {x' : ι → Point c'} {a : ι → ℍ}

theorem Shape.density_smul (Z : Shape D) (a b : ℍ) {r : ℝ} (n : r ≠ 0) : Z.density (r • a) (r • b) = ENNReal.ofReal (r ^ 2)⁻¹ • Z.density a b :=
  funext fun _ => by rw [density, smul_mul_assoc, newton_smul _ _ _ n]; rfl

@[simp] theorem Shape.push_pull (Z : Shape D) (s : Surjective π) : (Z.pull π).push π s = Z :=
  Shape.ext (Subgroup.map_comap_eq_self_of_surjective (s.prodMap surjective_id) _)

namespace PreDisc

theorem Places.covers (h : Δ'.Places Z' x' a) (Δ : Disc S) (q : S'.NearQuot S φ π) (e : ∀ i b, x' i (φ b) = x i b) :
    Δ.Places (Z'.push π q.surjective) x fun i => (√φ.depth.toReal)⁻¹ • a i := by
  have p := ENNReal.toReal_pos q.depth_ne_zero q.depth_ne_top
  have d := ENNReal.ofReal_toReal q.depth_ne_top
  generalize φ.depth.toReal = t at *
  have n (q : ℍ) : ‖(√t)⁻¹ • q‖ ^ 2 = t⁻¹ * ‖q‖ ^ 2 := by simp [norm_smul, mul_pow, p.le]
  have z : (√t)⁻¹ ≠ 0 := by positivity
  have f i : (x i).depth = .ofReal (‖(√t)⁻¹ • a i‖ ^ 2)⁻¹ := by
    rw [n, mul_inv, inv_inv, ENNReal.ofReal_mul p.le, ← h.depth, d, mul_comm, ← φ.depth_comp _ (.inl q.depth_ne_top)]
    exact congrArg NHom.depth (NHom.ext fun b => (e i b).symm)
  refine ⟨fun i => smul_ne_zero z (h.ne_zero i), f, fun i j => ?_⟩
  have u : unequal D ((√t)⁻¹ • a i) ((√t)⁻¹ • a j) = unequal D (a i) (a j) := by simp [unequal, n, mul_left_comm _ t⁻¹, p.ne']
  rw [u, Δ.green_covers Δ' q (e i) (e j) (by simp [f]), Shape.measure, Shape.density_smul _ _ _ z, withDensity_smul _ (by fun_prop), ← Shape.measure]
  simp only [Measure.restrict_smul, Z'.measure_push, Measure.restrict_map π.continuous.measurable (isOpen_unequal _ _).measurableSet, preimage_unequal,
    h.green, inv_pow, inv_inv, Real.sq_sqrt p.le, d]

omit [VComplete F] [VComplete F'] in
theorem _root_.QuaternionForms.Supplement.exists_below (q : S'.Above S φ π) (x' : ι → Point c') :
    ∃ (c : Const F →ᵣ 𝒪 E) (x : ι → Point c), ∀ i b, x' i (φ b) = x i b :=
  let χ : Const F →ᵣ Const F' := ⟨((𝒪.incl F').comp (φ.comp (𝒪.ofConst F))).toRingHom.codRestrict (consts F') q.const,
    fun g a => Const.ext (((𝒪.incl F').comp (φ.comp (𝒪.ofConst F))).map_smul' g a)⟩
  ⟨c'.comp χ, fun i => ⟨(x' i).hom.comp φ, fun a => (x' i).const (χ a)⟩, fun _ _ => rfl⟩

theorem Obeys.push (h : Δ'.Obeys Z') (Δ : Disc S) (q : S'.IsQuot S φ π) : Δ.Obeys (Z'.push π q.surjective) := by
  intro E ι _ c x z t
  obtain ⟨E', _, _, j, c', x', e⟩ := Δ'.exists_lift q Δ.residue x z
  have d i : (x i).depth = (x' i).depth * φ.depth := by
    rw [← φ.depth_comp _ (.inl q.depth_ne_top), show (x' i).hom.comp φ = j.int.comp (x i).hom from NHom.ext (e i), NHom.depth_comp _ _ (.inl (t i))]
    simp
  obtain ⟨a, p⟩ := h x' (fun i => left_ne_zero_of_mul (d i ▸ z i)) fun i f => t i (by simp [d, f, q.depth_ne_zero])
  exact ⟨_, (p.covers Δ q.nearQuot (x := fun i => (x i).map j.int) e).of_pt (by simp [← ConfigurationRing.comp_lift])⟩

theorem Fills.push (h : Δ'.Fills Z') (Δ : Disc S) (q : S'.NearQuot S φ π) : Δ.Fills (Z'.push π q.surjective) := by
  intro ι a n
  have z := (Real.sqrt_pos.2 (ENNReal.toReal_pos q.depth_ne_zero q.depth_ne_top)).ne'
  obtain ⟨E, _, k, c', x', p⟩ := h _ fun i => smul_ne_zero z (n i)
  obtain ⟨c, x, e⟩ := exists_below q.toAbove x'
  exact ⟨E, _, k, c, x, by simpa only [inv_smul_smul₀ z] using p.covers Δ q e⟩

namespace Obeys

theorem density_push (h : Δ.Obeys Z) (k : Δ'.Obeys Z') (q : S'.NearQuot S φ π) : Z.density 1 1 = (Z'.push π q.surjective).density 1 1 := by
  refine Supplement.density_eq one_ne_zero rfl rfl ?_
  have m := (isOpen_unequal (D := D) 1 1).measurableSet
  rw [unequal_self one_ne_zero] at m ⊢
  rw [← h.crossing, Δ.crossing_covers Δ' q, Measure.restrict_restrict_of_subset (by simp), Z'.measure_push]
  simp only [Measure.restrict_map π.continuous.measurable m, preimage_ofPred_eq, π.pos_map, k.crossing]

theorem top_iff (h : Δ.Obeys Z) (k : Δ'.Obeys Z') (q : S'.NearQuot S φ π) : Z.H = ⊤ ↔ Z'.image (π : D' →* D).ker = ⊤ := by
  rw [← not_iff_not, ← Ne, ← density_self_eq_top one_ne_zero, h.density_push k q, density_self_eq_top one_ne_zero, Z'.push_H]

theorem pull_eq_conj (h : Δ.Obeys Z) (k : Δ'.Obeys Z') (q : S'.NearQuot S φ π) (z : Z.H = ⊥) : ∃ g, Z.pull π = Z'.conj g := by
  obtain ⟨g, e⟩ := Supplement.eq_conj z (h.density_push k q)
  have z' : (Z.pull π).H = ⊥ := (Z.pull_H π).trans z
  have le {σ r} (m : (σ, r) ∈ (Z'.conj g⁻¹).graph) : (σ, r) ∈ (Z.pull π).graph := by
    have : (π σ, _) ∈ (Z'.push π q.surjective).graph := ⟨_, Z'.mem_conj.1 m, rfl⟩
    rw [e] at this
    exact show (π σ, r) ∈ Z.graph by simpa [mul_assoc] using this
  refine ⟨g⁻¹, Shape.ext (Subgroup.ext fun ⟨σ, r⟩ => ⟨fun m => ?_, le⟩)⟩
  rw [← (Shape.mem_graph_of_bot _ z').1 m, (Shape.mem_graph_of_bot _ z').1 (le (Shape.rot_mem _ σ))]
  exact Shape.rot_mem ..

theorem _root_.QuaternionForms.PreDisc.Places.subgroup (h : Δ.Places Z x a) (o : IsOpenEmbedding π) {S' : Scaling F D'} (k : ∀ σ, S' σ = S (π σ)) (Δ' : Disc S') :
    Δ'.Places (Z.pull π) x a :=
  ⟨h.ne_zero, h.depth, fun i j => by
    rw [Δ.green_comp o k Δ' (.inl (h.depth_ne_top i)), Z.measure_pull _ _ π o, ← preimage_unequal π]
    simp only [Measure.restrict_smul, ← o.measurableEmbedding.comap_restrict, h.green]⟩

theorem subgroup (h : Δ.Obeys Z) (o : IsOpenEmbedding π) {S' : Scaling F D'} (k : ∀ σ, S' σ = S (π σ)) (Δ' : Disc S') : Δ'.Obeys (Z.pull π) :=
  fun _ _ _ _ x z t => (h x z t).imp fun _ p => p.subgroup o k Δ'

end Obeys

theorem Fills.subgroup (h : Δ.Fills Z) (o : IsOpenEmbedding π) {S' : Scaling F D'} (k : ∀ σ, S' σ = S (π σ)) (Δ' : Disc S') : Δ'.Fills (Z.pull π) :=
  fun _ a n => let ⟨E, _, i, c, x, p⟩ := h a n; ⟨E, _, i, c, x, p.subgroup o k Δ'⟩

end PreDisc
end QuaternionForms
