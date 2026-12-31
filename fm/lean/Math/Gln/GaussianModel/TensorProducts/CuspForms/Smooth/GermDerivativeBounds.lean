import Gln.GaussianModel.TensorProducts.CuspForms.Smooth.Germs

noncomputable section
namespace GaussianTensorProducts.Cusp.Smooth
open Grand Grand.𝔸 Grand.Limit Matrix Filter Topology Finset
open Chain (join)
open scoped ContDiff SchwartzMap

variable {n : ℕ} {ι U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] {R B : ι → ℝ}
  {F W : ι → GL (Fin n) 𝔸 → ℂ}

theorem exists_open {f : U → V} {x} (d : ContDiffAt ℝ ∞ f x) (k : ℕ) : ∃ s, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ k f s :=
  let ⟨s, m, h⟩ := d.contDiffOn (m := k) (mod_cast le_top) (by simp)
  ⟨interior s, isOpen_interior, mem_interior_iff_mem_nhds.2 m, h.mono interior_subset⟩

theorem exists_power (w : MildSmooth R W) :
    ∃ C : ℕ, ∀ k, ∃ A ≥ 0, ∀ j ≤ k, ∀ i h, ‖iteratedFDeriv ℝ j (germ (W i) h) 0‖ ≤ A * (big (R i) ^ C) ^ (k + 1) := by
  obtain ⟨Q, b, le⟩ := w.bound
  obtain ⟨C, c⟩ := b.exists_big_le
  choose A le using le
  refine ⟨C, fun k => ⟨∑ j ∈ range (k + 1), |A j|, by positivity, fun j l i h => (le j i h).trans ?_⟩⟩
  have := big_pos (Q i)
  gcongr ?_ * ?_
  · exact (le_abs_self _).trans (single_le_sum (f := fun j => |A j|) (fun _ _ => abs_nonneg _) (mem_range_succ_iff.2 l))
  · exact (big_pow_le _ (Nat.succ_le_succ l)).trans (pow_le_pow_left₀ this.le (c i) _)

theorem of_germs (b : Bounded R B) (f : ι → GL (Fin n) 𝔸 → Mat n → ℂ) (d : ∀ i h, ContDiffAt ℝ ∞ (f i h) 0)
    (e : ∀ i h, ∀ᶠ x in 𝓝 0, ∀ g : GL (Fin n) ℝ, g.1 = 1 + of x → W i (join g 1 * h) = f i h x)
    (le : ∀ k, ∃ A ≥ 0, ∀ i h, ‖iteratedFDeriv ℝ k (f i h) 0‖ ≤ A * big (B i) ^ (k + 1)) : MildSmooth R W := by
  have this (i h) : germ (W i) h =ᶠ[𝓝 0] f i h := by filter_upwards [e i h, eventually_unit] with x e ⟨g, k⟩ using (germ_eq k ..).trans (e g k)
  exact ⟨fun i h => (d i h).congr_of_eventuallyEq (this i h), B, b, fun k => (le k).imp fun A l i h =>
    ((this i h).iteratedFDeriv ℝ k).eq_of_nhds ▸ l.2 i h⟩

theorem mild_of_smooth {F : GL (Fin n) 𝔸 → ℂ} (s : IsSmooth F) : MildSmooth R fun _ => F := by
  obtain ⟨θ, d, e⟩ := s
  refine of_germs .self (fun _ h => BoundedContinuousFunction.evalCLM ℝ h ∘ θ) (fun _ _ => d.continuousLinearMap_comp _)
    (fun _ h => e.mono fun x e g k => ((e h).trans (germ_eq k ..)).symm) fun k => ⟨‖iteratedFDeriv ℝ k θ 0‖, norm_nonneg _, fun i h => ?_⟩
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ d (mod_cast le_top)).trans ?_
  rw [mul_comm]; gcongr
  exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simpa using u.norm_coe_le_norm h).trans (one_le_pow₀ (one_le_big _))

theorem mild_mul (f : MildSmooth R F) (w : MildSmooth R W) : MildSmooth R fun i h => F i h * W i h := by
  obtain ⟨C, a⟩ := exists_power f
  obtain ⟨D, b⟩ := exists_power w
  refine of_germs (B := fun i => big (R i) ^ C * big (R i) ^ D) (by fun_prop) (fun i h x => germ (F i) h x * germ (W i) h x) (fun i h => (f.1 i h).mul (w.1 i h))
    (fun i h => .of_forall fun x g e => by simp only [germ_eq e]) fun k => ?_
  obtain ⟨A, p, a⟩ := a k
  obtain ⟨B, q, b⟩ := b k
  refine ⟨(∑ j ∈ range (k + 1), (k.choose j : ℝ)) * A * B, by positivity, fun i h => ?_⟩
  obtain ⟨s, o, m, d⟩ := exists_open ((f.1 i h).prodMk (w.1 i h)) k
  have le := norm_iteratedFDerivWithin_mul_le d.fst d.snd o.uniqueDiffOn m le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ o m] at le
  have := big_pos (R i)
  grw [le, ← le_big (_ * _)]
  simp only [sum_mul]
  refine sum_le_sum fun j l => ?_
  grw [a j (mem_range_succ_iff.1 l), b _ (k.sub_le j)]
  exact le_of_eq (by ring)

theorem mild_comp (Ψ : 𝓢(V, ℂ)) {φ : Mat n → U} (d : ContDiffAt ℝ ∞ φ 0) (b : Bounded R B)
    (e : ∀ i h, ∃ (L : U →L[ℝ] V) (v : V), ‖L‖ ≤ B i ∧ ∀ᶠ x in 𝓝 0, ∀ g : GL (Fin n) ℝ, g.1 = 1 + of x → W i (join g 1 * h) = Ψ (L (φ x) + v)) :
    MildSmooth R W := by
  choose L v le e using e
  have bound (k i h) := ((Schwartz.decays Ψ k).bound.shift (v i h)).comp (L i h) (one_le_big _) ((le i h).trans (le_big _))
  refine of_germs b (fun i h => (fun y => Ψ (L i h y + v i h)) ∘ φ) (fun i h => (bound 0 i h).smooth.comp_contDiffAt _ d) e fun k => ?_
  obtain ⟨s, o, m, d⟩ := exists_open d k
  obtain ⟨D, large, one⟩ := (((eventually_all_finset (range (k + 1))).2 fun j _ => eventually_ge_atTop ‖iteratedFDerivWithin ℝ j φ s 0‖).and
    (eventually_ge_atTop 1)).exists
  have := Schwartz.size_nonneg k Ψ
  refine ⟨k.factorial * Schwartz.size k Ψ * D ^ k, by positivity, fun i h => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen _ o m]
  refine (norm_iteratedFDerivWithin_comp_le (D := D) ((bound k i h).smooth.of_le (mod_cast le_top)).contDiffOn d le_rfl uniqueDiffOn_univ o.uniqueDiffOn
    (Set.mapsTo_univ ..) m (fun j l => by rw [iteratedFDerivWithin_univ]; exact (bound k i h).le j l _)
    fun j p l => (large j (mem_range_succ_iff.2 l)).trans (le_self_pow₀ one (by omega))).trans ?_
  grw [← big_pow_le (B i) k.le_succ]
  exact le_of_eq (by ring)

end GaussianTensorProducts.Cusp.Smooth
