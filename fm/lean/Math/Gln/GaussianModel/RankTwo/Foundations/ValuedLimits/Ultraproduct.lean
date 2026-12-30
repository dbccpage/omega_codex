import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SmithNormalForm
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Maass.Reduction.ValuationRanks.Valuations
open Maass.Adic (Scalars)

variable {I ι κ : Type} [Finite ι] [Finite κ] {L : Lin}

namespace Prevaluation

theorem dist_riemann_le {u : ℝ → ℝ} (m : Monotone u) {n : ℕ} (p : 0 < n) :
    dist (∫ t in 0..1, u t) ((∑ k ∈ Finset.range n, u (k / n)) / n) ≤ (u 1 - u 0) / n := by
  replace p : (0 : ℝ) < n := mod_cast p
  have k : MonotoneOn (fun x => u (x / n)) (Set.Icc 0 (0 + n)) := fun _ _ _ _ l => m (by gcongr)
  have a := k.sum_le_integral; have b := k.integral_le_sum; have c := Finset.sum_range_sub (fun k : ℕ => u (k / n)) n
  simp only [zero_add, intervalIntegral.integral_comp_div _ p.ne', zero_div, div_self p.ne', smul_eq_mul, Finset.sum_sub_distrib, Nat.cast_zero] at a b c
  rw [Real.dist_eq, sub_div' p.ne', abs_of_nonneg (div_nonneg (by linarith) p.le)]
  exact div_le_div_of_nonneg_right (by linarith) p.le

theorem tendsto_integral {l : Filter I} [l.NeBot] {u : I → ℝ → ℝ} {g : ℝ → ℝ} (m : ∀ i, Monotone (u i)) (h : ∀ t, Tendsto (u · t) l (𝓝 (g t))) :
    Tendsto (fun i => ∫ t in 0..1, u i t) l (𝓝 (∫ t in 0..1, g t)) := Metric.tendsto_nhds.2 fun ε e => by
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨n, p, k⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (g 1 - g 0)).eventually_lt_const e)).exists
  filter_upwards [(((h 1).sub (h 0)).div_const n).eventually_lt_const k,
    Metric.tendsto_nhds.1 ((tendsto_finsetSum (Finset.range n) fun k _ => h (k / n)).div_const n) _ e] with i a b
  have := dist_riemann_le (u := g) (fun s t l => le_of_tendsto_of_tendsto' (h s) (h t) (m · l)) p
  rw [dist_comm] at this
  exact ((dist_triangle4 ..).trans (add_le_add_three (dist_riemann_le (m i) p) b.le this)).trans_lt (by linarith)

theorem graph_diag (τ : L.Map Unit Unit) : (diag ι τ).graph = inter fun i : ι => τ.graph.comap (.pull (Sum.map (fun _ => i) fun _ => i)) := by
  ext; simp [Lin.Map.mem_graph, diag_apply, funext_iff, Unique.forall_iff]

section
variable [Tensor L] (ϖ : Prevaluation L)

def scale {θ : ℝ} (p : 0 < θ) : Prevaluation L := { ϖ with
  power s := ϖ (s * θ)
  ne_zero _ := ϖ.ne_zero _
  mul_le s t := by rw [add_mul]; exact ϖ.mul_le ..
  le_mul s t := by rw [add_mul]; exact ϖ.le_mul ..
  zero h := ϖ.zero (mul_pos h p) }

@[simp] theorem test_scale {θ : ℝ} (p : 0 < θ) (s) (f : Mat ι κ) (X) : (ϖ.scale p).test s f X = ϖ.test (s * θ) f X := by
  unfold test; simp only [← mul_assoc]; rfl

theorem abs_test_le (θ) (f : Mat ι κ) (X) : |ϖ.test θ f X| ≤ Nat.card κ :=
  (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun t => ϖ.count (t * θ) f X) fun _ _ => abs_rk_le_card _).trans (by simp)

theorem monotone_count [Complete L] (f : Mat ι κ) (X) : Monotone (ϖ.count · f X) := by simp only [count_eq]; exact ϖ.monotone_rOn _ _

end

variable {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] (z : ∀ i, Scalars (F i)) (a : ∀ i, (F i).Map ι κ) [HasLim fun i => (a i).graph]

instance : HasLim fun i => (Scalars.val (z i)).graph := .of_on Set.countable_empty fun i => (z i).on_val
instance : HasLim fun i => (diag ι (Scalars.val (z i))).graph := by simp only [graph_diag]; infer_instance
instance : HasLim fun i => (z i • a i).graph := HasLim.graph_comp a _

variable (𝒰) in
def ultralimitScalar : (∀ i, Scalars (F i)) →* Scalars (FieldUltraproduct 𝒰 F) where
  toFun z := ⟨ultralimitMap 𝒰 fun i => Scalars.val (z i), show On ∅ _ by rw [← ultralimit_graph]; exact on_ultralimit (.of_forall fun i => (z i).on_val)⟩
  map_one' := Scalars.val_injective (show ultralimitMap _ _ = _ by simpa using ultralimitMap_ofMat (𝒰 := 𝒰) (K := F) (1 : Mat Unit Unit))
  map_mul' y z := Scalars.val_injective (ultralimitMap_comp (fun i => Scalars.val (z i)) fun i => Scalars.val (y i))

theorem val_ultralimitScalar : Scalars.val (ultralimitScalar 𝒰 z) = ultralimitMap 𝒰 fun i => Scalars.val (z i) := rfl

variable {z} in
theorem ultralimitScalar_mul_inv (n : ∀ i, z i ≠ 0) : ultralimitScalar 𝒰 z * ultralimitScalar 𝒰 z⁻¹ = 1 := by
  rw [← map_mul, ← _root_.map_one (ultralimitScalar 𝒰)]; exact congrArg _ (funext fun i => mul_inv_cancel₀ (n i))

variable {z} in
theorem inv_ultralimitScalar (n : ∀ i, z i ≠ 0) : (ultralimitScalar 𝒰 z)⁻¹ = ultralimitScalar 𝒰 z⁻¹ := inv_eq_of_mul_eq_one_right (ultralimitScalar_mul_inv n)

theorem ultralimitScalar_smul : ultralimitScalar 𝒰 z • ultralimitMap 𝒰 a = ultralimitMap 𝒰 fun i => z i • a i := Lin.Map.graph_injective <| by
  rw [← ultralimit_graph]; simp [smul_def, Lin.Map.graph_comp, graph_diag, val_ultralimitScalar]

variable (ϖ : ∀ i, Prevaluation (F i))

variable (𝒰) in
theorem tendsto_pol : Tendsto (fun i => pol (ϖ i).val (a i)) 𝒰 (𝓝 (pol (Galois.Point.uprod 𝒰 fun i => (ϖ i).point).toSpec (ultralimitMap 𝒰 a))) := by
  rw [pol, poles, ← ultralimit_graph, Galois.Point.uprod_ultralimit, ← ultralimit_comap]; unfold pol poles; exact tendsto_rk_ultralimit ..

variable (𝒰) in
def uprod : Prevaluation (FieldUltraproduct 𝒰 F) where
  Ω := FieldUltraproduct 𝒰 fun i => (ϖ i).Ω
  point := .uprod 𝒰 fun i => (ϖ i).point
  const := .uprod 𝒰 fun i => (ϖ i).const
  constants := by
    have s (i) : (ϖ i).const.Swaps ⊤ := fun g R c f ι _ X _ ε e => by
      simpa using (ϖ i).constants.rich.exists_swap_family (fun _ : Unit => (ϖ i).constants.old X) g c f e
    refine ⟨.uprod fun i => (ϖ i).constants.rich, fun X => exchangeable_of_dist_turn_perm_lt fun g ε e =>
      (SubField.Swaps.uprod s g ∅ (by simp) (by simp) (X := X) (by simp) ε e).imp fun _ h => ⟨h.1, h.2.2.2⟩, ?_⟩
    rintro ι _ _ _ ⟨X, _, x, rfl⟩ ⟨Y, _, y, rfl⟩
    rw [Galois.Point.uprod_ultralimit, Galois.Point.uprod_ultralimit, ← ultralimit_sup, ← ultralimit_sup]
    exact le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit ..) (tendsto_rk_ultralimit ..) fun i => (ϖ i).constants.rk_sup (x i) (y i)
  power s := ultralimitScalar 𝒰 fun i => ϖ i s
  ne_zero s := left_ne_zero_of_mul_eq_one (ultralimitScalar_mul_inv (by simp))
  mul_le s t := by
    rw [div_eq_mul_inv, inv_ultralimitScalar (by simp), ← map_mul, ← map_mul, val_ultralimitScalar]
    exact le_of_tendsto' (tendsto_pol ..) fun i => (ϖ i).mul_le s t
  le_mul s t := by
    rw [div_eq_mul_inv, ← map_mul, inv_ultralimitScalar (by simp), ← map_mul, val_ultralimitScalar]
    exact le_of_tendsto' (tendsto_pol ..) fun i => (ϖ i).le_mul s t
  zero p := by
    rw [HasValue, val_ultralimitScalar, ← ultralimit_graph, Galois.Point.uprod_ultralimit, ← Lin.Map.ofMat_zero, ← ultralimitMap_ofMat, ← ultralimit_graph]
    exact congrArg _ (funext fun i => ((ϖ i).zero p).trans (by simp))

variable (𝒰)

theorem uprod_power (s) : uprod 𝒰 ϖ s = ultralimitScalar 𝒰 fun i => ϖ i s := rfl

theorem tendsto_r_uprod (s) : Tendsto (fun i => (ϖ i).r s (a i)) 𝒰 (𝓝 ((uprod 𝒰 ϖ).r s (ultralimitMap 𝒰 a))) := by
  rw [r, uprod_power, inv_ultralimitScalar (by simp), ultralimitScalar_smul]; exact tendsto_pol 𝒰 (fun i => (ϖ i s)⁻¹ • a i) ϖ

theorem tendsto_count_uprod (s) (f : Mat ι κ) (X : ∀ i, (F i).Sub ι) [HasLim X] :
    Tendsto (fun i => (ϖ i).count s f (X i)) 𝒰 (𝓝 ((uprod 𝒰 ϖ).count s f (ulim 𝒰 X))) := by
  rw [count, uprod_power, inv_ultralimitScalar (by simp), ← ultralimitMap_ofMat, ultralimitScalar_smul, ← ultralimit_graph, ← ultralimit_comap, ← ultralimit_inf]
  have := tendsto_rk_ultralimit 𝒰 fun i => ((ϖ i).point ((X i).comap .fst ⊓ ((ϖ i s)⁻¹ • Lin.Map.ofMat f : (F i).Map ι κ).graph)).comap .inr
  rw [ultralimit_comap, ← Galois.Point.uprod_ultralimit] at this; exact this

variable [∀ i, Complete (F i)]

theorem tendsto_test_uprod {θ} (p : 0 < θ) (f : Mat ι κ) (X : ∀ i, (F i).Sub ι) [HasLim X] :
    Tendsto (fun i => (ϖ i).test θ f (X i)) 𝒰 (𝓝 ((uprod 𝒰 ϖ).test θ f (ulim 𝒰 X))) :=
  tendsto_integral (fun i _ _ l => (ϖ i).monotone_count f _ (mul_le_mul_of_nonneg_right l p.le)) fun _ => tendsto_count_uprod ..

theorem saturated_uprod [Unbounded (𝒰 : Filter I)] : (uprod 𝒰 ϖ).Saturated := fun ι κ _ _ f A C θ p => by
  choose X x a using fun n => exists_ultralimit_eq (A n)
  choose Y y c using fun n => exists_ultralimit_eq (C n)
  have (m : ℕ) : ∃ b, Tendsto (fun n => (uprod 𝒰 ϖ).test θ f ((A n).prod (C m))) (hyperfilter ℕ) (𝓝 b) :=
    ⟨_, Remote.tendsto_limUnder_of_mem fun _ => abs_le.1 (abs_test_le ..)⟩
  choose b t using this
  obtain ⟨n, h⟩ := exists_diagonal (l := (𝒰 : Filter I)) (A := fun _ => ℕ)
    (p := fun (m : ℕ × ℕ) i n => dist ((ϖ i).test θ f ((X n i).prod (Y m.1 i))) (b m.1) < 1 / (m.2 + 1)) fun s => by
      obtain ⟨n, h⟩ := (s.eventually_all.2 fun m _ => Metric.tendsto_nhds.1 (t m.1) _ (Nat.one_div_pos_of_nat (n := m.2))).exists
      refine (s.eventually_all.2 fun m k => ((tendsto_test_uprod 𝒰 ϖ p f fun i => (X n i).prod (Y m.1 i)).dist
        tendsto_const_nhds).eventually_lt_const ?_).mono fun _ h => ⟨n, h⟩
      rw [ultralimit_prod₂, a, c]; exact h m k
  choose S s o using fun n => HasLim.exists_on (X n)
  have : HasLim fun i => X (n i) i := .of_on (Set.countable_iUnion s) fun i => On.mono (o _ i) (Set.subset_iUnion ..)
  refine ⟨ulim 𝒰 fun i => X (n i) i, fun m => (t m).trans_eq (congrArg _ ?_)⟩
  rw [← c, ← ultralimit_prod₂]
  exact tendsto_nhds_unique (Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun k _ => h (m, k)) (tendsto_test_uprod 𝒰 ϖ p ..)

end Prevaluation
end RankTwoForms
