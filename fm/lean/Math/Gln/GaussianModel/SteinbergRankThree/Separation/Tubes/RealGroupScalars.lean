import Gln.GaussianModel.SteinbergRankThree.Separation.Rigidity.Main
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces
import Gln.GaussianModel.Foundations.Galois.CompactGroups.Main

noncomputable section
namespace SteinbergRankThree.Separation.Tubes
open Filter Topology Rigid GaussianFoundations.Ideles NumberField
open scoped MatrixGroups Pointwise

theorem eq_one_of_bounded {w : SL(3, ℝ)} {K : ℝ} (h : ∀ g, Bounded K (g * w * g⁻¹)) : w = 1 := by
  refine eq_one_of_lines fun v => by_contra fun n => ?_
  obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem n
  obtain ⟨l, e⟩ := (dotProductEquiv ℝ (Fin 3)).surjective ((f (w • v))⁻¹ • f)
  have e (x) : l ⬝ᵥ x = (f (w • v))⁻¹ * f x := LinearMap.congr_fun e x
  have z : f v = 0 := b (Submodule.mem_span_singleton_self v)
  have one : l ⬝ᵥ (w • v) = 1 := by rw [e, inv_mul_cancel₀ a]
  have k : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖w • v‖ ≤ s ^ 2 * (K * (s * ‖v‖)) := eventually_nhdsWithin_of_forall fun s (p : 0 < s) => by
    obtain ⟨g, hg⟩ := exists_stretch p.ne' one
    have := h g (g • v)
    rw [mul_smul, inv_smul_smul, mul_smul, hg, hg, one, e, z] at this
    simpa [sub_smul, norm_smul, abs_of_pos p, inv_mul_le_iff₀, p] using this
  have := ge_of_tendsto ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds) k
  exact n (by rw [show w • v = 0 by simpa using this]; exact zero_mem _)

theorem exists_nhds_conj {ι : Type} [Finite ι] {O : Set (ι → SL(3, ℝ))} (o : O ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1 : ι → SL(3, ℝ)), ∀ w ∈ O, (∀ g, g * w * g⁻¹ ∈ O → g * w * g⁻¹ ∈ V) → w = 1 := by
  classical
  have a : ∀ᶠ w in 𝓝 (1 : ι → SL(3, ℝ)), ∀ c ∈ Rigid.ball 2, c * w * c⁻¹ ∈ O :=
    isCompact_ball.eventually_forall_of_forall_eventually fun c _ => Tendsto.eventually_mem (Continuous.tendsto' (by fun_prop) _ 1 (by simp)) o
  have b : ∀ᶠ w in 𝓝 (1 : ι → SL(3, ℝ)), ∀ i, Close 1 (w i • ·) :=
    eventually_all.2 fun i => ((continuous_apply i).tendsto (1 : ι → SL(3, ℝ))).eventually (eventually_close one_pos)
  refine ⟨_, a.and b, fun w m h => funext fun i => eq_one_of_bounded (K := 1 + 1) fun g => ?_⟩
  let S : Submonoid (ι → SL(3, ℝ)) :=
    { carrier := {c | ∀ g, g * w * g⁻¹ ∈ O → c * g * w * (c * g)⁻¹ ∈ O}
      one_mem' := by simp
      mul_mem' := fun a b g m => by simpa only [mul_assoc] using a _ (b g m) }
  have := mem_of_bounded (S.comap (MonoidHom.mulSingle (fun _ => SL(3, ℝ)) i))
    (fun c b g m => by simpa [mul_assoc] using (h g m).1 _ (single_mem_ball i b one_le_two)) g 1 (by simpa)
  simpa [Rigid.Bounded] using ((h _ this).2 i).le

variable [Datum]

open scoped Matrix.Norms.Operator in
theorem noSmallSubgroups : GaussianFoundations.Galois.NoSmallSubgroups ArchimedeanGroup₂ :=
  GaussianFoundations.Galois.noSmallSubgroups_of_injective (A := InfinitePlace E → Matrix (Fin 3) (Fin 3) ℝ) ⟨⟨fun g w => (g w).1, rfl⟩, fun _ _ => rfl⟩
    (continuous_pi fun w => continuous_subtype_val.comp (continuous_apply w)) fun _ _ e => funext fun w => Subtype.ext (congrFun e w)

theorem commute_real {k : G} (h : G.realPart k = 1) (r) : Commute k (G.real r) := mul_inv_eq_iff_eq_mul.1 (by simpa [h] using G.conj_real k r)

theorem exists_compact_scal : ∃ C : Set Scalˣ, IsCompact C ∧ ∀ z, ∃ a : Eˣ, Units.map (algebraMap E Scal).toMonoidHom a * z ∈ C := by
  obtain ⟨C, c, h⟩ := exists_compact E
  let π : Idele E →* Scalˣ := Units.map (Away.proj lam).toMonoidHom
  have q : (1 : ℝ) < pnorm lam := mod_cast one_lt_pnorm lam
  have p := Real.log_pos q
  have π₁ : π (primeIdele lam) = 1 := Units.ext <| show Away.proj lam _ = _ by
    rw [Units.val_one, ← map_one (Away.proj lam)]
    exact Away.ext (by simp only [Away.arch_proj]; simp) fun w n => by simp only [Away.ev_proj n]; simp [ev_primeIdele_ne n]
  have π₂ (z) : π (Away.idele z) = z := Units.ext <| show Away.proj lam (_ + _) = _ by simp
  refine ⟨π '' (C * (realIdele E '' Set.Icc 0 (Real.log (pnorm lam)))⁻¹),
    (c.mul (isCompact_Icc.image (by fun_prop)).inv).image (Units.continuous_map Away.continuous_proj), fun z => ?_⟩
  obtain ⟨k, m, -⟩ := existsUnique_sub_zsmul_mem_Ico p (Real.log (inorm (Away.idele z))) 0
  rw [zero_add] at m
  obtain ⟨a, e⟩ := h (Away.idele z * primeIdele lam ^ k * realIdele E (Real.log (inorm (Away.idele z)) - k • Real.log (pnorm lam))) (by
    have := inorm_pos (Away.idele z)
    rw [map_mul, map_mul, map_zpow, inorm_realIdele, inorm_primeIdele, neg_sub, Real.exp_sub, Real.exp_log this, zsmul_eq_mul, ← Real.log_zpow,
      Real.exp_log (by positivity), inv_zpow]
    field_simp)
  refine ⟨a, _, Set.mul_mem_mul e (Set.inv_mem_inv.2 ⟨_, Set.Ico_subset_Icc_self m, rfl⟩), ?_⟩
  rw [mul_right_comm, mul_inv_cancel_right, map_mul, map_mul, map_zpow, π₁, π₂, one_zpow, mul_one, mul_comm]
  rfl

end SteinbergRankThree.Separation.Tubes
