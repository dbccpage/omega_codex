import Gln.GaussianModel.Foundations.Ideles.Main
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion

namespace SteinbergRankThree
open GaussianFoundations.Ideles NumberField Filter Topology

variable {K : Type} [Field K] [NumberField K] {v w : Place K} {x y : Idele K}

@[simp] theorem arch_atFin (u) : arch (atFin v u).1 = 1 := arch_eq_one_iff.2 fun _ => inf_atFin u
@[simp] theorem ev_atFin (u) : ev v (atFin v u).1 = u := congrArg Units.val (fin_self u)
theorem ev_atFin_ne (h : w ≠ v) (u) : ev w (atFin v u).1 = 1 := congrArg Units.val (fin_ne h u)

theorem eq_atFin (a : arch x.1 = 1) (h : ∀ w ≠ v, ev w x.1 = 1) : x = atFin v (fin v x) :=
  Units.ext <| Adele.ext (by rw [a, arch_atFin]) fun w => by
    obtain rfl | n := eq_or_ne w v
    exacts [(ev_atFin (fin w x)).symm, by rw [h w n, ev_atFin_ne n]]

@[simp] theorem inorm_atFin (u) : inorm (atFin v u) = ‖u.1‖ := by
  rw [inorm_eq, finprod_eq_single _ v fun w n => by rw [ev_atFin_ne n, norm_one], arch_atFin, map_one, one_mul, ev_atFin]

@[simp] theorem pos_atFin (u) : pos (atFin v u : GaussianFoundations.Ideles.Class K) = -Real.log ‖u.1‖ := by rw [pos_mk, inorm_atFin]

theorem atFin_mem_level {N : ℕ} {u} : atFin v u ∈ level K N ↔ ‖u.1‖ = 1 ∧ ‖u.1 - 1‖ ≤ ‖(N : v.adicCompletion K)‖ :=
  ⟨fun h => fin_self u ▸ h.2 v, fun h => ⟨fun _ => inf_atFin u, fun w => by
    obtain rfl | n := eq_or_ne w v
    · rwa [fin_self]
    · simp [fin_ne n]⟩⟩

variable (K) in
theorem eventually_atFin_mem_U {N : ℕ} (n : N ≠ 0) :
    ∀ᶠ v : Place K in cofinite, ∀ u : (v.adicCompletion K)ˣ, ‖u.1‖ = 1 → (atFin v u : GaussianFoundations.Ideles.Class K) ∈ U K N :=
  (eventually_norm_nat K n).mono fun v e u h => ⟨_, atFin_mem_level.2 ⟨h, (norm_sub_le_max ..).trans (by simp [h, e])⟩, rfl⟩

@[fun_prop] theorem continuous_atFin : Continuous (atFin v) := continuous_of_continuousAt_one _ <| by
  let S := near (v.adicCompletion K) one_pos
  rw [ContinuousAt, map_one, ← S.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨1, S.one_mem⟩, tendsto_map'_iff]
  refine tendsto_one (fun _ _ => inf_atFin _) (fun u w => ?_) fun w => ?_ <;> obtain rfl | n := eq_or_ne w v
  · simpa using u.2.1
  · simp [fin_ne n]
  · simp only [Function.comp_apply, fin_self]; exact (Units.continuous_val.comp continuous_subtype_val).tendsto' _ _ rfl
  · simp [fin_ne n]

theorem ideleClass_eq_iff_of_arch (a : arch x.1 = arch y.1) : (x : GaussianFoundations.Ideles.Class K) = y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  obtain ⟨c, (e : diag c = _)⟩ := QuotientGroup.eq.1 h
  obtain rfl : c = 1 := Units.ext <| mixedEmbedding_injective K <| by
    rw [← arch_algebraMap, ← diag_val, e, Units.val_mul, map_mul, ← a, ← map_mul]; simp
  exact inv_mul_eq_one.1 (e.symm.trans (map_one _))

theorem ideleClass_eq_iff_of_ev (a : ev v x.1 = ev v y.1) : (x : GaussianFoundations.Ideles.Class K) = y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  obtain ⟨c, (e : diag c = _)⟩ := QuotientGroup.eq.1 h
  obtain rfl : c = 1 := Units.ext <| (algebraMap K (v.adicCompletion K)).injective <| by
    rw [← ev_algebraMap, ← diag_val, e, Units.val_mul, map_mul, ← a, ← map_mul]; simp
  exact inv_mul_eq_one.1 (e.symm.trans (map_one _))

variable (v) in
theorem isClosedEmbedding_atFin : IsClosedEmbedding fun u => (atFin v u : GaussianFoundations.Ideles.Class K) := by
  have c : Continuous fun u => (atFin v u : GaussianFoundations.Ideles.Class K) := QuotientGroup.continuous_mk.comp continuous_atFin
  refine .of_continuous_injective_isClosedMap c (fun a b h => ?_) (isProperMap_of_comp_of_t2 c continuous_pos
    (isProperMap_iff_isCompact_preimage.2 ⟨continuous_pos.comp c, fun s k => Units.isEmbedding_val₀.isCompact_iff.2 ?_⟩)).isClosedMap
  · simpa using congrArg (fin v) ((ideleClass_eq_iff_of_arch (by rw [arch_atFin, arch_atFin])).1 h)
  convert (isProperMap_dist (0 : v.adicCompletion K)).isCompact_preimage (k.image (f := fun t => Real.exp (-t)) (by fun_prop)) using 1
  ext a
  refine ⟨?_, fun ⟨t, m, e⟩ => ⟨.mk0 a (by rintro rfl; simp at e), ?_, rfl⟩⟩
  · rintro ⟨u, m, rfl⟩; exact ⟨_, m, by simp [Real.exp_log]⟩
  · rw [dist_zero_left] at e; simpa [← e]

theorem exists_atFin_eq_pow {a : (v.adicCompletion K)ˣ} {n : ℕ} (h : ‖a.1‖ = (pnorm v : ℝ)⁻¹ ^ n) :
    ∃ u : (v.adicCompletion K)ˣ, ‖u.1‖ = 1 ∧ atFin v a = primeIdele v ^ n * atFin v u := by
  obtain ⟨u, rfl⟩ := mul_left_surjective (fin v (primeIdele v) ^ n) a
  refine ⟨u, ?_, by rw [map_mul, map_pow, primeIdele, fin_self]⟩
  rw [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, fin_eq_ev, norm_ev_primeIdele] at h
  exact (mul_eq_left₀ (pow_pos (inv_pos.2 (pnorm_pos v)) n).ne').1 h

end SteinbergRankThree
