import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Puiseux.Defs
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Puiseux.Roots
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Completion.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Ser

theorem nonempty_puiseux (k : Type) [OpField k] : Nonempty (Puiseux k) := by
  obtain ⟨L, _, ι, cs, den, le⟩ := Puiseux.exists_roots k
  have law (n) (s : ℝ) (X) : rks s (ι n X) = rk (⌊2 ^ n * s⌋ + 1) X := by
    obtain ⟨Y, h⟩ := Ser.exists_smith (⌊2 ^ n * s⌋ + 1) X
    have : s < v (ι n (X - X * Y * X)) := (EReal.coe_lt_coe_iff.2 ((lt_div_iff₀' (by positivity)).2 (Int.lt_floor_add_one (2 ^ n * s)))).trans_le
      (le n _ _ (by rw [mul_div_cancel₀ _ (by simp)]; exact h.rest))
    simp only [map_sub, map_mul] at this
    rw [← h.rank_inverse, ← (ι n).rank_map]
    exact (Splits.rank ⟨by simpa using congr(ι n $h.outer), by simpa using le n 0 (X * Y) (by simpa using h.image),
      by simpa using le n 0 (Y * X) (by simpa using h.coimage), le n _ _ (Val.mono h.inverse (by simp [Int.floor_le])), this.le, rks_eq_zero this⟩).symm
  let c : k →ᵣ Const L := ⟨((ι 0).comp C).toRingHom.codRestrict (consts L) fun a => (cs 0).superset ⟨a, rfl⟩,
    fun g a => Const.ext (map_smul ((ι 0).comp C) g a)⟩
  have onto : Surjective c := fun a => Exists.imp (fun _ => Const.ext) ((cs 0).subset a.mem)
  have res (a : 𝒪 L) : red a ∈ range (red.comp (𝒪.ofConst L)).toOpHom := by
    refine (OpHom.isometry _).isClosedEmbedding.isClosed_range.closure_subset (Metric.mem_closure_range_iff.2 fun ε p => ?_)
    obtain ⟨_, m, l⟩ := den.exists_dist_lt (a : L) (half_pos p)
    obtain ⟨n, X, rfl⟩ := mem_iUnion.1 m
    have := rks_le (s := -(2 ^ n)⁻¹) ((EReal.coe_neg'.2 (by simp)).trans_le a.v_nonneg) (ι n X)
    rw [law, ← dist_eq_norm'] at this
    obtain ⟨Y, y, r⟩ := rk_lt_iff.1 (by simpa [Int.floor_neg] using this.trans_lt l : rk 0 X < ε / 2)
    refine ⟨.mk (ι n (C (coeff 0 Y))) ((cs n).superset ⟨_, rfl⟩), ?_⟩
    rw [dist_eq_norm] at l ⊢
    have z : rks 0 (ι n (Y - C (coeff 0 Y))) = 0 := by rw [law]; simpa using Val.sub_C y
    calc _ = rks 0 (a - ι n X + ι n (X - Y) + ι n (Y - C (coeff 0 Y))) := by
          rw [NHom.coe_toOpHom, NHom.comp_apply, ← map_sub, rank_red]; simp
      _ < ε := by
        rw [rks_add_of_rks_eq_zero z]
        exact ((rks_le_rank ..).trans (norm_add_le ..)).trans_lt (by rw [OpHom.rank_map]; linarith)
  let σ : PowerSeries k →+* Ser k := of.comp (HahnSeries.ofPowerSeries ℤ k)
  have co (f) (n : ℕ) : coeff n (σ f) = PowerSeries.coeff n f := (coeff_of ..).trans (HahnSeries.ofPowerSeries_apply_coeff f n)
  have int (f) : σ f ∈ Val 0 :=
    mem_val.2 ⟨of_mem_series _, fun n l => (coeff_of ..).trans ((PowerSeries.coeff_coe f n).trans (ite_eq_left (mod_cast l)))⟩
  let φ := Completed.of L
  replace law (s : ℝ) (X) : rks s (φ (ι 0 X)) = rk (⌊s⌋ + 1) X := by simp [law]
  replace le {s : ℝ} {X} (h : X ∈ Val s) : s ≤ v (φ (ι 0 X)) := by simpa using le 0 s X (by simpa)
  refine ⟨Completed L, (Completed.ofConst L).comp c.toOpHom, Completed.bijective_ofConst.2.comp onto, fun a => ?_,
    ((φ.toOpHom.comp (ι 0)).toRingHom.comp σ).codRestrict (integers _) fun f => le (int f), fun a => 𝒪.ext (congrArg (φ <| ι 0 ·) ?_),
    fun g f => 𝒪.ext ((map_smul (φ.toOpHom.comp (ι 0)) g (σ f)).symm.trans (congrArg (φ <| ι 0 ·) ?_)),
    (?_ : Within 1 1 (φ (ι 0 (σ .X)))), fun {n f} => (?_ : (n : ℝ) ≤ v (φ (ι 0 (σ f))) ↔ _),
    fun s f => (law s (σ f)).trans (.trans (by simp) (law _ (σ f)).symm)⟩
  · obtain ⟨b, l⟩ := (Completed.dense L).exists_int a 1
    obtain ⟨d, e⟩ := onto.exists.1 (res b)
    refine ⟨d, ?_⟩
    rw [← sub_add_sub_cancel' (φ b), rks_add_of_rks_eq_zero (rks_eq_zero_of_le l one_pos)]
    exact (map_sub φ _ _ ▸ φ.rks_map).trans (red_eq_red.1 e.symm)
  · simp [σ, C_def]
  · refine Ser.ext (copy_mem_series (Val.series (int f))) (Val.series (int _)) fun n => ?_
    rw [coeff_smul (Val.series (int f))]
    obtain l | l := lt_or_ge n 0
    · simp [Val.coeff_eq_zero (n := n) (int _) (mod_cast l)]
    · lift n to ℕ using l; simp [co]
  · rw [show σ .X = t k ^ (1 : ℤ) • 1 by simp [σ, of_single]]
    refine within_of_mul_eq_one (b := φ (ι 0 (t k ^ (-1 : ℤ) • 1))) ?_ (le (by val)) (le (by val))
    rw [← map_mul, ← map_mul]; simp
  · refine ⟨fun h m l => ?_, fun h => le (mem_val.2 ⟨Val.series (int f), fun m l => ?_⟩)⟩
    · have := rks_eq_zero_of_le h (Nat.cast_lt.2 l)
      rw [law, rk_eq_zero] at this
      exact co f m ▸ Val.coeff_eq_zero this (by simp)
    · obtain p | p := lt_or_ge m 0
      · exact Val.coeff_eq_zero (int f) (mod_cast p)
      · lift m to ℕ using p; exact (co f m).trans (h m (mod_cast l))

end QuaternionForms
