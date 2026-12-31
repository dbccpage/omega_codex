import Gln.GaussianModel.Foundations.CodesAndCurves.Divisors.ApproximatingLattices

namespace SteinbergRankThree.Constants.Twists
open GaussianFoundations Lin.Sub Sheaf Filter Topology MeasureTheory Places Parts Set

section
variable {X : Type} [MeasureSpace X] {f g : X → ℝ}

theorem dist_toL1 (i : Integrable f) (i' : Integrable g) : dist (i.toL1 f) (i'.toL1 g) = ∫ v, |f v - g v| := by
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

theorem exists_limit {f : ℕ → X → ℝ} (i : ∀ n, Integrable (f n)) (h : Tendsto (fun p : ℕ × ℕ => ∫ v, |f p.1 v - f p.2 v|) atTop (𝓝 0)) :
    ∃ g, Integrable g ∧ Tendsto (fun n => ∫ v, |f n v - g v|) atTop (𝓝 0) := by
  obtain ⟨g, t⟩ := cauchySeq_tendsto_of_complete (u := fun n => (i n).toL1 _) (cauchySeq_iff_tendsto_dist_atTop_0.2 (by simpa only [dist_toL1]))
  refine ⟨g, L1.integrable_coeFn g, (tendsto_iff_dist_tendsto_zero.1 t).congr fun n => ?_⟩
  rw [← dist_toL1 (i n) (L1.integrable_coeFn g), Integrable.toL1_coeFn]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {T : Type} {l : Filter T}

theorem lenMod_locLen_le {I : L.Sheaf Unit} {g} (s : sat I = ⊤) (a : Sheaf.Apart I (move g I)) :
    lenMod (locLen I) I + hid I ≤ height I - height (I ⊔ move g I) := by
  have c : sheafCorank I = 0 := by simp [sheafCorank, s]
  have c' : sheafCorank (I ⊔ move g I) = 0 := by simp [sheafCorank, s]
  have h := hiddenPart_sup a
  rw [sheafCorank_move, c] at h
  suffices k : lenMod (locLen I) I ≤ ∫ v, (locLen I v - locLen (I ⊔ move g I) v) by
    rw [integral_sub (integrable_locLen _) (integrable_locLen _), integral_locLen, integral_locLen] at k; linarith
  refine integral_mono_ae (integrable_lenTo I (integrable_locLen I)) ((integrable_locLen _).sub (integrable_locLen _)) ?_
  filter_upwards [ae_integrableOn_tail I, ae_integrableOn_tail (I ⊔ move g I)] with v i i'
  set Q := locLen I v with q
  have i'' := ((integrableOn_sub_tail I (tail I v Q) v 0 Q).integrable_indicator measurableSet_Ioc).restrict (s := Ioi 0)
  have key := setIntegral_mono_on (i'.add i'') (i.const_mul (tail I v Q)) measurableSet_Ioi fun b (p : 0 < b) => by
    have e : tail (move g I) v b = tail I v b := by simp [tail, law_move]
    have one : tail I v b ≤ 1 := by simpa using tail_le_card I v b
    rw [Pi.add_apply, c, c', tail_sup a, e]
    obtain m | m := le_or_gt b Q
    · rw [indicator_of_mem (by exact ⟨p, m⟩)]; nlinarith [antitone_tail I v m]
    · rw [indicator_of_notMem (fun k => m.not_ge k.2)]; nlinarith [antitone_tail I v m.le, tail_nonneg I v b]
  have p : 0 ≤ Q := locLen_nonneg I v
  rw [integral_add' i' i'', integral_const_mul, setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
    integral_sub (f := fun _ => tail I v Q) (by simp) (integrableOn_tail ..), setIntegral_const, Real.volume_real_Ioc_of_le p, ← locLen, ← locLen, ← q] at key
  rw [lenTo_eq I v p]
  simp only [Nat.card_unique, Nat.cast_one, smul_eq_mul] at key ⊢
  linarith

theorem near_locLen {I : T → L.Sheaf Unit} (s : ∀ n, sat (I n) = ⊤)
    (h : ∀ g : T → _, Tendsto (fun n => height (I n) - height (I n ⊔ move (g n) (I n))) l (𝓝 0)) : Near l I fun n => locLen (I n) := by
  choose g a using fun n => exists_apart (I n) (I n)
  have key n := lenMod_locLen_le (s n) (a n)
  exact .of_le (fun _ => integrable_locLen _) s (squeeze_zero (by simp) (fun n => by linarith [key n, hiddenDegree_nonneg (I n)]) (h g)) (h g)
    fun n => by linarith [key n, integral_locLen (I n), lenMod_nonneg (locLen (I n)) (I n)]

theorem near_dist {I H : T → L.Sheaf Unit} {U V} (a : Near l I U) (b : Near l H V) :
    Tendsto (fun n => height (I n ⊓ H n) - height (I n ⊔ H n) - ∫ v, |U n v - V n v|) l (𝓝 0) := by
  obtain ⟨s, i⟩ := a.sup_inf b
  refine (sub_zero (0 : ℝ) ▸ i.4.sub s.4).congr fun n => ?_
  have := integral_sub (i.1 n) (s.1 n)
  simp only [Pi.sup_apply, Pi.inf_apply, max_sub_min_eq_abs'] at this ⊢
  linarith

end SteinbergRankThree.Constants.Twists
