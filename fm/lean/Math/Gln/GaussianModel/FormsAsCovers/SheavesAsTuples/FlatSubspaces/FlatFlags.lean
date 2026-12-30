import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.Main
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

namespace FormsAsCovers.Tuples.Flatten
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.Mean Set Equiv
open _root_.GaussianFoundations.Flag (ind)

variable {k L : Lin} [Tensor k] [Tensor L] {S W W' : Set Site} {X Y Z C : L.Sub Unit} {y z : RankOneConstantFlag L} {c : ℝ}

theorem meanOn_img (φ : Emb L k) (y : RankOneConstantFlag L) (C) : (img φ y).meanOn (φ C) = y.meanOn C := by
  simp [Flag.meanOn, -Hom.map_inf, ← φ.map_inf]

theorem meanOn_smul (p : 0 ≤ c) : (c • y).meanOn C = c * y.meanOn C := by simp only [← Flag.pair_ind, Flag.pair_smul_left _ _ p]

def IsStack (W : Set Site) (y : RankOneConstantFlag L) (Y : L.Sub Unit) : Prop := ∀ C, On Wᶜ C → rk (Y ⊓ C) = y.meanOn C

theorem IsStack.copy (h : IsStack W y Y) (g : Perm Site) : IsStack (g '' W) (img (perm g) y) (perm g Y) := fun C o => by
  rw [← perm_perm_inv g C, meanOn_img, ← Hom.map_inf, Emb.rk_eq]
  exact h _ (on_perm.2 (On.mono o fun s n m => n ⟨_, m, by simp⟩))

theorem IsStack.rk_eq (h : IsStack W y Y) : rk Y = y.mean := by simpa using h ⊤ (Class.top _)

variable [Complete k] [Complete L]

theorem smul_times (hy : IsWeight y) (hz : IsWeight z) (p : 0 < c) : times (c • y) (c • z) = (c * c) • times y z := by
  refine times_eq (hy.smul c) (hz.smul c) (fun a a0 b b0 => ?_) ?_
  · simp only [Flag.smul_apply _ p, Flag.smul_apply _ (mul_pos p p)]
    exact inf_le_times hy hz (by positivity) (by positivity) (div_mul_div_comm ..).ge
  · rw [Flag.mean_smul _ (mul_pos p p).le, mean_times hy hz, Flag.pair_smul_left _ _ p.le, Flag.pair_smul_right _ _ p.le, mul_assoc]

theorem meanOn_times_ind (h : IsWeight z) : (times z (ind C)).meanOn X = z.meanOn (C ⊓ X) := by
  refine (Flag.integrates_meanOn ..).unique (Flag.integrates_meanOn ..) fun t => ?_
  obtain l | l := le_or_gt t 0
  · simp [l, h.eq_top l, (h.times (.ind C)).eq_top l]
  · simp [l.not_ge, times_ind_apply h C l, inf_assoc]

theorem IsStack.rk_inf_le (h : IsStack W y Y) (h' : IsStack W' z Z) (hy : IsWeight y) (hz : IsWeight z) (o : On Wᶜ Z) (o' : ∀ t, On W'ᶜ (y t))
    (c : On Wᶜ C) (c' : On W'ᶜ C) : rk (Y ⊓ Z ⊓ C) ≤ (times y z).meanOn C := by
  have w := hz.times (.ind C)
  have w' := hy.times hz
  have e : y.meanOn (Z ⊓ C) = Flag.pair (times z (ind C)) y := (Flag.integrates_meanOn ..).unique (Flag.integrates_pair ..) fun t => by
    rw [meanOn_times_ind hz, mean_times hz (.ind C), Flag.pair_ind, ← h' _ c', ← h' _ (Class.inf _ c' (o' t)), inf_comm (y t), inf_assoc]
  rw [inf_assoc, h _ (Class.inf _ o c), e, ← mean_times w hy, ← Flag.pair_ind, ← mean_times w' (.ind C)]
  have l : times (times z (ind C)) y ≤ times (times y z) (ind C) := times_le w hy fun a a0 b b0 => by
    obtain l | l := le_or_gt (a * b) 0
    · simp [(w'.times (.ind C)).eq_top l]
    rw [times_ind_apply w' C l, times_ind_apply hz C (pos_of_mul_pos_left l b0), inf_right_comm, inf_comm (z a)]
    exact inf_le_inf_right _ (inf_le_times hy hz b0 a0 (mul_comm ..).le)
  exact sub_nonneg.1 (Flag.dist_of_le l ▸ dist_nonneg)

theorem exists_flag (rich : Rich k) (j : SitedFieldEmbedding k L) (o : On S X) (c : S.Countable) (pos : 0 < rk X) :
    ∃ (E : Extension k) (y : RankOneConstantFlag E.Ω), FlatExt E.j ∧ (∀ t, On S (y t)) ∧ y.LawSupportedIn (Icc 0 1) ∧ y.mean = rk X ∧
      (∀ g C, rk (perm g X ⊓ j C) ≤ (img (perm g) y).meanOn (E.j C)) ∧ ∀ g h : Perm Site, Disjoint (g '' S) (h '' S) →
        ∀ C, rk (perm g X ⊓ perm h X ⊓ j C) ≤ (times (img (perm g) y) (img (perm h) y)).meanOn (E.j C) := by
  obtain ⟨P, rfl, -⟩ := exists_spins c countable_empty
  have u := isState_uniform o pos.ne'
  obtain ⟨E, ρ, f, s, b, -, p⟩ := theorem63 k rich P ⟨L, j⟩ _ u
  replace b : ρ.LawSupportedIn (Icc 0 (rk X)⁻¹) := (IsWeight.ae s.bounded).and (b _ ((lawSupportedIn_uniform X).mono Icc_subset_Iic_self))
  have le d C : (P.statePower (uniform X) d).meanOn (j C) ≤ (P.statePower ρ d).meanOn (E.j C) := by
    obtain ⟨g, T, fix, -, -, off, t⟩ := Maass.exists_perm_fresh (P.countable_sites (Iio d)) (P.countable_sites (Ici d)) C
    rw [← Shadow.meanOn_perm (P.on_statePower u.bounded u.on d) fix, ← Shadow.meanOn_perm (P.on_statePower s.bounded s.on d) fix]
    simpa using p d _ (P.isTest_ind (On.compl t ((P.disjoint_sites (Iio_disjoint_Ici le_rfl).symm).union_right off)))
  have smul {L : Lin} [Tensor L] {c : ℝ} (p : 0 < c) g (y : RankOneConstantFlag L) : img (perm g) (c • y) = c • img (perm g) y := by
    ext1; simp [Flag.smul_apply _ p]
  have on t : On (P.sites {0}) ((rk X • ρ) t) := by rw [Flag.smul_apply _ pos]; exact s.on _
  have w : IsWeight (rk X • ρ) := IsWeight.smul s.bounded _
  refine ⟨E, rk X • ρ, f.flat, on, ?_, by simp [Flag.mean_smul _ pos.le, s.mean], fun g C => ?_, fun g h d C => ?_⟩
  · obtain ⟨b0, b1⟩ := Flag.lawSupportedIn_Icc_iff.1 b
    simp only [Flag.lawSupportedIn_Icc_iff, Flag.smul_apply _ pos, zero_div]
    exact ⟨b0, fun t l => b1 _ (by rw [inv_eq_one_div]; gcongr)⟩
  · have := le 1 (perm g⁻¹ C)
    rw [P.statePower_one u.bounded, P.statePower_one s.bounded, meanOn_uniform, inv_mul_le_iff₀ pos] at this
    rwa [← perm_perm_inv g C, j.map_perm g, E.j.map_perm g, meanOn_img, ← Hom.map_inf, Emb.rk_eq, meanOn_smul pos.le]
  let m := P.move (swap 0 1)
  obtain ⟨n, e, e'⟩ := Site.exists_glue₂ c (c.image m) g (h * m⁻¹) (by simpa [m] using P.disjoint_sites (by simp))
    (by simpa [image_image] using d)
  have one {L : Lin} [Tensor L] {X : L.Sub Unit} (o : On (P.sites {0}) X) : perm g X = perm n X ∧ perm h X = perm n (perm m X) :=
    ⟨(On.congr o e).symm, perm_mul n m X ▸ On.congr o fun s a => by simpa using (e' _ ⟨s, a, rfl⟩).symm⟩
  have := le 2 (perm n⁻¹ C)
  rw [P.statePower_succ 1, P.statePower_succ 1, P.statePower_one u.bounded, P.statePower_one s.bounded, uniform, smul (inv_pos.2 pos),
    smul_times (.ind _) (.map (.ind _) _) (inv_pos.2 pos), meanOn_smul (by positivity), ← mul_inv, inv_mul_le_iff₀ (by positivity),
    ← meanOn_smul (by positivity), ← smul_times s.bounded (.map s.bounded _) pos, ← smul pos] at this
  rw [show img (perm g) (rk X • ρ) = img (perm n) (rk X • ρ) from DFunLike.ext _ _ fun t => (one (on t)).1,
    show img (perm h) (rk X • ρ) = img (perm n) (img (perm m) (rk X • ρ)) from DFunLike.ext _ _ fun t => (one (on t)).2, ← img_times w (w.map _),
    (one o).1, (one o).2, ← perm_perm_inv n C, j.map_perm n, E.j.map_perm n, meanOn_img, ← Hom.map_inf, ← Hom.map_inf, Emb.rk_eq]
  exact le_trans (by simp [meanOn_times_ind (.ind _), inf_assoc, m]) this

end FormsAsCovers.Tuples.Flatten
