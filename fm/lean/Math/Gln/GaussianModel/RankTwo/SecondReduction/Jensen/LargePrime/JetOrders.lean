import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.SubstitutionErrors
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.BoundOperators
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.TruncatedPolynomial

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Frobenius Polynomial Filter Topology

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ε : ℝ}

theorem ratio_succ (pos : 0 < ε) : (Width.N τ).Ratio (fun i => (Width.N τ).len ε i + 1) ε := by
  simpa using (Width.N τ).ratio_add ((Width.N τ).ratio_len pos.le) (Width.ratio_const _ 1)

variable (τ) in
def narrow (pos : 0 < ε) : Width τ := ⟨fun i => (Width.N τ).len ε i + 1, by simp, Short.poly (.of_ratio (ratio_succ pos)),
  (tendsto_natCast_atTop_iff (R := ℝ)).1 (((ratio_succ pos).pos_mul_atTop pos (tendsto_natCast_atTop_atTop.comp (Width.N τ).tendsto)).congr fun i =>
    div_mul_cancel₀ _ (Nat.cast_pos.2 (τ.N_pos i)).ne')⟩

instance (pos : 0 < ε) : (narrow τ pos).Linear := ⟨.of_ratio (ratio_succ pos)⟩

variable (Φ : Frame W (.N τ)) (Λ : Levels W) (S : Set Site)

structure Rig (m M n : ℕ+) where
  C : Frame W ((Width.N τ).times m)
  wide : Wide Φ m C
  P : Frame W (Λ.width M)
  Z : Frame W (narrow τ (ε := 3 * M / n) (by positivity))
  copy : Equiv.Perm Site
  countable : S.Countable
  two : 2 ≤ (n : ℕ)
  apart : [P.sites, C.sites, Z.sites, (Φ.move copy).sites, Λ.sites, S].Pairwise Disjoint

variable {Φ Λ S} {m M n : ℕ+}

theorem ratio_level {k : τ → ℕ} {t} (h : (Width.N τ).Ratio k t) : (Λ.width M).Ratio k (t / M) := by
  have := (Λ.width M).ratio_scale
  rw [Λ.scale_width (by simp)] at this
  exact (h.div this (by simp)).congr fun i => div_div_div_cancel_right₀ (Nat.cast_pos.2 (τ.N_pos i)).ne' ..

@[reducible] def Rig.shape (r : Rig Φ Λ S m M n) : Series.Shape W where
  M := Λ.width M
  Mc := (Width.N τ).times m
  Mz := narrow τ (ε := 3 * M / n) (by positivity)
  Mq q := Λ.width (q * M)
  scale_pos := by simp [Λ.scale_width]
  level q := (Λ.coarser (by simp) q.2.pos).width
  m := m / M
  ε := (n : ℝ)⁻¹
  ζ := 3 * M / n / M
  ratio_c := ratio_level (tendsto_const_nhds.congr fun i => by simp [(τ.N_pos i).ne'])
  ratio_z := ratio_level (Λ := Λ) (M := M) (ratio_succ (τ := τ) (ε := 3 * M / n) (by positivity))
  ε_pos := by simp
  ε_le := by grw [← r.two]; simp
  lt_ζ := by field_simp; norm_num
  P := r.P
  C := r.C
  Z := r.Z
  Y := Φ.move r.copy
  Q _ := Λ.frame _
  line := Λ.sites
  sources := S
  finite := Λ.sites_frame 1 ▸ (Λ.frame 1).finite
  countable := r.countable
  Q_le _ := (Λ.sites_frame _).le
  apart := r.apart

theorem nonempty_rig (c : S.Countable) (h : [Φ.sites, Λ.sites, S].Pairwise Disjoint) (two : 2 ≤ (n : ℕ)) : Nonempty (Rig Φ Λ S m M n) := by
  have k := (Λ.sites_frame 1 ▸ (Λ.frame 1).finite).countable.union c
  obtain ⟨C, w, a⟩ := exists_wide Φ m k
  replace k := C.finite.countable.union k
  obtain ⟨P, b⟩ := Frame.exists_fresh (Λ.width M) W k
  replace k := P.finite.countable.union k
  obtain ⟨Z, d⟩ := Frame.exists_fresh (narrow τ (ε := 3 * M / n) (by positivity)) W k
  obtain ⟨g, -, e⟩ := exists_perm_disjoint Set.countable_empty Φ.finite.countable (Z.finite.countable.union k) (by simp)
  exact ⟨C, w, P, Z, g, c, two, by simp [w.sites_eq] at h a b d e ⊢; simp [h, a, b, d, e, Disjoint.symm]⟩

variable (Φ Λ S) in
def ShapesDefinedOverSubfield (shapes : Set (Series.Shape W)) (old : SubField L) : Prop := ∀ m M n : ℕ+, 2 ≤ (n : ℕ) →
  ∃ r : Rig Φ Λ S m M n, r.shape ∈ shapes ∧ old r.wide.split.graph ∧ ∀ l, old (Φ.affine (Fin m) l 0).graph

theorem order_blur (pos : 0 < ε) : Order (narrow τ pos) (fun _ u v => v ≤ u) 1 ε :=
  ⟨le_rfl, by simp, fun _ u _ h => ⟨h, (Nat.sub_le ..).trans (Nat.le_of_lt_succ u.2)⟩⟩

theorem order_stretch {k : ℕ} (pos : 0 < k) : Order (.N τ) (Series.SameBlock k) 0 (1 / k) := by
  refine ⟨by simp, fun i u => ⟨le_rfl, ?_⟩, fun _ _ _ h => ⟨h.1, h.le⟩⟩
  by_contra! h
  have all (j : ℕ) (le : j ≤ k) : (Width.N τ).len (j / k) i ≤ u := by induction j with | zero => simp | succ j ih => exact h j le (ih (by omega))
  exact u.2.not_ge (by simpa [pos.ne', Width.len] using all k le_rfl)

theorem shiftMatrix_eq_differ (Q Z : Width τ) (i) : shiftMatrix (Q i) (Z i) (X ^ Z i) X = differ Q Z (fun _ u v => v ≤ u) 1 i := by
  ext ⟨⟨k, hk⟩, s, hs⟩ ⟨⟨n, hn⟩, t, ht⟩
  trans if s = n - k + t then n.choose k else 0
  · simp [shiftMatrix, mulMod, subst, Acts.coeff_rat_cut, hs, mul_assoc, ← pow_add]
  simp only [differ, Matrix.of_apply]
  obtain g | g := lt_or_ge n k
  · rw [Nat.choose_eq_zero_of_lt g, ite_eq_right (show ¬(_ ∧ _) by omega)]; simp
  split_ifs <;> first | omega | rfl | rw [← Nat.choose_symm g, show n - k = s - t by omega]

theorem stretch_eq (D : Series.Shape W) (k) : D.stretch k = act W (D.C.chart.tens D.Y.chart D.disjoint) (differ D.Mc (.N τ) (Series.SameBlock k) 0) := by
  unfold Series.Shape.stretch; congr! 2 with i; ext p q
  classical exact ite_congr (by simp [Fin.val_inj]) (fun h => by rw [← h.1]; simp) fun _ => rfl

end RankTwoForms.Integers.Jensen.Far
