import Gln.Reciprocity.FontaineMazur.BaseCurve.ThinLayer

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Weil BaseCurve

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {S : (ℝ → ℝ) → E.Sub} {D G : ℝ → ℝ} {s : ℝ}

theorem BaseCurve.segment_induction {R : ℝ → ℝ → Prop} (refl : R 0 0)
    (trans : ∀ a b, 0 ≤ a → a ≤ b → R 0 a → R a b → R 0 b)
    (right : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ h in 𝓝[>] 0, R t (t + h))
    (left : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ h in 𝓝[>] 0, 0 ≤ t - h → R (t - h) t) : R 0 1 := by
  have zero : (0 : ℝ) ∈ {t ∈ Icc 0 1 | R 0 t} := ⟨by simp, refl⟩
  obtain ⟨t, lub⟩ := Real.exists_isLUB ⟨_, zero⟩ ⟨1, fun _ h => h.1.2⟩
  have ht : t ∈ Icc 0 1 := ⟨lub.1 zero, lub.2 fun _ h => h.1.2⟩
  have mem : R 0 t := by
    obtain ⟨r, hr, near⟩ := (nhdsGT_basis _).eventually_iff.1 (left t ht)
    obtain ⟨a, ha, l, l'⟩ := lub.exists_between (sub_lt_self t hr)
    rcases l'.eq_or_lt with rfl | lt
    · exact ha.2
    have := near (x := t - a) ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel] at this
    exact trans _ _ ha.1.1 l' ha.2 (this ha.1.1)
  rcases ht.2.eq_or_lt with rfl | lt
  · exact mem
  obtain ⟨h, step, pos, small⟩ := ((right t ht).and (Ioo_mem_nhdsGT (sub_pos.2 lt))).exists
  have : t + h ≤ t := lub.1 ⟨⟨by linarith [ht.1], by linarith⟩, trans _ _ ht.1 (by linarith) mem step⟩
  linarith

theorem BaseCurve.exists_fibreSlope_le (hG : IsSmooth G) (hD : IsTest D) (d : ℝ) :
    ∃ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → fibreSlope d (G + t • D) u ≤ s := by
  have cont : Continuous fun q : ℝ × ℝ => fibreSlope d (G + q.1 • D) q.2 := by
    have := hG.continuous_pairing
    have := hD.isSmooth.continuous_pairing
    simp only [fibreSlope, Weil.pairing_add hG (hD.isSmooth.smul _), Weil.pairing_smul]
    fun_prop
  obtain ⟨s, h⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hD.hasCompactSupport).bddAbove_image cont.continuousOn
  exact ⟨s, fun t ht u hu => h ⟨(t, u), ⟨ht, subset_tsupport D hu.ne'⟩, rfl⟩⟩

namespace IsBaseCurve

variable (hS : IsBaseCurve P S) (hG : NullAtEnds G) (G0 : 0 ≤ G) (hD : IsTest D) (h0 : 0 ≤ D)
  (hd : deg (G + D) < E.dim)

include hS hG G0 hD h0 hd

theorem slopeDeficit_path {α β : ℝ}
    (le : ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, D u * max (s - fibreSlope E.dim (G + t • D) u) 0 ≤ α + 2 * β * t) :
    slopeDeficit Bundle.Sub.deg (S (G + D)) (S G) s ≤ α + β := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have reg (t : ℝ) := hG.1.regular.add (hD.regular.smul t)
  have nonneg {t : ℝ} (ht : 0 ≤ t) := add_nonneg G0 (smul_nonneg ht h0)
  have fin {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :=
    hS.finLE_of_regular_of_le (reg a) (nonneg ha) (reg b) (add_le_add le_rfl (smul_le_smul_of_nonneg_right hb h0))
  have layer {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {A} (hA : IsTest A) :=
    hS.eventually_slopeDeficit_layer (hG.add (hD.smul t))
      ((deg_mono (reg t) (hG.1.regular.add hD.regular) (add_le_add le_rfl (smul_le_of_le_one_left h0 ht.2))).trans_lt hd)
      hD h0 hA (lt_add_of_le_of_pos (le t ht) (half_pos hε))
  have := segment_induction (R := fun a b => slopeDeficit Bundle.Sub.deg (S (G + b • D)) (S (G + a • D)) s ≤
    (b - a) * (α + β * (a + b) + ε)) ?_ (fun a b ha hb h h' => ?_) (fun t ht => ?_) fun t ht => ?_
  · simpa using this
  · rw [(SlopesGE.refl (fin le_rfl le_rfl).finDeg_left).slopeDeficit_eq]; simp
  · linarith [slopeDeficit_le_add Bundle.Sub.deg (fin ha hb) (fin le_rfl ha) s]
  · filter_upwards [layer ht .zero, self_mem_nhdsWithin, eventually_mul_lt (-β) (half_pos hε)] with h H (pos : 0 < h) small
    rw [smul_zero, add_zero, add_assoc G, ← add_smul] at H
    linarith [H (nonneg ht.1), mul_lt_mul_of_pos_left small pos]
  · filter_upwards [layer ht hD.neg, self_mem_nhdsWithin, eventually_mul_lt β (half_pos hε)] with h H (pos : 0 < h) small n
    rw [show G + t • D + h • -D + h • D = G + t • D by module, show G + t • D + h • -D = G + (t - h) • D by module] at H
    linarith [H (nonneg n), mul_lt_mul_of_pos_left small pos]

theorem slopesGE_path (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → s ≤ fibreSlope E.dim (G + t • D) u) :
    SlopesGE Bundle.Sub.deg (S (G + D)) (S G) s := by
  refine slopesGE_of_slopeDeficit_nonpos (hS.finLE_of_regular_of_le hG.1.regular G0 (hG.add hD).1.regular (le_add_of_nonneg_right h0))
    ((hS.slopeDeficit_path hG G0 hD h0 hd (α := 0) (β := 0) fun t ht => ?_).trans (by simp))
  refine (integral_nonpos fun u => ?_).trans (by simp)
  rcases (show 0 ≤ D u from h0 u).eq_or_lt with e | pos
  · simp [← e]
  · simp [h t ht u pos]

theorem deg_le_path_add {η : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∫ u, D u * max (fibreSlope E.dim (G + t • D) u - s) 0 ≤ η)
    {X : E.Sub} (hX : X.FinDeg) (l : S (G + D) ≤ X) (l' : X ≤ S G) :
    X.deg + exactHeight E.dim (G + D) ≤ (S G).deg + exactHeight E.dim G + s * (val X - val (S (G + D))) + η := by
  have rG := hG.1.regular
  have rD := hD.regular
  have := (le_slopeDeficit Bundle.Sub.deg s hX l l').trans (hS.slopeDeficit_path hG G0 hD h0 hd
    (α := s * deg D - E.dim * wt D + deg G * wt D + wt G * deg D - 2 * polar G D + η) (β := deg D * wt D - Q D) fun t ht => ?_)
  · rw [hS.val_of_le (.of_regular (rG.add rD) (add_nonneg G0 h0)) hd.le, exactHeight, exactHeight, wt_add rG rD, Q_add rG rD]
    rw [deg_add rG rD] at hd ⊢
    rw [hS.val_of_le (.of_regular rG G0) (by linarith [Weil.deg_nonneg h0])] at this
    linarith
  have e (u : ℝ) : D u * max (s - fibreSlope E.dim (G + t • D) u) 0 = s * D u - E.dim * (exp u * D u) +
      Weil.pairing (G + t • D) u * D u + D u * max (fibreSlope E.dim (G + t • D) u - s) 0 := by
    rw [eq_add_of_sub_eq (max_zero_sub_max_neg_zero_eq_self (s - _)), neg_sub, fibreSlope]; ring
  have rt := rD.smul t
  have cont := continuous_fibreSlope (hG.add (hD.smul t)).1 E.dim
  have i₁ := hD.integrable.const_mul s
  have i₂ := rD.integrable_exp_mul.const_mul E.dim
  have i₃ := integrable_pairing_mul (rG.add rt) rD
  simp only [e]
  rw [integral_add ((i₁.sub' i₂).fun_add i₃) (hD.integrable_mul (by fun_prop)), integral_add (i₁.sub' i₂) i₃,
    integral_sub i₁ i₂, integral_const_mul, integral_const_mul, ← deg, ← wt, ← form, form_eq (rG.add rt) rD,
    deg_add rG rt, wt_add rG rt, polar_add_left rG rt rD]
  simp only [deg_smul, wt_smul, polar_smul_left, polar_self]
  linarith [h t ht]

theorem deg_le_path (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → fibreSlope E.dim (G + t • D) u ≤ s)
    {X : E.Sub} (hX : X.FinDeg) (l : S (G + D) ≤ X) (l' : X ≤ S G) :
    X.deg + exactHeight E.dim (G + D) ≤ (S G).deg + exactHeight E.dim G + s * (val X - val (S (G + D))) := by
  refine (hS.deg_le_path_add hG G0 hD h0 hd (fun t ht => integral_nonpos fun u => ?_) hX l l').trans_eq (add_zero _)
  rcases (show 0 ≤ D u from h0 u).eq_or_lt with e | pos
  · simp [← e]
  · simp [h t ht u pos]

theorem deg_add_exactHeight_le :
    (S (G + D)).deg + exactHeight E.dim (G + D) ≤ (S G).deg + exactHeight E.dim G := by
  obtain ⟨s, h⟩ := exists_fibreSlope_le hG.1 hD E.dim
  have fin := hS.finLE_of_regular_of_le hG.1.regular G0 (hG.add hD).1.regular (le_add_of_nonneg_right h0)
  simpa using hS.deg_le_path hG G0 hD h0 hd h fin.finDeg_left le_rfl fin.le

end IsBaseCurve

end FontaineMazurTheory
