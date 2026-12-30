import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.AdditionalVariables
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Defs

noncomputable section

open Set MetricLattice RealFiltration

namespace FontaineMazurTheory.Local.Principle

open Bundle Pairing

variable {Λ : DepthSpace} {G : Ground Λ} {δ : Λ} {R ω : ℝ} {y Θ : RealFiltration G.Sub}

structure IsLow (R : ℝ) (y : RealFiltration G.Sub) : Prop where
  nonneg : 0 ≤ R
  top : ∀ a ≤ -R, y.step a = ⊤
  bot : ∀ a > 0, y.step a = ⊥

theorem isLow_translate (hR : 0 ≤ R) (h : y.IsBounded R) : IsLow (2 * R) (y.translate (-R)) :=
  ⟨by positivity, fun a ha => h.top _ (by linarith), fun a ha => h.bot _ (by linarith)⟩

theorem IsLow.isBounded (h : IsLow R y) : y.IsBounded R :=
  ⟨const_le_iff.2 h.top, le_const_iff.2 fun a ha => h.bot a (h.nonneg.trans_lt ha)⟩

theorem IsLow.filtLat_mem (h : IsLow R y) (hδ : 0 ≤ δ) : filtLat δ y ∈ Icc (-(R • δ) +ᵥ G.o) G.o := by
  refine ⟨(boundedBy_filtLat hδ h.isBounded h.nonneg).2, ?_⟩
  rw [← filtLat_zero (E := G.toBundle) hδ]
  refine filtLat_mono (R' := 0) hδ h.isBounded zero_isBounded fun a => ?_
  rw [step_zero]
  split_ifs with ha
  exacts [le_top, (h.bot a (not_le.1 ha)).le]

theorem smul_depth_pos {a : ℝ} (ha : 0 < a) (hδ : 0 < δ) : 0 < a • δ :=
  (smul_nonneg ha.le hδ.le).lt_of_ne' (smul_ne_zero ha.ne' hδ.ne')

theorem twist_le (hδ : 0 ≤ δ) {a b : ℝ} (le : a ≤ b) (Y : G.Lat) : a • δ +ᵥ Y ≤ b • δ +ᵥ Y :=
  Lat.vadd_le_vadd (smul_le_smul_of_nonneg_right le hδ) le_rfl

theorem twist_le_self (hδ : 0 ≤ δ) {a : ℝ} (le : a ≤ 0) (Y : G.Lat) : a • δ +ᵥ Y ≤ Y := by
  simpa using twist_le hδ le Y

theorem exists_largest (hR : 0 ≤ R) (Z : ℕ → G.Sub) {y : ℕ → RealFiltration G.Sub} {n : ℕ} (hy : ∀ l < n, IsLow R (y l)) :
    ∃ Θ, IsLow R Θ ∧ ∀ c ≤ 0, ∀ V, V ≤ Θ.step c ↔ ∀ l < n, V ≤ G.tensor.left (Z l) ⊔ G.tensor.right ((y l).step c) := by
  induction n with
  | zero =>
    exact ⟨0, ⟨hR, fun a ha => by rw [step_zero, if_pos (by linarith)], fun a ha => by rw [step_zero, if_neg ha.not_ge]⟩,
      fun c hc => by simp [step_zero, hc]⟩
  | succ n ih =>
    obtain ⟨Θ, low, iff⟩ := ih fun l _ => hy l (by omega)
    have hn := hy n (by omega)
    refine ⟨Θ ⊓ ((R.toNNReal • indicator (G.tensor.left (Z n))).translate (-R) ⊔ G.tensor.inr (y n)),
      ⟨hR, fun a ha => by simp [step_inf, step_sup, low.top a ha, hn.top a ha], fun a ha => by simp [step_inf, low.bot a ha]⟩,
      fun c hc V => ?_⟩
    rw [step_inf, le_inf_iff, iff c hc, Nat.forall_lt_succ_right, step_sup, step_translate, step_smul_indicator,
      Tensor.step_inr, Real.coe_toNNReal _ hR]
    split_ifs with h₁ h₂
    · simp [hn.top c (by linarith)]
    · rfl
    · exact (h₂ (by linarith)).elim

theorem filtLat_le_red_sup (hδ : 0 ≤ δ) (hΘ : IsLow R Θ) (hy : IsLow R y) {X : G.Sub}
    (le : ∀ c ≤ 0, Θ.step c ≤ G.tensor.left X ⊔ G.tensor.right (y.step c)) :
    filtLat δ Θ ≤ (G.tensor.left X).red (R • δ) ⊔ G.tensor.lat G.o (filtLat δ y) := by
  refine (filtLat_le_iff hδ hΘ.isBounded).2 fun a => ?_
  obtain ha | ha := lt_or_ge 0 a
  · simp [hΘ.bot a ha]
  refine (Sub.cut_mono (le a ha) (le_of_eq (b := G.tensor.lat G.o (a • δ +ᵥ G.o)) (by simp)) le_rfl).trans ?_
  rw [Tensor.cut_sup]
  refine sup_le ((meetLE_iff (le_sup_of_le_left (Sub.le_red ..))).2 (le_sup_of_le_left ?_))
    ((meetLE_iff le_sup_right).2 (le_sup_of_le_right ?_))
  · exact Sub.cut_mono le_rfl (by simpa using twist_le_self hδ ha G.o) le_rfl
  · rw [Tensor.cut_right]
    exact G.tensor.lat_mono le_rfl (meetLE_filtLat hδ hy.isBounded a)

theorem shortfall_anti (δ : Λ) (X X' Y : G.Sub) {V V' : G.Sub} (le : V ≤ V') :
    shortfall G δ X X' Y V' ≤ shortfall G δ X X' Y V :=
  relVal_mono le_rfl (sup_le_sup_right (Sub.red_mono le δ) _)

theorem shortfall_nonneg (δ : Λ) (X X' Y V : G.Sub) : 0 ≤ shortfall G δ X X' Y V := relVal_nonneg ..

theorem relVal_cut_le_shortfall (hδ : 0 ≤ δ) (hΘ : IsLow R Θ) {c : ℝ} (hc : c ∈ Icc (-R) 0) (X X' Y : G.Sub) :
    relVal ((G.tensor.left X).red (R • δ) ⊓ G.tensor.lat G.o (Y.cut (c • δ +ᵥ G.o) (-(R • δ) +ᵥ G.o)))
      (filtLat δ Θ ⊔ (G.tensor.left X').red (R • δ)) ≤ shortfall G (R • δ) X X' Y (Θ.step c) := by
  have hΔ : 0 ≤ R • δ := smul_nonneg hΘ.nonneg hδ
  have low : -(R • δ) +ᵥ G.o ≤ c • δ +ᵥ G.o := by simpa using twist_le hδ hc.1 G.o
  have part (S : G.Sub) : S.cut (c • δ +ᵥ G.o) (-(R • δ) +ᵥ G.o) = S.red (R • δ) ⊓ (c • δ +ᵥ G.o) := by
    rw [Sub.red, Sub.cut_inf _ _ low, inf_of_le_right (twist_le_self hδ hc.2 _)]
  have shift (S : G.Sub) : S.cut (c • δ +ᵥ G.o) (-(R • δ) +ᵥ G.o) = (c • δ +ᵥ S.red (R • δ)) ⊔ (-(R • δ) +ᵥ G.o) := by
    rw [Sub.red, Sub.vadd_cut, Sub.cut_sup, sup_of_le_right (twist_le_self hδ hc.2 _)]
  have bottom := (hΘ.filtLat_mem hδ).1
  rw [← Tensor.cut_right, Tensor.lat_vadd, Tensor.lat_vadd, Tensor.lat_o, part, ← inf_assoc, ← G.tensor.red_inf hΔ, ← part,
    shift, relVal_sup_eq_of_le (le_sup_of_le_left bottom), shortfall]
  refine (relVal_mono le_rfl ?_).trans (Lat.relVal_vadd (c • δ) _ _).le
  rw [Lat.vadd_sup]
  exact sup_le_sup (le_sup_left.trans ((shift _).ge.trans ((meetLE_iff bottom).1 (meetLE_filtLat hδ hΘ.isBounded c))))
    (twist_le_self hδ hc.2 _)

theorem relVal_le_shortfall (hδ : 0 ≤ δ) (hΘ : IsLow R Θ) (hy : IsLow R y) (hω : 0 < ω) {X X' : G.Sub} (le : X' ≤ X) :
    relVal ((G.tensor.left X).red (R • δ) ⊓ G.tensor.lat G.o (filtLat δ y)) (filtLat δ Θ ⊔ (G.tensor.left X').red (R • δ)) ≤
      (val X - val X') * (3 * ω * size δ) + ∑ i ∈ Finset.range (⌊R / ω⌋₊ + 1),
        shortfall G (R • δ) X X' (y.step (-(i * ω) + 2 * ω)) (Θ.step (-(i * ω))) := by
  have hR := hΘ.nonneg
  have bottom : -(R • δ) +ᵥ G.o ≤ G.o := Lat.neg_vadd_le (smul_nonneg hR hδ) _
  set M := filtLat δ Θ ⊔ (G.tensor.left X').red (R • δ)
  set k := (G.tensor.left X).red (R • δ)
  have sums n : n ≤ ⌊R / ω⌋₊ + 1 → ∃ N ∈ Icc (-(R • δ) +ᵥ G.o) G.o,
      (∀ i < n, (y.step (-(i * ω) + 2 * ω)).cut ((-(i * ω)) • δ +ᵥ G.o) (-(R • δ) +ᵥ G.o) ≤ N) ∧
      relVal (k ⊓ G.tensor.lat G.o N) M ≤
        ∑ i ∈ Finset.range n, shortfall G (R • δ) X X' (y.step (-(i * ω) + 2 * ω)) (Θ.step (-(i * ω))) := by
    induction n with
    | zero =>
      exact fun _ => ⟨_, ⟨le_rfl, bottom⟩, by simp, relVal_nonpos_iff.2 (inf_le_of_right_le
        (le_sup_of_le_right (by simpa using Sub.le_red (R • δ) (G.tensor.left X'))))⟩
    | succ n ih =>
      intro hn
      obtain ⟨N, hN, above, bound⟩ := ih (by omega)
      have hc : -(n * ω) ∈ Icc (-R) 0 :=
        ⟨neg_le_neg ((le_div_iff₀ hω).1 ((Nat.le_floor_iff (by positivity)).1 (by omega))), neg_nonpos.2 (by positivity)⟩
      have hY : (y.step (-(n * ω) + 2 * ω)).cut ((-(n * ω)) • δ +ᵥ G.o) (-(R • δ) +ᵥ G.o) ∈ Icc (-(R • δ) +ᵥ G.o) G.o :=
        ⟨Sub.le_cut .., (Sub.cut_le_sup ..).trans (sup_le (twist_le_self hδ hc.2 _) bottom)⟩
      refine ⟨_, ⟨le_sup_of_le_left hN.1, sup_le hN.2 hY.2⟩,
        Nat.forall_lt_succ_right.2 ⟨fun i hi => le_sup_of_le_left (above i hi), le_sup_right⟩, ?_⟩
      rw [Tensor.lat_sup, (G.tensor.distributes_red hN hY X).inf_sup, Finset.sum_range_succ]
      exact (relVal_sup_le_add ..).trans (add_le_add bound (relVal_cut_le_shortfall hδ hΘ hc ..))
  obtain ⟨N, hN, above, bound⟩ := sums _ le_rfl
  have inside : filtLat δ y ≤ (3 * ω) • δ +ᵥ N := by
    refine (filtLat_le_iff hδ hy.isBounded).2 fun a => ?_
    obtain ha | ha := lt_or_ge 0 a
    · simp [hy.bot a ha]
    rw [show a • δ +ᵥ G.o = (3 * ω) • δ +ᵥ ((a - 3 * ω) • δ +ᵥ G.o) by rw [vadd_vadd, ← add_smul, add_sub_cancel],
      ← Sub.vadd_cut]
    refine Lat.vadd_le_vadd le_rfl ?_
    obtain lt | ge := lt_or_ge (a - 3 * ω) (-R)
    · exact (Sub.cut_of_le _ ((twist_le hδ lt.le _).trans (by simpa using hN.1))).le
    have h₁ := (le_div_iff₀ hω).1 (Nat.floor_le (div_nonneg (by linarith : 0 ≤ 3 * ω - a) hω.le))
    have h₂ := (div_lt_iff₀ hω).1 (Nat.lt_floor_add_one ((3 * ω - a) / ω))
    refine (meetLE_iff hN.1).2 (le_trans ?_ (above ⌊(3 * ω - a) / ω⌋₊ (Nat.lt_succ_of_le (by gcongr; linarith))))
    exact Sub.cut_mono (y.antitone_step (by linarith)) (twist_le hδ (by linarith) _) le_rfl
  have close : relVal (filtLat δ y) N ≤ 3 * ω * size δ := (relVal_mono inside le_rfl).trans <| by
    rw [relVal_of_ge (Lat.le_vadd (smul_nonneg (by positivity) hδ) _)]; simp
  refine (relVal_triangle _ (((G.tensor.left X').red (R • δ) ⊔ G.tensor.lat G.o N) ⊓ k) _).trans (add_le_add ?_ ?_)
  · rw [relVal_inf_eq_of_le inf_le_left, G.tensor.relVal_red_inf_lat (hy.filtLat_mem hδ) hN le]
    exact mul_le_mul_of_nonneg_left close (sub_nonneg.2 (val_mono le))
  · rwa [sup_inf_assoc_of_le _ (Sub.red_mono (OrderHomClass.mono G.tensor.left le) _), sup_comm, inf_comm,
      relVal_sup_eq_of_le le_sup_right]

end FontaineMazurTheory.Local.Principle
