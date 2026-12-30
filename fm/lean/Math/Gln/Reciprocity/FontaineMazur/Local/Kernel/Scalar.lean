import Gln.Reciprocity.FontaineMazur.Local.Kernel.PairLattices
import Gln.Reciprocity.FontaineMazur.Extension.Position

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Bundle

theorem le_integral_three {f : ℝ → ℝ} (i : IntervalIntegrable f volume 0 1) {a b c₁ c₂ c₃ : ℝ} (ha : 0 ≤ a) (ab : a ≤ b)
    (hb : b ≤ 1) (h₁ : ∀ θ ∈ Ioo 0 a, c₁ ≤ f θ) (h₂ : ∀ θ ∈ Ioo a b, c₂ ≤ f θ) (h₃ : ∀ θ ∈ Ioo b 1, c₃ ≤ f θ) :
    a * c₁ + (b - a) * c₂ + (1 - b) * c₃ ≤ ∫ θ in (0 : ℝ)..1, f θ := by
  have I {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) (hy : y ≤ 1) : IntervalIntegrable f volume x y :=
    i.mono_set (by rw [uIcc_of_le le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  have B {x y c : ℝ} (hx : 0 ≤ x) (le : x ≤ y) (hy : y ≤ 1) (h : ∀ θ ∈ Ioo x y, c ≤ f θ) : (y - x) * c ≤ ∫ θ in x..y, f θ := by
    simpa using intervalIntegral.integral_mono_on_of_le_Ioo le intervalIntegrable_const (I hx le hy) h
  rw [← intervalIntegral.integral_add_adjacent_intervals (I le_rfl (ha.trans ab) hb) (I (ha.trans ab) hb le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (I le_rfl ha (ab.trans hb)) (I ha ab hb)]
  linarith [B le_rfl ha (ab.trans hb) h₁, B ha ab hb h₂, B (ha.trans ab) hb le_rfl h₃]

variable {Λ : DepthSpace} {δ q q' : Λ} {G : Ground Λ} {A B C A' B' : G.Sub} {c m ε ε' : ℝ}

theorem val_le_one (A : G.Sub) : val A ≤ 1 := (val_mono le_top).trans G.dim_eq.le

theorem exists_position_between [G.SplitPlaces] (h : 0 ≤ δ) {Y : G.Lat} (ge : B.red δ ≤ Y) (le : Y ≤ C.red δ) :
    ∃ q : ℝ → Λ, Antitone q ∧ (∀ θ, -δ ≤ q θ ∧ q θ ≤ 0) ∧ (∀ θ ∈ Ioo 0 (val B), q θ = 0) ∧ (∀ θ ∈ Ioo (val C) 1, q θ = -δ) ∧
      val Y = (∫ θ in (0 : ℝ)..1, size (q θ)) ∧
      ∀ Z, val (G.tensor.lat Y G.o ⊓ G.tensor.lat G.o Z) = ∫ θ in (0 : ℝ)..1, val ((q θ +ᵥ G.o) ⊓ Z) := by
  have top := le.trans (Sub.red_le_o h C)
  obtain ⟨q, anti, mem, law⟩ := G.exists_position (β := 0) ((Sub.le_red δ B).trans ge) (by simpa using top)
  have twist (η : Λ) : val (Y ⊓ (η +ᵥ G.o)) = ∫ θ in (0 : ℝ)..1, size (q θ ⊓ η) := by
    have := law (η +ᵥ G.o)
    rw [G.tensor.lat_vadd, ← G.tensor.vadd_lat, ← G.tensor.inf_lat, G.tensor.val_lat] at this
    simpa [← Lat.inf_vadd] using this
  have mean : val Y = ∫ θ in (0 : ℝ)..1, size (q θ) := by simpa [top, (mem _).2] using twist 0
  have i₀ : IntervalIntegrable (fun θ => size (q θ)) volume 0 1 := Antitone.intervalIntegrable fun _ _ l => size_mono (anti l)
  have i η : IntervalIntegrable (fun θ => size (q θ ⊓ η)) volume 0 1 :=
    Antitone.intervalIntegrable fun _ _ l => size_mono (inf_le_inf_right _ (anti l))
  have red θ (X : G.Sub) : val (X.red δ ⊔ (q θ +ᵥ G.o)) = size (q θ) * (1 - val X) := by
    have := Sub.red_sup_vadd (neg_le.1 (mem θ).1) X
    rw [neg_neg] at this
    rw [this, Sub.val_red (neg_nonneg.2 (mem θ).2), size_neg, G.dim_eq]; ring
  refine ⟨q, anti, mem, fun θ hθ => ?_, fun θ hθ => ?_, mean, law⟩
  · have b := le_integral_three ((i (q θ)).sub i₀) hθ.1.le le_rfl (hθ.2.le.trans (val_le_one B)) (c₁ := size (q θ)) (c₂ := 0) (c₃ := 0)
      (fun t ht => by simpa [anti ht.2.le] using size_mono (mem t).2) (by simp) fun t ht => by simp [anti ht.1.le]
    rw [intervalIntegral.integral_sub (i _) i₀, ← twist, ← mean] at b
    have r := relVal_mono ge (le_refl (q θ +ᵥ G.o))
    rw [relVal_eq_val_sup_sub, red, relVal] at r
    simp only [Lat.val_vadd, val_o, G.dim_eq] at r
    exact Depth.eq_of_le_of_size_le (mem θ).2 (by rw [size_zero]; nlinarith [hθ.2])
  · have b := le_integral_three (i (q θ)) ((CompleteMetricLattice.val_nonneg C).trans hθ.1.le) le_rfl hθ.2.le (c₂ := 0)
      (fun t ht => size_mono (le_inf (anti ht.2.le) le_rfl)) (by simp) fun t _ => size_mono (le_inf (mem t).1 (mem θ).1)
    rw [← twist] at b
    have r := relVal_mono (le_refl (q θ +ᵥ G.o)) le
    rw [relVal_eq_val_sup_sub, sup_comm, red, relVal, inf_comm, Sub.val_red h] at r
    simp only [Lat.val_vadd, val_o, G.dim_eq, size_neg] at r b
    exact (Depth.eq_of_le_of_size_le (mem θ).1 (by rw [size_neg]; nlinarith [hθ.1])).symm

def Near (A B : G.Sub) (q : Λ) (ε : ℝ) : Prop :=
  ∀ δ : Λ, 0 ≤ δ → |contact δ A B - relVal A B * size (δ ⊓ q)| ≤ ε * relVal A B

theorem Near.mono (h : Near A B q ε) (le : ε ≤ ε') : Near A B q ε' :=
  fun δ hδ => (h δ hδ).trans (mul_le_mul_of_nonneg_right le (relVal_nonneg ..))

theorem Near.lengthMod_le (h : Near A B q ε) (h0 : 0 ≤ q) : lengthMod q A B ≤ ε * relVal A B := by
  have := (abs_le.1 (h q h0)).1
  rw [inf_idem] at this
  rw [lengthMod_eq]; linarith

theorem Near.size_le (h : Near A B q ε) (pos : 0 < relVal A B) (h0 : 0 ≤ δ) (le : lengthMod δ A B ≤ ε' * relVal A B) :
    size δ ≤ size (δ ⊓ q) + (ε + ε') := by
  rw [lengthMod_eq] at le
  nlinarith [(abs_le.1 (h δ h0)).2]

theorem Near.dist_le (h : Near A B q ε) (h' : Near A B q' ε') (pos : 0 < relVal A B) (h0 : 0 ≤ q) (h0' : 0 ≤ q') :
    dist q q' ≤ 2 * (ε + ε') := by
  have a := h.size_le pos h0' (h'.lengthMod_le h0')
  have b := h'.size_le pos h0 (h.lengthMod_le h0)
  rw [inf_comm] at b
  rw [dist_eq_norm, norm_eq_size_abs, ← sup_sub_inf_eq_abs_sub, size_sub]
  linarith [size_sup_add_size_inf q' q]

theorem Near.move (h : Near A B q ε) (le : dist q q' ≤ ε') : Near A B q' (ε + ε') := fun δ hδ => by
  have := ((abs_size_le _).trans (norm_inf_sub_inf_le_norm q q' δ)).trans ((dist_eq_norm ..).ge.trans le)
  rw [size_sub, inf_comm q, inf_comm q'] at this
  have b := h δ hδ
  rw [abs_le] at *
  constructor <;> nlinarith [relVal_nonneg A B]

structure Close (A B A' B' : G.Sub) (ε : ℝ) : Prop where
  fin₁ : A.FinDeg
  fin₂ : B.FinDeg
  fin₃ : A'.FinDeg
  fin₄ : B'.FinDeg
  le : excess A B A' B' ≤ ε * relVal A B * relVal A' B'
  ge : excess A' B' A B ≤ ε * relVal A' B' * relVal A B

variable [G.SplitPlaces]

section

variable (hA : A.FinDeg) (hB : B.FinDeg) (hA' : A'.FinDeg) (hB' : B'.FinDeg) (h : 0 ≤ δ)
include hA hB hA' hB' h

theorem le_excess (hm : ∀ q, 0 ≤ q → q ≤ δ → m ≤ lengthMod q A' B' - c * size q) :
    relVal A B * m + c * contact δ A B ≤ excess A B A' B' := by
  obtain ⟨q, anti, mem, zero, full, mean, law⟩ := exists_position_between h le_sup_right (Sub.red_sup_red_le δ A B)
  have i₀ : IntervalIntegrable (fun θ => size (q θ)) volume 0 1 := Antitone.intervalIntegrable fun _ _ l => size_mono (anti l)
  have i := Position.integrable (G := G) anti
  have e θ : val ((q θ +ᵥ G.o) ⊓ B'.red δ) - val ((q θ +ᵥ G.o) ⊓ (A'.red δ ⊔ B'.red δ)) =
      lengthMod (-q θ) A' B' - lengthMod δ A' B' := by
    have le := neg_le.1 (mem θ).1
    rw [lengthMod_eq_of_depth_le le, ← Sub.red_sup_vadd le B', neg_neg, lengthMod, relVal_eq_val_sup_sub, inf_comm, inf_comm (q θ +ᵥ G.o)]
    linarith [val_sup_add_val_inf (B'.red δ) (q θ +ᵥ G.o), val_sup_add_val_inf (A'.red δ ⊔ B'.red δ) (q θ +ᵥ G.o)]
  have b := le_integral_three (((i (B'.red δ)).sub (i (A'.red δ ⊔ B'.red δ))).add (i₀.const_mul c))
    (CompleteMetricLattice.val_nonneg B) (val_mono le_sup_right) (val_le_one (A ⊔ B))
    (c₁ := -lengthMod δ A' B') (c₂ := m - lengthMod δ A' B') (c₃ := -(c * size δ))
    (fun θ hθ => by simp only [e]; simp [zero θ hθ])
    (fun θ _ => by
      have := hm _ (neg_nonneg.2 (mem θ).2) (neg_le.1 (mem θ).1)
      simp only [e, size_neg] at this ⊢; linarith)
    fun θ hθ => by simp only [e]; simp [full θ hθ]
  rw [intervalIntegral.integral_add ((i _).sub (i _)) (i₀.const_mul c), intervalIntegral.integral_sub (i _) (i _),
    intervalIntegral.integral_const_mul, ← law, ← law, ← mean] at b
  have r := relVal_le_excess hA hB hA' hB' h
  rw [relVal_eq_val_sup_sub, sup_left_comm, ← G.tensor.lat_sup] at r
  have v Z := val_sup_add_val_inf (G.tensor.lat (A.red δ ⊔ B.red δ) G.o) (G.tensor.lat G.o Z)
  simp only [G.tensor.val_lat, val_o, G.dim_eq] at v
  have l : lengthMod δ A' B' = _ := relVal_eq_val_sup_sub ..
  rw [contact_eq_sup h, Sub.val_red h, G.dim_eq, relVal_eq_val_sup_sub]
  linarith [v (B'.red δ), v (A'.red δ ⊔ B'.red δ)]

theorem contact_le_excess : relVal A' B' * contact δ A B ≤ relVal A B * contact δ A' B' + excess A B A' B' := by
  have := le_excess hA hB hA' hB' h (m := -contact δ A' B') (c := relVal A' B') fun q h0 le => by
    rw [lengthMod_eq]; linarith [contact_mono h0 le A' B']
  linarith

theorem Near.lengthMod_le_excess (n : Near A B δ ε) : relVal A B * lengthMod δ A' B' ≤ ε * relVal A B + excess A B A' B' := by
  have one : relVal A' B' ≤ 1 := by rw [relVal]; linarith [val_le_one A', CompleteMetricLattice.val_nonneg (A' ⊓ B')]
  have := le_excess hA hB hA' hB' h (m := lengthMod δ A' B' - size δ) (c := 1) fun q h0 le => by
    nlinarith [lengthMod_le_of_depth_le h0 le A' B', size_mono le]
  linarith [n.lengthMod_le h, lengthMod_eq δ A B]

end

theorem Close.near (h : Close A B A' B' ε) (pos : 0 < relVal A' B') (n : Near A' B' q ε') : Near A B q (ε + ε') := fun δ hδ => by
  have a := contact_le_excess h.fin₁ h.fin₂ h.fin₃ h.fin₄ hδ
  have b := contact_le_excess h.fin₃ h.fin₄ h.fin₁ h.fin₂ hδ
  obtain ⟨lo, hi⟩ := abs_le.1 (n δ hδ)
  refine abs_le.2 ⟨le_of_mul_le_mul_left ?_ pos, le_of_mul_le_mul_left ?_ pos⟩
  · linarith [h.ge, mul_le_mul_of_nonneg_left lo (relVal_nonneg A B)]
  · linarith [h.le, mul_le_mul_of_nonneg_left hi (relVal_nonneg A B)]

theorem Close.exists_near (h : Close A B A' B' ε) (hε : 0 < ε) (pos : 0 < relVal A B) (pos' : 0 < relVal A' B') :
    ∃ q, 0 ≤ q ∧ Near A' B' q (5 * ε) := by
  have small := mul_pos hε pos'
  have bdd : BddAbove ((contact · A' B') '' Ici 0) := ⟨_, forall_mem_image.2 fun _ => contact_le_gap h.fin₃ h.fin₄⟩
  obtain ⟨_, ⟨δ, hδ, rfl⟩, lt⟩ := exists_lt_of_lt_csSup (nonempty_Ici.image _) (sub_lt_self (sSup ((contact · A' B') '' Ici 0)) small)
  obtain ⟨q, h0, le, hq⟩ : ∃ q, 0 ≤ q ∧ q ≤ δ ∧
      lengthMod q A' B' - relVal A' B' / 2 * size q < 2 * ε * relVal A' B' - contact δ A' B' / 2 := by
    by_contra! hm
    linarith [le_excess h.fin₁ h.fin₂ h.fin₃ h.fin₄ hδ hm, contact_le_excess h.fin₃ h.fin₄ h.fin₁ h.fin₂ hδ, h.le, h.ge, mul_pos small pos]
  refine ⟨q, h0, fun η hη => ?_⟩
  have top : contact (η ⊔ q) A' B' ≤ _ := le_csSup bdd ⟨η ⊔ q, le_sup_of_le_left hη, rfl⟩
  have m := lengthMod_modular η q A' B'
  have a := lengthMod_mono (inf_le_right : η ⊓ q ≤ q) (le_refl A') (le_refl B')
  have b := lengthMod_nonneg (η ⊓ q) A' B'
  simp only [lengthMod_eq, eq_sub_of_add_eq (size_sup_add_size_inf η q)] at m a b hq lt
  exact abs_le.2 ⟨by linarith [contact_mono h0 le A' B', contact_mono (le_inf hη h0) inf_le_left A' B'], by linarith⟩

end FontaineMazurTheory.Local.Kernel
