import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Length

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {β : Type*} {A B : K.Sub ι} {Y Z : K.Mod ι} {s t : ℝ}

attribute [simp] fib_move fib_inf_ball fib_ball lead_lat

@[simp] theorem fib_lat (A : K.Sub ι) : fib (lat A) = red A := by simp [lat]
@[simp] theorem fib_ball_of_nonpos (h : t ≤ 0) : fib (ball t : K.Mod ι) = ⊤ := by simpa using fib_inf_ball_of_nonpos (⊤ : K.Mod ι) h
theorem fib_eq_bot (l : Y ≤ ball t) (h : 0 < t) : fib Y = ⊥ := by simpa [h] using fib.mono l
theorem fib_le_red (h : Y ≤ sub A) : fib Y ≤ red A := by simpa using fib.mono h
theorem fib_le_red_span (Y : K.Mod ι) : fib Y ≤ red (span Y) := fib_le_red (le_sub_span Y)
theorem red_le_fib (h : lat A ≤ Y) : red A ≤ fib Y := by simpa using fib.mono h
theorem rk_fib_le (Y : K.Mod ι) : rk (fib Y) ≤ rk (span Y) := by simpa using rk_mono (fib_le_red_span Y)
theorem eq_of_le_of_red_le' (h : A ≤ B) (l : red B ≤ red A) : A = B := eq_of_le_of_rk_le h (by simpa using rk_mono l)
@[simp] theorem red_eq_bot : red A = ⊥ ↔ A = ⊥ := by rw [← rk_eq_zero, red.rk_eq, rk_eq_zero]
@[simp] theorem red_eq_top : red A = ⊤ ↔ A = ⊤ := ⟨fun h => eq_of_le_of_red_le' le_top (by simp [h]), by simp +contextual⟩

theorem fib_sup (h : Y ≤ ball 0) (Z : K.Mod ι) : fib (Y ⊔ Z) = fib Y ⊔ fib Z := by
  rw [← fib_inf_ball, sup_inf_assoc_of_le Z h, Lin.Sub.sup_eq_map, fib_map, Lax.map_prod, ← Lin.Sub.sup_eq_map, fib_inf_ball]
  rw [← ball_prod]; exact fun x m => ⟨h m.1, m.2.2⟩

theorem fib_sup' (Y : K.Mod ι) (h : Z ≤ ball 0) : fib (Y ⊔ Z) = fib Y ⊔ fib Z := by rw [sup_comm, fib_sup h, sup_comm]

theorem fib_finsetSup {F : Finset β} {Y : β → K.Mod ι} (h : ∀ a ∈ F, Y a ≤ ball 0) : fib (F.sup Y) = F.sup fun a => fib (Y a) := by
  induction F using Finset.cons_induction <;> simp_all [fib_sup]

theorem fib_sup_of_le (Y : K.Mod ι) (l : Z ≤ ball t) (h : 0 < t) : fib (Y ⊔ Z) = fib Y := by
  simp [fib_sup' Y (l.trans (ball_le_ball h.le)), fib_eq_bot l h]

@[simp] theorem fib_sup_ball (Y : K.Mod ι) (h : 0 < t) : fib (Y ⊔ ball t) = fib Y := fib_sup_of_le Y le_rfl h
theorem fib_le_of_le_sup_ball (l : Y ≤ Z ⊔ ball t) (h : 0 < t) : fib Y ≤ fib Z := by simpa [h] using fib.mono l

theorem lat_le_of_fib (h : Y ≤ sub A) (l : red A ≤ fib Y) : lat A ≤ Y := by
  obtain ⟨B, m, e⟩ := exists_lat_le Y
  rwa [← eq_of_le_of_red_le' (lat_le_sub_iff.1 (m.trans h)) (e ▸ l)]

theorem eq_lat_of_fib (h : Y ≤ lat A) (l : red A ≤ fib Y) : Y = lat A := h.antisymm (lat_le_of_fib (h.trans (by simp)) l)

theorem eq_lat_of_rk (h : Y ≤ lat A) (l : rk A ≤ rk (fib Y)) : Y = lat A :=
  eq_lat_of_fib h (eq_of_le_of_rk_le (fib_le_red (h.trans (lat_le_sub A))) (by simpa)).ge

theorem fib_eq_top : fib Y = ⊤ ↔ ball 0 ≤ Y :=
  ⟨fun h => by simpa [h] using lat_le_of_fib (Y := Y) (A := ⊤), fun h => by simpa using fib.mono h⟩

theorem lat_sup (h : red (A ⊔ B) = red A ⊔ red B) : lat (A ⊔ B) = lat A ⊔ lat B := (eq_lat_of_fib (lat_sup_le A B) (by simp [fib_sup, h])).symm

theorem lat_map {f : Mat ι κ} (h : red (A.map f) = (red A).map f) : lat (A.map f) = (lat A).map f :=
  (eq_lat_of_fib (lat_map_le f A) (by simp [fib_map, h])).symm

theorem red_sup_of_disjoint' (h : Disjoint (red A) (red B)) : red (A ⊔ B) = red A ⊔ red B :=
  red.map_inf_iff.1 (red.map_inf_of_rk (by simp [h.eq_bot]))

theorem red_inf_of_codisjoint' (h : Codisjoint (red A) (red B)) : red (A ⊓ B) = red A ⊓ red B :=
  red.map_inf_iff.2 (red.map_sup_of_rk (by simpa [h.eq_top] using rk_le_card _))

theorem fib_inf (h : red (span Y ⊔ span Z) ≤ fib Y ⊔ fib Z) : fib (Y ⊓ Z) = fib Y ⊓ fib Z := by
  obtain ⟨A, a, e⟩ := exists_lat_le Y
  obtain ⟨B, b, e'⟩ := exists_lat_le Z
  refine (fib.inf_le Y Z).antisymm ?_
  rw [← e, ← e'] at h ⊢
  rw [← red.map_inf_iff.2 ((red.sup_le A B).antisymm' ((red.mono (by simpa using span.mono (sup_le_sup a b))).trans h))]
  exact red_le_fib (by rw [lat_inf]; gcongr)

theorem fib_inf_of_codisjoint (h : Codisjoint (fib Y) (fib Z)) : fib (Y ⊓ Z) = fib Y ⊓ fib Z := fib_inf (by simp [h.eq_top])

theorem le_sup_twist_of_le (l : Y ≤ Z ⊔ twist t Y) (h : 0 < t) (s : ℝ) : Y ≤ Z ⊔ twist s Y := by
  obtain ⟨n, hn⟩ := Archimedean.arch s h
  refine le_trans ?_ (sup_le_sup_left (antitone_twist Y hn) Z); clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans (sup_le le_sup_left (((twist _).mono l).trans ?_))
    simp only [Hom.map_sup, twist_twist, succ_nsmul]; exact sup_le_sup_right (twist_le _ (by positivity)) _

theorem nakayama_of_within (l : Y ≤ Z ⊔ twist t Y) (h : 0 < t) (w : Y ≲ Z := by within) : Y ≤ Z :=
  let ⟨s, w⟩ := w; (le_sup_twist_of_le l h s).trans (sup_le le_rfl w)

theorem nakayama' (l : Y ≤ Z ⊔ twist t Y) (h : 0 < t) (c : ∀ C, sub C ≤ Y → sub C ≤ Z) : Y ≤ Z := by
  obtain ⟨R, rfl⟩ := exists_image Y
  have k : lat (R.map .fst) ≤ (sub R).relPreimage Z := by
    refine lat_le_of_fib (by rw [Hom.map_map, ← relPreimage_top]; gcongr; exact le_top) (fib_lat (R.map .fst) ▸ fib_le_of_le_sup_ball (fun x m => ?_) h)
    obtain ⟨y, r⟩ := mem_map_fst.1 (Hom.map_map sub .fst R ▸ (mem_inf.1 m).1)
    obtain ⟨z, hz, b, hb, rfl⟩ := Lin.Sub.mem_sup.1 (l (mem_relImage.2 ⟨x, m.2, r⟩))
    obtain ⟨a, ha, r'⟩ : ∃ a ∈ (ball t : K.Mod ι), (sub R).Rel a b := by simpa using hb
    exact Lin.Sub.mem_sup.2 ⟨x - a, mem_relPreimage.2 ⟨z, hz, by simpa using r.sub r'⟩, a, ha, by simp⟩
  intro y m
  obtain ⟨x, hx, r⟩ := mem_relImage.1 m
  obtain ⟨z, hz, r'⟩ := mem_relPreimage.1 (k (Lin.Sub.mem_inf.2 ⟨by rw [Hom.map_map]; exact mem_map_fst.2 ⟨y, r⟩, hx⟩))
  simpa using add_mem (c (R.relImage ⊥) (by rw [Hom.map_relImage]; gcongr; simp) (show y - z ∈ _ by simpa using r.sub r')) hz

theorem nakayama (l : Y ≤ Z ⊔ twist t Y) (h : 0 < t) (w : Y ≲ ball 0 := by within) : Y ≤ Z :=
  nakayama' l h fun C c => by simp [show C = ⊥ by simpa using c.trans_within w]

@[simp] theorem lead_zero (Y : K.Mod ι) : lead 0 Y = fib Y := by simp [lead]
@[gcongr] theorem lead_mono (h : s ≤ t) (l : Y ≤ Z) : lead s Y ≤ lead t Z := fib.mono (twist_le_twist (neg_le_neg h) l)
theorem monotone_lead (Y : K.Mod ι) : Monotone fun t => lead t Y := fun _ _ h => lead_mono h le_rfl
theorem monotone_rk_lead (Y : K.Mod ι) : Monotone fun t => rk (lead t Y) := fun _ _ h => rk_mono (monotone_lead Y h)
@[simp] theorem lead_twist (s t : ℝ) (Y : K.Mod ι) : lead t (twist s Y) = lead (t - s) Y := by simp [lead, neg_add_eq_sub]
theorem fib_twist (t : ℝ) (Y : K.Mod ι) : fib (twist t Y) = lead (-t) Y := by simp [lead]
@[simp] theorem lead_sub (t : ℝ) (A : K.Sub ι) : lead t (sub A) = red A := by simp [lead]
@[simp] theorem lead_top (t : ℝ) : lead t (⊤ : K.Mod ι) = ⊤ := by simp [lead]
@[simp] theorem lead_bot (t : ℝ) : lead t (⊥ : K.Mod ι) = ⊥ := by simp [lead]
@[simp] theorem lead_move (t g) (Y : K.Mod ι) : lead t (move g Y) = perm g (lead t Y) := by rw [lead, ← move_twist, fib_move, lead]
theorem lead_eq_top : lead t Y = ⊤ ↔ ball t ≤ Y := by simp [lead, fib_eq_top, le_twist_iff]
theorem lead_eq_bot (l : Y ≤ ball s) (h : t < s) : lead t Y = ⊥ := fib_eq_bot (t := -t + s) (by simpa using (twist (-t)).mono l) (by linarith)
@[simp] theorem lead_ball_of_le (h : s ≤ t) : lead t (ball s : K.Mod ι) = ⊤ := lead_eq_top.2 (ball_le_ball h)
@[simp] theorem lead_ball_of_lt (h : t < s) : lead t (ball s : K.Mod ι) = ⊥ := lead_eq_bot le_rfl h
theorem lead_le_red_span (t : ℝ) (Y : K.Mod ι) : lead t Y ≤ red (span Y) := fib_le_red (by simpa using le_sub_span Y)
theorem rk_lead_le (t : ℝ) (Y : K.Mod ι) : rk (lead t Y) ≤ rk (span Y) := by simpa using rk_mono (lead_le_red_span t Y)
@[simp] theorem lead_inf_ball (Y : K.Mod ι) (h : s ≤ t) : lead t (Y ⊓ ball s) = lead t Y := by simp [lead, fib_inf_ball_of_nonpos, h]
@[simp] theorem lead_sup_ball (Y : K.Mod ι) (h : t < s) : lead t (Y ⊔ ball s) = lead t Y := by simp [lead, h]
theorem lead_le_of_le_sup_ball (l : Y ≤ Z ⊔ ball s) (h : t < s) : lead t Y ≤ lead t Z := by simpa [h] using lead_mono (le_refl t) l
theorem lead_sup_le (t : ℝ) (Y Z : K.Mod ι) : lead t Y ⊔ lead t Z ≤ lead t (Y ⊔ Z) := by simpa only [lead, Hom.map_sup] using fib.sup_le ..
theorem lead_inf_le (t : ℝ) (Y Z : K.Mod ι) : lead t (Y ⊓ Z) ≤ lead t Y ⊓ lead t Z := by simpa only [lead, Hom.map_inf] using fib.inf_le ..
theorem lead_map_le (t : ℝ) (f : Mat ι κ) (Y : K.Mod ι) : (lead t Y).map f ≤ lead t (Y.map f) := by simpa [lead] using fib.map_le ..
theorem lead_comap_le (t : ℝ) (f : Mat κ ι) (Y : K.Mod ι) : lead t (Y.comap f) ≤ (lead t Y).comap f := by simpa [lead] using fib.comap_le ..
theorem lead_sup (h : Y ≤ ball t) (Z : K.Mod ι) : lead t (Y ⊔ Z) = lead t Y ⊔ lead t Z := by simp [lead, fib_sup, twist_le_iff, h]
theorem lead_map (f : Mat ι κ) (h : Y ≤ ball t) : lead t (Y.map f) = (lead t Y).map f := by simp [lead, fib_map, twist_le_iff, h]
@[simp] theorem lead_prod (t : ℝ) (Y : K.Mod ι) (Z : K.Mod κ) : lead t (Y.prod Z) = (lead t Y).prod (lead t Z) := by simp [lead]
@[simp] theorem lead_pi (t : ℝ) (Y : α → K.Mod ι) : lead t (.pi Y) = .pi fun a => lead t (Y a) := by simp [lead]
@[simp] theorem lead_left (t : ℝ) (Y : K.Mod ι) : lead t (Y.left κ) = (lead t Y).left κ := by simp [lead]
@[simp] theorem lead_right (t : ℝ) (Y : K.Mod ι) : lead t (Y.right κ) = (lead t Y).right κ := by simp [lead]
@[simp] theorem lead_pow (t : ℝ) (Q : K.Mod Unit) : lead t (Q.pow κ) = (lead t Q).pow κ := by simp [lead]
@[simp] theorem lead_reindex (t : ℝ) (e : ι ≃ κ) (Y : K.Mod ι) : lead t (Y.reindex e) = (lead t Y).reindex e := by simp [lead]

theorem exists_lat_le_lead (t : ℝ) (Y : K.Mod ι) : ∃ A, twist t (lat A) ≤ Y ∧ red A = lead t Y := by
  simpa only [twist_le_iff, lead] using exists_lat_le (twist (-t) Y)

theorem tendsto_rk_lead (Y : K.Mod ι) (s : ℝ) : Tendsto (fun t => rk (lead t Y)) (𝓝[>] s) (𝓝 (rk (lead s Y))) := by
  have h : Tendsto (· - s) (𝓝[>] s) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right s).tendsto' s 0 (sub_self s)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ => by simp⟩
  simpa [Function.comp_def, fib_twist] using (tendsto_lead_zero (twist (-s) Y)).comp h

theorem tendsto_lead (Y : K.Mod ι) (s : ℝ) : Tendsto (fun t => lead t Y) (𝓝[>] s) (𝓝 (lead s Y)) :=
  tendsto_iff_dist_tendsto_zero.2 <| (tendsto_sub_nhds_zero_iff.2 (tendsto_rk_lead Y s)).congr' <|
    eventually_mem_nhdsWithin.mono fun t h => by simp only [dist_comm (lead t Y), dist_of_le (monotone_lead Y (le_of_lt h))]

theorem tendsto_lead_red (Y : K.Mod ι) : Tendsto (fun t => lead t Y) atTop (𝓝 (red (span Y))) :=
  tendsto_iff_dist_tendsto_zero.2 <| by simpa [dist_of_le (lead_le_red_span _ Y)] using (tendsto_lead_atTop Y).const_sub (rk (span Y))

theorem intervalIntegrable_rk_lead (Y : K.Mod ι) (s t : ℝ) : IntervalIntegrable (fun u => rk (lead u Y)) MeasureTheory.volume s t :=
  (monotone_rk_lead Y).intervalIntegrable

theorem len_inf_ball_eq_integral (Y : K.Mod ι) (h : s ≤ t) : len (Y ⊓ ball s) (ball t) = ∫ u in s..t, rk (lead u Y) := by
  rw [← len_twist (-s) _ _, twist_ball, len_ball (by simp) (by linarith)]
  simp only [lead_twist, sub_neg_eq_add]
  rw [intervalIntegral.integral_comp_add_right (fun u => rk (lead u (Y ⊓ ball s))), zero_add, neg_add_cancel_comm]
  exact intervalIntegral.integral_congr fun u m => by simp [(Set.uIcc_of_le h ▸ m).1]

theorem len_ball_add (Y : K.Mod ι) (h : s ≤ t) (w : Y ≲ ball 0 := by within) : len Y (ball t) = len Y (ball s) + ∫ u in s..t, rk (lead u Y) := by
  rw [len_eq_of_le_right Y (ball_le_ball h), len_inf_ball_eq_integral Y h]

theorem len_ball_eq_integral (l : Y ≤ ball s) (h : s ≤ t) : len Y (ball t) = ∫ u in s..t, rk (lead u Y) := by simp [len_ball_add Y h, len_of_le l]

theorem len_sup_ball_eq_integral (l : Z ≤ Y) (b : Y ≤ ball s) (h : s ≤ t) : len Y (Z ⊔ ball t) = ∫ u in s..t, (rk (lead u Y) - rk (lead u Z)) := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_rk_lead ..) (intervalIntegrable_rk_lead ..), ← len_ball_eq_integral b h,
    ← len_ball_eq_integral (l.trans b) h, len_eq_of_le_left l (ball t)]; ring

theorem mul_rk_lead_le (Y : K.Mod ι) (h : s ≤ t) : (t - s) * rk (lead s Y) ≤ len (Y ⊓ ball s) (ball t) := by
  simpa [len_inf_ball_eq_integral Y h] using
    intervalIntegral.integral_mono_on h intervalIntegrable_const (intervalIntegrable_rk_lead Y s t) fun _ m => monotone_rk_lead Y m.1

theorem le_mul_rk_lead (Y : K.Mod ι) (h : s ≤ t) : len (Y ⊓ ball s) (ball t) ≤ (t - s) * rk (lead t Y) := by
  simpa [len_inf_ball_eq_integral Y h] using
    intervalIntegral.integral_mono_on h (intervalIntegrable_rk_lead Y s t) intervalIntegrable_const fun _ m => monotone_rk_lead Y m.2

theorem mul_rk_fib_le (Y : K.Mod ι) (h : 0 ≤ t) (w : Y ≲ ball 0 := by within) : t * rk (fib Y) ≤ len Y (ball t) := by
  simpa using (mul_rk_lead_le Y h).trans (len_mono_left inf_le_left _)

theorem len_ball_le_lead (l : Y ≤ ball 0) (h : 0 ≤ t) : len Y (ball t) ≤ t * rk (lead t Y) := by simpa [l] using le_mul_rk_lead Y h

theorem slope_len_ball (Y : K.Mod ι) (h : s < t) (w : Y ≲ ball 0 := by within) :
    (len Y (ball t) - len Y (ball s)) / (t - s) ∈ Set.Icc (rk (lead s Y)) (rk (lead t Y)) := by
  rw [len_eq_of_le_right Y (ball_le_ball h.le), add_sub_cancel_left]
  exact ⟨(le_div_iff₀' (sub_pos.2 h)).2 (mul_rk_lead_le Y h.le), (div_le_iff₀' (sub_pos.2 h)).2 (le_mul_rk_lead Y h.le)⟩

theorem convexOn_len_ball (Y : K.Mod ι) (w : Y ≲ ball 0 := by within) : ConvexOn ℝ .univ fun t => len Y (ball t) :=
  convexOn_of_slope_mono_adjacent convex_univ fun _ _ h h' => (slope_len_ball Y h).2.trans (slope_len_ball Y h').1

theorem hasDerivWithinAt_len_ball (Y : K.Mod ι) (s : ℝ) (w : Y ≲ ball 0 := by within) :
    HasDerivWithinAt (fun t => len Y (ball t)) (rk (lead s Y)) (Set.Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), slope_fun_def_field]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_rk_lead Y s)
    (eventually_mem_nhdsWithin.mono fun _ h => (slope_len_ball Y h).1) (eventually_mem_nhdsWithin.mono fun _ h => (slope_len_ball Y h).2)

theorem tendsto_len_div (l : Y ≤ ball 0) : Tendsto (fun t => len Y (ball t) / t) (𝓝[>] 0) (𝓝 (rk (fib Y))) := by
  simpa [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field, len_of_le l] using hasDerivWithinAt_len_ball Y 0

theorem tendsto_len_sup_div (l : Y ≤ ball 0) (Z : K.Mod ι) : Tendsto (fun t => len Y (Z ⊔ ball t) / t) (𝓝[>] 0) (𝓝 (exc (fib Y) (fib Z))) := by
  have := (tendsto_len_div (sup_le l (inf_le_right (a := Z)))).sub (tendsto_len_div (inf_le_right (a := Z)))
  rw [fib_sup l, fib_inf_ball] at this
  refine this.congr' (eventually_mem_nhdsWithin.mono fun t h => ?_)
  dsimp only
  rw [len_sup_eq Y _ _, sup_comm _ (ball t), ← sup_inf_assoc_of_le Z (ball_le_ball (le_of_lt h)), len_inf_of_le l, sup_comm]; ring

theorem len_div_mono (l : Y ≤ ball 0) (h : 0 < s) (h' : s ≤ t) : len Y (ball s) / s ≤ len Y (ball t) / t := by
  simpa [len_of_le l] using (convexOn_len_ball Y).secant_mono (a := 0) trivial trivial trivial h.ne' (h.trans_le h').ne' h'

theorem tendsto_len_div_atTop (Y : K.Mod ι) (w : Y ≲ ball 0 := by within) : Tendsto (fun t => len Y (ball t) / t) atTop (𝓝 (rk (span Y))) := by
  have lim (c r : ℝ) : Tendsto (fun t : ℝ => c / t + r) atTop (𝓝 r) := by simpa using (tendsto_id.const_div_atTop c).add_const r
  refine tendsto_order.2 ⟨fun a h => ?_, fun a h => ?_⟩
  · obtain ⟨s, h⟩ := ((tendsto_lead_atTop Y).eventually_const_lt h).exists
    filter_upwards [(lim (-s * rk (lead s Y)) _).eventually_const_lt h, eventually_ge_atTop s, eventually_gt_atTop 0] with t h l p
    refine h.trans_le ?_
    rw [div_add' _ _ _ p.ne']; gcongr
    linarith [mul_rk_lead_le Y l, len_mono_left (inf_le_left (a := Y) (b := ball s)) (ball t)]
  · filter_upwards [(lim (len Y (ball 0)) _).eventually_lt_const h, eventually_gt_atTop 0] with t h p
    have := (slope_len_ball Y p).2.trans (rk_lead_le t Y)
    rw [sub_zero, sub_div] at this; linarith

end RankTwoForms.ValuedField
