import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Weight
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.MinimiserFlag
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SteinbergRankThree.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass MeasureTheory intervalIntegral

section
variable {f : ℝ → ℝ} {a b c ε : ℝ}

theorem integrable_div (m : Measurable f) (h : ∀ τ, |f τ| ≤ |τ|) (a b) : IntervalIntegrable (fun τ => f τ / τ) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' (m.div measurable_id).aestronglyMeasurable <|
    .of_forall fun τ => (abs_div ..).trans_le (div_le_one_of_le₀ (h τ) (abs_nonneg τ))

theorem integrable_scale (h : ∀ a b, IntervalIntegrable f volume a b) (p : 0 < c) : IntervalIntegrable (fun τ => f (c * τ)) volume 0 1 := by
  simpa [p.ne'] using (h 0 c).comp_mul_left (c := c)

theorem integral_scale (f : ℝ → ℝ) (p : 0 < c) : ∫ τ in 0..1, f (c * τ) = (∫ τ in 0..c, f τ) / c := by
  simp [integral_comp_mul_left f p.ne', div_eq_inv_mul]

theorem integral_const_div (p : 0 < a) (l : a ≤ b) (ε : ℝ) : ∫ τ in a..b, ε / τ = ε * Real.log (b / a) := by
  simp only [div_eq_mul_inv ε, intervalIntegral.integral_const_mul, integral_inv_of_pos p (p.trans_le l)]

theorem integral_div_le (h : ∀ a b, IntervalIntegrable (fun τ => f τ / τ) volume a b) (p : 0 < a) (l : a ≤ b) (e : ∀ τ, f τ ≤ ε) :
    ∫ τ in 0..b, f τ / τ ≤ (∫ τ in 0..a, f τ / τ) + ε * Real.log (b / a) := by
  rw [← integral_add_adjacent_intervals (h 0 a) (h a b), ← integral_const_div p l, add_le_add_iff_left]
  exact integral_mono_on l (h a b) ((continuousOn_const.div continuousOn_id fun τ t => (p.trans_le t.1).ne').intervalIntegrable_of_Icc l)
    fun τ t => div_le_div_of_nonneg_right (e τ) (p.le.trans t.1)

end

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {A B C Y Z : Ω.Sub Unit} {U : Set Site} {X M : Sys Ω} {τ Λ L : ℝ}

theorem excess_top_sup_mul_of_compl (a : On U A) (c : On Uᶜ C) : exc ⊤ (A ⊔ C) = exc ⊤ A * exc ⊤ C := by
  rw [← excess_inf_sup_of_on_compl₂ (Class.top _) a (Class.top _) c, top_inf_eq]

theorem sys_top_mul (a : On U A) (c : On Uᶜ C) : sys ⊤ A * sys ⊤ C = sys ⊤ (A ⊔ C) := by
  rw [sys_mul (Class.top _) a (Class.top _) c, top_inf_eq]

theorem exists_off (x : X ∈ fullSystems F) (u : U.Countable) :
    ∃ (A : _) (V : Set Site), V.Countable ∧ Disjoint U V ∧ F A ∧ On V A ∧ 0 < exc ⊤ A ∧ sys ⊤ A = X := by
  obtain ⟨B, b, q, rfl⟩ := x
  obtain ⟨N, C, V, c, d, -, o, e⟩ := (sys ⊤ B).exists_off u
  obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 e.symm
  exact ⟨_, V, c, d, F.perm_mem g b, o, by simpa [exc] using q, by simpa using sys_perm g ⊤ B⟩

namespace Weight
variable (W : Weight k F) (a : F A)
include a

theorem mono (y : F Y) (z : F Z) (b : F B) (l : Y ≤ Z) (m : B ≤ A) : W Y A ≤ W Z B := by
  simpa [excess_eq_zero₂.2 l, excess_eq_zero₂.2 m] using W.le_add y z a b

theorem bot : W ⊥ A = 0 := by simp [W.const (Class.bot _) a]

theorem nonneg (y : F Y) : 0 ≤ W Y A := W.bot a ▸ W.mono a (Class.bot _) y a bot_le le_rfl

theorem weight_le_excess_top (y : F Y) : W Y A ≤ exc ⊤ A := (W.mono a y F.top a le_top le_rfl).trans_eq (W.const k.top a)

variable [Complete Ω]

theorem isWeight : Flags.IsWeight W.field (W · A) :=
  ⟨W.bot a, fun y z => by simpa [add_comm] using W.le_add (W.le y) (W.le z) a a, fun y z => by simpa using W.sup_add_inf (W.le y) (W.le z) a a⟩

omit a in
theorem flag_eq : W.flag τ A = Flags.flag W.field (W · A) ⊤ τ := by simp [flag, Flags.flag]

theorem mem_flag (τ) : W.field (W.flag τ A) := W.flag_eq ▸ (W.isWeight a).mem ..

theorem field_flag (τ) : F (W.flag τ A) := W.le (W.mem_flag a τ)

theorem monotone_flag : Monotone (W.flag · A) := by simpa only [flag_eq] using (W.isWeight a).monotone ⊤

theorem flag_of_one_le (t : 1 ≤ τ) : W.flag τ A = ⊤ := W.flag_eq ▸ (W.isWeight a).of_one_le (Class.top _) t

theorem on_flag (u : U.Countable) (o : On U A) (τ) : On U (W.flag τ A) :=
  W.flag_eq ▸ (W.isWeight a).on u (Class.top _) (fun g f Y y => by
    have ⟨_, l, _, e⟩ := o
    simpa [e g fun s m => f s (l m)] using W.copy g (W.le y) a) τ

theorem hull_le (y : W.field Y) (t : 0 < τ) : W.hull τ A ≤ exc ⊤ Y + W Y A / τ := by
  have := (W.isWeight a).max y le_top τ
  rw [hull, flag_eq, ← mul_le_mul_iff_left₀ t, add_mul, add_mul, div_mul_cancel₀ _ t.ne', div_mul_cancel₀ _ t.ne']
  simp only [exc, top_sup_eq]; linarith

theorem flag_le (τ) : W (W.flag τ A) A ≤ |τ| := by
  have := (W.isWeight a).max (Class.bot _) le_top τ
  rw [W.bot a, rk_bot, ← flag_eq] at this
  nlinarith [le_abs_self τ, abs_nonneg τ, rk_nonneg (W.flag τ A), show rk (W.flag τ A) ≤ 1 by simpa using rk_mono (le_top (a := W.flag τ A))]

theorem integrable_excess_flag (Y s t) : IntervalIntegrable (fun τ => exc Y (W.flag τ A)) volume s t :=
  Flags.integrable monotone_const (W.monotone_flag a) s t

theorem measurable_weight {Y : ℝ → Ω.Sub Unit} (m : Monotone Y) (y : ∀ τ, F (Y τ)) : Measurable fun τ => W (Y τ) A :=
  Monotone.measurable fun _ _ l => W.mono a (y _) (y _) a (m l) le_rfl

theorem integrable_inf (y : F Y) (s t) : IntervalIntegrable (fun τ => W (W.flag τ A ⊓ Y) A / τ) volume s t :=
  have m τ := F.inf (W.field_flag a τ) y
  integrable_div (W.measurable_weight a ((W.monotone_flag a).inf monotone_const) m) (fun τ => (abs_of_nonneg (W.nonneg a (m τ))).trans_le <|
    (W.mono a (m τ) (W.field_flag a τ) a inf_le_left le_rfl).trans (W.flag_le a τ)) s t

theorem integrable_weight (s t) : IntervalIntegrable (fun τ => W (W.flag τ A) A / τ) volume s t := by
  simpa using W.integrable_inf a F.top s t

theorem integrable_hull (s t) : IntervalIntegrable (W.hull · A) volume s t := (W.integrable_excess_flag a ⊤ s t).add (W.integrable_weight a s t)

theorem integral_excess_top_flag (l : 1 ≤ L) : ∫ τ in 0..L, exc ⊤ (W.flag τ A) = exc ⊤ A := by
  rw [← integral_add_adjacent_intervals (W.integrable_excess_flag a ⊤ 0 1) (W.integrable_excess_flag a ⊤ 1 L),
    integral_congr (a := 1) (g := 0) fun τ t => by simp [W.flag_of_one_le a (Set.uIcc_of_le l ▸ t).1]]
  simp [flag_eq, (W.isWeight a).integral_excess_flag_eq (Class.top _), W.const k.top a]

theorem integral_hull : ∫ τ in 0..1, W.hull τ A = exc ⊤ A + ∫ τ in 0..1, W (W.flag τ A) A / τ := by
  rw [← W.integral_excess_top_flag a le_rfl]; exact integral_add (W.integrable_excess_flag a ..) (W.integrable_weight a ..)

theorem integral_hull_eq (l : 1 ≤ L) : ∫ τ in 0..L, W.hull τ A = (∫ τ in 0..1, W.hull τ A) + exc ⊤ A * Real.log L := by
  rw [← integral_add_adjacent_intervals (W.integrable_hull a 0 1) (W.integrable_hull a 1 L),
    integral_congr (a := 1) (g := (exc ⊤ A / ·)) fun τ t => by simp [hull, W.flag_of_one_le a (Set.uIcc_of_le l ▸ t).1, W.const k.top a],
    integral_const_div one_pos l, div_one]

theorem hull_perm_le (g) (t : 0 < τ) : W.hull τ (perm g A) ≤ W.hull τ A :=
  (W.hull_le (F.perm_mem g a) (W.field.perm_mem g (W.mem_flag a τ)) t).trans_eq (by simp [W.copy g (W.field_flag a τ) a, hull, exc])

theorem ent_sys : W.ent (sys ⊤ A) = (∫ τ in 0..1, W.hull τ A) / exc ⊤ A := by
  obtain ⟨g, -, e⟩ := Sys.exists_perm ⊤ A
  rw [Weight.ent, Sys.rank_sys, e, integral_of_le zero_le_one, integral_of_le zero_le_one]
  exact congrArg (· / _) <| setIntegral_congr_fun measurableSet_Ioc fun τ t =>
    (W.hull_perm_le a g t.1).antisymm (by simpa using W.hull_perm_le (F.perm_mem g a) g⁻¹ t.1)

theorem integral_hull_sup_le (c : F C) (z : W.field Z) (u : U.Countable) (oC : On U C) (oA : On Uᶜ A) (oZ : On Uᶜ Z) (p : 1 ≤ Λ) (l : Λ ≤ L) :
    ∫ τ in 0..1, W.hull τ (C ⊔ A) ≤ exc ⊤ A * (∫ τ in 0..1, W.hull τ C) +
      exc ⊤ C * (exc ⊤ Z / Λ + 1 / L + exc ⊤ A * (Real.log Λ - 1) + W Z A * Real.log (L / Λ)) := by
  have m : F (C ⊔ A) := Class.sup _ c a
  have s := W.field_flag c
  have s' τ : F (W.flag τ C ⊔ Z) := Class.sup _ (s τ) (W.le z)
  have p0 := one_pos.trans_le p
  have l0 := p0.trans_le l
  have e τ : W (W.flag τ C) (C ⊔ A) = W (W.flag τ C) C * exc ⊤ A := by
    simpa using W.mul (s τ) c k.top a (W.on_flag c u oC τ) oC (Class.top _) oA
  have e' : W Z (C ⊔ A) = W Z A * exc ⊤ C := by
    simpa [sup_comm] using W.mul (W.le z) a k.top c oZ oA (Class.top _) (by rwa [compl_compl])
  let h τ := W Z (C ⊔ A) + W (W.flag τ C) (C ⊔ A) - W (W.flag τ C ⊔ Z) (C ⊔ A)
  have ih := integrable_div (f := h) (((W.measurable_weight m (W.monotone_flag c) s).const_add _).sub
    (W.measurable_weight m ((W.monotone_flag c).sup monotone_const) s')) fun τ => by
      rw [abs_of_nonneg (by linarith [(W.isWeight m).sup_le (W.mem_flag c τ) z] : 0 ≤ W Z (C ⊔ A) + _ - _)]
      linarith [W.mono m (W.le z) (s' τ) m le_sup_right le_rfl, W.mono m (s τ) (s τ) c le_rfl le_sup_left, W.flag_le c τ]
  let f τ := exc ⊤ Z * exc ⊤ (W.flag τ C) + Λ * (exc ⊤ A * (W (W.flag τ C) C / τ) - h τ / τ)
  let g τ := exc ⊤ (W.flag τ C) + L * (h τ / τ)
  have ix := W.integrable_excess_flag c ⊤
  have iw s t := (W.integrable_weight c s t).const_mul (exc ⊤ A)
  have i := integrable_scale (f := f) (fun s t => ((ix s t).const_mul _).add (((iw s t).sub (ih s t)).const_mul _)) p0
  have j := integrable_scale (f := g) (fun s t => (ix s t).add ((ih s t).const_mul _)) l0
  refine (integral_mono_on_of_le_Ioo zero_le_one (W.integrable_hull m 0 1) (i.add j) fun τ ⟨t, _⟩ => ?_).trans ?_
  · have le := W.monotone_flag c (mul_le_mul_of_nonneg_right l t.le)
    have x : exc ⊤ ((W.flag (Λ * τ) C ⊔ Z) ⊓ W.flag (L * τ) C) ≤ exc ⊤ (W.flag (Λ * τ) C) * exc ⊤ Z + exc ⊤ (W.flag (L * τ) C) := by
      rw [Hulls.excess_inf_eq_add₂, excess_top_sup_mul_of_compl (W.on_flag c u oC _) oZ]; gcongr; exact le_top
    have y := W.sup_add_inf (s' (Λ * τ)) (s (L * τ)) m m
    rw [sup_idem, inf_idem, sup_right_comm, sup_eq_right.2 le] at y
    have y : W ((W.flag (Λ * τ) C ⊔ Z) ⊓ W.flag (L * τ) C) (C ⊔ A) ≤ W (W.flag (Λ * τ) C) C * exc ⊤ A + h (L * τ) - h (Λ * τ) := by
      simp only [h, ← e]; linarith
    grw [W.hull_le m (W.field.inf (Class.sup _ (W.mem_flag c (Λ * τ)) z) (W.mem_flag c (L * τ))) t, x, y]
    exact le_of_eq (by simp only [f, g]; field_simp; ring)
  · rw [integral_add i j, integral_scale f p0, integral_scale g l0, integral_add ((ix ..).const_mul _) (((iw ..).sub (ih ..)).const_mul _),
      integral_add (ix ..) ((ih ..).const_mul _)]
    simp only [intervalIntegral.integral_const_mul, integral_sub (iw ..) (ih ..), W.integral_excess_top_flag c p, W.integral_excess_top_flag c (p.trans l),
      W.integral_hull c, add_div, mul_div_cancel_left₀ _ p0.ne', mul_div_cancel_left₀ _ l0.ne']
    have x := integral_div_le (W.integrable_weight c) one_pos p fun τ => W.weight_le_excess_top c (s τ)
    have y := integral_div_le (ε := W Z A * exc ⊤ C) ih p0 l fun τ => by
      simp only [h]; linarith [W.mono m (s τ) (s' τ) m le_sup_left le_rfl]
    have := exc_nonneg ⊤ A
    grw [x, y, div_one]; exact le_of_eq (by ring)

theorem ent_mul_le (z : W.field Z) (r : 0 < exc ⊤ A) (m : M ∈ fullSystems F) (p : 1 ≤ Λ) (l : Λ ≤ L) :
    W.ent (sys ⊤ A * M) ≤ W.ent M + (Real.log Λ - 1) + (exc ⊤ Z / Λ + 1 / L + W Z A * Real.log (L / Λ)) / exc ⊤ A := by
  obtain ⟨V, v, oZ, oA⟩ := Sys.exists_sites Z A
  obtain ⟨C, U, u, d, c, oC, q, rfl⟩ := exists_off m v
  have oA := On.mono oA d.subset_compl_right
  grw [mul_comm (sys ⊤ A), sys_top_mul oC oA, W.ent_sys (Class.sup _ c a), W.ent_sys c, excess_top_sup_mul_of_compl oC oA,
    W.integral_hull_sup_le a c z u oC oA (On.mono oZ d.subset_compl_right) p l]
  exact le_of_eq (by field_simp; ring)

end Weight
end SteinbergRankThree.Pads
