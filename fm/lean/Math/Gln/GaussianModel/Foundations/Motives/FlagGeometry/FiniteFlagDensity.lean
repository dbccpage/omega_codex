import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height

namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α} {δ : ℝ}

theorem IsFinite.exists_finset_lawSupportedIn (h : y.IsFinite) : ∃ S : Finset ℝ, y.LawSupportedIn S := by
  have f : {x : ℝ | ∀ q : ℚ, x < q → y x ≠ y q}.Finite := .of_finite_image (f := y) (Set.Finite.subset h (image_subset_range ..)) <|
    StrictAntiOn.injOn fun s m t _ l => let ⟨q, a, b⟩ := exists_rat_btwn l; (y.step_le b.le).trans_lt ((y.step_le a.le).lt_of_ne' (m q a))
  refine ⟨f.toFinset, ?_⟩
  rw [f.coe_toFinset]
  refine ae_all_iff.2 fun q => measure_null_of_locally_null _ fun x m => ?_
  have null {x} (m : ¬(x < (q : ℝ) → y x ≠ y q)) : y.law (Ico x q) = 0 := by
    push Not at m; rw [← measureReal_eq_zero_iff, y.law_Ico m.1.le, m.2, sub_self]
  by_cases e : ∃ s < x, ¬(s < (q : ℝ) → y s ≠ y q)
  · obtain ⟨s, l, k⟩ := e
    exact ⟨_, nhdsWithin_le_nhds (Ico_mem_nhds l (Classical.not_imp.1 m).1), null k⟩
  · exact ⟨Ico x q, mem_of_superset self_mem_nhdsWithin fun s k => ⟨not_lt.1 fun l => e ⟨s, l, k⟩, (Classical.not_imp.1 k).1⟩, null m⟩

theorem IsFinite.eventually_eq (h : y.IsFinite) (t : ℝ) : ∀ᶠ s in 𝓝[<] t, y s = y t :=
  ((y.tendsto_lt t).eventually ((Set.Finite.sdiff h (t := {y t})).isClosed.compl_mem_nhds (by simp))).mono fun s k => by_contra fun n => k ⟨⟨s, rfl⟩, n⟩

theorem IsFinite.in_of_ae (h : y.IsFinite) {P : α → Prop} (e : ∀ᵐ t, P (y t)) : y.In P := fun t =>
  (y.in_of_ae (P := fun a => a ∈ range y ∧ P a) (Set.Finite.inter_of_left h _).isClosed (by simpa using e) t).2

theorem comp_mem (y : Flag α) {φ} (h : Score φ) (t) : y.comp φ h t ∈ insert ⊥ (insert ⊤ (range y)) := by
  rw [comp_eq_on, on]; split_ifs <;> simp

theorem d2_le_of_shift (p : 0 ≤ δ) (h : ∀ t, y (t + δ) ≤ z t) (k : ∀ t, z (t + δ) ≤ y t) : d2 y z ≤ δ * √(rk (⊤ : α)) := by
  have key {y z : Flag α} (h : ∀ t, y (t + δ) ≤ z t) : ∀ᵐ p ∂joint y z, p.1 - p.2 ≤ δ :=
    ((integral_eq_zero_iff_of_nonneg (fun _ => le_max_right ..) (integrable_excess y z δ)).1 ((integrates_excess y z δ).unique .zero (by simpa))).mono
      fun _ e => sub_nonpos.1 (max_eq_right_iff.1 e)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [d2_sq_eq_integral]
  refine (integral_mono_ae (memLp_sub y z).integrable_sq (integrable_const (δ ^ 2)) ?_).trans_eq (by simp [mul_pow, mul_comm])
  filter_upwards [key h, ae_of_ae_map measurable_swap.aemeasurable (joint_swap y z ▸ key k)] with x a b
  exact sq_le_sq' (by dsimp at b; linarith) a

theorem exists_shift (y z : Flag α) : ∃ c, (y.shift c).mean = z.mean ∧ d2 (y.shift c) z ≤ d2 y z := by
  obtain ⟨c, e⟩ : ∃ c, y.mean + rk (⊤ : α) * c = z.mean := by
    obtain e | n := eq_or_ne (rk (⊤ : α)) 0
    · have k (y : Flag α) : y.mean = 0 := by have := y.mean_sq_le; rw [e] at this; nlinarith
      exact ⟨0, by simp [k]⟩
    · exact ⟨(z.mean - y.mean) / rk (⊤ : α), by field_simp; ring⟩
  refine ⟨c, by simpa, le_of_sq_le_sq ?_ (by simp)⟩
  rw [d2_sq, d2_sq, norm_shift_sq, pair_shift_left, ← e]; linarith [mul_nonneg (rk_nonneg (⊤ : α)) (sq_nonneg c)]

theorem converges_cut (y : Flag α) : Converges (fun R => (y.comp _ (.min R)).comp _ (.max (-R))) atTop y := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := y.law) (l := atTop) (F := fun R x => (max (min x R) (-R) - x) ^ 2) (f := 0) _
    (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono fun R p => .of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq]; grind) y.integrable_sq
    (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop |x|).mono fun R l => by simp [abs_le.1 l]))
  simpa only [Converges, comp_comp, ← Real.sqrt_sq (d2_nonneg (y.comp ..) y) ▸ congrArg Real.sqrt (d2_comp_sq y _).symm, Pi.zero_apply, integral_zero,
    Real.sqrt_zero] using this.sqrt

theorem exists_stairs {X : ℤ → α} (anti : Antitone X) {a b} (top : X a = ⊤) (bot : X b = ⊥) (p : 0 < δ) :
    ∃ z : Flag α, z.IsFinite ∧ ∀ t, z t = X ⌈t / δ⌉ := by
  refine ⟨δ • ofSteps (fun t => X ⌈t⌉) (.of_bounded (a := a) (b := b) (anti.comp_monotone Int.ceil_mono) (by simpa) (by simpa)) fun t =>
    tendsto_const_nhds.congr' ((tendsto_pure.1 ((tendsto_ceil_left_pure_ceil t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self))).mono
      fun _ e => by simp [e]), ((finite_Icc (min a b) (max a b)).image X).subset ?_, Flag.smul_apply _ p⟩
  rintro _ ⟨t, rfl⟩; rw [Flag.smul_apply _ p, coe_ofSteps]
  obtain l | l := le_total ⌈t / δ⌉ a
  · exact ⟨a, by simp, (anti l).antisymm (by simp [top])⟩
  obtain k | k := le_total b ⌈t / δ⌉
  · exact ⟨b, by simp, (anti k).antisymm' (by simp [bot])⟩
  · exact ⟨_, by simp [l, k], rfl⟩

theorem IsFinite.exists_top (h : y.IsFinite) : ∃ t, y t = ⊤ :=
  (Set.Finite.isClosed h).mem_of_tendsto y.tendsto_atBot (.of_forall mem_range_self)

theorem IsFinite.exists_bot (h : y.IsFinite) : ∃ t, y t = ⊥ :=
  (Set.Finite.isClosed h).mem_of_tendsto y.tendsto_atTop (.of_forall mem_range_self)

theorem IsFinite.climb (h : y.IsFinite) {p : ℝ → Prop} (base : ∀ b, y b = ⊤ → p b) (step : ∀ a b, a < b → (∀ t ∈ Ioc a b, y t = y b) → p a → p b)
    (b) : p b := by
  obtain ⟨S, h⟩ := h.exists_finset_lawSupportedIn
  obtain ⟨T, m, l⟩ : ∃ T : Finset ℝ, (∀ x ∈ S, x < b → x ∈ T) ∧ ∀ x ∈ T, x < b := ⟨{x ∈ S | x < b}, by grind⟩
  induction T using Finset.induction_on_max generalizing b with
  | empty => exact base b (lawSupportedIn_Ici_iff.1 (h.mono fun x k => by simpa using m x k))
  | insert a T top ih => exact step a b (l a (by simp)) (fun t k => h.step_eq (by grind)) (ih a (by grind) top)

theorem ind_step (y : Flag α) (b : ℝ) : ∃ h, ind (y b) = y.comp (fun x => if b ≤ x then 1 else 0) h := by
  refine ⟨⟨fun _ _ _ => by grind, fun t => ?_, 0, 1, by grind⟩, ext fun t => ?_⟩
  · exact ((isClosed_Ici (a := b)).upperSemicontinuous_indicator zero_le_one).isClosed_preimage t
  rw [ind_apply, eq_comm]; split_ifs
  exacts [comp_apply_top _ _ (by grind), comp_apply _ _ (by grind), comp_apply_bot _ _ (by grind)]

theorem Score.sum {φ ψ} (h : Score φ) (k : Score ψ) : Score fun x => φ x + ψ x :=
  ⟨h.mono.add k.mono, ((upperSemicontinuous_iff_isClosed_preimage.2 h.closed).add (upperSemicontinuous_iff_isClosed_preimage.2 k.closed)).isClosed_preimage,
    let ⟨A, B, a⟩ := h.growth; let ⟨C, D, b⟩ := k.growth; ⟨A + C, B + D, fun x => by linarith [a x, b x, abs_add_le (φ x) (ψ x)]⟩⟩

variable [CompleteSpace α]

theorem IsFinite.add_mem (h : y.IsFinite) (k : z.IsFinite) (t) : (y + z) t ∈ infClosure (insert ⊤ (image2 (· ⊔ ·) (range y) (range z))) :=
  ((Set.Finite.image2 _ h k).insert ⊤).infClosure.isClosed.mem_of_tendsto (tendsto_finset_inf_glb _) <| .of_forall fun _ =>
    Finset.inf_mem _ (subset_infClosure (.inl rfl)) (fun _ a _ b => infClosed_infClosure a b) _ _ fun _ _ =>
      subset_infClosure (.inr (mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩))

theorem IsFinite.induction (h : y.IsFinite) {p : Flag α → Prop} (const : ∀ c, p (const c)) (step : ∀ z, ∀ c > (0 : ℝ), ∀ t, p z → p (z + c • ind (y t))) :
    p y := by
  obtain ⟨b, e⟩ := h.exists_bot
  convert h.climb (p := fun b => p (y.comp _ (.min b))) (fun b e => ?_) (fun a b l e ih => ?_) b
  · rw [eq_comm, ← dist_eq_zero, dist_comp]; exact integral_eq_zero_of_ae (Eventually.mono (lawSupportedIn_Iio_iff.2 e) fun x (k : x < b) => by simp [k.le])
  · convert const b; rw [← y.comp_const (.const b), ← dist_eq_zero, dist_def, integral_joint_comp_self ..]
    exact integral_eq_zero_of_ae (Eventually.mono (lawSupportedIn_Ici_iff.2 e) fun x (k : b ≤ x) => by simp [k])
  convert step _ (b - a) (by linarith) b ih
  obtain ⟨s, q⟩ := y.ind_step b
  rw [q, smul_eq _ (sub_pos.2 l).le, comp_comp, y.comp_add_comp _ _ ((Score.min a).sum ((Score.mul (sub_pos.2 l).le).comp s)) fun _ => rfl]
  simp only [mul_ite, mul_one, mul_zero]; ext t : 1
  obtain k | k := le_or_gt t a
  · rw [y.comp_apply (a := t) _ (by grind), y.comp_apply (a := t) _ (by grind)]
  obtain m | m := le_or_gt t b
  · rw [y.comp_apply (a := t) _ (by grind), y.comp_apply (a := b) _ (by grind), e t ⟨k, m⟩]
  · rw [y.comp_apply_bot _ (by grind), y.comp_apply_bot _ (by grind)]

end

variable {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι] {y z : Flag (L.Sub ι)} {ε δ : ℝ}

theorem IsFinite.simple (h : y.IsFinite) (b : y.In fun X => Bdl X) : y.Simple := ⟨h.exists_finset_lawSupportedIn, b⟩
theorem IsFinite.simple_of_height (h : y.IsFinite) (b : y.height ≠ ∞) : y.Simple := h.simple (h.in_of_ae (ae_finiteHeight b))

namespace Simple

theorem isFinite (h : y.Simple) : y.IsFinite := let ⟨S, k⟩ := h.scores; k.isFinite S.finite_toSet

protected theorem comp (h : y.Simple) {φ} (s : Score φ) : (y.comp φ s).Simple :=
  IsFinite.simple (((Set.Finite.insert _ h.isFinite).insert _).subset (range_subset_iff.2 (y.comp_mem s))) (In.comp h.bdl (isLat_class _) s)

protected theorem shift (h : y.Simple) (c) : (y.shift c).Simple := h.comp _
protected theorem smul (h : y.Simple) (c : ℝ) : (c • y).Simple := h.comp _

protected theorem ind {X : L.Sub ι} (b : Bdl X) : (ind X).Simple :=
  IsFinite.simple ((toFinite {⊤, X, ⊥}).subset (range_subset_iff.2 fun t => by rw [ind_apply]; split_ifs <;> simp)) ((isLat_class _).ind b)

protected theorem const (c) : (const c : Flag (L.Sub ι)).Simple := (Simple.ind Bdl.bot).comp _

protected theorem add [Complete L] (h : y.Simple) (k : z.Simple) : (y + z).Simple :=
  have m := h.isFinite.add_mem k.isFinite
  IsFinite.simple (((Set.Finite.image2 _ h.isFinite k.isFinite).insert ⊤).infClosure.subset (range_subset_iff.2 m)) fun t =>
    infClosure_min (t := {X : L.Sub ι | Bdl X}) (by simpa [insert_subset_iff] using fun s t => Bdl.sup (h.bdl s) (k.bdl t)) (fun _ a _ b => Bdl.inf a b) (m t)

theorem height_ne_top [Complete L] (h : y.Simple) : y.height ≠ ∞ := h.isFinite.induction (p := (·.height ≠ ∞)) (by simp) fun z c _ t n =>
  ne_top_of_le_ne_top (by simp [n, mul_eq_top, eheight_ne_top.2 (h.bdl t)]) (height_add_le ..)

end Simple

theorem exists_sample {a b} (top : y a = ⊤) (bot : y b = ⊥) (p : 0 < δ) :
    ∃ z : Flag (L.Sub ι), z.IsFinite ∧ z.height ≤ y.height ∧ ∀ t, ∃ u ∈ Icc (t - δ) (t + δ), z t = y u := by
  let I (k : ℤ) := Ioc ((k - 1) * δ) (k * δ)
  have mem {t k} : t ∈ I k ↔ ⌈t / δ⌉ = k := by rw [Int.ceil_eq_iff, lt_div_iff₀ p, div_le_iff₀ p]; rfl
  choose u m l using fun k => exists_le_setLAverage (μ := volume) (s := I k) (by simp [I, p]) (by simp [I]) y.measurable_extendedHeight.aemeasurable
  have mono : Monotone u := monotone_int_of_le_succ fun k => (m k).2.trans (by simpa using (m (k + 1)).1.le)
  have near t : u ⌈t / δ⌉ ∈ Icc (t - δ) (t + δ) := by
    obtain ⟨_, _⟩ := m ⌈t / δ⌉; obtain ⟨_, _⟩ := (mem (t := t)).2 rfl; constructor <;> linarith
  obtain ⟨z, f, e⟩ := exists_stairs (y.antitone.comp_monotone mono) (a := ⌈(a - δ) / δ⌉) (b := ⌈(b + δ) / δ⌉)
    (eq_top_mono (y.step_le (by simpa using (near (a - δ)).2)) top) (eq_bot_mono (y.step_le (by simpa using (near (b + δ)).1)) bot) p
  refine ⟨z, f, ?_, fun t => ⟨_, near t, e t⟩⟩
  have sum (y : Flag (L.Sub ι)) : y.height = ∑' k, ∫⁻ t in I k, extendedHeight (y t) := by
    rw [← lintegral_iUnion (s := I) (fun _ => measurableSet_Ioc) fun i j n => disjoint_left.2 fun t a b => n ((mem.1 a).symm.trans (mem.1 b)),
      iUnion_eq_univ_iff.2 fun t => ⟨_, mem.2 rfl⟩, setLIntegral_univ, height]
  rw [sum, sum]; refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← measure_mul_setLAverage (fun t => extendedHeight (y t)) (by simp [I]), mul_comm, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun t h => by rw [e, mem.1 h]; exact l k

theorem exists_isFinite (y : Flag (L.Sub ι)) (p : 0 < ε) : ∃ z : Flag (L.Sub ι), z.IsFinite ∧ d2 z y ≤ ε ∧ z.mean = y.mean ∧ z.height ≤ y.height ∧
    ∀ P, IsLat P → y.In P → z.In P := by
  obtain ⟨R, d, r⟩ := ((converges_iff_eventually.1 y.converges_cut _ (half_pos p)).and (eventually_ge_atTop 0)).exists
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (half_pos p) √(rk (⊤ : L.Sub ι))
  set w := (y.comp _ (.min R)).comp _ (.max (-R)) with e
  obtain ⟨z, f, l, h⟩ := exists_sample (y := w) (a := -R) (b := R + 1) (comp_apply_top _ _ (by simp))
    (by rw [e, comp_comp]; exact comp_apply_bot _ _ (by grind)) q
  choose u m k using h
  have := d2_le_of_shift (y := z) (z := w) q.le (fun t => k _ ▸ w.step_le (by simpa using (m (t + δ)).1)) fun t => k _ ▸ w.step_le (m t).2
  obtain ⟨c, a, b⟩ := exists_shift z y
  exact ⟨z.shift c, Set.Finite.subset f (by simp [range_subset_iff]), by linarith [d2_triangle z w y], a,
    by simpa using l.trans ((height_max_le ..).trans (height_min_le ..)), fun P hP h => In.shift (fun t => k t ▸ (h.comp hP _).comp hP _ _) c⟩

theorem exists_simple [Complete L] (y : Flag (L.Sub ι)) (p : 0 < ε) : ∃ z : Flag (L.Sub ι), z.Simple ∧ d2 z y ≤ ε ∧ z.mean = y.mean ∧ z.height ≤ y.height := by
  obtain ⟨w, f, d, m, l, -⟩ := y.exists_isFinite (half_pos p)
  obtain n | e := ne_or_eq y.height ∞
  · exact ⟨w, f.simple_of_height (ne_top_of_le_ne_top n l), by linarith, m, l⟩
  obtain ⟨z, s, t⟩ := f.induction (p := fun w => ∃ z : ℕ → Flag (L.Sub ι), (∀ n, (z n).Simple) ∧ Converges z atTop w)
    (fun c => ⟨_, fun _ => .const c, .const _⟩) fun _ c _ u ⟨z, s, t⟩ => by
      obtain ⟨X, b, k⟩ := mem_closure_iff_seq_limit.1 (Degrees.dense (w u))
      exact ⟨_, fun n => (s n).add ((Simple.ind (b n)).smul c),
        t.add (Converges.smul (by simpa [Converges] using (tendsto_iff_dist_tendsto_zero.1 k).sqrt) tendsto_const_nhds)⟩
  obtain ⟨n, k⟩ := (converges_iff_eventually.1 t _ (half_pos p)).exists
  obtain ⟨c, a, b⟩ := exists_shift (z n) y
  exact ⟨_, (s n).shift c, by linarith [d2_triangle (z n) w y], a, by simp [e]⟩

end GaussianFoundations.Flag
