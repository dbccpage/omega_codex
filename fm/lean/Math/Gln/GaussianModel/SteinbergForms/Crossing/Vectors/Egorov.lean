import Gln.GaussianModel.SteinbergForms.Crossing.Sections.RapidlyThinningCells

noncomputable section
namespace SteinbergForms.Sections
open Filter Topology MeasureTheory

variable {α X : Type} {l : Filter α} {a k r : ℕ} {p : (ℕ → α) → Prop}

variable (l r) in
def next : Filter (ℕ → α) := ⨆ x : ℕ → α, comap (· r) l ⊓ 𝓟 {y | ∀ t < r, y t = x t}

theorem eventually_next : (∀ᶠ x in next l r, p x) ↔ ∀ x : ℕ → α, ∀ᶠ γ in l, ∀ y : ℕ → α, y r = γ → (∀ t < r, y t = x t) → p y := by
  simp only [next, eventually_iSup, eventually_inf_principal, eventually_comap, Set.mem_ofPred_eq]

variable (l a k) in
def soon : Filter (ℕ → α) := ⨅ r : Set.Ico a k, next l r

theorem soon_le (h : a ≤ r) (lt : r < k) : soon l a k ≤ next l r := iInf_le (fun r : Set.Ico a k => next l r) ⟨r, h, lt⟩

theorem soon_mono {b j} (h : a ≤ b) (le : j ≤ k) : soon l a k ≤ soon l b j := le_iInf fun r => soon_le (h.trans r.2.1) (r.2.2.trans_le le)

theorem nested_le_next [Nonempty α] : nested l ≤ next l r := fun _ h =>
  (eventually_nested r (eventually_next.1 h) fun x y e => by simp +contextual [e]).mono fun x h => h x rfl fun _ _ => rfl

theorem nested_le_soon [Nonempty α] : nested l ≤ soon l a k := le_iInf fun _ => nested_le_next

theorem tendsto_nested [Nonempty α] {f : ℕ → ℕ} (h : StrictMono f) : Tendsto (fun x t => x (f t)) (nested l) (nested l) := fun _ ⟨s, m, k⟩ =>
  ⟨fun r x => ⋂ t, ⋂ e : f t = r, s t fun i => x ⟨f i, e ▸ h i.2⟩, fun r _ => by
    by_cases e : ∃ t, f t = r; swap; simp [not_exists.1 e]
    obtain ⟨t, rfl⟩ := e; simpa [h.injective.eq_iff] using m t _, fun _ x =>
    k _ fun t => Set.mem_iInter₂.1 (x (f t)) t rfl⟩

variable [Nonempty α] [l.IsCountablyGenerated] [MeasurableSpace X] {ν : Measure X}

theorem eventually_lt_outer {s : Set X} {p : α → X → Prop} {c} (lt : c < ν s) (h : ∀ g ∈ s, ∀ᶠ γ in l, p γ g) : ∀ᶠ γ in l, c < ν {g | p γ g} := by
  obtain ⟨u, b⟩ := l.exists_antitone_basis
  have mono : Monotone fun i => {g | ∀ γ ∈ u i, p γ g} := fun _ _ le _ h γ m => h γ (b.antitone le m)
  obtain ⟨i, lt⟩ := lt_iSup_iff.1 (lt.trans_le ((measure_mono fun g m => Set.mem_iUnion.2 (b.mem_iff.1 (h g m))).trans_eq mono.measure_iUnion))
  exact mem_of_superset (b.mem i) fun γ m => lt.trans_le (measure_mono fun _ h => h γ m)

theorem egorov {p : (ℕ → α) → X → Prop} (h : ∀ g, ∀ᶠ x in soon l a k, p x g) {c : (ℕ → α) → _} (lt : ∀ x, c x < ν .univ)
    (e : ∀ x y, (∀ t < a, y t = x t) → c y = c x) : ∀ᶠ x in nested l, c x < ν {g | p x g} := by
  choose s mem eq using fun g => (mem_iInf_of_finite _).1 (h g)
  let P (r) (x : ℕ → α) := {g | ∀ i : Set.Ico a k, i.1 < r → ∀ y : ℕ → α, (∀ t ≤ i.1, y t = x t) → y ∈ s g i}
  suffices ∀ r, ∀ᶠ x in nested l, c x < ν (P r x) from (this k).mono fun x lt => lt.trans_le (measure_mono fun g m => (eq g).ge (Set.mem_iInter.2 fun i => m i i.2.2 x fun _ _ => rfl))
  intro r
  induction r with
  | zero => simp [P, lt]
  | succ r ih =>
    by_cases m : r ∈ Set.Ico a k; swap; exact ih.mono fun x lt => lt.trans_le (measure_mono fun g h i lt => h i (by grind))
    refine ih.mp (nested_le_next (r := r) (eventually_next.2 fun x => ?_))
    filter_upwards [eventually_imp_distrib_left.2 fun lt : c x < ν (P r x) => eventually_lt_outer lt fun g h => (eventually_next.1 (mem g ⟨r, m⟩) x).mono fun _ => And.intro h]
      with γ h y last same lt
    rw [e x y fun t lt => same t (lt.trans_le m.1)] at lt ⊢
    refine (h (lt.trans_le (measure_mono fun g h i lt z e => h i lt z (by grind)))).trans_le (measure_mono fun g ⟨old, new⟩ i lt z e => ?_)
    obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
    exacts [old i lt z (by grind), new z ((e _ le_rfl).trans last) fun t lt => (e t lt.le).trans (same t lt)]

theorem eventually_tail [IsFiniteMeasure ν] {p : (ℕ → α) → X → Prop} (h : ∀ g, ∀ᶠ x in soon l a k, p x g) {c : (ℕ → α) → ℝ} (pos : ∀ x, 0 < c x)
    (e : ∀ x y, (∀ t < a, y t = x t) → c y = c x) : ∀ᶠ x in nested l, ∀ s, NullMeasurableSet s ν → (∀ g ∈ s, ¬p x g) → ν.real s ≤ c x := by
  obtain rfl | ne := eq_or_ne ν 0; simp [(pos _).le]
  filter_upwards [egorov (ν := ν) h (c := fun x => ν .univ - .ofReal (c x)) (fun x => ENNReal.sub_lt_self (by simp) (by simpa) (by simp [pos])) fun x y h => by rw [e x y h]]
    with x lt s m off
  have := ENNReal.toReal_le_add (tsub_le_iff_right.1 (lt.le.trans (measure_mono (t := sᶜ) fun g h m => off g m h))) (by simp) (by simp)
  rw [ENNReal.toReal_ofReal (pos x).le] at this
  linarith! [measureReal_add_measureReal_compl₀ m, show ν.real .univ ≤ ν.real sᶜ + c x from this]

variable (l k p) in
def fading (s : Set X) : Submodule ℝ ((ℕ → α) → X → ℝ) where
  carrier := {u | (∀ g ∈ s, Tendsto (u · g) (soon l 0 k ⊓ 𝓟 {x | p x}) (𝓝 0)) ∧ (∃ C, ∀ g, ∀ᶠ x in soon l 1 k, p x → |u x g| ≤ C) ∧
    ∃ C : α → ℝ, ∀ᶠ x in nested l, ∀ g, |u x g| ≤ C (x 0)}
  zero_mem' := ⟨fun _ _ => tendsto_const_nhds, ⟨0, by simp⟩, 0, by simp⟩
  add_mem' := fun ⟨a, ⟨C, b⟩, D, c⟩ ⟨a', ⟨C', b'⟩, D', c'⟩ => ⟨fun g m => by simpa using (a g m).add (a' g m),
    ⟨C + C', fun g => ((b g).and (b' g)).mono fun _ h m => (abs_add_le ..).trans (add_le_add (h.1 m) (h.2 m))⟩,
      D + D', (c.and c').mono fun _ h g => (abs_add_le ..).trans (add_le_add (h.1 g) (h.2 g))⟩
  smul_mem' := fun t _ ⟨a, ⟨C, b⟩, D, c⟩ => ⟨fun g m => by simpa using (a g m).const_mul t, ⟨|t| * C, fun g => (b g).mono fun _ h m => by simp; grw [h m]⟩,
    (|t| * D ·), c.mono fun _ h g => by simp; grw [h g]⟩

theorem tendsto_fading {e : X → ℝ} {u} (h : u ∈ fading l k p e.support) (int : Integrable e ν) (good : ∀ᶠ x in nested l, p x ∧ Integrable (fun g => e g * u x g) ν) :
    Tendsto (fun x => ∫ g, e g * u x g ∂ν) (nested l) (𝓝 0) := by
  obtain ⟨lim, ⟨C, mid⟩, D, far⟩ := h
  let μ := ν.withDensity (‖e ·‖₊)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity int.2.ne
  let v (x g) := |e g * u x g| / |e g|
  have eq (x g) : v x g = if e g = 0 then 0 else |u x g| := by split_ifs with h <;> simp [v, h]
  have le (x g) : v x g ≤ |u x g| := by rw [eq]; split_ifs <;> simp
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (μ.real .univ + |C| + 1)
  have near (g) : ∀ᶠ x in soon l 0 k, p x → v x g ≤ δ := by
    by_cases z : e g = 0; simp [eq, z, pos.le]
    exact (eventually_inf_principal.1 (Metric.tendsto_nhds.1 (lim g z) δ pos)).mono fun x h m => (le ..).trans (by simpa using (h m).le)
  filter_upwards [good, far, eventually_tail (ν := μ) near (fun _ => pos) fun _ _ _ => rfl,
    eventually_tail (ν := μ) mid (c := fun x => δ / (|D (x 0)| + 1)) (fun _ => by positivity) fun _ _ h => by rw [h 0 one_pos]] with x ⟨m, i⟩ far a b
  have meas (t) : NullMeasurableSet {g | t < v x g} μ := nullMeasurableSet_lt aemeasurable_const ((i.abs.aemeasurable.div int.abs.aemeasurable).mono_ac (withDensity_absolutelyContinuous ..))
  have ind (t) (c : ℝ) := (integrable_const (μ := μ) c).indicator₀ (meas t)
  specialize a _ (meas δ) fun g h k => (k m).not_gt h
  specialize b _ (meas C) fun g h k => ((le ..).trans (k m)).not_gt h
  refine mem_closedBall_zero_iff.2 ((norm_integral_le_integral_norm _).trans ?_)
  calc _ = ∫ g, v x g ∂μ := by
        rw [integral_withDensity_eq_integral_smul₀ int.aemeasurable.nnnorm]; congr; funext g
        by_cases z : e g = 0 <;> simp [eq, z, NNReal.smul_def]
    _ ≤ _ := integral_mono_of_nonneg (.of_forall fun _ => by positivity) (((integrable_const δ).add (ind δ |C|)).add (ind C (|D (x 0)| + 1))) (.of_forall fun g => by
        have := (le x g).trans (far g); simp only [Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]; grind)
    _ ≤ ε := by
        rw [integral_add' ((integrable_const δ).add (ind ..)) (ind ..), integral_add' (integrable_const δ) (ind ..), integral_indicator₀ (meas _), integral_indicator₀ (meas _)]
        simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
        grw [a, b, div_mul_cancel₀ _ (by positivity)]; linarith

end SteinbergForms.Sections
