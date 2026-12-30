import Gln.GaussianModel.MaassForms.Variety.StableHull.BasesAndFrames

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y K V Z : ∀ n, Sys (Ω n)} {N A A' B C : ∀ n, (Ω n).Sub Unit} {a b : ι → ℝ} {κ : I → ℝ} {c ε σ θ u Λ Λ' D : ℝ} {i : ι}

set_option linter.unusedSectionVars false

theorem Even.bounded (x : 𝓕.Even X a) : 𝓕.Bounded X := ⟨x.over, X, a, x, .refl x.over⟩
theorem Box.bounded (x : 𝓕.Box X a) : 𝓕.Bounded X := x.even.bounded
@[simp] theorem Bounded.one : 𝓕.Bounded 1 := Box.one.bounded
theorem Bounded.rational (x : 𝓕.Bounded X) : 𝓕.Rational X := let ⟨o, _, _, e, i⟩ := x; i.rational o e.rational
theorem Incl.bounded (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Bounded Y) : 𝓕.Bounded X := let ⟨_, _, _, e, i⟩ := y; ⟨x, _, _, e, h.comp i⟩

theorem Bounded.mul (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) : 𝓕.Bounded (X * Y) :=
  let ⟨o, _, _, e, i⟩ := x; let ⟨o', _, _, e', i'⟩ := y; ⟨o.mul o', _, _, e.mul e', i.mul i'⟩

theorem Bounded.prod {α : Type*} {t : Finset α} {X : α → ∀ n, Sys (Ω n)} (x : ∀ j ∈ t, 𝓕.Bounded (X j)) : 𝓕.Bounded (∏ j ∈ t, X j) :=
  Finset.prod_induction _ 𝓕.Bounded (fun _ _ => .mul) .one x

theorem Bounded.pow (x : 𝓕.Bounded X) (m : ℕ) : 𝓕.Bounded (X ^ m) := by simpa using Bounded.prod (t := .range m) fun _ _ => x
theorem Bounded.of_mul (h : 𝓕.Bounded (X * Y)) (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Bounded X := (incl_mul x y).bounded x h

theorem Pad.box (T : 𝓕.Pad) : 𝓕.Box T.sys T.width := T.isPad.box
theorem Pad.even (T : 𝓕.Pad) : 𝓕.Even T.sys T.width := T.box.even
theorem Pad.bounded (T : 𝓕.Pad) : 𝓕.Bounded T.sys := T.box.bounded
theorem Pad.rational (T : 𝓕.Pad) : 𝓕.Rational T.sys := T.even.rational
theorem Pad.over (T : 𝓕.Pad) : 𝓕.Over T.sys := T.even.over
theorem Pad.width_pos (T : 𝓕.Pad) (i) : 0 < T.width i := T.isPad.pos i
theorem Pad.κ_pos (T : 𝓕.Pad) (n) : 0 < T.κ n := T.isPad.unit_pos n

theorem IsPad.hullIn_eq (t : 𝓕.IsPad X κ a) (l : 0 ≤ Λ) : 𝓕.hullIn X κ Λ = min (∏ i, a i) Λ := by
  obtain h | h := le_total (∏ i, a i) Λ
  · rw [t.absorbed.even t.unit_pos t.box.even h, t.full, min_eq_left h]
  · rw [hullIn_of_le t.box.even.over t.unit_pos t.full.ge l h, min_eq_right h]

@[simps] def Pad.mul (T : 𝓕.Pad) (v : 𝓕.Box V b) (h : 𝓕.Absorbed (T.sys * V) T.κ) : 𝓕.Pad where
  sys := T.sys * V
  κ := T.κ
  width := T.width + b
  isPad := T.isPad_mul v h
  isPad_mul w k := by rw [mul_assoc] at k ⊢; rw [add_assoc]; exact T.isPad_mul (v.mul w) k

theorem Stable.absorbed_factors (T : 𝓕.Pad) (x : 𝓕.Over X) (y : 𝓕.Over Y) (h : 𝓕.Absorbed (T.sys * (X * Y)) T.κ) :
    𝓕.Absorbed (T.sys * X) T.κ :=
  h.incl T.κ_pos (T.over.mul (x.mul y)) (T.over.mul x) ((incl_mul x y).mul_left T.over)

variable [DecidableEq ι] {s : Finset ι}

theorem Pad.unit_pos (T : 𝓕.Pad) (s n) : 0 < T.unit s n := mul_pos (T.κ_pos n) (Finset.prod_pos fun i _ => T.width_pos i)
@[simp] theorem Pad.unit_univ (T : 𝓕.Pad) : T.unit .univ = T.κ := by ext; simp [Pad.unit]

theorem Pad.unit_erase (T : 𝓕.Pad) (m : i ∈ s) (n) : T.unit (s.erase i) n = T.width i * T.unit s n := by
  simp [Pad.unit, m, mul_left_comm]

theorem Pad.unit_mul (T : 𝓕.Pad) (m : i ∈ s) (v : 𝓕.Box V (Pi.single i D)) (h n) :
    (T.mul v h).unit (s.erase i) n = (T.width i + D) * T.unit s n := by
  rw [Pad.unit_erase _ m, Pad.unit, Finset.prod_congr rfl (g := T.width) fun j k => by simp [show j ≠ i by grind [Finset.mem_compl]]]
  simp [Pad.unit]

theorem eventually_absorbed_sys_mul (s) (x : 𝓕.Over X) : ∀ᶠ T : 𝓕.Pad in 𝓕.late s, 𝓕.Absorbed (T.sys * X) T.κ := by
  rw [late]
  exact le_principal_iff.1 (inf_le_right.trans (iInf_le_of_le (⟨X, x⟩ : {X // 𝓕.Over X}) le_rfl))

theorem Stable.tendsto_width (s i) : Tendsto (fun T : 𝓕.Pad => T.width i) (𝓕.late s) (if i ∈ s then 𝓝 0 else atTop) :=
  (tendsto_eval_pi (fun i => if i ∈ s then 𝓝 (0 : ℝ) else atTop) i).comp (tendsto_comap.mono_left inf_le_left)

theorem tendsto_width_free (m : i ∈ s) : Tendsto (fun T : 𝓕.Pad => T.width i) (𝓕.late s) (𝓝 0) := by
  simpa [m] using Stable.tendsto_width (𝓕 := 𝓕) s i

theorem tendsto_width_frozen (m : i ∉ s) : Tendsto (fun T : 𝓕.Pad => T.width i) (𝓕.late s) atTop := by
  simpa [m] using Stable.tendsto_width (𝓕 := 𝓕) s i

theorem Stable.eventually_width_le_and_le_width (p : ∀ i ∈ s, 0 < a i) (b : ι → ℝ) :
    ∀ᶠ T : 𝓕.Pad in 𝓕.late s, (∀ i ∈ s, T.width i ≤ a i) ∧ ∀ i ∉ s, b i ≤ T.width i := by
  simp only [eventually_and, eventually_all]
  exact ⟨fun i m => (tendsto_width_free m).eventually_le_const (p i m), fun i m => (tendsto_width_frozen m).eventually_ge_atTop _⟩

theorem eventually_width_le_of_mem (s) (e : 0 < ε) : ∀ᶠ T : 𝓕.Pad in 𝓕.late s, ∀ i ∈ s, T.width i ≤ ε := (Stable.eventually_width_le_and_le_width (fun _ _ => e) 0).mono fun _ h => h.1

theorem eventually_le_width_of_notMem (s) (D : ℝ) : ∀ᶠ T : 𝓕.Pad in 𝓕.late s, ∀ i ∉ s, D ≤ T.width i :=
  (Stable.eventually_width_le_and_le_width (fun _ _ => one_pos) fun _ => D).mono fun _ h => h.2

theorem eventually_iff_exists_absorbed_width {P : 𝓕.Pad → Prop} : (∀ᶠ T in 𝓕.late s, P T) ↔ ∃ X, 𝓕.Over X ∧ ∃ δ > 0, ∃ D, ∀ T : 𝓕.Pad,
    𝓕.Absorbed (T.sys * X) T.κ → (∀ i ∈ s, T.width i ≤ δ) → (∀ i ∉ s, D ≤ T.width i) → P T := by
  refine ⟨fun h => ?_, fun ⟨X, x, δ, d, D, h⟩ => by filter_upwards [eventually_absorbed_sys_mul s x, eventually_width_le_of_mem s d, eventually_le_width_of_notMem s D] using h⟩
  obtain ⟨U, ⟨W, w, sub⟩, R, r, h⟩ := eventually_inf.1 h
  have : Nonempty {X // 𝓕.Over X} := ⟨⟨1, .one⟩⟩
  obtain ⟨X, r⟩ := (mem_iInf_of_directed (fun X Y : {X // 𝓕.Over X} => ⟨⟨_, X.2.mul Y.2⟩, principal_mono.2 fun T => Stable.absorbed_factors T X.2 Y.2,
    principal_mono.2 fun T h => Stable.absorbed_factors T Y.2 X.2 (mul_comm X.1 Y ▸ h)⟩) R).1 r
  obtain ⟨J, -, t, m, le⟩ := Filter.mem_pi.1 w
  have free : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ s, Metric.closedBall 0 δ ⊆ t i :=
    nhdsWithin_le_nhds (s.eventually_all.2 fun i k => eventually_closedBall_subset (by simpa [k] using m i))
  have frozen : ∀ᶠ D : ℝ in atTop, ∀ i ∈ sᶜ, ∀ y, D ≤ y → y ∈ t i :=
    sᶜ.eventually_all.2 fun i k => eventually_forall_ge_atTop.2 (by have := m i; rwa [ite_eq_right (Finset.mem_compl.1 k)] at this)
  obtain ⟨δ, d, free⟩ := (eventually_mem_nhdsWithin.and free).exists
  obtain ⟨D, frozen⟩ := frozen.exists
  refine ⟨X, X.2, δ, d, D, fun T ab p q => h T ⟨sub (le fun i _ => ?_), r ab⟩⟩
  by_cases k : i ∈ s
  exacts [free i k (by simpa [abs_of_pos (T.width_pos i)] using p i k), frozen i (by simpa) _ (q i k)]

instance : (𝓕.late s).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => by
  obtain ⟨X, x, δ, d, D, h⟩ := eventually_iff_exists_absorbed_width.1 m
  obtain ⟨T, w, ab⟩ := exists_pad (fun _ : Unit => x) (a := fun i => if i ∈ s then δ else max D 1) fun i => by positivity
  exact ⟨T, h T (ab ()) (by simp +contextual [w]) (by simp +contextual [w])⟩

instance : ((𝓕.late s).curry (𝓕.𝒰 : Filter I)).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))

theorem eventually_exists_mul_box_single {P : 𝓕.Pad → Prop} (_m : i ∈ s) (h : ∀ᶠ T in 𝓕.late (s.erase i), P T) :
    ∀ᶠ D in atTop, ∀ V (v : 𝓕.Box V (Pi.single i D)), ∀ᶠ T : 𝓕.Pad in 𝓕.late s, ∃ h, P (T.mul v h) := by
  obtain ⟨X, x, δ, d, E, h⟩ := eventually_iff_exists_absorbed_width.1 h
  filter_upwards [eventually_ge_atTop E] with D l V v
  filter_upwards [eventually_absorbed_sys_mul s v.even.over, eventually_absorbed_sys_mul s (v.even.over.mul x), eventually_width_le_of_mem s d, eventually_le_width_of_notMem s E] with T a b p q
  refine ⟨a, h _ (by rwa [← mul_assoc] at b) (by simp +contextual [p]) fun j m => ?_⟩
  obtain rfl | n := eq_or_ne j i
  · simpa using le_add_of_nonneg_of_le (T.width_pos j).le l
  · simpa [n] using q j (by simpa [n] using m)

end
end Maass.Varieties
