import Gln.GaussianModel.RankTwo.Points.Legs.PrimeLaws

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Integers Maass Planes Points Filter Topology MeasureTheory
open scoped ENNReal

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] (W : AllFields τ L) (Θ : Integers.Theta L) (t : ℕ → ℝ)

def usual : Filter (ℕ × PrimePlace L) where
  sets := {S | ∀ δ > (0 : ℝ≥0∞), ∀ᶠ n in atTop, ∀ s ≥ t n, window Θ.primes 1 s {x | (n, x) ∉ S} ≤ δ}
  univ_sets := by simp
  sets_of_superset h l δ p := (h δ p).mono fun _ h s k => (measure_mono fun _ => mt (@l _)).trans (h s k)
  inter_sets h k δ p := by
    filter_upwards [h _ (ENNReal.half_pos p.ne'), k _ (ENNReal.half_pos p.ne')] with n h k s l
    exact (measure_mono fun _ => not_and_or.1).trans ((measure_union_le _ _).trans ((add_le_add (h s l) (k s l)).trans_eq (ENNReal.add_halves δ)))

structure Run extends Far W where
  (n c : I → ℕ)
  tendsto_c : Tendsto c 𝒰 atTop

variable {W} in
abbrev Run.x (r : Run W) (i : r.I) : PrimePlace L := (r.p i, r.v i)

def slow : Filter (Run W) where
  sets := {S | ∃ B : ℕ → Set _, (∀ c, B c ∈ usual Θ t) ∧ ∀ r : Run W, (∀ᶠ i in r.𝒰, (r.n i, r.x i) ∈ B (r.c i)) → r ∈ S}
  univ_sets := ⟨fun _ => .univ, by simp⟩
  sets_of_superset h l := h.imp fun _ h => ⟨h.1, fun r m => l (h.2 r m)⟩
  inter_sets := fun ⟨_, b, h⟩ ⟨_, c, k⟩ => ⟨_, fun n => inter_mem (b n) (c n), fun r m => ⟨h r (m.mono fun _ => And.left), k r (m.mono fun _ => And.right)⟩⟩

variable {W Θ t}

instance : CountableInterFilter (slow W Θ t) where
  countable_sInter_mem S c h := by
    rcases S.eq_empty_or_nonempty with rfl | n; simp
    obtain ⟨s, rfl⟩ := c.exists_eq_range n
    choose B b h using fun n => h _ ⟨n, rfl⟩
    refine ⟨fun c => {y | ∀ k ∈ Set.Iic c, y ∈ B k c}, fun c => (Set.finite_Iic c).eventually_all.2 fun k _ => b k c, ?_⟩
    rintro r m _ ⟨k, rfl⟩
    exact h k r ((r.tendsto_c.eventually_ge_atTop k).mp (m.mono fun _ m => m k))

theorem tendsto_fst_usual : Tendsto Prod.fst (usual Θ t) atTop := fun s h _ _ => Eventually.mono h fun n (m : n ∈ s) => by simp [m]

theorem usual_le_log : ∀ᶠ y in usual Θ t, t y.1 ≤ Real.log y.2.1 := fun _ _ => .of_forall fun n s l => by
  rw [window_apply, Finset.sum_eq_zero fun p m => by simp [l.le.trans (mem_primesIn.1 m).1, not_lt.2]]; exact zero_le

theorem tendsto_log_usual (h : Tendsto t atTop atTop) : Tendsto (fun y : _ × PrimePlace L => Real.log y.2.1) (usual Θ t) atTop :=
  tendsto_atTop_mono' _ usual_le_log (h.comp tendsto_fst_usual)

theorem usual_of_typical [HasCopies L] (same : ∀ p, Θ.primes.div p = W.primes.div p) (l : Tendsto t atTop atTop) {q : PrimePlace L → Prop}
    (h : ∀ᶠ F in typicalFar W, Countable F.I → ∀ᶠ i in F.𝒰, q (F.p i, F.v i)) : ∀ᶠ y in usual Θ t, q y.2 := fun δ p => by
  refine l.eventually_forall_ge_atTop (p := fun s => window Θ.primes 1 s {x | ¬q x} ≤ δ) (by_contra fun n => ?_)
  obtain ⟨s, u, b⟩ := exists_seq_forall_of_frequently (not_eventually.1 n)
  have : Nonempty (PrimePlace L) := (nonempty_of_measure_ne_zero (not_le.1 (b 0)).ne_bot).to_type
  obtain ⟨ω, m, _, _, k⟩ := (Legs.inWindow_window (u.mono_left Nat.hyperfilter_le_atTop)).exists_mem same h p (.of_forall fun n => not_le.1 (b n))
  exact (m.and (k (inferInstanceAs (Countable ℕ)))).exists.elim fun _ h => h.1 h.2

theorem slow_eventually {q : ℕ → ℕ × PrimePlace L → Prop} (h : ∀ᶠ c in atTop, ∀ᶠ y in usual Θ t, q c y) :
    ∀ᶠ r in slow W Θ t, ∀ᶠ i in r.𝒰, q (r.c i) (r.n i, r.x i) :=
  ⟨fun c => {y | (∀ᶠ y in usual Θ t, q c y) → q c y}, fun _ => eventually_imp_distrib_left.2 id, fun r => (r.tendsto_c.eventually h).mp⟩

theorem eventually_forall_pos {α : Type*} {l : Filter α} [CountableInterFilter l] {q : ℝ → α → Prop} (h : ∀ ε > 0, ∀ᶠ r in l, q ε r)
    (mono : ∀ {ε δ r}, ε < δ → q ε r → q δ r) : ∀ᶠ r in l, ∀ ε > 0, q ε r :=
  (eventually_countable_forall.2 fun n : ℕ => h (1 / (n + 1)) (by positivity)).mono fun _ h _ e => (exists_nat_one_div_lt e).elim fun n l => mono l (h n)

theorem slow_tendsto {u : ℕ → ℕ × PrimePlace L → ℝ} {v : ℕ → ℝ} {a} (h : ∀ c, Tendsto (u c) (usual Θ t) (𝓝 (v c))) (k : Tendsto v atTop (𝓝 a)) :
    ∀ᶠ r in slow W Θ t, Tendsto (fun i => u (r.c i) (r.n i, r.x i)) r.𝒰 (𝓝 a) := by
  simp only [Metric.tendsto_nhds]
  exact eventually_forall_pos (fun ε e => slow_eventually (q := fun c y => dist (u c y) a < ε) ((Metric.tendsto_nhds.1 k ε e).mono fun c l =>
    ((h c).dist tendsto_const_nhds).eventually_lt_const l)) fun l h => h.mono fun _ h => h.trans l

theorem exists_stages_slow {q : Run W → Prop} (h : ∀ᶠ r in slow W Θ t, q r) {p : ℕ → ℕ → Prop} (k : ∀ c, ∀ᶠ n in atTop, p c n) :
    ∃ c, Tendsto c atTop atTop ∧ (∀ᶠ n in atTop, p (c n) n) ∧ ∃ B ∈ usual Θ t, ∀ r : Run W, r.c = c ∘ r.n → (∀ᶠ i in r.𝒰, (r.n i, r.x i) ∈ B) → q r := by
  obtain ⟨B, b, h⟩ := h
  obtain ⟨c, l, k⟩ := exists_slow fun c : ℕ => (k c).and (b c (c : ℝ≥0∞)⁻¹ (by simp))
  refine ⟨c, l, k.mono fun _ k => (k _ le_rfl).1, {y | y ∈ B (c y.1)}, fun δ d => ?_, fun r e m => h r (e ▸ m)⟩
  filter_upwards [k, (ENNReal.tendsto_inv_nat_nhds_zero.comp l).eventually_le_const d] with n k d s u using ((k _ le_rfl).2 s u).trans d

end RankTwoForms.Lift.Near
