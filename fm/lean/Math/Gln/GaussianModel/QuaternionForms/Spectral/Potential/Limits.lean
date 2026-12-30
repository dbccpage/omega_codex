import Gln.GaussianModel.QuaternionForms.Spectral.Potential.Lengths
import Gln.GaussianModel.QuaternionForms.Spectral.Baire.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {R R' : Type} [NRing R] [NRing R'] {K K' : Set (Pt R)} {x : Pt R} {a : R} {s c ε : ℝ} {α : Type*} {μ ν : Measure (Pt R)}

namespace Potential

theorem of_seq {u : Pt R → ℝ≥0∞} (p : ℕ → Pt R → ℝ) (h : ∀ n, IsContinuousPotential K (p n))
    (k : ∀ x ∈ K, Monotone (p · x) ∧ ⨆ n, ENNReal.ofReal (p n x) = u x) : IsPot K u := fun ε q =>
  ⟨_, fun n => (h n).add (.const q.le), fun x m => ⟨(k x m).1.add_const ε, by
    simp only [ENNReal.ofReal_add ((h _).nonneg m) q.le, ← ENNReal.iSup_add, (k x m).2]⟩⟩

theorem ofReal_mono {p : ℕ → ℝ} (h : Monotone p) : Monotone fun n => ENNReal.ofReal (p n) := fun _ _ l => ENNReal.ofReal_le_ofReal (h l)

theorem add_halves (p : 0 < ε) (t : ℝ≥0∞) : t + .ofReal (ε / 2) + .ofReal (ε / 2) = t + .ofReal ε := by
  rw [add_assoc, ← ENNReal.ofReal_add (half_pos p).le (half_pos p).le, _root_.add_halves]

theorem exists_margins (p : 0 < ε) : ∃ δ : ℕ → ℝ, StrictMono δ ∧ (∀ n, δ n ∈ Ioo 0 ε) ∧ ⨆ n, ENNReal.ofReal (δ n) = .ofReal ε :=
  let ⟨δ, m, i, t⟩ := exists_seq_strictMono_tendsto' p
  ⟨δ, m, i, iSup_eq_of_tendsto (ofReal_mono m.monotone) (ENNReal.tendsto_ofReal t)⟩

theorem dini (k : IsClosed K) {f : Pt R → ℝ≥0∞} {g : ℕ → Pt R → ℝ≥0∞} (u : UpperSemicontinuousOn f K) (l : ∀ n, LowerSemicontinuousOn (g n) K)
    (m : ∀ x ∈ K, Monotone (g · x)) (h : ∀ x ∈ K, f x < ⨆ n, g n x) : ∃ n, ∀ x ∈ K, f x < g n x := by
  refine Eventually.exists (f := atTop) (k.isCompact.induction_on (p := fun V => ∀ᶠ n in atTop, ∀ x ∈ V, f x < g n x) (by simp)
    (fun _ _ s e => e.mono fun _ e x i => e x (s i)) (fun _ _ e e' => (e.and e').mono fun _ e x i => i.elim (e.1 x) (e.2 x)) fun x i => ?_)
  obtain ⟨n, h⟩ := lt_iSup_iff.1 (h x i)
  obtain ⟨t, p, q⟩ := exists_between h
  exact ⟨_, ((u x i t p).and (l n x i t q)).and self_mem_nhdsWithin,
    (eventually_ge_atTop n).mono fun _ l y e => (e.1.1.trans e.1.2).trans_le (m y e.2 l)⟩

end Potential

open Potential

theorem IsContinuousPotential.isPot {u : Pt R → ℝ} (h : IsContinuousPotential K u) : IsPot K fun x => .ofReal (u x) := of_seq (fun _ => u) (fun _ => h) (by simp [monotone_const])

namespace IsPot
variable {u w : Pt R → ℝ≥0∞}

theorem congr (h : IsPot K u) (e : EqOn u w K) : IsPot K w := fun ε p => let ⟨q, b, l⟩ := h ε p; ⟨q, b, fun x m => e m ▸ l x m⟩

theorem mono (h : IsPot K u) (l : K' ⊆ K) : IsPot K' u := fun ε p => let ⟨q, b, e⟩ := h ε p; ⟨q, fun n => (b n).mono l, fun x m => e x (l m)⟩

theorem comap (h : IsPot K u) (φ : R →ᵣ R') {K' : Set (Pt R')} (m : MapsTo (Pt.comap φ) K' K) : IsPot K' fun x => u (x.comap φ) := fun ε p =>
  let ⟨_, b, e⟩ := h ε p; ⟨_, fun n => (b n).comap φ m, fun _ i => e _ (m i)⟩

theorem scale (h : IsPot K u) (p : 0 < c) (m : MapsTo (Pt.scale c) K' K) : IsPot K' fun x => u (x.scale c) := fun ε q =>
  let ⟨_, b, e⟩ := h ε q; ⟨_, fun n => (b n).scale p m, fun _ i => e _ (m i)⟩

theorem exists_baire (h : IsPot K u) : ∃ w, Baire w ∧ LowerSemicontinuous w ∧ EqOn u w K := by
  obtain ⟨p, b, e⟩ := h 1 one_pos
  choose w c _ _ k using fun n => (b n).exists_continuous
  have c (n) : Continuous fun x => ENNReal.ofReal (w n x) := ENNReal.continuous_ofReal.comp (c n)
  refine ⟨fun x => (⨆ n, ENNReal.ofReal (w n x)) - 1, (Measurable.iSup fun n => (c n).baire).sub_const 1,
    (ENNReal.continuous_sub_right 1).comp_lowerSemicontinuous (lowerSemicontinuous_iSup fun n => (c n).lowerSemicontinuous)
      fun _ _ l => tsub_le_tsub_right l 1, fun x m => ?_⟩
  simp [← k _ m, (e x m).2]

theorem lowerSemicontinuousOn (h : IsPot K u) : LowerSemicontinuousOn u K := fun x m t p => by
  obtain ⟨w, -, l, e⟩ := h.exists_baire
  filter_upwards [l.lowerSemicontinuousOn K x m t (by simpa only [e m] using p), self_mem_nhdsWithin] with y q i
  rwa [e i]

theorem lowerSemicontinuous (h : IsPot univ u) : LowerSemicontinuous u := lowerSemicontinuousOn_univ_iff.1 h.lowerSemicontinuousOn
protected theorem baire (h : IsPot univ u) : Baire u := let ⟨_, b, _, e⟩ := h.exists_baire; (eqOn_univ ..).1 e ▸ b

theorem aemeasurable (h : IsPot K u) (k : ∀ᵐ x ∂μ, x ∈ K) : AEMeasurable u μ :=
  let ⟨w, b, _, e⟩ := h.exists_baire; ⟨w, b.borel, k.mono fun _ m => e m⟩

protected theorem len (a : R) : IsPot K fun x => x.len a :=
  of_seq _ (fun n => .lenTo n a) fun x _ => ⟨(x.lenTo_mono a).comp Nat.mono_cast, rfl⟩

protected theorem const (c : ℝ≥0∞) : IsPot K fun _ => c := by
  cases c with
  | top => simpa using IsPot.len (K := K) 0
  | coe c => simpa using (IsContinuousPotential.const (K := K) c.coe_nonneg).isPot

theorem of_add (h : ∀ ε : ℝ, 0 < ε → IsPot K fun x => u x + .ofReal ε) : IsPot K u := fun ε p => by
  simpa only [Potential.add_halves p] using h _ (half_pos p) _ (half_pos p)

theorem add (h : IsPot K u) (k : IsPot K w) : IsPot K fun x => u x + w x := fun ε p => by
  obtain ⟨f, b, i⟩ := h _ (half_pos p)
  obtain ⟨g, c, j⟩ := k _ (half_pos p)
  refine ⟨_, fun n => (b n).add (c n), fun x m => ⟨(i x m).1.add (j x m).1, ?_⟩⟩
  simp only [ENNReal.ofReal_add ((b _).nonneg m) ((c _).nonneg m)]
  rw [← ENNReal.iSup_add_iSup_of_monotone (ofReal_mono (i x m).1) (ofReal_mono (j x m).1), (i x m).2, (j x m).2, ← Potential.add_halves p]
  ring

protected theorem min (h : IsPot K u) (k : IsPot K w) : IsPot K fun x => min (u x) (w x) := fun ε p => by
  obtain ⟨f, b, i⟩ := h ε p
  obtain ⟨g, c, j⟩ := k ε p
  refine ⟨_, fun n => (b n).min (c n), fun x m => ⟨(i x m).1.min (j x m).1, ?_⟩⟩
  simp only [ENNReal.ofReal_min]
  rw [iSup_inf_of_monotone (ofReal_mono (i x m).1) (ofReal_mono (j x m).1), (i x m).2, (j x m).2, min_add_add_right]

theorem const_mul (h : IsPot K u) {c : ℝ≥0∞} (n : c ≠ ∞) : IsPot K fun x => c * u x := by
  obtain rfl | z := eq_or_ne c 0
  · simpa using IsPot.const (K := K) 0
  intro ε p
  have q := ENNReal.toReal_pos z n
  obtain ⟨f, b, i⟩ := h _ (div_pos p q)
  refine ⟨_, fun n => (b n).const_mul q.le, fun x m => ⟨(i x m).1.const_mul q.le, ?_⟩⟩
  simp only [ENNReal.ofReal_mul q.le, ← ENNReal.mul_iSup, (i x m).2, mul_add, ENNReal.ofReal_div_of_pos q, ENNReal.ofReal_toReal n,
    ENNReal.mul_div_cancel z n]

theorem sum {S : Finset α} {u : α → Pt R → ℝ≥0∞} (h : ∀ i ∈ S, IsPot K (u i)) : IsPot K fun x => ∑ i ∈ S, u i x := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction u (IsPot K) (fun _ _ => add) (.const 0) h

protected theorem inf {S : Finset α} {u : α → Pt R → ℝ≥0∞} (h : ∀ i ∈ S, IsPot K (u i)) : IsPot K fun x => S.inf (u · x) := by
  simpa only [← Finset.inf_apply] using Finset.inf_induction (f := u) (p := IsPot K) (.const ⊤) (fun _ h _ k => h.min k) h

theorem exists_between (h : IsPot K u) (k : IsClosed K) {f : Pt R → ℝ≥0∞} (n : UpperSemicontinuousOn f K) (p : 0 < ε)
    (l : ∀ x ∈ K, f x < u x + .ofReal ε) : ∃ w, IsBasicPotential w ∧ ∀ x ∈ K, f x < .ofReal (w x) ∧ .ofReal (w x) < u x + .ofReal ε := by
  obtain ⟨δ, m, d, e⟩ := exists_margins p
  obtain ⟨i, l⟩ := dini k n (fun i => (h.add (.const (.ofReal (δ i)))).lowerSemicontinuousOn) (fun _ _ => (ofReal_mono m.monotone).const_add _)
    (by simpa only [← ENNReal.add_iSup, e] using l)
  obtain ⟨g, c, e⟩ := h _ (d i).1
  obtain ⟨j, l⟩ := dini k n (fun j => (c j).isPot.lowerSemicontinuousOn) (fun x m => ofReal_mono (e x m).1) fun x m => (e x m).2 ▸ l x m
  obtain ⟨w, b, t⟩ := exists_basic (c j) (half_pos (sub_pos.2 (d i).2))
  refine ⟨w, b, fun x m => ⟨(l x m).trans_le (ENNReal.ofReal_le_ofReal (t x m).1), ?_⟩⟩
  refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (b.nonneg x)).2 (by linarith [(t x m).2, (d i).2] : _ < g j x + (ε - δ i))).trans_le ?_
  grw [ENNReal.ofReal_add_le, le_iSup (fun j => ENNReal.ofReal (g j x)) j, (e x m).2, add_assoc,
    ← ENNReal.ofReal_add (d i).1.le (sub_pos.2 (d i).2).le, add_sub_cancel]

theorem _root_.QuaternionForms.Potential.upper {u : Pt R → ℝ} (h : ContinuousOn u K) : UpperSemicontinuousOn (fun x => ENNReal.ofReal (u x)) K :=
  (ENNReal.continuous_ofReal.comp_continuousOn h).upperSemicontinuousOn

theorem isContinuousPotential_of_continuousOn {u : Pt R → ℝ} (h : IsPot K fun x => .ofReal (u x)) (k : IsClosed K) (n : ContinuousOn u K) (p : ∀ x ∈ K, 0 ≤ u x) : IsContinuousPotential K u := by
  intro ε q
  obtain ⟨w, b, l⟩ := h.exists_between k (upper n) q fun x _ => ENNReal.lt_add_right (by simp) (by simpa)
  refine ⟨w, b, fun x m => ?_⟩
  have := l x m
  simp only [← ENNReal.ofReal_add (p x m) q.le, ENNReal.ofReal_lt_ofReal_iff'] at this
  exact abs_le.2 ⟨by linarith, by linarith⟩

protected theorem iSup {u : ℕ → Pt R → ℝ≥0∞} (k : IsClosed K) (h : ∀ n, IsPot K (u n)) (m : ∀ x ∈ K, Monotone (u · x)) :
    IsPot K fun x => ⨆ n, u n x := by
  intro ε p
  let D := {w // IsContinuousPotential K w ∧ ∃ n, ∀ x ∈ K, .ofReal (w x) < u n x + .ofReal ε}
  have up (f g : D) : ∃ w : D, ∀ x ∈ K, max (f.1 x) (g.1 x) ≤ w.1 x := by
    obtain ⟨f, b, i, l⟩ := f
    obtain ⟨g, c, j, l'⟩ := g
    obtain ⟨w, b, t⟩ := (h (max i j)).exists_between k (upper (b.continuousOn.sup c.continuousOn)) p fun x e => by
      rw [ENNReal.ofReal_max, (m x e).map_max, ← max_add_add_right]; exact max_lt_max (l x e) (l' x e)
    exact ⟨⟨w, b.isContinuousPotential₂, _, fun x e => (t x e).2⟩, fun x e => (ENNReal.ofReal_lt_ofReal_iff'.1 (t x e).1).1.le⟩
  choose up le using up
  obtain ⟨δ, -, d, e⟩ := exists_margins p
  choose f c t using fun n i => h n _ (d i).1
  have lt (n i j x) (m : x ∈ K) : .ofReal (f n i j x) < u n x + .ofReal ε := by
    by_cases z : u n x = ∞
    · simp [z]
    exact ((le_iSup _ j).trans (t n i x m).2.le).trans_lt (ENNReal.add_lt_add_left z ((ENNReal.ofReal_lt_ofReal_iff p).2 (d i).2))
  obtain ⟨σ, onto⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  let g (r) : D := ⟨f (σ r).1 (σ r).2.1 (σ r).2.2, c _ _ _, _, lt _ _ _⟩
  let w (r : ℕ) : D := r.rec (g 0) fun r w => up w (g r)
  refine ⟨fun r => (w r).1, fun r => (w r).2.1, fun x m => ⟨monotone_nat_of_le_succ fun r => le_of_max_le_left (le _ _ x m),
    le_antisymm (iSup_le fun r => ?_) ?_⟩⟩
  · obtain ⟨n, l⟩ := (w r).2.2
    exact (l x m).le.trans (add_le_add (le_iSup (u · x) n) le_rfl)
  · conv_lhs => rw [← e]
    refine ENNReal.iSup_add_iSup_le fun n i => (t n i x m).2 ▸ iSup_mono' fun j => ?_
    obtain ⟨r, e⟩ := onto (n, i, j)
    exact ⟨r + 1, ENNReal.ofReal_le_ofReal (le_trans (by simp [g, e]) (le_of_max_le_right (le (w r) (g r) x m)))⟩

theorem of_approx (k : IsClosed K) (h : ∀ ε : ℝ, 0 < ε → ∃ w, IsPot K w ∧ ∀ x ∈ K, u x ≤ w x + .ofReal ε ∧ w x ≤ u x + .ofReal ε) : IsPot K u := by
  refine of_add fun ε p => ?_
  obtain ⟨δ, m, d, e⟩ := exists_margins p
  have (n : ℕ) : ∃ w, IsPot K w ∧ ∀ x ∈ K, u x + .ofReal (δ n) ≤ w x ∧ w x ≤ u x + .ofReal (δ (n + 1)) := by
    have q := sub_pos.2 (m n.lt_add_one)
    obtain ⟨w, b, l⟩ := h _ (half_pos q)
    refine ⟨_, (b.add (.const (.ofReal ((δ (n + 1) - δ n) / 2)))).add (.const (.ofReal (δ n))), fun x m => ⟨by grw [(l x m).1], ?_⟩⟩
    grw [(l x m).2, Potential.add_halves q, add_assoc, ← ENNReal.ofReal_add q.le (d n).1.le, sub_add_cancel]
  choose w b l using this
  refine (IsPot.iSup k b fun x m => monotone_nat_of_le_succ fun n => (l n x m).2.trans (l _ x m).1).congr fun x m => ?_
  simp only [← e, ENNReal.add_iSup]
  exact (iSup_mono' fun n => ⟨n + 1, (l n x m).2⟩).antisymm (iSup_mono fun n => (l n x m).1)

theorem of_pos {t : Pt R → ℝ≥0∞} (k : IsClosed K) (d : IsPot K t) (h : IsPot {x ∈ K | 0 < t x} u) : IsPot K ({x | 0 < t x}.indicator u) := by
  have top : IsPot K fun x => ∞ * t x := by
    simpa only [← ENNReal.iSup_mul, ENNReal.iSup_natCast] using
      IsPot.iSup k (fun n => d.const_mul (ENNReal.natCast_ne_top n)) fun x _ _ _ l => by dsimp; gcongr
  refine of_approx k fun ε p => ?_
  obtain ⟨f, c, e⟩ := h ε p
  have (n : ℕ) : IsPot K ({x | 0 < t x}.indicator fun x => .ofReal (f n x)) := of_approx k fun δ q => by
    obtain ⟨w, b, l⟩ := exists_basic (c n) q
    refine ⟨_, b.isContinuousPotential₂.isPot.min top, fun x m => ?_⟩
    obtain z | z := eq_zero_or_pos (t x)
    · simp [z]
    simpa [z, z.ne'] using And.intro (le_add_right (c := .ofReal δ) (ENNReal.ofReal_le_ofReal (l x ⟨m, z⟩).1))
      ((ENNReal.ofReal_le_ofReal (l x ⟨m, z⟩).2).trans ENNReal.ofReal_add_le)
  refine ⟨_, IsPot.iSup k this fun x m => ?_, fun x m => ?_⟩ <;> by_cases z : 0 < t x
  · simpa [z] using ofReal_mono (e x ⟨m, z⟩).1
  · simp [z, monotone_const]
  · simp [z, (e x ⟨m, z⟩).2, add_assoc]
  · simp [z]

theorem exists_seq [HasConst R] (h : IsPot K u) (k : Pt.Anchored K') (l : K ⊆ K') (p : 0 < ε) : ∃ a : ℕ → R,
    (∀ n, ∃ C, ∀ x ∈ K', Within 0 C (x (a n))) ∧ (∀ n, ∃ δ > 0, ∀ x ∈ K, x.len (a n) + .ofReal δ ≤ x.len (a (n + 1))) ∧
      ∀ x ∈ K, ⨆ n, x.len (a n) = u x + .ofReal ε := by
  obtain ⟨δ, i, d, e⟩ := exists_margins (half_pos p)
  obtain ⟨f, c, t⟩ := h _ (half_pos p)
  have q (n : ℕ) := half_pos (sub_pos.2 (i n.lt_add_one))
  choose a C w l using fun n => ((c n).add (.const (d n).1.le)).exists_len k l (q n)
  have step (n x) (m : x ∈ K) : x.len (a n) + .ofReal ((δ (n + 1) - δ n) / 2) ≤ .ofReal (f (n + 1) x + δ (n + 1)) := by
    grw [(l n x m).2, ← ENNReal.ofReal_add (by linarith [(c n).nonneg m, (d n).1, q n]) (q n).le]
    exact ENNReal.ofReal_le_ofReal (by linarith [(t x m).1 n.lt_add_one.le])
  refine ⟨a, fun n => ⟨_, w n⟩, fun n => ⟨_, q n, fun x m => (step n x m).trans (l _ x m).1⟩, fun x m => ?_⟩
  rw [← Potential.add_halves p, ← (t x m).2, ← e, ENNReal.iSup_add_iSup_of_monotone (ofReal_mono (t x m).1) (ofReal_mono i.monotone)]
  simp only [← ENNReal.ofReal_add ((c _).nonneg m) (d _).1.le]
  exact (iSup_mono' fun n => ⟨n + 1, le_self_add.trans (step n x m)⟩).antisymm (iSup_mono fun n => (l n x m).1)

end IsPot
end QuaternionForms
