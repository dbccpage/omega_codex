import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.Defs

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι α : Type} [Fintype ι] (𝓕 : Varieties Ω ι) (W : ∀ n, Sys (Ω n)) (κ : I → ℝ)

def Retains (c : ℝ) : Prop := ∀ ⦃K : ∀ n, Sys (Ω n)⦄ ⦃σ γ : ℝ⦄,
  (∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (W n) ∧ (W n).size - (K n).size ≤ γ * κ n * (W n).rank) →
    Tendsto (fun n => (K n).rank / (W n).rank) 𝓕.𝒰 (𝓝 σ) → c ≤ σ * 𝓕.hull K c + γ

structure Counted : Prop extends Level 𝓕 W where
  unit (n) : 0 < κ n
  retains : Retains 𝓕 W κ (NS.cls 𝓕 W).vol
  hullInLeVol (Λ : ℕ) : 𝓕.hullIn W κ Λ ≤ (NS.cls 𝓕 W).vol

variable {𝓕 W κ} [∀ n, Complete (Ω n)] {X : ∀ n, Sys (Ω n)} {c Λ : ℝ}

theorem exists_retains_iff_forall_eventually (𝓕 : Varieties Ω ι) (c0 : 0 ≤ c) : ∃ P : ℕ × ℕ → ∀ n, Sys (Ω n) → ℝ → Prop, ∀ {W κ}, 𝓕.Over W → (∀ n, 0 < κ n) →
    (Retains 𝓕 W κ c ↔ ∀ j, ∀ᶠ n in 𝓕.𝒰, P j n (W n) (κ n)) := by
  let H (j : ℕ) n (K : Sys (Ω n)) := (𝓕.term n).hull K (fun _ => 1 / (j + 1) * 𝓕.unit n) (c * 𝓕.unit n ^ Fintype.card ι) / 𝓕.unit n ^ Fintype.card ι
  have lim (j : ℕ) {W K : ∀ n, Sys (Ω n)} {σ} (w : 𝓕.Over W) (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (W n))
      (s : Tendsto (fun n => (K n).rank / (W n).rank) 𝓕.𝒰 (𝓝 σ)) : (σ = 0 ∨ 𝓕.Over K) ∧
      Tendsto (fun n => (K n).rank / (W n).rank * H j n (K n)) 𝓕.𝒰 (𝓝 (σ * 𝓕.hullAt K (fun _ => 1 / (j + 1)) c)) := by
    obtain z | o := Ultrafilter.eventually_or.1 (Stable.piece_of_sub w k s).alt
    · obtain rfl : σ = 0 := tendsto_nhds_unique_of_eventuallyEq s tendsto_const_nhds z
      exact ⟨.inl rfl, tendsto_const_nhds.congr' (z.mono fun n z => by simp only [z, zero_mul])⟩
    · exact ⟨.inr o, s.mul (Volume.tendsto_term_hull o (fun _ => by positivity) c0)⟩
  refine ⟨fun j n W κ => ∀ K : Sys _, K.IsSub (𝓕.const n) W → (c - 1 / (j.2 + 1) - K.rank / W.rank * H j.1 n K) * κ * W.rank ≤ W.size - K.size,
    fun {W κ} w p => ⟨fun h j => ?_, fun h K σ γ k s => ?_⟩⟩
  · by_contra no
    simp only [← Ultrafilter.eventually_not, not_forall, exists_prop, not_le] at no
    obtain ⟨K, k⟩ := Filter.skolem.1 no
    have b : ∀ᶠ n in 𝓕.𝒰, (K n).rank / (W n).rank ∈ Set.Icc 0 1 := by
      filter_upwards [k, w] with n k w using ⟨div_nonneg (K n).rank_nonneg w.pos.le, (div_le_one w.pos).2 k.1.rank_le⟩
    have s := 𝓕.tendsto_lim b
    have s0 := (𝓕.lim_mem b).1
    generalize 𝓕.lim _ = σ at s s0
    obtain ⟨o, t⟩ := lim j.1 w (k.mono fun _ k => k.1) s
    have : σ * 𝓕.hull K c ≤ σ * 𝓕.hullAt K (fun _ => 1 / (j.1 + 1)) c :=
      o.elim (by simp [·]) fun o => mul_le_mul_of_nonneg_left (hull_le_hullAt o (fun _ => by positivity) c0) s0
    obtain ⟨γ, lo, hi⟩ : ∃ γ, c - 1 / (j.2 + 1) - σ * 𝓕.hullAt K (fun _ => 1 / (j.1 + 1)) c < γ ∧ γ < c - σ * 𝓕.hull K c :=
      exists_between (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := j.2)])
    refine hi.not_ge (sub_le_iff_le_add'.2 (h ?_ s))
    filter_upwards [k, (t.const_sub _).eventually_le_const lo] with n k l
    have := p n; have := (W n).rank_nonneg
    exact ⟨k.1, k.2.le.trans (by gcongr)⟩
  replace lim (j) := lim j w (k.mono fun _ k => k.1) s
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t : Tendsto (fun j : ℕ => σ * 𝓕.hullAt K (fun _ => 1 / (j + 1)) c) atTop (𝓝 (σ * 𝓕.hull K c)) := (lim 0).1.elim (by simp [·]) fun o =>
    ((tendsto_hullAt o c0).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun _ => z, .of_forall fun _ _ => by positivity⟩)).const_mul σ
  suffices c - 0 - σ * 𝓕.hull K c ≤ γ by linarith
  refine le_of_tendsto' ((z.const_sub c).sub t) fun j => le_of_tendsto ((lim j).2.const_sub _) ?_
  filter_upwards [h (j, j), k, w] with n h k w
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right ((h _ k.1).trans k.2) w.pos) (p n)

theorem Retains.diag {W : ℕ → ∀ n, Sys (Ω n)} {κ : ℕ → I → ℝ} (h : ∀ m, Retains 𝓕 (W m) (κ m) c) (w : ∀ m, 𝓕.Over (W m)) (p : ∀ m n, 0 < κ m n) (c0 : 0 ≤ c) :
    ∀ᶠ k in 𝓕.slow, Retains 𝓕 (fun n => W (k n) n) (fun n => κ (k n) n) c := by
  obtain ⟨P, e⟩ := exists_retains_iff_forall_eventually 𝓕 c0
  filter_upwards [slow_of_eventually (.of_forall w), eventually_countable_forall.2 fun j => slow_of_eventually (.of_forall fun m => (e (w m) (p m)).1 (h m) j)]
    with k o t using (e o fun _ => p ..).2 t

variable [Nonempty ι]

theorem Level.rational (h : Level 𝓕 W) : 𝓕.Rational W := by
  by_contra n
  simpa [NS.cls, cls_of_not n, NS.vol] using h.pos

theorem Level.hull_le (h : Level 𝓕 W) (l : 0 ≤ Λ) : 𝓕.hull W Λ ≤ (NS.cls 𝓕 W).vol := by
  obtain m | m := le_total Λ (NS.cls 𝓕 W).vol
  · exact (price_hull_le_parameter₂ h.rational.over l).trans m
  simpa [volume_eq_vol (.cls W)] using hull_sub_le h.rational h.pos m (h.le.antisymm' (price_hull_le_parameter₂ h.rational.over h.pos.le))

theorem Level.of_covers (h : Level 𝓕 W) (x : 𝓕.Over X) (c : 𝓕.Covers X W) (e : NS.cls 𝓕 X = NS.cls 𝓕 W) : Level 𝓕 X := by
  constructor <;> rw [e]
  exacts [h.pos, h.le.trans (c.hull_le x h.rational.over h.pos.le)]

variable (𝓕) in
structure Padding where
  τ : Type
  late : Filter τ
  [ne : late.NeBot]
  sys : τ → ∀ n, Sys (Ω n)
  κ : τ → I → ℝ
  width : τ → ι → ℝ
  isPad : ∀ᶠ T in late, 𝓕.IsPad (sys T) (κ T) (width T)
  thin (i) : Tendsto (width · i) late (𝓝 0)
  hull {X : _} {Λ : ℝ} : 𝓕.Over X → 0 ≤ Λ → Tendsto (fun T => 𝓕.hullIn (sys T * X) (κ T) Λ) late (𝓝 (𝓕.hull X Λ))

instance : Nonempty (Padding 𝓕) := letI := Classical.decEq ι; ⟨{
  τ := 𝓕.Pad, late := 𝓕.late .univ, sys := (·.sys), κ := (·.κ), width := (·.width), isPad := .of_forall (·.isPad)
  thin i := tendsto_width_free (Finset.mem_univ i)
  hull x l := by simpa [hullOver_univ x l] using tendsto_hullOver .univ x l }⟩

theorem exists_counted [Countable α] {X : α → ∀ n, Sys (Ω n)} (h : ∀ a, Level 𝓕 (X a)) (F : Padding 𝓕) (Q : ℕ → ∀ n, Sys (Ω n) → Prop)
    (q : ∀ m, ∀ᶠ T in F.late, ∀ᶠ n in 𝓕.𝒰, Q m n (F.sys T n)) :
    ∃ T κ, 𝓕.Rational T ∧ NS.cls 𝓕 T = 0 ∧ (∀ a, Counted 𝓕 (T * X a) κ) ∧ ∃ k : I → ℕ, Tendsto k 𝓕.𝒰 atTop ∧ ∀ᶠ n in 𝓕.𝒰, Q (k n) n (T n) := by
  have x (a) := (h a).rational
  have := F.ne
  have t : Tendsto (fun T => (F.width T, fun p : α × ℕ => 𝓕.hullIn (F.sys T * X p.1) (F.κ T) p.2)) F.late (𝓝 (0, fun p => 𝓕.hull (X p.1) p.2)) :=
    (tendsto_pi_nhds.2 F.thin).prodMk_nhds (tendsto_pi_nhds.2 fun p => F.hull (x p.1).over p.2.cast_nonneg)
  obtain ⟨U, b⟩ := (𝓝 ((0 : ι → ℝ), fun p : α × ℕ => 𝓕.hull (X p.1) p.2)).exists_antitone_basis
  choose T pad q m using fun m => (F.isPad.and ((q m).and (t.eventually_mem (b.mem m)))).exists
  replace t := b.tendsto m
  have o (a m) := (pad m).box.even.over.mul (x a).over
  have box := Stable.box_diag (.of_forall fun m => (pad m).box) (b := 0) (tendsto_pi_nhds.1 t.fst_nhds)
  have r (a) := Retains.diag (W := fun m => F.sys (T m) * X a) (κ := fun m => F.κ (T m)) (c := (NS.cls 𝓕 (X a)).vol)
    (fun m _ _ _ k s => (h a).le.trans ((pad m).hull_le_sub (x a).over (h a).pos.le k s)) (o a) (fun m => (pad m).unit_pos) (h a).pos.le
  have f (p : α × ℕ) := Stable.tendsto_diag (fun m => tendsto_hullIn (o p.1 m) (pad m).unit_pos p.2.cast_nonneg) (c := 𝓕.hull (X p.1) p.2) (tendsto_pi_nhds.1 t.snd_nhds p :)
  obtain ⟨k, top, q, box, r, f⟩ := (slow_tendsto.and <| (slow_of_eventually (p := fun m n => Q m n (F.sys (T m) n)) (.of_forall q)).and <| box.and <|
    (eventually_countable_forall.2 r).and (eventually_countable_forall.2 f)).exists
  have v := box.even.rational
  have z : (NS.cls 𝓕 fun n => F.sys (T (k n)) n) = 0 := by simp [NS.cls, Roofs.cls_box (b := 0) box]
  have e (a) := (NS.cls_mul v (x a)).trans (by rw [z, zero_add] : _ = NS.cls 𝓕 (X a))
  have p (n) := (pad (k n)).unit_pos n
  refine ⟨_, _, v, z, fun a => ⟨(h a).of_covers (v.mul (x a)).over (mul_comm (X a) _ ▸ covers_mul (x a).over v.over) (e a), p, e a ▸ r a, fun Λ => ?_⟩, k, top, q⟩
  rw [e, tendsto_nhds_unique (tendsto_hullIn (v.mul (x a)).over p Λ.cast_nonneg) (f (a, Λ))]
  exact (h a).hull_le Λ.cast_nonneg

end RankTwoForms.Hybrid
