import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Mixed

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F₁ F ι : Type} [OpField K] [OpField F₁] [OpField F] [Consts K F₁] [Consts K F] [Consts F₁ F] {d N : ℕ} {n j : ℕ → ℕ} {P P' z z' : ℕ → F} {a ζ ζ' s : ℕ → F₁}
  {D D' D'' : Fin 2 → ℝ} {t u : ℝ}

local notation "x" => emb F₁ F

def Represents (n : ℕ → ℕ) (P : ℕ → F) (a : ℕ → F₁) (P' z : ℕ → F) (ζ : ℕ → F₁) : Prop :=
  ∀ η > 0, ∀ᶠ m in late, od (a m) ∣ ζ m ∧ Close F₁ (η / n m) η {ev (z m) * od (P' m) - od (P m) * x (ζ m)} ∅

def room : Site ↪ Site := GaussianFoundations.TestsBoundedBy.halves.symm.toEmbedding.trans ((GaussianFoundations.TestsBoundedBy.even.sumMap (.refl _)).trans GaussianFoundations.TestsBoundedBy.halves.toEmbedding)

theorem room_even : GaussianFoundations.TestsBoundedBy.even.trans room = GaussianFoundations.TestsBoundedBy.even.trans GaussianFoundations.TestsBoundedBy.even := DFunLike.ext _ _ (by simp [room, GaussianFoundations.TestsBoundedBy.even])
theorem room_odd : GaussianFoundations.TestsBoundedBy.odd.trans room = GaussianFoundations.TestsBoundedBy.odd := DFunLike.ext _ _ (by simp [room, GaussianFoundations.TestsBoundedBy.odd])

theorem disjoint_room : Disjoint (range room) (range (GaussianFoundations.TestsBoundedBy.odd.trans GaussianFoundations.TestsBoundedBy.even)) :=
  disjoint_range_iff.2 (GaussianFoundations.TestsBoundedBy.halves.surjective.forall.2 (by simp [room, GaussianFoundations.TestsBoundedBy.even, GaussianFoundations.TestsBoundedBy.odd]))

namespace Represents

theorem of_eq (h : ∀ᶠ m in late, od (a m) ∣ ζ m ∧ ev (z m) * od (P' m) = od (P m) * x (ζ m)) : Represents n P a P' z ζ := fun η p =>
  h.mono fun m h => ⟨h.1, ((Close.refl ∅).mono (by simp [h.2]) subset_span).weaken (by positivity) p.le⟩

theorem zero : Represents n P a P' 0 0 := of_eq (by simp)

theorem add (h : Represents n P a P' z ζ) (k : Represents n P a P' z' ζ') : Represents n P a P' (z + z') (ζ + ζ') := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with m h k
  refine ⟨h.1.add k.1, ?_⟩
  simpa only [← add_div, add_self_div_two, Pi.add_apply, map_add, add_mul, mul_add, sub_add_sub_comm] using h.2.add k.2

theorem twist (h : Represents n P a P' z ζ) (s : ℕ → F₁) : Represents n P a P' (fun m => ev (z m) * od (x (s m))) fun m => move room (ζ m) * ev (od (s m)) := fun η p =>
  (h η p).mono fun m h => by
    have e (s : F) : moveHom room (ev s) = ev (ev s) := (move_move' ..).trans (room_even ▸ (move_move' ..).symm)
    have o {F : Type} [OpField F] (s : F) : moveHom room (od s) = od s := (move_move' ..).trans (congrArg (move · s) room_odd)
    refine ⟨(o (a m) ▸ map_dvd (moveHom room) h.1).mul_right _, ((Close.move_single room).2 h.2).mono
      (singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨.op (ev (od (s m))), ?_⟩)) subset_span⟩
    rw [map_mul x, map_move room x (by simp)]
    simp only [smul_eq, MulOpposite.unop_op, ← moveHom_apply, map_sub, map_mul, e, o, map_ev, map_oddEmbedding, sub_mul, mul_assoc, (commute_evenEmbedding_oddEmbedding (od _) (P' m)).eq]

end Represents

namespace Tower
variable (X : Tower K F₁ late Unit d) (y : F₁ →ₒ F) (j : ℕ → ℕ) (N : ℕ)

def Spans (u : ℝ) (P : ℕ → F) : Prop := ∀ η > 0, ∀ᶠ m in late, Generates K (X.κ (j m) * N) η (y '' X.pad₁ u m (j m)) (P m)

def Sends (z : ℕ → F) (D D' : Fin 2 → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late, excess K (X.κ (j m) * X.κ i : ℕ) (tens {z m} (X.both y D m (j m) i)) (od '' X.both y D' m (j m) i) ≤ ε

structure IsSlice (t : ℝ) (P : ℕ → F) (a : ℕ → F₁) : Prop where
  spans : X.Spans y j N t P
  const : ∃ c : ℕ → K, (fun m => emb K F₁ (c m)) = a
  fix : ∀ᶠ m in late, a m * a m = a m ∧ P m * x (a m) = P m
  rich : ∀ η > 0, ∀ᶠ m in late, KeepsDimension F₁ (X.κ (j m) * N) (‖a m‖ - η) (P m)
  rank : Tendsto (‖a ·‖) late (𝓝 (X.len (Function.const _ t) / N))

variable {X y j N}

theorem Sends.zero : X.Sends y j 0 D D' := fun _ p => .of_forall fun _ => .of_forall fun _ => (excess_eq_zero (tens_subset.2 (by simp))).trans_le p.le

theorem Sends.one : X.Sends y j 1 D D := fun _ p => .of_forall fun _ => .of_forall fun _ => (excess_eq_zero (one_tens.le.trans subset_span)).trans_le p.le

theorem Sends.add (h : X.Sends y j z D D') (k : X.Sends y j z' D D') : X.Sends y j (z + z') D D' := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with m h k
  filter_upwards [h, k] with i h k
  refine (excess_le_of_span (tens_subset.2 ?_) subset_span).trans ((excess_union ..).trans ((add_le_add h k).trans (by simp)))
  rintro _ rfl s i
  rw [Pi.add_apply, map_add, add_mul]; exact add_mem (subset_span (.inl (mul_mem_tens rfl i))) (subset_span (.inr (mul_mem_tens rfl i)))

theorem Sends.mul (h : X.Sends y j z D' D'') (k : X.Sends y j z' D D') : X.Sends y j (z * z') D D'' := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with m h k
  filter_upwards [h, k] with i h k
  replace k := (excess_lmul (ev (z m)) ..).trans k
  rw [← tens_single, tens_single (z' m), image_image] at k
  simp only [← mul_assoc, ← map_mul, ← tens_single] at k
  exact (excess_triangle ..).trans ((add_le_add k h).trans (by simp))

end Tower

namespace IsSquare
variable [NeZero d] {y : F₁ →ₒ F} (h : IsSquare K y) (X : Tower K F₁ late Unit d)
include h

theorem small (u) : ∀ᶠ j in fast, ∀ ε > 0, ∀ᶠ m in late, Close K ε (X.κ (j m) * (X.len (const _ u) + ε)) (y '' X.pad₁ u m (j m)) ∅ :=
  eventually_fast (p := fun ε m j => Close K ε (X.κ j * (_ + ε)) (y '' X.pad₁ u m j) ∅) (fun _ p =>
    (eventually_pair_iff_eventually_eventually.1 (stable_close (X.stable_real _) (X.len_nonneg _) p)).mono fun _ k => k.mono fun _ k =>
      image_empty y ▸ ((Close.move_iff _ (X.finite ..)).1 k).hom y h.y_emb) fun _ _ _ _ l k => k.wider l

theorem sends_snd (u) : ∀ᶠ j in fast, ∀ (s : ℕ → F₁) (b T), UltraPower.mk late s ∈ X.𝒜 (const _ b) → X.Sends y j (x <| s ·) ![u, T] ![u, b + T] := by
  refine (h.small X u).mono fun j dim s b T mem ε p => ?_
  obtain ⟨η, q, small⟩ : ∃ η > 0, (X.len (const _ u) + η) * η + (η + η) < ε := ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).exists_gt
  have := (X.Rk_le_iff (ι := Unit) (ι' := Unit) (s := fun _ => s) (s' := fun _ => 1) (t := fun _ => const _ T) (t' := fun _ => const _ (b + T)) le_rfl).1
    (by rw [X.image_unit, X.image_unit, map_one, X.im_one]; exact (Rk.eq_zero (X.mem_𝒜.1 mem _)).trans_le zero_le) η q
  filter_upwards [this, dim η q] with m l dim
  refine l.mono fun i l => le_trans ?_ small.le
  have := ((l.hom x h.x_emb).tens dim).comm
  simp only [Tower.row, iUnion_const, image_tens, image_singleton, Pi.one_apply, map_one] at this
  rw [← one_tens, excess_comm, excess_assoc]
  obtain ⟨g, e₁, e₂, e₃⟩ := exists_swap (GaussianFoundations.TestsBoundedBy.even.trans GaussianFoundations.TestsBoundedBy.odd) (GaussianFoundations.TestsBoundedBy.odd.trans GaussianFoundations.TestsBoundedBy.odd) fun _ _ =>
    GaussianFoundations.TestsBoundedBy.odd.injective.ne (even_ne_odd _ _)
  have eq (A B C : Set F) : (g • ·) '' tens A (tens B C) = tens A (tens C B) := by
    have a (s : F) : g • od (ev s) = od (od s) := by simp only [ev, od, moveHom_apply, move_move']; exact smul_move e₁ _
    have b (s : F) : g • od (od s) = od (ev s) := by simp only [ev, od, moveHom_apply, move_move']; exact smul_move e₂ _
    have c (s : F) : g • ev s = ev s := smul_move (fun s => e₃ (GaussianFoundations.TestsBoundedBy.even s) (fun _ => (even_ne_odd _ _).symm) fun _ => (even_ne_odd _ _).symm) _
    ext z
    simp only [mem_image, mem_tens]
    constructor
    · rintro ⟨_, ⟨s, k, _, ⟨t, l, u, m, rfl⟩, rfl⟩, rfl⟩; exact ⟨s, k, _, ⟨u, m, t, l, commute_evenEmbedding_oddEmbedding ..⟩, by simp only [map_mul, smul_mul', a, b, c]⟩
    · rintro ⟨s, k, _, ⟨u, m, t, l, rfl⟩, rfl⟩; exact ⟨_, ⟨s, k, _, ⟨t, l, u, m, commute_evenEmbedding_oddEmbedding ..⟩, rfl⟩, by simp only [map_mul, smul_mul', a, b, c]⟩
  replace this := this.copy g
  rw [eq, eq] at this
  exact Close.excess (this.weaken le_rfl (by push_cast; linarith)) (by have := X.len_nonneg (const _ u); positivity)

theorem exists_spans (l : X.len (const _ u) < N) : ∀ᶠ j in fast, ∃ (P : ℕ → F) (a : ℕ → K), X.Spans y j N u P ∧
    ∀ η > 0, ∀ᶠ m in late, a m * a m = a m ∧ P m * emb K F (a m) = P m ∧ ‖a m‖ ≤ X.len (const _ u) / N + η := by
  have pos := (X.len_nonneg _).trans_lt l
  refine (h.small X u).mono fun j dim => ?_
  obtain ⟨z, k⟩ := exists_diagonal (α := F × K) (p := fun η m z => Generates K (X.κ (j m) * N) η (y '' X.pad₁ u m (j m)) z.1 ∧
      z.2 * z.2 = z.2 ∧ z.1 * emb K F z.2 = z.1 ∧ ‖z.2‖ ≤ X.len (const _ u) / N + η) (fun ε p => by
    obtain ⟨η, q, s₁, s₂⟩ : ∃ η > 0, η < ε ∧ (X.len (const _ u) + η) / N < min 1 (X.len (const _ u) / N + ε) :=
      ((eventually_lt_nhds p).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa [p, div_lt_one pos]))).exists_gt
    refine (dim η q).mono fun m k => Prod.exists.2 <| exists_generates (k.weaken s₁.le (le_of_eq ?_)) (mul_pos (X.κ_pos _) (Nat.cast_pos.1 pos))
      ((X.finite ..).image _) (lt_min_iff.1 s₂).1.le (lt_min_iff.1 s₂).2
    push_cast; field_simp) fun _ _ _ _ l k => ⟨k.1.weaken l, k.2.1, k.2.2.1, by linarith [k.2.2.2]⟩
  exact ⟨(z · |>.1), (z · |>.2), fun η p => (k η p).mono fun _ => And.left, fun η p => (k η p).mono fun _ => And.right⟩

theorem exists_slice (l : X.len (const _ t) < N) : ∀ᶠ j in fast, ∃ P a, X.IsSlice y j N t P a := by
  have pos := (X.len_nonneg _).trans_lt l
  have low := eventually_fast (p := fun ε m j => X.len (const _ t) / N - ε ≤ excess F₁ (X.κ j * N : ℕ) (y '' X.pad₁ t m j) ∅) (fun ε p =>
    (eventually_pair_iff_eventually_eventually.1 ((X.stable_real (const _ t) N pos).eventually_const_le ((sub_lt_self _ p).trans_le (le_min ((div_le_one pos).2 l.le) le_rfl)))).mono
      fun m k => k.mono fun j k => k.trans <| le_of_eq_of_le (by simpa using excess_image_oddEmbedding (K := K) (X.finite _ j) finite_empty) <|
        h.le _ (X.finite ..) _ (by have := X.κ_pos j; push_cast; positivity)) fun _ _ _ _ _ _ => by linarith
  filter_upwards [h.exists_spans X l, low] with j ⟨P, a, gen, k⟩ low
  have rich (η) (p : 0 < η) : ∀ᶠ m in late, KeepsDimension F₁ (X.κ (j m) * N) (X.len (const _ t) / N - η) (P m) := by
    filter_upwards [gen _ (half_pos p), low _ (half_pos p)] with m gen low δ r k
    linarith [gen.rich h.x_emb (mul_pos (X.κ_pos _) (Nat.cast_pos.1 pos)) ((X.finite ..).image _) k]
  refine ⟨P, _, gen, ⟨a, rfl⟩, (k 1 one_pos).mono fun m k => by simp only [← map_mul, h.x_emb, k, and_self], fun η p => ?_, Metric.tendsto_nhds.2 fun η p => ?_⟩
  all_goals filter_upwards [k _ (half_pos p), rich _ (half_pos p)] with m k rich; rw [show ‖emb K F₁ (a m)‖ = ‖a m‖ by simp]
  · intro δ r c; linarith [rich c, k.2.2]
  · have := Close.mul_const (K := K) (P m) (a m)
    rw [k.2.1] at this
    exact abs_sub_lt_iff.2 ⟨by linarith [k.2.2], by linarith [rich (this.extend h.x_emb)]⟩

variable [Serves K F] {X} {X₂ : Tower K F late (Fin 2) d} (down : (h.mixed X).Above X₂) (mem : UltraPower.mk late z ∈ X₂.𝒜 D)
include down mem

theorem sends (D') : ∀ᶠ j in fast, X.Sends y j z D' (D + D') :=
  eventually_fast (fun _ => h.keeps down mem D') fun _ _ _ _ l k => k.mono fun _ k => k.trans l

theorem exists_represents (p : 0 < t) (pos : 0 < N) : ∀ᶠ j in fast, ∀ P a P', X.IsSlice y j N t P a → X.Spans y j N (t - D 0) P' →
    ∃ ζ, Represents (fun m => X.κ (j m) * N) P a P' z ζ := by
  refine (eventually_fast (fun _ => h.keeps_over down mem p) fun _ _ _ _ l k => k.trans l).mono fun j keeps P a P' slice gen =>
    exists_diagonal (p := fun η m ζ => od (a m) ∣ ζ ∧ Close F₁ (η / (X.κ (j m) * N : ℕ)) η {ev (z m) * od (P' m) - od (P m) * x ζ} ∅) (fun η q => ?_)
      fun _ _ _ _ l k => ⟨k.1, k.2.weaken (by gcongr) l⟩
  have q := half_pos q
  filter_upwards [gen _ q, slice.spans _ q, slice.fix, keeps _ (half_pos q)] with m gen gen' fix keeps
  obtain ⟨ζ, k⟩ := gen.exists_rep h.x_emb gen' (mul_pos (X.κ_pos _) pos) q <| (Close.of_excess (Nat.cast_nonneg _) (keeps.trans_lt (half_lt_self q))).weaken le_rfl <| by
    gcongr; exact Nat.le_mul_of_pos_right _ pos
  refine ⟨od (a m) * ζ, dvd_mul_right .., ?_⟩
  rw [map_mul, map_oddEmbedding, ← mul_assoc, ← map_mul od, fix.2]
  rwa [mul_div_cancel₀ _ two_ne_zero] at k

end IsSquare
end FormsAsCovers.Blur.True
