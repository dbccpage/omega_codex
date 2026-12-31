import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.InteriorLengthsOffset
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.RemainderRank

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Fine
open RamanujanBound Transport Filter Topology QuaternionForms Robustness.Inner InteriorAlongRays Set
open Grand.Limit (Divisors IsConvex)
variable {P ι : Type} [Divisors P] {d K : ℕ} {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {B D h u α α₀ : Degs C} {x y z a δ w k : ℝ}

theorem eventually_each {β : Type} {l : Filter ι} {Φ : ι → β → Prop} (k : ∀ y : ι → β, ∀ᶠ i in l, Φ i (y i)) : ∀ᶠ i in l, ∀ y, Φ i y := by
  cases isEmpty_or_nonempty β; · simp
  choose! y h using fun i => (not_forall (p := Φ i)).1
  exact (k y).mono fun i k => not_not.1 (h i · k)

theorem within_of (edge : Slight 𝒰 C fun i => -(C i).e.1) (cv : ∀ᶠ i in 𝒰, IsConvex (D i).1) (s : Slight 𝒰 C fun i => |(D i).1 - ((B i).1 + a • (C i).e.1)| - x • (C i).e.1)
    (lo : y ≤ a - x := by linarith) (hi : a + x ≤ z := by linarith) : Inner.Within 𝒰 C B y z D := by
  refine ⟨cv, (s.add (edge.smul (sub_nonneg.2 lo))).le fun i v => ?_, (s.add (edge.smul (sub_nonneg.2 hi))).le fun i v => ?_⟩ <;> dsimp
  · linarith only [neg_abs_le ((D i).1 v - ((B i).1 v + a * (C i).e.1 v))]
  · linarith only [le_abs_self ((D i).1 v - ((B i).1 v + a * (C i).e.1 v))]

variable (𝒰 C) in
structure IsAimed (δ x : ℝ) (h u α α₀ : Degs C) : Prop where
  pos : 0 < x
  small : δ ≤ 32⁻¹
  ample (i : ι) : IsAmple (C i).A (h i)
  flat (i : ι) : Dom (C i).A 0 (h i - u i)
  close : Close 𝒰 C x (C · |>.q) u
  dom : ∀ᶠ i in 𝒰, Dom (C i).A (δ • h i) (α i) ∧ Dom (C i).A ((32⁻¹ : ℝ) • (C i).q) (α₀ i)
  slight : Slight 𝒰 C fun i => |(α i).1 - (α₀ i).1| - x • (C i).e.1

abbrev centre (h u α₀ : Degs C) (t : ι → ℝ) : Degs C := fun i => t i • ((C i).q + (h i - u i)) + α₀ i

namespace IsAimed
variable (r : IsAimed 𝒰 C δ x h u α α₀) {t : ι → ℝ} {n : ℝ} (m : ∀ i, t i ∈ Icc 16⁻¹ n)
include r m

theorem win : ∀ᶠ i in 𝒰, (C i).InNefDegreeRange (t i - 32⁻¹) (n + 1) (centre h u α₀ t i) := r.dom.mono fun i k =>
  ⟨mem_of_eq_of_mem (by module) (add_mem k.2.1 (flat_nef (r.flat i) (t i))), mem_of_eq_of_mem (by module) (add_mem (add_mem k.2.2 (flat_nef (r.flat i) (-t i)))
    (add_mem ((C i).A.nef.smul_mem (show 0 ≤ n + 1 by linarith [(m i).1, (m i).2]) (C i).q_le) ((C i).A.nef.smul_mem (show 0 ≤ n + 1 - t i - 32⁻¹ by linarith [(m i).2]) (C i).q_nef)))⟩

theorem nef : ∀ᶠ i in 𝒰, t i • h i + α i ∈ (C i).A.nef := r.dom.mono fun i k => (k.1.of_le (y := t i) (r.ample i).nef (by linarith [r.small, (m i).1])).1

variable (edge : Slight 𝒰 C fun i => -(C i).e.1)
include edge

theorem near : Slight 𝒰 C fun i => |(t i • h i + α i).1 - (centre h u α₀ t i).1| - ((n + 1) * x) • (C i).e.1 := by
  have z (i) : 0 ≤ t i := le_trans (by simp) (m i).1
  have n0 : 0 ≤ n := 𝒰.1.nonempty_of_neBot.elim fun i => (z i).trans (m i).2
  refine ((r.close.abs₀.smul n0).add r.slight).le fun i v => ?_
  have := abs_add_le (t i * ((u i).1 v - (C i).q.1 v)) ((α i).1 v - (α₀ i).1 v)
  rw [abs_mul, abs_of_nonneg (z i)] at this
  dsimp
  linarith only [this, mul_le_mul_of_nonneg_right (m i).2 (abs_nonneg ((u i).1 v - (C i).q.1 v)), congrArg abs
    (show t i * (h i).1 v + (α i).1 v - (t i * ((C i).q.1 v + ((h i).1 v - (u i).1 v)) + (α₀ i).1 v) = t i * ((u i).1 v - (C i).q.1 v) + ((α i).1 v - (α₀ i).1 v) by ring)]

theorem isCell (long : n + 2 ≤ K) (a0 : 0 ≤ a) (l : (n + 1) * x ≤ y) :
    IsCell 𝒰 C K 32⁻¹ 0 a y (centre h u α₀ t) (fun i => t i • h i + α i) fun i => t i • h i + α i + a • (C i).e :=
  ⟨(r.win m).mono fun i k => k.mono (by linarith [(m i).1]), within_of (a := 0) (x := (n + 1) * x) edge (r.nef m) (by simpa using r.near m edge),
    within_of (a := a) (x := (n + 1) * x) edge ((r.nef m).mono fun i k => (add_mem k ((C i).A.nef.smul_mem a0 (C i).e_nef) :))
      (by simpa only [Submodule.coe_add _ (a • _), Submodule.coe_smul a, add_sub_add_right_eq_sub] using r.near m edge)⟩

end IsAimed

noncomputable abbrev halved (C : Inner.Cover X) : Inner.Cover X := { C with
  q := (2⁻¹ : ℝ) • C.q
  e := (2⁻¹ : ℝ) • C.e
  nonneg := smul_nonneg (by simp) C.nonneg
  e_nef := C.A.nef.smul_mem (by simp) C.e_nef
  e_le := mem_of_eq_of_mem (smul_sub ..).symm (C.A.nef.smul_mem (by simp) C.e_le)
  q_le := mem_of_eq_of_mem (by module) (add_mem C.q_le (C.A.nef.smul_mem (by simp : (0 : ℝ) ≤ 2⁻¹) C.q_nef)) }

theorem slight_halved {v} (s : Slight 𝒰 C v) : Slight 𝒰 (halved <| C ·) v := fun θ z => (s (θ * 2⁻¹) (by positivity)).mono fun _ k => by rwa [mul_smul] at k

theorem based_halved (b : Based 𝒰 C x (w * 2⁻¹) k B D) : Based 𝒰 (halved <| C ·) (x * 2) w k B D :=
  ⟨b.1.mono fun i m => ⟨mul_smul w 2⁻¹ (C i).q ▸ m.1, m.2⟩, b.2, slight_halved (b.3.le fun _ _ => by simp [smul_smul])⟩

theorem isInner_halved (s : IsInner K δ a 𝒰 C) (l : δ ≤ 32⁻¹) : IsInner K (2 * δ) (2 * a) 𝒰 (halved <| C ·) := by
  have := s.pos; have := s.nonneg; have := s.le
  have win {i k D} (m : (halved (C i)).InNefDegreeRange 0 k D) : (C i).InNefDegreeRange 0 k D := ⟨by simpa using m.nef le_rfl, m.2⟩
  have image (i D x) : (halved (C i)).image D x = (C i).image D (x * 2⁻¹) := by simp only [Cover.image, mul_smul]
  refine ⟨IsCover.mono (η := δ) ⟨s.pos, s.fits.mono fun i f => ⟨fun _ m => ?_, fun _ _ _ m m' => ?_, fun _ _ _ l m m' => f.later l (win m) (win m'), fun _ m => f.flaw (win m)⟩,
    slight_halved ((s.edge.smul (x := 2⁻¹) (by simp)).le fun _ _ => by simp), ?_⟩ (by linarith), by linarith, by linarith, by linarith, s.flat.mono fun i f D m u x v y => ?_⟩
  · rw [image, zero_mul]; exact f.le (win m)
  · rw [image, image, zero_mul]; exact f.step (win m) (win m')
  · refine (s.steady.and self_mem_nhdsWithin).mono fun θ k => k.1.mono fun i l D m => (Rk.mono_left ((C i).row_mono _ fun v => ?_)).trans (l D (win m))
    have := mul_nonneg (le_of_lt k.2) ((C i).nonneg v)
    dsimp at this ⊢; linarith only [this]
  rw [image, image]
  linarith [f (win m) (u * 2⁻¹) ⟨by linarith [x.1], by linarith [x.2]⟩ (v * 2⁻¹) ⟨by linarith [y.1], by linarith [y.2]⟩]

variable (X K)

set_option maxHeartbeats 1000000 in
theorem exists_flaws [NeZero d] : ∃ Λ > 0, ∃ s, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {δ a x n : ℝ} {h u α α₀ : Degs C} (r : IsAimed 𝒰 C δ x h u α α₀),
    IsInner K δ a 𝒰 C → 1 ≤ n → n + 1 + room d 1 ≤ K → 4 * (K * x) ≤ a →
    ∀ᶠ i in 𝒰, ∀ t ∈ Icc (1 / 2) n, ∀ M ∈ [(C i).inner a, (C i).quot a], Ranks.koszulHomologyLength₃ (r.ample i).axes M (t • h i + α i) ≤ Λ * δ ∧ len (M.obj (t • h i + α i)) ≤ s := by
  obtain ⟨⟨Λ, _, s, -, k⟩, Λ', -, s', -, k'⟩ := And.intro (exists_inner K X 1) (exists_quot K X 1)
  refine ⟨max Λ Λ' * 2, by positivity, max s s', fun {ι 𝒰 C δ a x n h u α α₀} r inner one long narrow => eventually_icc (by linarith) fun t m => ?_⟩
  have m' (i) : t i ∈ Icc 16⁻¹ n := (m i).imp_left (le_trans (by norm_num))
  have ray : Based 𝒰 C x (0 * 2⁻¹) (1 : ℕ) (fun i => (C i).q + (h i - u i)) h := based_of_slight (k' := 1) (.of_forall fun i => ⟨by simpa using add_mem (C i).q_nef (flat_nef (r.flat i) 1),
    mem_of_eq_of_mem (by module) (add_mem (C i).q_le (flat_nef (r.flat i) (-1)))⟩) (.of_forall (r.ample · |>.nef)) zero_le_one (by simp) (r.close.abs₀.le fun _ _ => by dsimp; clear * -; grind)
  have row : Based 𝒰 C x (2⁻¹ * 2⁻¹) (n + 1) (centre h u α₀ t) fun i => t i • h i + α i := based_of_slight (k' := n + 1) ((r.win m').mono fun i w => w.mono (by linarith [(m i).1]))
    (r.nef m') (by linarith) le_rfl (by simpa only [mul_smul] using r.near m' inner.edge)
  have x0 : 0 ≤ x * 2 := by linarith [r.pos]
  have := inner.pos
  filter_upwards [k (C := (halved <| C ·)) r.ample (isInner_halved inner r.small) x0 (by linarith) (based_halved ray) (based_halved row) (by linarith) long,
    k' (C := (halved <| C ·)) r.ample (isInner_halved inner r.small) x0 (by linarith) (based_halved ray) (based_halved row) (by linarith) long] with i k k'
  have eq : (2 * a) • (2⁻¹ : ℝ) • (C i).e = a • (C i).e := by module
  rw [show (halved (C i)).inner (2 * a) = (C i).inner a from congrArg (fun e => (C i).Γ.sp (shift (C i).Rel e)) eq] at k
  rw [show (halved (C i)).quot (2 * a) = (C i).quot a from congrArg (fun e => (C i).Γ.sp (shift (C i).Rel e ⊔ (C i).Rel)) eq] at k'
  rw [mul_assoc, List.forall_mem_cons, List.forall_mem_singleton]
  exact ⟨k.imp (·.trans (by gcongr; simp)) le_max_of_le_left, k'.imp (·.trans (by gcongr; simp)) le_max_of_le_right⟩

theorem exists_eventually_rank_row_le : ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {δ a x n : ℝ} {h u α α₀ : Degs C}, IsAimed 𝒰 C δ x h u α α₀ → IsInner K δ a 𝒰 C →
    n + 2 ≤ K → (n + 1) * x ≤ a / 2 → ∀ᶠ i in 𝒰, ∀ t : Icc 16⁻¹ n, Rk ((C i).Rel.row (t.1 • h i + α i)) ((C i).Rel.row (t.1 • h i + α i + a • (C i).e)) ≤ .ofReal (Λ * δ) :=
  (exists_nested X K).imp fun Λ => .imp_right fun k _ _ C _ a _ _ h u _ α₀ r inner long narrow => eventually_each fun t => by
    have := inner.nonneg; have := inner.le; have := r.small
    have c := r.isCell (K := K) (t · |>.2) inner.edge long inner.nonneg narrow
    refine (k (w := 32⁻¹) (B := fun i => centre h u α₀ (t ·) i + (a / 2) • (C i).e) inner.toIsCover (by simp)
      ((c.1.mono fun _ w => (w.shift (x := a / 2) (by positivity)).mono).and (c.2.1.and c.3.1)) c.2.3 (c.3.2.le fun _ _ => by dsimp; linarith only)).mono fun _ => And.right

theorem exists_level : ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {δ a : ℝ}, IsInner K δ a 𝒰 C → δ ≤ 32⁻¹ →
    IsPlateau 𝒰 C K Λ (2 * (Λ + 1) * δ) 32⁻¹ 0 a (a / 4) := (exists_cells X K).imp fun Λ ⟨p, k⟩ => ⟨p, fun h l => by
  have := h.nonneg; have := h.le; have := h.pos
  exact k h.toIsCover (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith) (h.flat.mono fun _ f => f.mono (l := by nlinarith))⟩

theorem exists_dense : ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {δ a x n ξ : ℝ} {h u α α₀ : Degs C}, IsInner K δ a 𝒰 C → IsAimed 𝒰 C δ x h u α α₀ →
    n + 3 ≤ K → (n + 2) * x ≤ a / 4 → ξ ∈ Icc 0 δ → (∀ i, 0 ≤ (h i).1) → Slight 𝒰 C (fun i => ξ • ((h i).1 - (C i).q.1) - x • (C i).e.1) →
    (∀ᶠ i in 𝒰, ∀ D, (C i).InNefDegreeRange 0 K D → Lies δ ((C i).Γ.row D ⊓ (C i).Rel.row (D + ξ • (C i).q)) ((C i).Rel.row D)) →
    ∀ᶠ i in 𝒰, ∀ ⦃s t : ℝ⦄, 16⁻¹ ≤ s → t ∈ Icc s (s + ξ) → t ≤ n → letI G (t : ℝ) := (C i).Γ.row (t • h i + α i); letI N (t : ℝ) := (C i).Rel.row (t • h i + α i + a • (C i).e)
      Lies (Λ * δ) (G t) (G s ⊔ N t) ∧ Lies (Λ * δ) (G s ⊓ N t) (N s) := by
  obtain ⟨⟨Λ, _, level⟩, L, _, nested⟩ := And.intro (exists_level K X) (exists_nested X K)
  refine ⟨5 * Λ + 2 * L + 5, by positivity, fun {ι 𝒰 C δ a x n ξ h u α α₀} inner r long narrow mξ up under kernel => ?_⟩
  refine (eventually_each (β := {p : ℝ × ℝ // 16⁻¹ ≤ p.1 ∧ p.2 ∈ Icc p.1 (p.1 + ξ) ∧ p.2 ≤ n}) (Φ := fun i p =>
    letI G (t : ℝ) := (C i).Γ.row (t • h i + α i); letI N (t : ℝ) := (C i).Rel.row (t • h i + α i + a • (C i).e)
    Lies ((5 * Λ + 2 * L + 5) * δ) (G p.1.2) (G p.1.1 ⊔ N p.1.2) ∧ Lies ((5 * Λ + 2 * L + 5) * δ) (G p.1.1 ⊓ N p.1.2) (N p.1.1)) fun p => ?_).mono fun i k s t x y z => k ⟨(s, t), x, y, z⟩
  have a0 := inner.nonneg; have := inner.le; have := r.small; have δ0 := inner.pos
  have m₁ (i) : (p i).1.1 ∈ Icc 16⁻¹ n := ⟨(p i).2.1, (p i).2.2.1.1.trans (p i).2.2.2⟩
  have m₂ (i) : (p i).1.2 ∈ Icc 16⁻¹ n := ⟨(p i).2.1.trans (p i).2.2.1.1, (p i).2.2.2⟩
  have c₁ := r.isCell (K := K) (y := a / 4) m₁ inner.edge (by linarith) a0 (by linarith [r.pos])
  have c₂ := r.isCell (K := K) (y := a / 4) m₂ inner.edge (by linarith) a0 (by linarith [r.pos])
  let T : Degs C := fun i => centre h u α₀ (p · |>.1.1) i + (a + a / 4) • (C i).e
  have win : ∀ᶠ i in 𝒰, (C i).InNefDegreeRange 32⁻¹ (K - 1) (T i) := (r.win m₁).mono fun i k => (k.shift (x := a + a / 4) (by positivity)).mono (by linarith [(m₁ i).1])
  have win' : ∀ᶠ i in 𝒰, (C i).InNefDegreeRange 32⁻¹ K (T i + ξ • (C i).q) := win.mono fun i w => (w.add ((C i).mem_interval_q.smul mξ.1)).mono (by linarith [mξ.1]) (by linarith [mξ.2])
  have c₃ : IsCell 𝒰 C K 32⁻¹ 0 a (a / 4) _ _ T := ⟨c₁.1, c₁.2, within_of (a := a + a / 4) (x := 0) inner.edge (win.mono fun _ w => w.nef) (.of_nonpos (.of_forall fun _ => by simp [T]))⟩
  have self (D : Degs C) : Slight 𝒰 C fun i => (D i).1 - (D i).1 := .of_nonpos (by simp)
  filter_upwards [kernel, win, level inner r.small c₁ c₃ le_rfl (.of_forall fun i => by simpa using Dom.zero (zero_mem (C i).A.nef)),
    level inner r.small c₂ c₁ mξ.1 (.of_forall fun i => by
      have := (p i).2.2.1
      exact ((((C i).mem_interval_q.smul (sub_nonneg.2 this.1)).mono (w' := 0) (k' := ξ) (by linarith [this.1]) (by linarith [this.2])).dom.neg.add
        (show Dom (C i).A 0 (((p i).1.1 - (p i).1.2) • (h i - u i)) from ⟨by simpa using flat_nef (r.flat i) _, 
          mem_of_eq_of_mem (by module) (flat_nef (r.flat i) ((p i).1.2 - (p i).1.1))⟩)).congr),
    nested (w := 32⁻¹) (D' := T) inner.toIsCover (by simp) ((win.and c₁.2.1).mono fun _ w => ⟨w.1.mono, w.2, w.1.nef⟩)
      ((c₁.2.3.add (inner.edge.smul a0)).le fun _ _ => by dsimp [T]; linarith only) (self T),
    nested (w := 32⁻¹) (D' := fun i => T i + ξ • (C i).q) inner.toIsCover (by simp) ((win'.and c₂.3.1).mono fun _ w => ⟨w.1, w.2, w.1.nef⟩) 
      (((r.isCell (K := K) (y := a / 4 - x) m₁ inner.edge (by linarith) a0 (by linarith)).3.3.add under).le fun i v => by
      have := mul_le_mul_of_nonneg_right (p i).2.2.1.2 (up i v)
      dsimp [T] at this ⊢; linarith only [this]) (self _)] with i kernel win one two top bot
  have ker := (((Lies.refl.inf (top.1 |> Lies.mk (by positivity) |>.inf (.mk (by positivity) bot.2) |>.trans (kernel _ win.mono))).trans (.mk (by positivity) (one.2.2 rfl).2)))
  rw [← inf_assoc, inf_idem] at ker
  refine ⟨?_, ker.mono (by nlinarith)⟩
  have le : (p i).1.1 • (h i).1 + (α i).1 ≤ (p i).1.2 • (h i).1 + (α i).1 := add_le_add (smul_le_smul_of_nonneg_right (p i).2.2.1.1 (up i)) le_rfl
  have sum := dim_sup ((C i).finite ((p i).1.1 • h i + α i)) ((C i).finite ((p i).1.2 • h i + α i)) ((C i).Rel.row ((p i).1.2 • h i + α i + a • (C i).e))
  have meet := dim_inf ((C i).finite ((p i).1.1 • h i + α i)) ((C i).Rel.row ((p i).1.2 • h i + α i + a • (C i).e)) ((C i).Rel.row ((p i).1.1 • h i + α i + a • (C i).e))
  rw [sup_of_le_right ((C i).row_mono _ le)] at sum
  rw [inf_of_le_right ((C i).row_mono _ (add_le_add le le_rfl))] at meet
  have len := ENNReal.toReal_le_add two.2.1 ((C i).finite.ne_top _) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by have := mξ.1; positivity)] at len
  exact (lies_dim ((C i).finite _) _).mono (by nlinarith [ker.dim_le, mξ.2, show Inner.dim _ _ ≤ Inner.dim _ _ + _ from len])

end FormsAsCovers.Summit.Robustness.Fine
