import Gln.GaussianModel.SteinbergForms.Descent.Shadows.TableFaces
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.InductionStep

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Maass Filter Topology Finset NNReal

variable {Ω : ℕ → Lin} [∀ i, Tensor (Ω i)] {I Λ Λ' : Type} [DecidableEq I] [DecidableEq Λ] [DecidableEq Λ'] {X : Scene Ω I} {C : ∀ i, CoinSiteAssignment (Ω i) I}
  {D : ∀ i, Datum (Ω i) I Λ} {D' : ∀ i, Datum (Ω i) I Λ'} {c c' : ℕ → ℝ≥0} {J J' S S' : Finset I} {j : ℕ → Λ → ℤ} {j' : ℕ → Λ' → ℤ} {k : I}

variable (X D c J j S) in
abbrev probe : Probe Λ X := ⟨fun i => (D i).test J, fun i => c i * X.u i, j, S⟩

variable (X C D c J j S) in
structure Valid : Prop where
  free : X.𝒰 ≤ (atTop : Filter ℕ)
  classes : X.Over C
  μ_eq (i) : (C i).μ = (C 0).μ
  sound : ∃ line, ∀ i, (D i).Sound (C i) line J
  natural : Natural D c
  off (i T) : X.P i T ≤ On (D i).Zᶜ
  window : ∃ R, ∀ᶠ i in X.𝒰, (D i).Window (j i) R
  disjoint : Disjoint S J

theorem h_test_const_mul (t : (probe X D c J S j).Tame) (a : ℝ≥0) (n E) : (probe X D (a * c ·) J S j).h n E = a * (probe X D c J S j).h n E :=
  (((t n E).const_mul (a : ℝ)).congr fun i => by push_cast; ring).limUnder_eq

theorem Natural.mul (h : Natural D c) (a : ℝ≥0) : Natural D (a * c ·) := by
  refine ⟨h.large, h.small, h.exact, fun R => ?_⟩
  obtain ⟨M, b⟩ := h.pure R
  refine ⟨a * M, fun ε e => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e a
  filter_upwards [b δ d] with i b j w
  obtain ⟨d, x, y⟩ := b j w
  simp only [NNReal.coe_mul, mul_assoc, ← mul_sum _ _ (a : ℝ)]
  exact ⟨d, by grw [x], fun F f => by grw [y F f, l]⟩

namespace Valid
variable (h : Valid X C D c J S j)
include h

theorem mono (l : J' ⊆ J) (d : Disjoint S' J') : Valid X C D c J' S' j := { h with sound := h.sound.imp fun _ s i => (s i).of_subset l, disjoint := d }

theorem mul (a : ℝ≥0) : Valid X C D (a * c ·) J S j := { h with natural := h.natural.mul a }

theorem move {l R} {m : ℕ → ℤ} (b : ∀ᶠ i in X.𝒰, |(m i : ℝ)| ≤ R * (D i).v l) : Valid X C D c J S fun i => j i + Pi.single l (m i) := by
  obtain ⟨N, w⟩ := h.window
  refine { h with window := ⟨N + |R|, (w.and b).mono fun i h k => ?_⟩ }
  grw [Pi.add_apply, Int.cast_add, abs_add_le, h.1 k, add_mul, add_le_add_iff_left]
  by_cases e : k = l
  · grw [e, Pi.single_eq_same, h.2, ← le_abs_self]
  · simp [e]; positivity

theorem back (m : k ∈ J) : Valid X C D c J S fun i => j i - ((D i).s k).width := by
  obtain ⟨line, s⟩ := h.sound
  convert h.move (l := line k) (R := 1) (m := fun i => -(D i).v (line k)) (by simp) using 2 with i
  obtain ⟨g, e⟩ := (s i).form k m
  simp [e, sub_eq_add_neg, Pi.single_neg]

theorem exact (l R) : ∀ᶠ i in X.𝒰, ∀ m : ℤ, |(m : ℝ)| ≤ R * (D i).v l → ((D i).test J).Exact (j i + Pi.single l m) l := by
  have all (L : List I) (m : ∀ k ∈ L, k ∈ J) {j} (h : Valid X C D c J S j) : ∀ᶠ i in X.𝒰, ((D i).K.test (D i).s L).Exact (j i) l := by
    induction L generalizing j with
    | nil => obtain ⟨R, w⟩ := h.window; filter_upwards [h.free (h.natural.exact R), w] with i e w using e _ w l
    | cons k L ih => exact ((ih (by grind) (h.back (m k (by simp)))).and (ih (by grind) h)).mono fun _ h => h.1.cone h.2 _
  by_contra no
  rw [← Ultrafilter.eventually_not] at no; push Not at no
  obtain ⟨m, b⟩ := no.choice
  obtain ⟨i, x, y⟩ := (b.and (all J.toList (by simp) (h.move (b.mono fun _ => And.left)))).exists
  exact x.2 y

theorem hasSum (E : Obj X) (i n) : HasSum (fun a => X.u i * (E.cx i).h (n - a) S * (c i * (D i).K.h a (j i)))
    ((c i * X.u i : ℝ≥0) * ((value ((D i).test ∅) (E.cx i)).twist (j i)).h n S) := by
  obtain ⟨line, s⟩ := h.sound
  rw [Datum.test_empty]
  exact ((hasSum_value (s i).coins (fun n => (On.indep_compl (s i).on_kernel (h.off i S (E.isIn i n S))).symm) n (j i)).mul_left _).congr_fun
    fun _ => by push_cast; ring

theorem good_empty : (probe X D c ∅ S j).Good := by
  obtain ⟨R, w⟩ := h.window
  obtain ⟨N, b⟩ := h.natural.pure R
  have key {ε} (e : 0 < ε) : ∀ᶠ i in X.𝒰, ∃ d, ∀ (E : Obj X) M n, (∀ n S, X.u i * (E.cx i).h n S ≤ M) →
      (c i * X.u i : ℝ≥0) * ((value ((D i).test ∅) (E.cx i)).twist (j i)).h n S ≤ X.u i * (E.cx i).h (n - d) S * |N| + M * ε := by
    filter_upwards [h.free (b ε e), w] with i b w
    obtain ⟨d, x, y⟩ := b _ w
    refine ⟨d, fun E M n m => le_of_tendsto (h.hasSum E i n) ((eventually_ge_atTop {d}).mono fun F f => ?_)⟩
    have z n := mul_nonneg (X.u i).coe_nonneg ((E.cx i).h_nonneg n S)
    have := (z 0).trans (m 0 S)
    grw [← add_sum_erase _ _ (singleton_subset_iff.1 f), ← y (F.erase d) (by simp), mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (x.trans (le_abs_self N)) (z _))
      (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (m ..) (mul_nonneg (c i).2 (Cx.h_nonneg ..)))
  have t : (probe X D c ∅ S j).Tame := fun n E =>
    let ⟨M, m⟩ := E.bounded
    tendsto_limUnder (M := M * |N| + M * 1) (fun i => mul_nonneg (coe_nonneg _) (Cx.h_nonneg ..))
      (((key one_pos).and m).mono fun i ⟨⟨d, k⟩, m⟩ => (k E M n m).trans (by grw [m]))
  refine ⟨t, fun n E δ pos => ?_⟩
  obtain ⟨M, m⟩ := E.bounded
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt pos M
  obtain ⟨d, k⟩ := (key e).choice
  have sub (G : ∀ i, Cx (Ω i) (Finset I)) (l : ∀ i n S, ∃ m, (G i).h n S ≤ (E.cx i).h m S) : ∀ᶠ i in X.𝒰, ∀ n S, X.u i * (G i).h n S ≤ M :=
    m.mono fun i m n S => let ⟨_, l⟩ := l i n S; by grw [l, m]
  have fin (G : Obj X) (l : ∀ i n S, ∃ m, (G.cx i).h n S ≤ (E.cx i).h m S) (z : ∀ i, (G.cx i).h (n - d i) S = 0) : (probe X D c ∅ S j).h n G ≤ δ :=
    le_of_tendsto (t n G) ((k.and (sub _ l)).mono fun i ⟨k, m⟩ => (k G M n m).trans (by simpa [z] using small.le))
  have le (p) [Decidable p] i n S : (if p then (E.cx i).h n S else 0) ≤ (E.cx i).h n S := by split; exacts [le_rfl, Cx.h_nonneg ..]
  let A : Obj X := ⟨fun i => (E.cx i).trunc (n - d i + 1), fun i => (E.isIn i).trunc _, M, sub _ fun i n S => ⟨n, Cx.h_trunc.trans_le (le ..)⟩⟩
  let f : A.Hom E := fun i => (E.cx i).ofTrunc _
  have r i m S : (f.inr.cone.cx i).h m S = if m + 1 < n - d i + 1 then (E.cx i).h (m + 1) S else 0 :=
    (congrFun₂ (f i).isQuasi_rotate.h_eq m S).trans ((Cx.h_shift _).trans Cx.h_trunc)
  exact ⟨_, f.inr, fin _ (fun i n S => ⟨n, Cx.h_cone_ofTrunc.trans_le (by rw [← ite_not]; exact le ..)⟩) fun i => Cx.h_cone_ofTrunc.trans (by simp),
    fin _ (fun i n S => ⟨_, (r ..).trans_le (le ..)⟩) (by simp [r])⟩

theorem unique_empty (h' : Valid X C D' c' J' S j') {o : ℤ} (z : Null fun i n => c i * (D i).K.h (n + o) (j i) - c' i * (D' i).K.h n (j' i)) (n E) :
    (probe X D c ∅ S j).h (n + o) E = (probe X D' c' ∅ S j').h n E := eq_of_forall_dist_le fun δ d => by
  obtain ⟨M, m⟩ := E.bounded
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt d M
  refine le_of_tendsto ((h.good_empty.tame _ E).sub (h'.good_empty.tame n E)).abs ?_
  filter_upwards [h.free (z ε e), m] with i z m
  have p n := mul_nonneg (X.u i).coe_nonneg ((E.cx i).h_nonneg n S)
  have := (p 0).trans (m 0 S)
  refine le_of_tendsto' (((Equiv.addRight o).hasSum_iff.2 (h.hasSum E i (n + o))).sub (h'.hasSum E i n)).abs fun F => ?_
  grw [← small, ← z F, mul_sum, abs_sum_le_sum_abs]
  refine sum_le_sum fun a _ => ?_
  simp only [Function.comp, Equiv.coe_addRight, add_sub_add_right_eq_sub, ← mul_sub]
  grw [abs_mul, abs_of_nonneg (p _), m]

end Valid

variable [∀ i, Complete (Ω i)] [∀ i, IsRich (Ω i)] [Finite I]

namespace Valid

section
variable (h : Valid X C D c (insert k J) S j) (m : k ∉ J)
include h m

omit [∀ i, Complete (Ω i)] [∀ i, IsRich (Ω i)] [Finite I] in
theorem faces : k ∉ S ∧ (Valid X C D c J S fun i => j i - ((D i).s k).width) ∧ Valid X C D c J (insert k S) j :=
  have d := disjoint_insert_right.1 h.disjoint
  ⟨d.1, (h.back (mem_insert_self ..)).mono (subset_insert ..) d.2, h.mono (subset_insert ..) (disjoint_insert_left.2 ⟨m, d.2⟩)⟩

theorem glued' (g : ∀ {S j}, Valid X C D c J S j → (probe X D c J S j).Good) : ∃ R, (probe X D c (insert k J) S j).Glued
    (probe X D c J S fun i => j i - ((D i).s k).width) (probe X D c J (insert k S) j) ((C 0).μ k) R := by
  obtain ⟨n, a, b⟩ := h.faces m
  obtain ⟨line, s⟩ := h.sound
  have mem := mem_insert_self k J
  have r : Ready C X (fun i => (D i).test J) (fun i => (D i).s k) k (line k) (fun i => (D i).v (line k)) (fun i => (D i).Q k) (fun i => (D i).ε) ((C 0).μ k) :=
    ⟨h.classes, fun i => by rwa [(s i).test_coins], fun i => (s i).form k mem, (h.natural.large _).mono_left h.free, h.natural.small.mono_left h.free,
      fun i => h.μ_eq i ▸ (s i).rk_eq k mem, fun i => (s i).generic k mem, fun i => (s i).countable.mono ((s i).subset k mem),
      fun i => ((s i).apart k mem).mono_left ((s i).subset k mem),
      fun i T _ _ _ x => On.mono (h.off i T x) (Set.compl_subset_compl.2 ((s i).subset k mem)), fun i => (s i).test_off (subset_insert ..) mem m⟩
  exact r.glued n ⟨((h.back mem).mono (subset_insert ..) b.disjoint).exact _, fun _ _ w => g (((h.back mem).mono (subset_insert ..) b.disjoint).move w)⟩ (g a).tame (g b).tame fun i => (D i).test_insert m

end

theorem good (h : Valid X C D c J S j) : (probe X D c J S j).Good := by
  induction J using Finset.induction generalizing S j with
  | empty => exact h.good_empty
  | insert k J m ih =>
    obtain ⟨n, a, b⟩ := h.faces m
    obtain ⟨R, g⟩ := h.glued' m ih
    obtain ⟨line, s⟩ := h.sound
    exact g.good (ih a) (ih b) ((C 0).μ_pos k).le ((C 0).μ_le k) (Probe.exists_upper _ (fun i => by rwa [(s i).test_coins]) n j)

theorem glued (h : Valid X C D c (insert k J) S j) (m : k ∉ J) : ∃ R, (probe X D c (insert k J) S j).Glued
    (probe X D c J S fun i => j i - ((D i).s k).width) (probe X D c J (insert k S) j) ((C 0).μ k) R := h.glued' m good

theorem unique (h : Valid X C D c J S j) (h' : Valid X C D' c' J' S' j') (l : J' ⊆ J) (e : S' \ J = S) {o : ℤ}
    (z : ∀ T, Null fun i n => c i * (D i).table J (j i) S T (n + o) - c' i * (D' i).table J' (j' i) S' T n) (n E) :
    (probe X D c J S j).h (n + o) E = (probe X D' c' J' S' j').h n E := by
  induction J using Finset.induction generalizing J' S S' j j' c c' o n E with
  | empty =>
    obtain rfl := subset_empty.1 l
    obtain rfl : S' = S := by simpa using e
    exact h.unique_empty h' (by simpa [Datum.table] using z S') n E
  | insert k J m ih =>
    obtain ⟨s, a, b⟩ := h.faces m
    obtain ⟨R, g⟩ := h.glued m
    have rank {Λ : Type} [DecidableEq Λ] {D : ∀ i, Datum (Ω i) I Λ} {c J S j} (h : Valid X C D c J S j) (m : k ∈ J) (i) : rk ((D i).s k).sub = (C 0).μ k :=
      let ⟨_, s⟩ := h.sound; h.μ_eq i ▸ (s i).rk_eq k m
    have null {c S j} (v : Valid X C D c J S j) (z : ∀ T, Null fun i n => c i * (D i).table J (j i) S T n) (n E) : (probe X D c J S j).h n E = 0 := by
      have w := h'.mono (empty_subset _) (disjoint_empty_right S)
      simpa using (ih (o := 0) v (w.mul 0) (empty_subset _) (sdiff_eq_left.2 v.disjoint) (by simpa using z) n E).trans (h_test_const_mul w.good.tame 0 n E)
    simp only [Datum.table_insert _ m s, rank h (mem_insert_self ..)] at z
    have z₀ {T} (t : k ∈ T) i := (D i).table_eq_zero (S := S) (T := T) m (by simp [t, s])
    have z₁ {T} (t : k ∉ T) i := (D i).table_eq_zero (S := insert k S) (T := T) m (by simp [t])
    lift (C 0).μ k to ℝ≥0 using ((C 0).μ_pos k).le with μ eμ
    have pos : (μ : ℝ) ≠ 0 := eμ ▸ ((C 0).μ_pos k).ne'
    by_cases mem : k ∈ J'
    · obtain ⟨J', m', rfl⟩ : ∃ J'', k ∉ J'' ∧ insert k J'' = J' := ⟨_, notMem_erase k J', insert_erase mem⟩
      have sub : J' ⊆ J := (insert_subset_insert_iff m').1 l
      obtain ⟨s', a', b'⟩ := h'.faces m'
      obtain ⟨R', g'⟩ := h'.glued m'
      simp only [Datum.table_insert _ m' s', rank h' (mem_insert_self ..)] at z
      have e₀ := ih (o := o) a a' sub (by grind) fun T => by
        by_cases t : k ∈ T
        · simpa [z₀ t, Datum.table_eq_zero _ m', t, s'] using Null.zero
        · exact (((z T).shift (-1)).mul μ⁻¹).congr fun i n => by simp [t, add_right_comm n (-1) o]; field_simp
      have e₁ := ih (o := o) b b' sub (by grind) fun T => by
        by_cases t : k ∈ T
        exacts [by simpa [t] using z T, by simpa [z₁ t, Datum.table_eq_zero _ m', t] using Null.zero]
      rw [← eμ] at g'
      have same n : R (n + o) E = R' n E := by
        have r₀ {A : Obj X} (f : A.Hom E) := a.good.rank_eq _ f a'.good.tame (e₀ n)
        have r₁ {A : Obj X} (f : A.Hom E) := b.good.rank_eq _ f b'.good.tame (e₁ n)
        apply le_antisymm <;> refine le_of_forall_pos_le_add fun δ d => ?_
        · obtain ⟨A, f, x⟩ := g'.hall n E d
          exact (g.natural _ f).1.trans (by rwa [e₀, r₀, r₁])
        · obtain ⟨A, f, x⟩ := g.hall (n + o) E d
          exact (g'.natural _ f).1.trans (by rwa [e₀, r₀, r₁] at x)
      rw [g.h_eq, g'.h_eq, add_right_comm n o, e₀, e₁, same, same]
    rename' mem => m'
    have := g.h_eq (n + o) E
    by_cases s' : k ∈ S'
    · have e₀ n := (h_test_const_mul a.good.tame μ n E).symm.trans <| null (a.mul μ) (fun T => by
        by_cases t : k ∈ T
        · simpa [z₀ t] using Null.zero
        · exact ((z T).shift (-1 - o)).congr fun i n => by simp [t, Datum.table_eq_zero _ m', s']; ring_nf) n E
      rw [← ih (o := o) b h' (by grind) (by grind) fun T => by
        by_cases t : k ∈ T
        exacts [by simpa [t] using z T, by simpa [z₁ t, Datum.table_eq_zero _ m', t, s'] using Null.zero]]
      linarith [g.nonneg (n + o) E, g.nonneg (n + o + 1) E, (g.le (n + o) E).1, (g.le (n + o + 1) E).1, e₀ (n + o), e₀ (n + o + 1)]
    have e₁ n := null b (fun T => by
      by_cases t : k ∈ T
      exacts [by simpa [t, Datum.table_eq_zero _ m', s'] using (z T).shift (-o), by simpa [z₁ t] using Null.zero]) n E
    rw [← ih (o := o + 1) (a.mul μ) h' (by grind) (by grind) fun T => by
      by_cases t : k ∈ T
      · simpa [z₀ t, Datum.table_eq_zero _ m', t, s'] using Null.zero
      · exact (z T).congr fun i n => by simp [t]; ring_nf, h_test_const_mul a.good.tame, ← add_assoc]
    linarith [g.nonneg (n + o) E, g.nonneg (n + o + 1) E, (g.le (n + o) E).2, (g.le (n + o + 1) E).2, e₁ (n + o), e₁ (n + o + 1)]

end Valid
end SteinbergForms.Descent.Shadow
