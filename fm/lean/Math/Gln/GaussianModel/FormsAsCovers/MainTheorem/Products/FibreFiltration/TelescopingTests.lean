import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FibreChain

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g o : Point} {τ x : ℝ}
  {𝒟 : Family W} {p : Presented W} {L : Leg ι} {R q n : ℕ} {S : Stairs 𝒟 (g + p.e none) L.f R} (z : W.Scalar (Dir.fast.by L.f))

def stair (K : W.Sub) (R n : ℕ) : W.Sub := K ⊔ (raised z (R - n)).endo.push ⊤

theorem raised_succ (l : n < R) (N) : (raised z (R - n)).endo.push N = (raised z (R - (n + 1))).endo.push (z.endo.push N) := by
  rw [raised_push, raised_push, show R - n = R - (n + 1) + 1 by omega]; rfl

theorem stair_top (K) (l : R ≤ n) : stair z K R n = ⊤ := by simp [stair, raised_push, Nat.sub_eq_zero_of_le l]

theorem stair_succ (K) (l : n < R) : (raised z (R - (n + 1))).endo.push ⊤ ⊔ stair z K R n = stair z K R (n + 1) := by
  rw [stair, raised_succ z l, sup_left_comm, ← (raised z _).endo.gc_push.l_sup, top_sup_eq, stair]

theorem push_le_stair (K) (l : n < R) : (raised z (R - (n + 1))).endo.push (K ⊔ z.endo.push ⊤) ≤ stair z K R n := by
  rw [stair, raised_succ z l, (raised z _).endo.gc_push.l_sup]; exact sup_le_sup_right (Scalar.push_le _ K) _

variable {z}

theorem Level.stair (h : Level z S o τ) (l : n ≤ R) : Matches (g + L.up R + o) (p.u none) (stair z p.ker R n) (S.step z o n) (S.step z o R) (4 * τ) := by
  rw [step_last, step_eq, add_assoc]; exact h.fibre _ (up_rest L l o)

theorem Level.gap_pull (h : Level z S o τ) (l : n < R) :
    gap (g + L.up (n + 1) + o) ↓(p.ker ⊔ z.endo.push ⊤) ↓((raised z (R - (n + 1))).endo.pull (Steps.stair z p.ker R n)) ≤ (R + 24) * τ := by
  have a := h.moved l; have b := h.stair l.le
  have lin := (b.linear.cast (e := g + L.up (n + 1) + o + L.up (R - (n + 1))) (by rw [add_assoc, ← up_rest L l]; abel)).pull a.linear.pos (raised z _).endo rfl
  have c := (excess_mono₂ ((p.u none).gc.monotone_l (down_mono ((raised z (R - (n + 1))).endo.gc_push.l_u_le _))) le_rfl _).trans b.excess_map_principal_le
  rw [add_assoc g, add_right_comm, ← mover_row L l, ← Endo.map_principal, Scalar.map_comm _ (p.u none), ← Endo.map_comp, a.excess_map_eq_excess_comap₄ lin] at c
  rw [gap, excess_eq_zero_of_le (down_mono ((Endo.gc_push _).le_u (push_le_stair z _ l)))]
  exact (add_le_add le_rfl ((excess_triangle₃ ..).trans (add_le_add c ((excess_swap_le_gap ..).trans a.ker)))).trans_eq (by ring)

theorem Level.gap_span (h : Level z S o τ) (l : n ≤ R) (s) : gap (g + p.e none + L.up R + (o + Dir.slow.by s)) (span (o + Dir.slow.by s) (S.step z 0 n)) (S.step z o n) = 0 := by
  have a := step_def z S h.fine (o := 0) rfl l; have b := gap_step z S h.fine (o := 0) rfl l o
  simp only [add_zero, zero_add] at a b
  have c := gap_slow (h.fine.plain (a.span h.fine h.flat)) (add_assoc _ (L.up R) o ▸ h.fine.plain (step_def z S h.fine h.flat l)) s
  rw [b, mul_zero, add_right_comm] at c
  rw [add_comm o, gap_congr ((h.fine.plain a).gap_slow o s) gap_self, ← add_assoc, ← c]
  exact gap_congr (gap_eq_zero.2 ⟨.of_le le_sup_left, .sup_le (.of_le le_rfl) (Sits.mono (h.fine.gen o (a.has.add _)).le le_rfl (span_mono o (a.bot_le h.fine)))⟩) gap_self

variable [NeZero d]

def _root_.FormsAsCovers.Summit.Products.Lat.Stairs.Ends {f} (S : Stairs 𝒟 g f R) (z : W.Scalar (Dir.fast.by f)) (w : Point) (N : ℕ → W.Sub) (x : ℝ) : Prop :=
  ∀ n ∈ [0, R], letI t := g + Dir.fast.by (R * f); (∀ o, (N n).IsTame (t + o)) ∧ quotientIrregularity w t (N n) ≤ x ∧ ∀ o ∈ F.wideBox w, gap (t + o) ↓(N n) (span o (S.step z 0 n)) ≤ x

set_option maxHeartbeats 600000 in
theorem exists_ends (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) (A : ℝ) : letI w := grid q 1 1 1; ∃ C ≥ (1 : ℝ), ∀ {W : Stage F} {𝒟 : Family W} {p : Presented W} {L : Leg ι} {g z N} {R : ℕ} {τ x : ℝ}
    {S : Stairs 𝒟 (g + p.e none) L.f R}, (∀ a ≤ q, ∀ b ≤ q, Level z S (grid q a b 0) τ) → p.Has g → 1 ≤ g .slow → 0 ≤ τ → (R + 1) * ((R + 24) * τ) ≤ x →
    ∑ n ∈ range R, quotientIrregularity w (g + L.up (n + 1)) (p.ker ⊔ z.endo.push ⊤) ≤ x → S.Ends z w N x → ∀ ⦃t⦄, F.Bounds w t A → letI T := test (E := W) t w
      |T (g + p.e none + L.up R) (N R) - T (g + p.e none + L.up R) (N 0) - ∑ n ∈ range R, (T (g + L.up (n + 1)) ⊤ - T (g + L.up (n + 1)) (p.ker ⊔ z.endo.push ⊤))| ≤ C * x := by
  have ev (x : ℝ) := eventually_ge_atTop x
  have mem {p : Point → Prop} (h : ∀ a ≤ q, ∀ b ≤ q, ∀ s ≤ 1, p (grid q a b 0 + Dir.slow.by s)) : ∀ o ∈ F.wideBox (grid q 1 1 1), p o := fun o m => by
    obtain ⟨a, la, b, lb, s, ls, rfl⟩ := mem_box m
    simpa [grid] using h a (by omega) b (by omega) (s / q) (tick_le (by omega))
  generalize grid q 1 1 1 = w at mem
  obtain ⟨Λ, big, rows, cost, norm⟩ := ((ev 20).and <| (ev #(F.wideBox w)).and <| (ev (F.cost w)).and (ev (F.cost w * A))).exists
  refine ⟨Λ ^ 15, one_le_pow₀ (by linarith), fun {W 𝒟 p L g z N R τ x S} level has slow τ0 small flaws ends t b => ?_⟩
  have : 0 ≤ R * τ ∧ 0 ≤ R * ((R + 24) * τ) ∧ 0 ≤ A := ⟨by positivity, by positivity, b.nonneg⟩
  have one : Power Λ x 0 x := ⟨big, by linarith, by simp⟩
  let V := stair z p.ker R
  let y n := (raised z (R - (n + 1))).endo
  have row {n} (l : n ≤ R) : g + L.up n + L.up (R - n) = g + L.up R := by rw [add_assoc, ← L.up_add, Nat.add_sub_cancel' l]
  have pos := Point.Pos.add has.1
  have lin {n} (l : n ≤ R) : IsLinear (g + L.up R) (V n) := (isLinear (formula_fibre (has_add has _) _ rfl)).cast (row l)
  have lin₁ n : IsLinear (g + L.up (n + 1)) (p.ker ⊔ z.endo.push ⊤) := (isLinear (formula_fibre (has_add has (L.up n)) z rfl)).cast (by rw [L.up_add, L.up_one, add_assoc])
  have lin₂ {n} (l : n < R) : IsLinear (g + L.up (n + 1)) ((y n).pull (V n)) := ((lin l.le).cast (row l).symm).pull (pos _) _ rfl
  have gaps : Power Λ x 2 (∑ n ∈ range R, apart w (g + L.up (n + 1)) (p.ker ⊔ z.endo.push ⊤) ((y n).pull (V n))) := by
    simp only [apart]; rw [sum_comm]
    exact (one.sum rows (mem fun a la b lb s ls => (one.mul big).of_le ((sum_le_card_nsmul _ _ (2 * ((R + 24) * τ)) fun n m => by
      grw [← add_assoc, ((lin₁ n).add _).gap_slow_le ((lin₂ (mem_range.1 m)).add _) (le_add_right (le_add_right (ls.trans slow))),
        ← (level a la b lb).gap_pull (mem_range.1 m)]).trans (by rw [card_range, nsmul_eq_mul]; linarith))))
  have pulls := ((one.of_le flaws).add (gaps.mul cost)).of_le (y := ∑ n ∈ range R, quotientIrregularity w (g + L.up (n + 1)) ((y n).pull (V n))) (by
    rw [mul_sum, ← sum_add_distrib]; exact sum_le_sum fun n m => (quotientIrregularity_le_add_apart_add_jump _ _ (p.ker ⊔ z.endo.push ⊤) _).trans (by simp [(lin₂ (mem_range.1 m)).jump]))
  have first := pulls.of_le (y := quotientIrregularity w (g + L.up R) (V 0)) (by
    have := sum_range_sub' (quotientIrregularity w (g + L.up R) <| V ·) R
    rw [show V R = ⊤ from stair_top z _ le_rfl, irregularity_top_eq_zero (pos _), sub_zero] at this
    refine this.ge.trans (sum_le_sum fun n m => ?_)
    have l := mem_range.1 m
    simp only [(lin l.le).irregularity_eq_sum_of_isLinear, (lin (n := n + 1) l).irregularity_eq_sum_of_isLinear, (lin₂ l).irregularity_eq_sum_of_isLinear, ← sum_sub_distrib]
    refine sum_le_sum fun o _ => sum_le_sum fun j _ => ?_
    have := (abs_le.1 ((isIrregularityMeasure_koszul (F.axis j) (w (F.axis j).i)).exact (u := y n) rfl (g + L.up (n + 1) + o) (V n))).2
    rw [stair_succ z _ l, add_right_comm _ o, row l] at this; exact sub_le_comm.1 this)
  have long := b.long (g := g + L.up R) R (V := V) (U := fun _ => p.ker ⊔ z.endo.push ⊤) (Z := fun _ => ⊤) (c := fun n => g + L.up (n + 1)) (u := y)
    (monotone_nat_of_le_succ fun n => (lt_or_ge n R).elim (fun l => le_sup_right.trans (stair_succ z _ l).le) fun l => le_top.trans (stair_top z _ (by omega)).ge)
    fun n l => ⟨row l, rfl, le_top, push_le_stair z _ l, stair_succ z _ l⟩
  replace long := ((first.add ((one.of_le flaws).add gaps)).mul norm (mul_nonneg (by simp) b.nonneg)).of_le (long.trans_eq (by
    rw [← sum_add_distrib]; congr 2; exact sum_congr rfl fun n m => by simp [irregularity_top_eq_zero (pos _), (lin (n := n + 1) (mem_range.1 m)).jump]))
  obtain ⟨t₀, f₀, g₀⟩ := ends 0 (by simp); obtain ⟨t₁, f₁, g₁⟩ := ends R (by simp)
  have eq : g + L.up R + p.e none = g + p.e none + L.up R := add_right_comm ..
  have map := b.map (U := V 0) (Z := ⊤) (U' := N 0) (Z' := N R) (p.u none) (pos (L.up R)) fun o _ => ⟨(lin R.zero_le).tame o, .top ((pos _).add o), eq ▸ t₀ o, eq ▸ t₁ o⟩
  rw [eq, add_assoc _ (apart ..), apart, apart, ← sum_add_distrib, top_inf_eq] at map
  rw [show V R = ⊤ from stair_top z _ le_rfl] at long
  have last : ∀ o ∈ F.wideBox w, o ∈ F.wideBox w → Power Λ x 1 (gap (g + L.up R + o) ↓(V 0) ↓((p.u none).pull (N 0)) +
      gap (g + p.e none + L.up R + o) ↓(N R) ↓((p.u none).push ⊤ ⊔ N 0)) := mem fun a la b lb s ls k => (one.mul big).of_le <| by
    have h := level a la b lb
    have m := (h.stair R.zero_le).matches_add_slow (le_add_right (le_add_right (ls.trans slow)))
    replace g₀ := (gap_congr gap_self (h.gap_span R.zero_le s)).ge.trans (g₀ _ k); replace g₁ := (gap_congr gap_self (h.gap_span le_rfl s)).ge.trans (g₁ _ k)
    rw [add_assoc] at m; generalize grid q a b 0 + Dir.slow.by s = o at m g₀ g₁
    have e : g + L.up R + o + p.e none = g + p.e none + L.up R + o := by abel
    have x := gap_comap_le (J := ↓(N 0)) m.left.tame (frequently_principal (e ▸ t₀ o)) m.linear.pos (p.u none)
    have y := m.onto
    rw [e, gap_comm _ (S.step ..), Endo.comap_principal] at x; rw [e, Endo.map_principal, gap_comm] at y
    have c := gap_sup (g + p.e none + L.up R + o) ↓((p.u none).push ⊤) (S.step z (grid q a b 0) 0) ↓((p.u none).push ⊤) ↓(N 0)
    rw [gap_self, gap_comm _ (S.step ..), ← principal_sup] at c
    linarith [(gap_trans ..).trans (add_le_add m.ker x), (gap_trans ..).trans (add_le_add g₁ ((gap_trans ..).trans (add_le_add y c)))]
  exact (((((((((first.add (one.of_le ((irregularity_top_eq_zero (pos _)).trans_le one.nonneg))).add (one.of_le f₀)).add (one.of_le f₁)).add
    (one.sum rows fun o m => last o m m)).mul norm (mul_nonneg (by simp) b.nonneg)).of_le map).add long).of_le (abs_sub_le ..))).mono.le

end FormsAsCovers.Summit.Products.Steps
