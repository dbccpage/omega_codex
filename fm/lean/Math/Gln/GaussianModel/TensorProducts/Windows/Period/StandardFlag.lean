import Gln.GaussianModel.TensorProducts.Windows.Period.ChangeOfLevel

noncomputable section
namespace GaussianTensorProducts.Window.Period
open Grand Grand.𝔸 Set Filter Topology
open Matrix hiding vec diag

variable {n p j k ν : ℕ} {c c' : Chain n} {a b d r s l L : ℝ} {u : Fin n → ℝ} {i : Fin n} {τ : ℝ → ℝ} {G : GL (Fin n) ℝ}

theorem joinGL_mulVec_mem_ints_iff {x} : (joinGL G 1).1 *ᵥ x ∈ integralVectors₃ n ↔ x ∈ integralVectors₃ n := by simp [FormsAsCovers.Boundary.Bars.mem_integers_iff₂, joinGL_mulVec]

theorem mem_ball_real : u ∈ ball ((joinGL G 1)⁻¹ • c) a ↔ G.1 *ᵥ u ∈ ball c a := by
  have surj : Function.Surjective ((joinGL G 1).1 *ᵥ ·) := (mulEquiv _).surjective
  rw [mem_ball, mem_ball, iff_comm, surj.exists]
  simp only [FormsAsCovers.Tube.mem_stab_inv, joinGL_mulVec_mem_ints_iff, re_join, (mulVec_injective_of_isUnit G.isUnit).eq_iff]

theorem exists_iterate (h : ∀ x, x < next c p x) (r b) : ∃ N, b ≤ (next c p)^[N] r := by
  by_contra! no
  obtain ⟨e, eq⟩ := (next c p).surjective (⨆ N, (next c p)^[N] r)
  obtain ⟨N, l⟩ := exists_lt_of_lt_ciSup ((h e).trans_eq eq)
  exact (le_ciSup ⟨b, forall_mem_range.2 fun N => (no N).le⟩ (N + 1)).not_gt (by rwa [← eq, Function.iterate_succ_apply', OrderIso.lt_iff_lt])

theorem Long.exists_le (h : Long c j i l) (born : Pi.single i 1 ∈ ball c r) (pos : 0 ≤ l) (lt : l < timeOfRadius c d - timeOfRadius c r) :
    ∃ a b, a ≤ b ∧ b ≤ d ∧ Pi.single i 1 ∈ ball c a ∧ Entire c j i b ∧ l < timeOfRadius c b - timeOfRadius c a := by
  obtain ⟨a, b, A, B, o⟩ := h
  obtain le | le := le_total b d
  exacts [⟨a, b, (lt_of_clock_lt_clock (c := c) (by linarith)).le, le, A, B, o⟩, ⟨r, d, (lt_of_clock_lt_clock (c := c) (by linarith)).le, le_rfl, born, B.mono le, lt⟩]

namespace Std
variable [pr : Fact p.Prime] (S : Std c j r s L)
include S

theorem exists_position (z : c.z = 0) (lt : ∀ x, x < next c p x) (o : Obeys c τ) : ∃ m : ℤ, τ (m * Real.log p) ≠ 0 := by
  obtain ⟨b, born⟩ := S.full
  obtain ⟨N, le⟩ := exists_iterate lt r b
  have back (N : ℕ) {u} (m : u ∈ ball c ((next c p)^[N] r)) : p ^ N • u ∈ ball c r := by
    induction N generalizing u with
    | zero => simpa
    | succ N ih => rw [Function.iterate_succ_apply'] at m; rw [pow_succ, mul_smul]; exact ih (smul_mem_ball m)
  have int (k : ℕ) (le' : k ≤ n) (i) : ∀ u ∈ ball c b, Low k u → ∃ m : ℤ, p ^ (N * k) * u i = m := by
    induction k with
    | zero => exact fun u _ low => ⟨0, by simp [low.eq_zero]⟩
    | succ k ih =>
      intro u m low
      obtain ⟨t, e⟩ := S.hasIntegralTailCovectors_zero S.lt ⟨k, le'⟩ (Nat.zero_le _) _ (back N (ball_mono le m)) fun i l => by simp [low i l]
      obtain ⟨w, f⟩ := ih (by omega) _ (sub_mem (AddSubgroup.nsmul_mem _ m (p ^ N)) (zsmul_mem (born ⟨k, le'⟩ le') t)) fun i l => by
        obtain rfl | l := l.eq_or_lt
        · rw [Pi.sub_apply, e]; simp
        simp [low i l, show i ≠ ⟨k, le'⟩ from Fin.ne_of_gt l]
      refine ⟨w + p ^ (N * k) * t * if i = ⟨k, le'⟩ then 1 else 0, ?_⟩
      push_cast; rw [← f]; split <;> simp [*] <;> ring
  have P : (p : ℝ) ^ (N * n) ≠ 0 := NeZero.ne _
  let f : (Fin n → ℤ) →+ Fin n → ℝ := .mk' (fun m i => m i / p ^ (N * n)) fun _ _ => by ext; simp [add_div]
  have sub : (red (p ^ (N * n))).ker ≤ (ball c b).comap f := fun m e => born.mem low_top fun i =>
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun e i)).imp fun t e => by simp [f, e, P]
  have dvd := AddSubgroup.index_dvd_of_le sub
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 red_surjective, AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod, ← pow_mul] at dvd
  obtain ⟨e, -, index⟩ := (Nat.dvd_prime_pow pr.out).1 dvd
  obtain ⟨A, mem, det⟩ := exists_matrix (index.trans_ne (NeZero.ne _))
  let M := ((p : ℝ) ^ (N * n))⁻¹ • A.map (Int.cast : ℤ → ℝ)
  replace det : |M.det| = ((p : ℝ) ^ (N * n))⁻¹ ^ n * p ^ e := by simp [M, det, index]
  have ne : M.det ≠ 0 := abs_ne_zero.1 (by simp [det, NeZero.ne p])
  let G := GeneralLinearGroup.mkOfDetNeZero M ne
  have val (w : Fin n → ℤ) : (G.1 *ᵥ fun i => w i) = f (A *ᵥ w) := (smul_mulVec ..).trans (by ext; simp [f, mulVec, dotProduct, inv_mul_eq_div])
  have ex : Exact ((joinGL G 1)⁻¹ • c) b := exact_iff.2 fun u => mem_ball_real.trans ⟨fun m => by
    choose w e using fun i => int n le_rfl i _ m low_top
    have e : f w = G.1 *ᵥ u := funext fun i => (congrArg (· / _) (e i).symm).trans (mul_div_cancel_left₀ _ P)
    obtain ⟨w, rfl⟩ := (mem w).1 (show f w ∈ ball c b from e ▸ m)
    exact ⟨w, mulVec_injective_of_isUnit G.isUnit ((val w).trans e)⟩, fun ⟨w, e⟩ => by rw [← e, val]; exact (mem _).2 ⟨w, rfl⟩⟩
  have s := ex.stays (by simpa) (by simpa using atomic_of_lt_next lt)
  obtain ⟨i, le⟩ := (o _ s).le
  refine ⟨N * n * n - e, ne_of_gt ?_⟩
  convert (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg s.duration_pos (s.age_nonneg _)) (s.mirror.age_nonneg _)).trans_le le
  rw [position, absDet_joinGL _ (one_mem _), show G.1 = M from rfl, det, Real.log_mul (by simp [NeZero.ne p]) (NeZero.ne _)]
  simp; ring

theorem exists_agree (lt : ∀ x, x < next c p x) (pos : 0 < ν) (first : HasIntegralTailCovectors c j ((next c p)^[ν] r))
    (later : ∀ N, ∃ k ≥ j, Born c k ((next c p)^[N] r) ∧ HasIntegralTailCovectors c k ((next c p)^[ν + N + 1] r)) :
    ∃ c', Agree c c' j ((next c p)^[ν] r) ∧ Born c' n r ∧ HasIntegralTailCovectors c' j ((next c p)^[ν] r) := by
  have mono := (next c p).monotone.monotone_iterate_of_le_map (lt r).le
  suffices ∀ N, ∀ k ≥ j, ∀ c', Agree c c' k ((next c p)^[ν + N] r) → Born c' n ((next c p)^[N] r) → HasIntegralTailCovectors c' k ((next c p)^[ν + N] r) →
      ∃ c', Agree c c' j ((next c p)^[ν] r) ∧ Born c' n r ∧ HasIntegralTailCovectors c' j ((next c p)^[ν] r) from
    let ⟨b, born⟩ := S.full; let ⟨N, le⟩ := exists_iterate lt r b; this N (j + n) (by simp) c .refl (born.mono le) (hasIntegralTailCovectors_of_le (by simp))
  intro N
  induction N with
  | zero => exact fun k le c' A B C => ⟨c', A.mono le_rfl le, B, min_eq_left le ▸ A.alive C first⟩
  | succ N ih =>
    intro k le c' A B C
    obtain ⟨m, le', born, alive⟩ := later N
    have e (N) : (next c p)^[N + 1] r = next c' p ((next c p)^[N] r) := by rw [A.next_eq, Function.iterate_succ_apply']
    obtain ⟨c'', A', B', C'⟩ := exists_step (p := p) (k := min m k) (d := (next c p)^[ν + N] r) (A.sharp S.sharp) (e N ▸ B)
      (fun i l => (A.mem (mono (by omega)) (low_single (by omega))).2 (born i (by omega))) (fun x => A.next_eq ▸ (lt x).le) (e N ▸ mono (by omega))
      (e (ν + N) ▸ A.alive C alive)
    exact ih _ (le_min le' le) c'' ((A.mono (mono (by omega)) (min_le_right ..)).trans A') B' C'

theorem le_deep (z : c.z = 0) (o : Obeys c τ) (pos : 0 < c.anomaly p) (same : c.mirror.anomaly p = c.anomaly p) (le : c.anomaly p ≤ l) (deep : 3 * l < L)
    (h : i < j) (short : ¬Long c j i l) (long : ∀ k : Fin n, k < j → k ≠ i → Long c j k l) : τ 0 ≤ l := by
  have lt := S.lt_next (p := p) z (by simpa [same])
  have l0 := pos.le.trans le
  have per {a} (late : r ≤ a) : per c p a = c.anomaly p := by
    have up := (S.per_le (by linarith) late).trans_eq same
    simpa [same, up.ge_iff_eq] using S.le_per z (fun k o => or_iff_not_imp_right.2 fun no => long k o fun e => no ⟨e, (S.holds h short long).1⟩)
      (by linarith) (up.trans le)
  have mono (N : ℕ) : r ≤ (next c p)^[N] r := (next c p).monotone.monotone_iterate_of_le_map (lt r).le N.zero_le
  have time (N : ℕ) : timeOfRadius c ((next c p)^[N] r) = timeOfRadius c r + N * c.anomaly p := by
    induction N with
    | zero => simp
    | succ N ih => have := per (mono N); unfold Period.per at this; rw [Function.iterate_succ_apply']; push_cast; linarith
  obtain ⟨ν, ν0, lo, hi⟩ : ∃ ν > (0 : ℕ), l < ν * c.anomaly p ∧ (ν - 1) * c.anomaly p ≤ l := ⟨⌊l / c.anomaly p⌋₊ + 1, by simp,
    by simpa [← div_lt_iff₀ pos] using Nat.lt_floor_add_one _, by simpa [← le_div_iff₀ pos] using Nat.floor_le (div_nonneg l0 pos.le)⟩
  have first := S.first (b := (next c p)^[ν] r) (by linarith [time ν, timeOfRadius_mono c S.lt.le])
  obtain ⟨c', A, B, C⟩ := S.exists_agree lt ν0 first fun N => S.later (mono N) (by rw [time, time]; push_cast; linarith)
  have far : l < timeOfRadius c ((next c p)^[ν] r) - timeOfRadius c r := by linarith [time ν]
  have rd := mono ν
  generalize (next c p)^[ν] r = d at *
  have eq {a b} (x : a ≤ b) (y : b ≤ d) : timeOfRadius c' b - timeOfRadius c' a = timeOfRadius c b - timeOfRadius c a := by
    rw [(C.mono y).timeOfRadius_sub_of_sharp (A.sharp S.sharp _) x, (first.mono y).timeOfRadius_sub_of_sharp (S.sharp _) x]; exact congrArg _ (A.green y le_rfl)
  have far' := eq rd le_rfl ▸ far
  have entire {b k} (y : b ≤ d) (e : k.1 < j → Entire c j k b) : Entire c' n k b :=
    ((B.mono (le_max_left r b)).entire (C.mono (max_le rd y)) fun o =>
      (A.entire (max_le rd y) le_rfl).2 (max_rec' _ (S.before k S.lt) (e o))).mono (le_max_right ..)
  obtain ⟨z', all⟩ := A.simple ⟨z, atomic_of_lt_next lt⟩
  refine Exact.le_window (i := i) ⟨B, fun k => entire rd fun _ => S.before k S.lt⟩ z' all (A.obeys o) (fun no => ?_) fun k ne => ?_
  · obtain ⟨a, b, x, y, m, e, lt⟩ := no.exists_le (B i i.2) l0 far'
    exact short ⟨a, b, (A.mem (x.trans y) (low_single h)).1 m, (A.entire y le_rfl).1 fun u m _ => e u m low_top, eq x y ▸ lt⟩
  obtain o | o := le_or_gt j k
  · exact ⟨r, d, B k k.2, entire le_rfl (absurd · o.not_gt), far'⟩
  obtain ⟨a, b, x, y, m, e, lt⟩ := (long k o ne).exists_le (S.born k o) l0 far
  exact ⟨a, b, (A.mem (x.trans y) (low_single o)).2 m, entire y fun _ => e, eq x y ▸ lt⟩

end Std
end GaussianTensorProducts.Window.Period
