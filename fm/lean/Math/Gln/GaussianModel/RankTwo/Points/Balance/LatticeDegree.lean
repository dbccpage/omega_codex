import Gln.GaussianModel.RankTwo.Points.Balance.RandomNets

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {Y Y' Z Z' : K.Mod Unit} {d d' m m' u Θ : ℝ}

theorem gap_twist (u) (v : Y ≲ Z := by within) : gap A (twist u Y) (twist u Z) = gap A Y Z := funext fun z => by
  simpa [gap] using len_twist u Y (Z ⊔ sub (A z))

theorem gap_self (p : 0 ≤ u) (b : Y ≲ ball 0 := by within) : gap A Y (twist u Y) = fun z => u * exc (span Y) (A z) := funext fun z => by
  rw [← fibreRank_sup_sub _ _ b, ← len_twist_eq_fibreRank _ p, Hom.map_sup, twist_sub, len_sup_of_le le_sup_right, gap]

theorem gap_add (h : Z ≤ Y') (l : Y' ≤ Y) (v : Y ≲ Z := by within) : gap A Y Z = fun z => gap A Y Y' z + gap A Y' Z z := funext fun z => by
  rw [gap, len_eq_of_le_left l (Z ⊔ sub (A z)), ← sup_assoc, sup_eq_left.2 h]; rfl

theorem mean_gap_self (p : 0 ≤ u) (b : Y ≲ ball 0 := by within) : w (gap A Y (twist u Y)) = u * w.share A (span Y) := by
  rw [gap_self p, w.const_mul]; rfl

theorem mean_gap_add (h : Z ≤ Y') (l : Y' ≤ Y) (v : Y ≲ Z := by within) : w (gap A Y Z) = w (gap A Y Y') + w (gap A Y' Z) := by
  rw [gap_add h l, w.map_add]

namespace Nets
variable (𝒩 : Nets K w)

theorem len_twist (u) (v : Y ≲ Z := by within) : 𝒩.len A (twist u Y) (twist u Z) m = 𝒩.len A Y Z m := 𝒩.line.congr fun y => y.1.rowLen_twist u v

variable (A Y) in
def surplus (Θ m : ℝ) : ℝ := 𝒩.len A Y (twist Θ Y) m - w.share A (span Y) * Θ ^ 2 / 2

variable (A Y) in
def HasDeg (d : ℝ) : Prop := Tendsto (fun m => 𝒩.surplus A Y m m / m) atTop (𝓝 d)

@[simp] theorem surplus_twist : 𝒩.surplus A (twist u Y) = 𝒩.surplus A Y := by
  ext Θ m; rw [surplus, twist_comm, 𝒩.len_twist, span_twist, surplus]

@[simp] theorem hasDeg_twist : 𝒩.HasDeg A (twist u Y) d ↔ 𝒩.HasDeg A Y d := by simp [HasDeg]

variable (b : Y ≲ ball 0)
include b

theorem len_nonneg (m) (v : Y ≲ Z := by within) : 0 ≤ 𝒩.len A Y Z m := 𝒩.line.nonneg (fun y => y.1.rowLen_nonneg ..) (Row.bdd_len v b)

theorem len_mono (l : Y' ≤ Y) (p : 0 ≤ m') (h : m' ≤ m) (v : Y ≲ Z := by within) : 𝒩.len A Y' Z m' ≤ 𝒩.len A Y Z m :=
  𝒩.line_mono (Row.len A Y' Z 0 m') (Row.len A Y Z 0 m) (.of_forall fun x _ π => x.rowLen_mono l le_rfl (seg_subset π 0 m' m) v)

theorem surplus_mono (Θ) (p : 0 ≤ m') (h : m' ≤ m) : 𝒩.surplus A Y Θ m' ≤ 𝒩.surplus A Y Θ m := sub_le_sub_right (𝒩.len_mono b le_rfl p h) _

variable [HasLim A]

theorem newton (h : Z ≤ twist u Y) (p : 0 ≤ u) (q : 0 ≤ m') (l : u + m' ≤ m) (v : Y ≲ Z := by within) :
    𝒩.len A Y (twist u Y) m + u * w (gap A (twist u Y) Z) + 𝒩.len A (twist u Y) Z m' ≤ 𝒩.len A Y Z m := by
  have := 𝒩.line_mono (fun y => y.len A Y (twist u Y) 0 m + y.total (gap A (twist u Y) Z) 0 u + y.len A (twist u Y) Z u m') (Row.len A Y Z 0 m) (by
    filter_upwards [𝒩.on A, 𝒩.lies Y, 𝒩.lies Z, 𝒩.long m] with x a y z k r π
    exact x.newton_shift a (disjoint_seg π (l.trans k.2)) (seg_subset π 0 u m) (seg_subset π u m' m) (mass_seg_le π 0) h y z)
  simpa [𝒩.line_total (bdd_gap (twist_within_iff.2 v)) p] using this

theorem len_eq (h : Z ≤ twist m Y) (p : 0 ≤ m) (v : Y ≲ Z := by within) :
    𝒩.len A Y Z m = 𝒩.surplus A Y m m - w.share A (span Y) * m ^ 2 / 2 + m * w (gap A Y Z) := by
  have := 𝒩.line_mono (Row.len A Y Z 0 m) (fun y => y.len A Y (twist m Y) 0 m + y.total (gap A (twist m Y) Z) 0 m) (by
    filter_upwards [𝒩.on A, 𝒩.lies (twist m Y), 𝒩.lies Z] with x a y z r π using x.rowLen_le_add a h z y)
  simp only [Weight.map_add, line_len, 𝒩.line_total (bdd_gap (twist_within_iff.2 v)) p] at this
  have := 𝒩.newton (A := A) b h p le_rfl (add_zero m).le
  have := 𝒩.len_nonneg (A := A) (Y := twist m Y) (Z := Z) (by within) 0
  rw [mean_gap_add h (twist_le Y p), mean_gap_self p, surplus]; linarith

theorem surplus_add (p : 0 ≤ u) (t : 0 ≤ Θ) (q : 0 ≤ m') (l : u + m' ≤ m) : 𝒩.surplus A Y u m + 𝒩.surplus A Y Θ m' ≤ 𝒩.surplus A Y (u + Θ) m := by
  have := 𝒩.newton (A := A) b (twist_le_twist_iff.2 (twist_le Y t)) p q l
  rw [gap_twist, 𝒩.len_twist, mean_gap_self t, twist_twist] at this
  unfold surplus; linarith

theorem eventually_lt (p : 0 < u) (q : 0 ≤ m) (l : d < 𝒩.surplus A Y u m / u) : ∀ᶠ T in atTop, d < 𝒩.surplus A Y T T / T := by
  have step (n : ℕ) {Θ} (t : 0 ≤ Θ) : ∀ M ≥ n * u + m, n * 𝒩.surplus A Y u m - w.share A (span Y) * Θ ^ 2 / 2 ≤ 𝒩.surplus A Y (n * u + Θ) M := by
    induction n with
    | zero => intro M _; simpa [surplus] using 𝒩.len_nonneg (Z := twist Θ Y) b M
    | succ n ih =>
      intro M h; push_cast at h ⊢
      have : 0 ≤ n * u := by positivity
      rw [show (n + 1) * u + Θ = u + (n * u + Θ) by ring]
      linarith [ih (M - u) (by linarith), 𝒩.surplus_mono (A := A) (m := M) b u q (by linarith),
        𝒩.surplus_add (A := A) (Θ := n * u + Θ) (m := M) (m' := M - u) b p.le (by positivity) (by linarith) (by linarith)]
  set s := 𝒩.surplus A Y u m / u with e
  have r : 0 ≤ w.share A (span Y) := w.nonneg fun _ => exc_nonneg ..
  filter_upwards [eventually_gt_atTop m, eventually_gt_atTop ((|s| * (m + u) + w.share A (span Y) * (m + u) ^ 2 / 2) / (s - d))] with T h k
  have i := (le_div_iff₀ p).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 h.le) p.le))
  have j := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one ((T - m) / u))
  generalize ⌊(T - m) / u⌋₊ = n at i j
  obtain ⟨Θ, rfl⟩ : ∃ Θ, T = n * u + Θ := ⟨T - n * u, by ring⟩
  have t : 0 ≤ Θ := by linarith
  have := step n t (n * u + Θ) (by linarith)
  rw [← (eq_div_iff p.ne').1 e] at this
  rw [div_lt_iff₀ (sub_pos.2 l)] at k
  have : s * Θ + w.share A (span Y) * Θ ^ 2 / 2 ≤ |s| * (m + u) + w.share A (span Y) * (m + u) ^ 2 / 2 := by
    gcongr <;> linarith [le_abs_self s]
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem exists_hasDeg (h : ∀ T > 0, 𝒩.surplus A Y T T ≤ d * T) : ∃ d' ≤ d, 𝒩.HasDeg A Y d' := by
  let f (T : Set.Ioi (0 : ℝ)) := 𝒩.surplus A Y T T / T
  have l (T) : f T ≤ d := (div_le_iff₀ T.2).2 (h T T.2)
  refine ⟨iSup f, ciSup_le l, tendsto_order.2 ⟨fun a k => ?_, fun a k => (eventually_gt_atTop 0).mono fun T p => ?_⟩⟩
  · obtain ⟨T, k⟩ := exists_lt_of_lt_ciSup k
    exact 𝒩.eventually_lt b T.2 (le_of_lt T.2) k
  · exact (le_ciSup ⟨d, Set.forall_mem_range.2 l⟩ ⟨T, p⟩).trans_lt k

variable {𝒩}

theorem ElementaryDivisorCountLE.exists_hasDeg (h : 𝒩.ElementaryDivisorCountLE A Y d) : ∃ d' ≤ d, 𝒩.HasDeg A Y d' :=
  𝒩.exists_hasDeg b fun T p => sub_le_iff_le_add'.2 (h T p.le T p.le)

theorem HasDeg.degLE (h : 𝒩.HasDeg A Y d) (l : d ≤ d') : 𝒩.ElementaryDivisorCountLE A Y d' := fun Θ p m q => by
  rcases p.eq_or_lt with rfl | p
  · have : Row.len A Y Y 0 m = fun _ => 0 := funext fun y => by simp [Row.len, Net.rowLen, len_of_le (y.1.le_row ..)]
    simp [twist_zero, len, this]
  refine sub_le_iff_le_add'.1 ((div_le_iff₀ p).1 (le_of_forall_lt_imp_le_of_dense fun a k => ?_))
  exact (ge_of_tendsto h ((𝒩.eventually_lt b p q k).mono fun _ => le_of_lt)).trans l

theorem HasDeg.le (h : 𝒩.HasDeg A Y d) (k : 𝒩.ElementaryDivisorCountLE A Y d') : d ≤ d' :=
  let ⟨_, l, k⟩ := k.exists_hasDeg b
  tendsto_nhds_unique k h ▸ l

theorem ElementaryDivisorCountLE.exists_of_le (h : 𝒩.ElementaryDivisorCountLE A Y d) (l : Y' ≤ Y) (v : Y ≲ Y') : ∃ d' ≤ d + w (gap A Y Y'), 𝒩.HasDeg A Y' d' := by
  refine 𝒩.exists_hasDeg (by within) fun T p => ?_
  have := 𝒩.len_mono (A := A) (Z := twist T Y') b l p.le le_rfl
  rw [𝒩.len_eq b (twist_le_twist_iff.2 l) p.le, 𝒩.len_eq (by within) le_rfl p.le, mean_gap_add (twist_le Y' p.le) l,
    le_antisymm l.within.span_le v.span_le] at this
  have k : 𝒩.surplus A Y T T ≤ d * T := sub_le_iff_le_add'.2 (h T p.le T p.le)
  linarith

end Nets
end RankTwoForms.Points.Balance
