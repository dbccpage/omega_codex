import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.CoverFibres

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g o t : Point} {τ η : ℝ}
  {𝒟 : Family W} {p : Presented W} {L : Leg ι} {R n m k : ℕ} (z : W.Scalar (Dir.fast.by L.f))

theorem exists_raised (k) : ∃ y : W.Scalar (L.up k), y.endo.map = z.endo.map^[k] ∧ y.endo.push = z.endo.push^[k] := by
  induction k with
  | zero => rw [L.up_zero]; exact ⟨.one W, funext Deform.map_one, funext Scalar.push_one⟩
  | succ k ih =>
    obtain ⟨y, a, b⟩ := ih
    rw [L.up_add, L.up_one, Function.iterate_succ', Function.iterate_succ', ← a, ← b]; exact ⟨y.mul z, funext (y.map_mul z), funext (y.push_mul z)⟩

def raised (k : ℕ) : W.Scalar (L.up k) := (exists_raised z k).choose

theorem raised_map (k) : (raised z k).endo.map = z.endo.map^[k] := (exists_raised z k).choose_spec.1

theorem raised_push (k) : (raised z k).endo.push = z.endo.push^[k] := (exists_raised z k).choose_spec.2

theorem map_spans (fine : 𝒟.IsFine) (y : W.Scalar t) (e : o + t = g) (I) : y.endo.map (𝒟.span o I) ≤ 𝒟.span g I := by
  rw [Family.span, y.endo.gc.l_sup, ← e]; exact sup_le_sup ((map_le_span y _).trans (span_span o t I)) (fine.map_bot (fine.scalar y))

theorem up_succ (L : Leg ι) (n o) : L.up n + o + Dir.fast.by L.f = L.up (n + 1) + o := by rw [L.up_add, L.up_one, add_right_comm]

theorem up_rest (L : Leg ι) (l : n ≤ R) (o) : L.up n + o + L.up (R - n) = L.up R + o := by rw [add_right_comm, ← L.up_add, Nat.add_sub_cancel' l]

theorem up_slow (L : Leg ι) (flat : o .slow = 0) (n) : (L.up n + o) .slow = 0 := by simp [Leg.up, flat]

section
variable (S : Stairs 𝒟 g L.f R)

theorem step_eq (o n) : S.step z o n = (raised z (R - n)).endo.map (𝒟.span (L.up n + o) S.Z) ⊔ 𝒟.span (L.up R + o) S.A := by rw [raised_map]; rfl

theorem step_last (o) : S.step z o R = 𝒟.span (L.up R + o) S.Z := by rw [Stairs.step, Nat.sub_self]; exact sup_of_le_left (𝒟.span_mono _ S.le)

def height (o : Point) (n : ℕ) : ℝ := exc (g + (L.up n + o)) (𝒟.span (L.up n + o) S.Z) (𝒟.span (L.up n + o) S.A)

variable (fine : 𝒟.IsFine)
include fine

theorem step_def (flat : o .slow = 0) (l : n ≤ R) : 𝒟.Def (g + (L.up R + o)) (S.step z o n) := by
  have := (S.right.span fine (up_slow L flat n)).map_sup (J := 𝒟.span (L.up R + o) S.A) fine rfl (fine.scalar (raised z (R - n)))
  rw [add_assoc g, up_rest L l] at this; rw [step_eq]; exact this (S.left.span fine (up_slow L flat R))

theorem step_lower (l : n < R) (o) : (raised z (R - (n + 1))).endo.map (z.endo.map (𝒟.span (L.up n + o) S.Z) ⊔ 𝒟.span (L.up (n + 1) + o) S.A) ⊔
    𝒟.span (L.up R + o) S.A = S.step z o n := by
  rw [(raised z _).endo.gc.l_sup, sup_assoc, sup_of_le_right (map_spans fine _ (up_rest L l o) S.A), step_eq, raised_map, raised_map, show R - n = R - (n + 1) + 1 by omega]; rfl

theorem step_le (l : n < R) (o) : S.step z o n ≤ S.step z o (n + 1) := by
  rw [← step_lower z S fine l, step_eq]; exact sup_le_sup_right ((Endo.gc _).monotone_l (sup_le (map_spans fine z (up_succ L n o) _) (𝒟.span_mono _ S.le))) _

theorem chain_spec (flat : o .slow = 0) : Monotone (S.chain z o) ∧ ∀ n, 𝒟.Def (g + (L.up R + o)) (S.chain z o n) := by
  unfold Stairs.chain; refine ⟨monotone_nat_of_le_succ fun n => ?_, fun n => ?_⟩
  · split_ifs; exacts [step_le z S fine ‹_› o, le_top, by omega, le_top]
  · split; exacts [step_def z S fine flat ‹_›, .top (S.left.has.add _)]

theorem gap_step (flat : o .slow = 0) (l : n ≤ R) (t) : gap (g + (L.up R + o) + t) (𝒟.span t (S.step z o n)) (S.step z (o + t) n) = 0 := by
  have key {I} (h : 𝒟.Def g I) e : gap (g + e + t) (𝒟.span t (𝒟.span e I)) (𝒟.span (e + t) I) = 0 := by
    rw [Family.span.eq_def 𝒟 e, 𝒟.span_sup, 𝒟.span_bot, Family.span, sup_right_idem, add_assoc]
    exact gap_eq_zero.2 ⟨.of_le (sup_le_sup_right (span_span e t I) _), Sits.sup (h.span_span fine e t).le (.of_le le_rfl)⟩
  have := (add_le_add ((raised z (R - n)).excess_scalar_map_le ..) ((raised z (R - n)).excess_scalar_map_le ..)).trans (key S.right (L.up n + o)).le
  rw [add_right_comm _ t, add_assoc g, up_rest L l] at this
  rw [step_eq, step_eq, fine.span_map_sup (fine.scalar _), ← add_assoc (L.up n), ← add_assoc (L.up R)]
  exact le_antisymm ((gap_sup ..).trans (add_nonpos this (key S.left _).le)) (gap_nonneg ..)

theorem excess_fibre_step_bound (y : W.Scalar t) (e : L.up n + o + t = L.up m + o) :
    exc (g + (L.up m + o)) (𝒟.span (L.up m + o) S.Z) (y.endo.map (𝒟.span (L.up n + o) S.Z) ⊔ 𝒟.span (L.up m + o) S.A) = height S o m - height S o n +
      exc (g + (L.up n + o)) (𝒟.span (L.up n + o) S.Z ⊓ y.endo.comap (𝒟.span (L.up m + o) S.A)) (𝒟.span (L.up n + o) S.A) := by
  have a := excess_sup_left₂ (g + (L.up m + o)) (𝒟.span (L.up m + o) S.Z) (y.endo.map (𝒟.span (L.up n + o) S.Z)) (𝒟.span (L.up m + o) S.A)
  have b := excess_inf_right₂ (g + (L.up n + o)) (𝒟.span (L.up n + o) S.Z) (y.endo.comap (𝒟.span (L.up m + o) S.A)) (𝒟.span (L.up n + o) S.A)
  rw [sup_of_le_left (map_spans fine y e _)] at a; rw [inf_of_le_right (y.endo.gc.le_u (map_spans fine y e _)), ← y.scalar_excess_map_eq_comap, add_assoc g, e] at b
  simp only [height]; linarith

end

abbrev Covering (S : Stairs 𝒟 (g + p.e none) L.f R) (o : Point) (τ : ℝ) : Prop :=
  ∀ n ≤ R + 3, Near 𝒟 p (g + (L.up n + o)) (𝒟.span (L.up n + o) S.A) (𝒟.span (L.up n + o) S.Z) τ

structure Level (S : Stairs 𝒟 (g + p.e none) L.f R) (o : Point) (τ : ℝ) : Prop where
  fine : 𝒟.IsFine
  flat : o .slow = 0
  near : Covering S o τ
  into : ∀ n ≤ R + 2, exc (g + p.e none + (L.up n + o)) (𝒟.span (L.up n + o) S.Z ⊓ z.endo.comap (𝒟.span (L.up (n + 1) + o) S.A)) (𝒟.span (L.up n + o) S.A) ≤ τ

abbrev mover (p : Presented W) (R n : ℕ) : W.Endo (p.e none + L.up (R - (n + 1))) := (p.u none).comp (raised z _).endo

theorem mover_row (L : Leg ι) (l : n < R) (g o e : Point) : g + L.up (n + 1) + o + (e + L.up (R - (n + 1))) = g + e + (L.up R + o) := by rw [← up_rest L l]; abel

namespace Level

variable {z} {S : Stairs 𝒟 (g + p.e none) L.f R} (h : Level z S o τ)
include h

theorem fibre (y : W.Scalar t) (e : L.up n + o + t = L.up m + o) (l : n ≤ R + 3 ∧ m ≤ R + 3 := by omega) (s : t .slow = 0 := by rfl) :
    Matches (g + (L.up m + o)) (p.u none) (p.ker ⊔ y.endo.push ⊤) (y.endo.map (𝒟.span (L.up n + o) S.Z) ⊔ 𝒟.span (L.up m + o) S.A) (𝒟.span (L.up m + o) S.Z) (4 * τ) := by
  have row : g + (L.up n + o) + t = g + (L.up m + o) := by rw [add_assoc, e]
  exact row ▸ (h.near n l.1).step (row ▸ h.near m l.2) y s (map_spans h.fine y e _) (map_spans h.fine y e _)

theorem size (l : n ≤ R) : exc (g + L.up (n + 1) + o) ↓⊤ ↓(p.ker ⊔ z.endo.push ⊤) ≤ height S o (n + 1) - height S o n + 9 * τ := by
  have := (abs_le.1 (h.fibre z (up_succ L n o)).size).2
  rw [add_right_comm, excess_fibre_step_bound S h.fine z (up_succ L n o), ← add_assoc] at this; linarith [h.into n (by omega)]

theorem moved (l : n < R) : Matches (g + L.up (n + 1) + o) (mover z p R n) (p.ker ⊔ z.endo.push ⊤) (S.step z o n) (S.step z o (n + 1)) ((R + 20) * τ) := by
  have τ0 := (excess_nonneg₃ ..).trans (h.into 0 (by simp))
  have row {n} (l : n < R) : g + p.e none + (L.up (n + 1) + o) + L.up (R - (n + 1)) = g + p.e none + (L.up R + o) := by rw [add_assoc, up_rest L l]
  have top n : (raised z (R - (n + 1))).endo.map (𝒟.span (L.up (n + 1) + o) S.Z) ⊔ S.step z o n = S.step z o (n + 1) ⊔ S.step z o n := by
    rw [step_eq z S o (n + 1), sup_assoc, sup_of_le_right (show 𝒟.span (L.up R + o) S.A ≤ S.step z o n from le_sup_right)]
  let f n := height S o n - (S.step z o n).size (g + p.e none + (L.up R + o))
  have eq {n} (l : n < R) := (excess_sup_self₂ ..).symm.trans ((congrArg (exc (g + p.e none + (L.up R + o)) · (S.step z o n)) (top n)).trans
    ((excess_sup_self₂ ..).trans (excess_eq_size_sub_size_of_le (step_le z S h.fine l o) _)))
  have one := single_le_sum (f := fun n => f (n + 1) - f n + τ) (fun n m => by
    have l := mem_range.1 m
    have := (excess_mono₂ le_rfl (le_sup_left.trans (step_lower z S h.fine l o).le) _).trans (Scalar.excess_scalar_map_le _ (g + p.e none + (L.up (n + 1) + o)) (𝒟.span (L.up (n + 1) + o) S.Z) _)
    rw [row l, eq l, excess_fibre_step_bound S h.fine z (up_succ L n o)] at this; simp only [f]; linarith [h.into n (by omega)]) (mem_range.2 l)
  have all := (excess_fibre_step_bound S h.fine (raised z (R - 0)) (up_rest L R.zero_le o)).ge.trans' (le_add_of_nonneg_right (excess_nonneg₃ ..))
  rw [← step_eq, ← step_last z, excess_eq_size_sub_size_of_le (by simpa [Stairs.chain] using (chain_spec z S h.fine h.flat).1 R.zero_le)] at all
  rw [sum_add_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul] at one
  have := (h.fibre z (up_succ L n o)).comp (τ := R * τ) (raised z (R - (n + 1))) rfl (I' := S.step z o n)
    (by rw [add_right_comm g, row l]; exact h.fine.plain (step_def z S h.fine h.flat l.le)) (le_sup_left.trans (step_lower z S h.fine l o).le) (by
      rw [add_right_comm g, row l, eq l, excess_fibre_step_bound S h.fine z (up_succ L n o)]; simp only [f] at one; linarith [h.into n (by omega)]) (by positivity)
  rw [top, sup_of_le_left (step_le z S h.fine l o), ← add_assoc] at this; exact this.mono (by linarith)

end Level

theorem Level.spans {S : Stairs 𝒟 (g + p.e none) L.f R} {z} (h : Level z S (o + t) τ) (l : n < R) : Matches (g + L.up (n + 1) + o + t) (mover z p R n)
    (p.ker ⊔ z.endo.push ⊤) (𝒟.span t (S.chain z o n)) (𝒟.span t (S.chain z o (n + 1))) ((R + 20) * τ) := by
  obtain ⟨a, b⟩ := add_eq_zero.1 h.flat
  refine (add_assoc _ o t ▸ h.moved l).congr ?_ ?_ <;> rw [add_right_comm _ t, mover_row L l, Stairs.chain, ite_eq_left (by omega)] <;>
    exact ⟨h.fine.plain ((step_def z S h.fine a (by omega)).span h.fine b), gap_step z S h.fine a (by omega) t⟩

def Summed (Λ e : ℝ) (R k : ℕ) (q : ℕ → ℝ → Prop) : Prop := ∃ r : ℕ → ℝ, Power Λ e k (∑ n ∈ range R, r n) ∧ ∀ n < R, 0 ≤ r n ∧ ∀ x ≥ r n, q n x

namespace Summed

variable {Λ e c : ℝ} {q q' : ℕ → ℝ → Prop}

theorem imp (h : Summed Λ e R k q) (f : ∀ n < R, ∀ x ≥ 0, q n x → q' n x) (l : k ≤ m := by decide) : Summed Λ e R m q' :=
  let ⟨r, s, a⟩ := h; ⟨r, s.mono l, fun n l => ⟨(a n l).1, fun x k => f n l x ((a n l).1.trans k) ((a n l).2 x k)⟩⟩

theorem mul (h : Summed Λ e R k q) (f : ∀ n < R, ∀ x ≥ 0, q n x → q' n (Λ * x)) : Summed Λ e R (k + 1) q' := by
  obtain ⟨r, s, a⟩ := h.imp (q' := (q' · <| Λ * ·)) f le_rfl
  have p : 0 < Λ := by linarith [s.big]
  exact ⟨(Λ * r ·), mul_sum _ r Λ ▸ s.mul le_rfl, fun n l => ⟨mul_nonneg p.le (a n l).1, fun x k => mul_div_cancel₀ x p.ne' ▸ (a n l).2 _ ((le_div_iff₀' p).2 k)⟩⟩

theorem and : Summed Λ e R k q → Summed Λ e R m q' → Summed Λ e R (max k m + 1) fun n x => q n x ∧ q' n x
  | ⟨r, s, a⟩, ⟨r', t, b⟩ => ⟨r + r', (s.add t).of_le sum_add_distrib.le, fun n l => ⟨add_nonneg (a n l).1 (b n l).1, fun x k =>
    ⟨(a n l).2 x ((le_add_of_nonneg_right (b n l).1).trans k), (b n l).2 x ((le_add_of_nonneg_left (a n l).1).trans k)⟩⟩⟩

theorem all {q : ℕ → ℕ → ℝ → Prop} (l : m + 1 ≤ Λ) (h : ∀ i ≤ m, Summed Λ e R k (q i)) : Summed Λ e R (k + 1) fun n x => ∀ i ≤ m, q i n x := by
  choose! r s a using h
  exact ⟨fun n => ∑ i ∈ Iic m, r i n, ((s m le_rfl).sum (by simpa) fun i k => s i (mem_Iic.1 k)).of_le sum_comm.le, fun n k =>
    have p i (l : i ∈ Iic m) := (a i (mem_Iic.1 l) n k).1
    ⟨sum_nonneg p, fun x b i l => (a i l n k).2 x ((single_le_sum p (mem_Iic.2 l)).trans b)⟩⟩

theorem of_le {r : ℕ → ℝ} (h : Power Λ e k (∑ n ∈ range R, r n)) (p : ∀ n < R, 0 ≤ r n) : Summed Λ e R k (r · ≤ ·) := ⟨r, h, fun n l => ⟨p n l, fun _ => id⟩⟩

end Summed

end FormsAsCovers.Summit.Products.Steps
