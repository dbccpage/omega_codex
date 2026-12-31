import Gln.GaussianModel.Foundations.Lines.Product.Line

noncomputable section
namespace GaussianFoundations.Lines.Product
open ENNReal
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {A' : Line L r'} {k l : Fin 8}
  {X Y Z V : L} {c d q s t v w ε : ℝ}

structure Mesh (A : Line L r) (A' : Line L r') (k l : Fin 8) (ε : ℝ) where
  (i j : Fin 8)
  pos : 0 < ε
  apart : i ≠ k ∧ j ≠ l ∧ k ≠ l ∧ i ≠ l ∧ j ≠ k ∧ i ≠ j

theorem exists_mesh (A : Line L r) (A' : Line L r') (h : k ≠ l) (hε : 0 < ε) : Nonempty (Mesh A A' k l ε) := by
  obtain ⟨i, j, p⟩ : ∃ i j, i ≠ k ∧ j ≠ l ∧ k ≠ l ∧ i ≠ l ∧ j ≠ k ∧ i ≠ j := by revert k l; decide +kernel
  exact ⟨i, j, hε, p⟩

namespace Mesh
variable (P : Mesh A A' k l ε)

def copy : L ≃o L := (A.swap P.i k).map.trans (A'.swap P.j l).map

theorem lies_copy (hY : Lies {(r, k), (r', l)} Y) : Lies {(r, P.i), (r', P.j)} (P.copy Y) := by
  have := P.apart
  have := lies_swap A P.i k {(r', l)} Y
  exact (lies_swap A' P.j l {(r, P.i)} ((A.swap P.i k).map Y)).mono

theorem copy_left (hX : Lies {(r, k)} X := by legs) : P.copy X = (A.swap P.i k).map X :=
  have := P.apart
  have := lies_swap_one A P.i hX
  A'.swap_fixed P.j l ((A.swap P.i k).map X)

theorem copy_right (hX : Lies {(r', l)} X := by legs) : P.copy X = (A'.swap P.j l).map X :=
  have := P.apart
  congrArg (A'.swap P.j l).map (A.swap_fixed P.i k X)

@[simp] theorem copy_deg : P.copy ((A.tripod k).deg t) = (A.tripod P.i).deg t := by rw [P.copy_left, swap_deg]
@[simp] theorem copy_deg' : P.copy ((A'.tripod l).deg t) = (A'.tripod P.j).deg t := by rw [P.copy_right, swap_deg]
@[simp] theorem copy_step (a : A.Point) : P.copy (a.step k t) = a.step P.i t := by rw [P.copy_left]; simp
@[simp] theorem copy_step' (b : A'.Point) : P.copy (b.step l t) = b.step P.j t := by rw [P.copy_right]; simp

def mul (Y Z : L) : L := res A' P.j l (2 * ε) (res A P.i k (2 * ε) (P.copy Y ⊓ Z))

def value (a : A.Point) (Y : L) : L := span {(r, P.i)} (a.step P.i ε) (P.copy Y)

theorem lies_mul (hY : Lies {(r, k), (r', l)} Y) (hZ : Lies {(r, k), (r', l)} Z) : Lies {(r, k), (r', l)} (P.mul Y Z) := by
  have := P.apart
  have := P.lies_copy hY
  unfold mul; legs

theorem lies_value (a : A.Point) (hY : Lies {(r, k), (r', l)} Y) : Lies {(r', P.j)} (P.value a Y) := by
  have := P.lies_copy hY
  unfold value; legs

macro_rules | `(tactic| lies_atom) => `(tactic| first | apply lies_mul | apply lies_value)
macro_rules | `(tactic| lies_rule) => `(tactic| apply lies_mul)

theorem value_le_iff (a : A.Point) (Y V : L) (hV : Lies {(r', l)} V := by legs) : P.value a Y ≤ P.copy V ↔ Y ≤ a.step k ε ⊔ V := by
  have := P.apart
  have : Lies {(r', P.j)} (P.copy V) := P.copy_right hV ▸ lies_swap_one A' P.j hV
  rw [value, span_le_iff, ← P.copy_step, ← P.copy.map_sup, P.copy.le_iff_le, sup_comm]

theorem value_le_deg (a : A.Point) (hw : Y ≤ (A'.tripod l).deg w) : P.value a Y ≤ (A'.tripod P.j).deg w :=
  P.copy_deg' ▸ (P.value_le_iff a Y ((A'.tripod l).deg w)).2 (le_sup_of_le_right hw)

theorem value_ne_bot {a : A.Point} (ne : ¬Y ≤ a.step k ε) : P.value a Y ≠ ⊥ := by simpa [ne] using P.value_le_iff a Y ⊥

theorem mul_total {u v : ℝ → L} {e e' : ℝ} (hY : Y ≤ total u v s) (hZ : Z ≤ total u v t)
    (fst : ∀ s t, res A P.i k (2 * ε) (P.copy (u s) ⊓ u t) ≤ u (s + t - e))
    (snd : ∀ s t, res A' P.j l (2 * ε) (P.copy (v s) ⊓ v t) ≤ v (s + t - e'))
    (hu : ∀ s, Lies {(r, k)} (u s) := by legs) (hv : ∀ s, Lies {(r', l)} (v s) := by legs) :
    P.mul Y Z ≤ total u v (s + t - e - e') := by
  obtain ⟨hi, hj, _⟩ := P.apart
  have hu' s : Lies {(r, P.i)} (P.copy (u s)) := P.copy_left (hu s) ▸ lies_swap_one A P.i (hu s)
  have hv' s : Lies {(r', P.j)} (P.copy (v s)) := P.copy_right (hv s) ▸ lies_swap_one A' P.j (hv s)
  refine (res_mono (res_mono (inf_le_inf (P.copy.monotone hY) hZ))).trans ?_
  rw [total, P.copy.map_iSup]; simp only [P.copy.map_inf]
  rw [Exact.iSup_inf {(r, P.i), (r', P.j)}, res_iSup hi, res_iSup hj]; refine iSup_le fun x => ?_
  rw [total, Exact.inf_iSup {(r, k), (r', l)}, res_iSup hi, res_iSup hj]; refine iSup_le fun y => ?_
  rw [inf_inf_inf_comm]
  exact (le_inf (res_le_of_le hj ((res_mono inf_le_left).trans (fst x y)))
    ((res_mono (res_le_of_le hi inf_le_right)).trans (snd _ _))).trans (le_total_of_eq _ _ (by ring))

theorem mul_degree (hY : Y ≤ total (A.tripod k).deg (fun v => (A'.tripod l).deg (v / q)) s)
    (hZ : Z ≤ total (A.tripod k).deg (fun v => (A'.tripod l).deg (v / q)) t) :
    P.mul Y Z ≤ total (A.tripod k).deg (fun v => (A'.tripod l).deg (v / q)) (s + t) := by
  simpa using P.mul_total (e := 0) (e' := 0) hY hZ (fun _ _ => by simpa using res_deg P.apart.1)
    fun _ _ => by simpa [add_div] using res_deg P.apart.2.1

theorem mul_weighted (hq : 0 < q) (a : A.Point) (b : A'.Point) (hY : Y ≤ total (a.step k) (fun v => b.step l (v / q)) s)
    (hZ : Z ≤ total (a.step k) (fun v => b.step l (v / q)) t) :
    P.mul Y Z ≤ total (a.step k) (fun v => b.step l (v / q)) (s + t - 2 * ε - 2 * ε * q) :=
  P.mul_total hY hZ (fun _ _ => by simpa using res_step P.apart.1 a)
    fun _ _ => by simpa [add_div, sub_div, hq.ne'] using res_step P.apart.2.1 b

theorem mul_order (a : A.Point) (b : A'.Point) (hY : Y ≤ total (a.step k) (b.step l) s) (hZ : Z ≤ total (a.step k) (b.step l) t)
    (le : c ≤ s + t - 4 * ε) : P.mul Y Z ≤ total (a.step k) (b.step l) c := by
  have := P.mul_weighted (Y := Y) (Z := Z) (s := s) (t := t) one_pos a b
  simp only [div_one] at this
  exact (this hY hZ).trans (((a.flag k).total (b.flag l)).anti (by linarith))

theorem mul_deg (hY : Y ≤ (A.tripod k).deg s) (hZ : Z ≤ (A.tripod k).deg t) : P.mul Y Z ≤ (A.tripod k).deg (s + t) :=
  have h := P.apart
  res_le_of_le h.2.1 ((res_mono (inf_le_inf (P.copy_deg ▸ P.copy.monotone hY) hZ)).trans (res_deg h.1))

theorem mul_deg' (hY : Y ≤ (A'.tripod l).deg s) (hZ : Z ≤ (A'.tripod l).deg t) : P.mul Y Z ≤ (A'.tripod l).deg (s + t) :=
  have h := P.apart
  (res_mono (res_le_of_le h.1 (inf_le_inf ((P.copy.monotone hY).trans_eq P.copy_deg') hZ))).trans (res_deg h.2.1)

theorem mul_zero (a : A.Point) (b : A'.Point) (hY : Y ≤ a.step k (2 * ε + s) ⊔ b.step l (2 * ε + t)) :
    P.mul Y Z ≤ a.step k s ⊔ b.step l t := by
  obtain ⟨hi, hj, _⟩ := P.apart
  refine (res_mono (res_mono (inf_le_of_left_le (P.copy.monotone hY)))).trans ?_
  rw [P.copy.map_sup, res_sup hi, res_sup hj, copy_step, copy_step']
  exact sup_le_sup (res_le_of_le hj (res_le (rem_le_step hi a le_sup_left)))
    (res_le (rem_le_step hj b (le_sup_of_le_left (res_le_of_le hi le_rfl))))

theorem layer_le (a : A.Point) (hX : X ≤ a.step k v) (le : X ≤ Z ⊔ a.step k (v + ε)) (hY : Lies {(r, k), (r', l)} Y)
    (hZ : Lies {(r, k), (r', l)} Z) : res A' P.j l (2 * ε) (P.value a Y ⊓ X) ≤ P.mul Y Z ⊔ a.step k (v + ε) := by
  obtain ⟨hi, hj, _⟩ := P.apart
  have := P.lies_copy hY
  have p : P.value a Y ⊓ X ≤ res A P.i k (2 * ε) (P.copy Y ⊓ Z) ⊔ a.step k (v + ε) := by
    refine (inf_le_inf_left _ (le_inf_sup hX ((a.flag k).anti (by linarith [P.pos])) le)).trans ?_
    rw [Exact.sup_inf' {(r, k), (r', l)}]
    exact sup_le ((value_le hi a {(r, k), (r', l)} inf_le_right).trans (by gcongr; exact inf_le_left)) (inf_le_of_right_le le_sup_right)
  exact (res_mono p).trans ((res_sup hj).trans_le (sup_le_sup_left (res_le_of_le hj le_rfl) _))

theorem rank_le_mul [Infinite A.Point] [Infinite A'.Point] (ne : Y ≠ ⊥) (bY : Y ≤ (A.tripod k).deg d ⊓ (A'.tripod l).deg w)
    (bZ : Z ≤ (A.tripod k).deg s ⊓ (A'.tripod l).deg t) (hY : Lies {(r, k), (r', l)} Y := by legs)
    (hZ : Lies {(r, k), (r', l)} Z := by legs) : rank {(r, k), (r', l)} Z ≤ rank {(r, k), (r', l)} (P.mul Y Z) := by
  obtain ⟨hi, hj, _⟩ := P.apart
  obtain ⟨a, ha⟩ := exists_value P.pos (bY.trans inf_le_left) ne
  obtain ⟨n, hn⟩ := Archimedean.arch s P.pos
  rw [nsmul_eq_mul] at hn
  have z : Disjoint Z (a.step k (n * ε)) :=
    ((a.graded k).isCompl _).disjoint.mono_left (bZ.trans (inf_le_of_left_le ((A.tripod k).mono hn)))
  rw [← excess_of_disjoint _ z]
  refine (excess_le_of_layers _ (W := P.mul Y Z) (a.flag k) P.pos.le n fun v _ _ => ?_).trans (excess_le_rank _ _ _)
  refine (excess_le_res hj _ P.pos (P.value_ne_bot ha) (P.value_le_deg a (bY.trans inf_le_right))
    (inf_le_of_left_le (bZ.trans inf_le_right))).trans (excess_le_of_le_sup _ ?_)
  exact le_inf_sup (res_le_of_le hj (inf_le_of_right_le inf_le_right)) ((a.flag k).anti (by linarith [P.pos]))
    (P.layer_le a inf_le_right (inf_le_of_left_le le_sup_left) hY hZ)

end Mesh

theorem corank_zeros {ι : Type} [Infinite A'.Point] (h : k ≠ l) (a : ι → A.Point) (b : ι → A'.Point) (z : A.Point) (hε : 0 < ε)
    (hY : Lies {(r, k), (r', l)} Y) (hw : Y ≤ (A'.tripod l).deg w) (ne : ¬Y ≤ z.step k ε)
    (zeros : ∀ n, Y ≤ (a n).step k (3 * ε) ⊔ (b n).step l (3 * ε)) (c : ℝ) :
    excess {(r, k), (r', l)} ⊤ ((⨅ n, (a n).step k ε ⊔ (b n).step l ε) ⊔ z.step k c) ≠ ∞ := by
  obtain ⟨P⟩ := exists_mesh A A' h hε
  obtain ⟨hi, hj, _⟩ := P.apart
  have le : P.mul Y ⊤ ≤ ⨅ n, (a n).step k ε ⊔ (b n).step l ε :=
    le_iInf fun n => P.mul_zero _ _ (by rw [show 2 * ε + ε = 3 * ε by ring]; exact zeros n)
  have : Lies {(r, k), (r', l)} (⨅ n, (a n).step k ε ⊔ (b n).step l ε) := by legs
  generalize ⨅ n, (a n).step k ε ⊔ (b n).step l ε = I at *
  have layer (v) (hv : 0 ≤ v) : excess {(r, k), (r', l)} (z.step k v) (I ⊔ z.step k (v + ε)) ≠ ∞ := by
    have p := (P.layer_le (v := v) z le_rfl (by simp) hY lies_top).trans (sup_le_sup_right le _)
    have q := corank_res hj hε (P.value_ne_bot ne) (P.value_le_deg z hw)
    rw [res_inf hj] at p
    have : Lies {(r', l)} (res A' P.j l (2 * ε) (P.value z Y)) := by legs
    generalize res A' P.j l (2 * ε) (P.value z Y) = J at *
    refine ne_top_of_le_ne_top (b := excess {(r, k), (r', l)} (z.step k v ⊓ ⊤) (z.step k (v + ε) ⊔ J)) ?_ ?_
    · rw [excess_mul {(r, k)} {(r', l)}, z.excess_step k hv (by linarith)]
      exact mul_ne_top ofReal_ne_top (ne_top_of_le_ne_top ofReal_ne_top q)
    · rw [inf_top_eq, ← excess_self_inf _ (Y := _ ⊔ J), Exact.inf_mixed {(r, k)}]; exact excess_mono _ le_rfl (by order)
  obtain ⟨n, hn⟩ := Archimedean.arch c hε
  refine ne_top_of_le_ne_top ?_ (excess_mono _ le_rfl (sup_le_sup_left ((z.flag k).anti hn) I))
  clear hn
  induction n with
  | zero => simp [(z.flag k).top, excess_of_le {(r, k), (r', l)} (le_refl (⊤ : L))]
  | succ n ih =>
    rw [succ_nsmul]
    refine ne_top_of_le_ne_top (add_ne_top.2 ⟨ih, ?_⟩) (excess_triangle _ _ (I ⊔ z.step k (n • ε)) _)
    refine ne_top_of_le_ne_top ?_ (excess_sup_le _ _ _ _)
    rw [excess_of_le _ le_sup_left, zero_add]; exact layer _ (by positivity)

end GaussianFoundations.Lines.Product
