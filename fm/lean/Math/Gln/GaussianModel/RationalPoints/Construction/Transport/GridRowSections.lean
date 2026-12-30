import Gln.GaussianModel.RationalPoints.Construction.Transport.Pushforward
import Gln.GaussianModel.RationalPoints.Construction.Fourier.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open LineBundle Lin.Sub Function
variable {k : Type} [Field k] [Ground k] {L : Lin} [Module k L.M] [Linear k L] {ι F : Type} [Finite ι] [Finite F] {m n : ℕ+} {ℓ : ℕ} [NeZero ℓ]

variable (k ℓ) in
abbrev Mesh : Type := torsion k ℓ × torsion k ℓ

def axis : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![0, 1]]

theorem axis_one (i) : ∃ j, axis i j = 1 := ⟨i, by fin_cases i <;> rfl⟩

def node {α : Type} : Fin 2 → α × α ≃ α × α := ![.prodComm α α, .refl _]

def slice : Fin 2 → M k → LineBundle (Torus k) →* LineBundle (M k) := ![Fourier.row, Fourier.column]

theorem deg_slice {ξ : LineBundle (Torus k)} {Q} (h : ξ.HasMatrix Q) (i b) : (slice i b ξ).deg = 2 * (Q i i).re := by
  fin_cases i
  exacts [Fourier.deg_row h b, Fourier.deg_column h b]

variable (k ℓ) in
abbrev knots : torsion k ℓ → tors k := AddSubgroup.inclusion (torsion_le ℓ)

open Classical in
def rescale (α : F → kˣ) (N : L.Sub (F × ι)) : L.Sub (F × ι) := N.scalarMap₂ (.diagonal fun p => (α p.1 : k))

omit [Ground k] in
theorem mem_rescale {α : F → kˣ} {N : L.Sub (F × ι)} {y} : y ∈ rescale α N ↔ ∃ x ∈ N, (fun p => (α p.1 : k) • x p) = y := by simp [rescale]

namespace Fibres

def Rows (W : Fibres k L ι) (i : Fin 2) (n : ℕ+) (ξ : LineBundle (Torus k)) (N : L.Sub ((Mesh k ℓ × offsets k m) × ι)) : Prop :=
  ∀ b : torsion k ℓ, W.Pushed (axis i) n (slice i b.1 ξ) (knots k ℓ) (part (Prod.map (fun a => node i (b, a)) id) N)

variable {W : Fibres k L ι} {i : Fin 2} {ξ η : LineBundle (Torus k)} {N N' : L.Sub ((Mesh k ℓ × offsets k m) × ι)}

theorem rows_lo : W.Rows i n ξ (W.bot fun p : Mesh k ℓ × offsets k m => p.2) := fun _ => pushed_lo.mono (part_pi_le ..)

protected theorem Rows.sup [Uncountable k] (h : W.Rows i n ξ N) (h' : W.Rows i n ξ N') : W.Rows i n ξ (N ⊔ N') := fun b =>
  ((h b).sup (h' b)).mono (Lin.Sub.map_sup ..).le

variable (k ℓ m) in
def stack (i : Fin 2) : torsion k ℓ × torsion k ℓ × offsets k m ≃ Mesh k ℓ × offsets k m := (Equiv.prodAssoc ..).symm.trans ((node i).prodCongr (.refl _))

theorem rows_glue {N : torsion k ℓ → L.Sub ((torsion k ℓ × offsets k m) × ι)} (h : ∀ b : torsion k ℓ, W.Pushed (axis i) n (slice i b.1 ξ) (knots k ℓ) (N b)) :
    W.Rows i n ξ (glue (stack k m ℓ i) N) := fun b =>
  (h b).mono fun _ y => by obtain ⟨x, q, rfl⟩ := mem_part.1 y; exact (mem_glue _).1 q b

omit [Module k L.M] [Linear k L] in
theorem bot_eq_stack (i) : (W.bot fun p : Mesh k ℓ × offsets k m => p.2) = glue (stack k m ℓ i) fun _ => W.bot fun p : torsion k ℓ × offsets k m => p.2 :=
  let := Fintype.ofFinite (torsion k ℓ); W.bot_eq_glue (e := stack k m ℓ i) fun _ _ => rfl

theorem Rows.exc_le_sq_mul [CharZero k] [Ranked L] {r : ℝ} (h : W.Rows i n ξ N)
    (few : ∀ b (N : L.Sub ((torsion k ℓ × offsets k m) × ι)), W.Pushed (axis i) n (slice i b ξ) (knots k ℓ) N → exc N (W.bot (·.2)) ≤ r) :
    exc N (W.bot (·.2)) ≤ ℓ ^ 2 * r := by
  let := Fintype.ofFinite (torsion k ℓ)
  refine (excess_mono₃ (le_glue (stack k m ℓ i) N) (W.bot_eq_stack i).ge).trans ?_
  rw [excess_glue₂]
  exact (Finset.sum_le_card_nsmul _ _ r fun b _ => few _ _ (h b)).trans_eq (by rw [Finset.card_univ, Fintype.card_eq_nat_card, card_torsion]; simp)

variable (m ℓ) in
theorem exists_rounding {Q Q' C C'} {twist : LineBundle (Torus k)} (h : ξ.HasMatrix Q) (h' : η.HasMatrix Q') (c : twist.HasMatrix C) (c' : W.twist.HasMatrix C')
    (e : Herm.Effective ((n : ℕ) ^ 2 • (Q' - Q) + (C' - C) - 1)) {lo : Torus k → L.Sub ι}
    (l : ∀ (ω : offsets k m) t, ∀ s ∈ (tors k : Set (M k)) ∪ poles k, lo (along ω t s) ≤ W.lo (along ω t s)) :
    ∃ α : Mesh k ℓ × offsets k m → kˣ, ∀ {i N}, Rows ⟨lo, W.hi, twist⟩ i n ξ N → W.Rows i n η (rescale α N) := by
  have (u : Torus k) := ((((h'.mul h.inv).translate (φ := fun p j => u j + p j) (by fun_prop) u fun _ => rfl).nsmul (φ := fun p j => (n : ℕ) • p j)
    (by fun_prop) n fun _ => rfl).mul (c'.mul c.inv)).generated (by simpa only [sub_eq_add_neg Q', sub_eq_add_neg C'] using e)
  choose g mem ne using fun u => (this u).exists_ne_zero (Subtype.val : offsets k m → _)
  refine ⟨fun p => .mk0 _ (ne (![p.1.1.1, p.1.2.1] - (n : ℕ) • p.2.1) p.2), fun {i N} r b ω => ?_⟩
  let u : Torus k := ![![0, b.1], ![b.1, 0]] i - (n : ℕ) • ω.1
  refine (r b ω).transfer (g := fun s => g u (along ω (axis i) s)) (mem_cast (comp_mem (mem u) fun s => along ω (axis i) s) ?_)
    (fun s p => l ω _ s (p.elim .inl (Or.rec .inr fun ⟨a, q⟩ => .inl (.of_nsmul (q.1 ▸ (knots k ℓ a.1).2) n.ne_zero)))) le_rfl fun _ y => ?_
  · have restrict (ζ : LineBundle (Torus k)) : cover n (slice i b.1 ζ) = pull (fun s j => u j + (n : ℕ) • along ω (axis i) s j) (by unfold along; fun_prop) ζ := by
      fin_cases i <;> refine (pull_pull ..).trans (pull_congr _ _ fun s => funext fun j => ?_) <;> fin_cases j <;> simp [u, along, axis, Matrix.vecHead, Matrix.vecTail]
    simp only [restrict, map_mul, map_inv, pull_pull, onLine, div_eq_mul_inv, mul_inv]
    exact mul_mul_mul_comm ..
  · obtain ⟨_, y', rfl⟩ := mem_part.1 y
    obtain ⟨x, q, rfl⟩ := mem_rescale.1 y'
    refine ⟨_, mem_part.2 ⟨x, q, rfl⟩, fun a s r => ⟨a, r, fun _ => ?_⟩⟩
    have e : (n : ℕ) • s = a.1.1 := r.1
    simp only [Units.val_mk0, Prod.map_snd, Prod.map_fst, id, r.2]
    congr 2
    funext j
    fin_cases i <;> fin_cases j <;> simp [u, along, axis, node, e, Matrix.vecHead, Matrix.vecTail]

end Fibres
end GaussianFoundations.Points.Construction.Transport
