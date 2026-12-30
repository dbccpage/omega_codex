import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {I : Type*} {a a' b : Letters F}

namespace Multiplicity
variable [Complete F] {V : Hodge.Variety F} (M : Multiplicity V) {B : Fibre V.const} {e f g h u φ ψ : B.Arc → ℝ≥0∞} {c d : Letters F}
  {S : Finset (B.Arc → ℝ≥0∞)}

section Sums
open Classical

theorem mults_absorb (fin : a.Finite V) (s : ∀ h ∈ S, B.Order a h) (o : B.Order a h) (m : f ∈ S) (l : f ≤ h) : M.mults a (insert h S) = M.mults a S :=
  (M.anti fin (by simpa [o]) (Finset.subset_insert ..)).antisymm (M.absorb fin s o m l)

theorem mults_mono (fin : a.Finite V) (s : ∀ h ∈ S, B.Order a h) (o : B.Order a f) (p : B.Order a h) (l : f ≤ h) :
    M.mults a (insert f S) ≤ M.mults a (insert h S) :=
  (M.absorb fin (by simpa [o]) p (Finset.mem_insert_self ..) l).trans (M.anti fin (by simpa [o, p]) (by grind))

theorem mults_layer (fin : a.Finite V) (s : ∀ h ∈ S, B.Order a h) (o : B.Order a f) (p : B.Order a h) (q : B.Order a g) (l : f ≤ h) :
    M.mults a (insert h (insert g S)) - M.mults a (insert f (insert g S)) ≤ M.mults a (insert h S) - M.mults a (insert f S) := by
  have h₁ := M.super (s := insert h (insert f S)) (t := insert h (insert g S)) fin (by simpa [o, p]) (by simpa [p, q])
  have h₂ := M.anti (s := insert h S) (t := insert h (insert f S) ∩ insert h (insert g S)) fin (by grind) (by grind)
  rw [show insert h (insert f S) ∪ insert h (insert g S) = insert h (insert f (insert g S)) by grind,
    M.mults_absorb (S := insert f S) fin (by simpa [o]) p (Finset.mem_insert_self ..) l,
    M.mults_absorb (S := insert f (insert g S)) fin (by simpa [o, q]) p (Finset.mem_insert_self ..) l] at h₁
  linarith

theorem mults_mono_on (fin : a.Finite V) (s : ∀ h ∈ S, B.Order a h) (x : B.Order b φ) (o : B.Order c f) (p : B.Order c h) (q : B.Order d g) (le : b + c + d ≤ a)
    (l : ∀ w, g w ≠ 0 → h w ≤ f w) : M.mults a (insert (φ + h) (insert (φ + g) S)) ≤ M.mults a (insert (φ + f) (insert (φ + g) S)) := by
  have o' := (x.add o).mono (le_self_add.trans le)
  have p' := (x.add p).mono (le_self_add.trans le)
  have q' := ((x.mono le_self_add).add q).mono le
  exact (M.cover fin (by simpa [p', q']) x o p q le l (by simp) (by simp)).trans (M.anti fin (by simpa [o', p', q']) (by grind))

theorem mult_mono (fin : a.Finite V) (o : B.Order a g) (p : B.Order a h) (l : g ≤ h) : M.mult a g ≤ M.mult a h := by
  simpa [M.single fin o, M.single fin p] using M.mults_mono (S := ∅) fin (by simp) o p l

theorem mult_nonneg (fin : a.Finite V) (o : B.Order a g) : 0 ≤ M.mult a g :=
  (M.zero fin).ge.trans (M.mult_mono fin .bot o fun _ => zero_le)

theorem mult_le_mults (fin : a.Finite V) (o : B.Order a f) (s : ∀ h ∈ S, B.Order a h ∧ f ≤ h) : M.mult a f ≤ M.mults a S := by
  refine le_trans ?_ (M.anti (t := insert f S) fin (by grind) (by grind))
  induction S using Finset.induction with
  | empty => exact (M.single fin o).ge
  | insert h S _ ih => rw [Finset.insert_comm]; exact (ih (by grind)).trans (M.absorb fin (by grind) (s h (by simp)).1 (by simp) (s h (by simp)).2)

theorem add_le_of_unit (fin : a.Finite V) (o : B.Order a f) (x : B.Order b e) (q : B.Order c g) (p : B.Order a h) (le : b + c ≤ a) (z : e ⊓ g = 0) (l : f ≤ e)
    (m : f ≤ h) (n : g ≤ h) : M.mult a f + M.mult a g ≤ M.mult a h := by
  have q' := q.mono (le_add_self.trans le)
  have h₁ := M.mults_layer (S := ∅) fin (by simp) o p q' m
  have h₂ := M.mults_mono (S := {g}) fin (by simpa) o (x.mono (le_self_add.trans le)) l
  have h₃ := M.mults_mono_on (S := ∅) fin (by simp) .zero .bot x q (by simpa) fun w h => (inf_eq_zero_iff.1 z w h).le
  have h₄ := M.anti (s := {0}) (t := {0, g}) fin (by simp [q', Fibre.Order.bot]) (by simp)
  simp only [zero_add, insert_empty_eq] at h₁ h₃
  rw [M.mults_absorb fin (by simpa) p (by simp) n] at h₁
  linarith [M.single fin o, M.single fin p, M.single fin q', M.single (B := B) fin .bot, M.zero (B := B) fin]

theorem add_le_of_disjoint (fin : a.Finite V) (o : B.Order b f) (q : B.Order c g) (p : B.Order a h) (le : b + c ≤ a) (z : f ⊓ g = 0) (m : f ≤ h) (n : g ≤ h) :
    M.mult a f + M.mult a g ≤ M.mult a h := M.add_le_of_unit fin (o.mono (le_self_add.trans le)) o q p le z le_rfl m n

theorem sum_le_of_units (fin : a.Finite V) {r} {g : ℕ → B.Arc → ℝ≥0∞}
    (t : ∀ i < r, ∃ b c h, b + c ≤ a ∧ B.Order c (g i) ∧ B.Order b h ∧ h ⊓ g i = 0 ∧ ∀ j < i, g j ≤ h) (p : B.Order a u) (l : ∀ i < r, g i ≤ u) :
    ∑ i ∈ .range r, M.mult a (g i) ≤ M.mult a u := by
  induction r generalizing u with
  | zero => exact M.mult_nonneg fin p
  | succ r ih =>
    obtain ⟨b, c, e, le, o, q, z, m⟩ := t r (by omega)
    have x := p.inf (q.mono (le_self_add.trans le))
    grw [Finset.sum_range_succ, ih (fun i _ => t i (by omega)) x fun i c => le_inf (l i (by omega)) (m i c)]
    exact M.add_le_of_unit fin x q o p le z inf_le_right inf_le_left (l r (by omega))

theorem sum_le_of_triangular (fin : a.Finite V) {r} {g : ℕ → B.Arc → ℝ≥0∞} (t : B.Triangular b r g) (o : ∀ i < r, B.Order c (g i)) (le : b + c ≤ a)
    (p : B.Order a u) (l : ∀ i < r, g i ≤ u) : ∑ i ∈ .range r, M.mult a (g i) ≤ M.mult a u :=
  M.sum_le_of_units fin (fun i m => let ⟨h, x⟩ := t i m; ⟨b, c, h, le, o i m, x⟩) p l

theorem sum_inf_layer_le (fin : a.Finite V) {s : Finset I} {g G : I → B.Arc → ℝ≥0∞} (oe : B.Order a' e) (apart : (s : Set I).Pairwise fun i j => G i ⊓ G j = 0)
    (z : ∀ i ∈ s, B.Order b (G i) ∧ ∀ w, g i w ≠ 0 → G i w ≠ 0 ∧ e w ≤ G i w) (o : ∀ i ∈ s, B.Order d (g i)) {t : ℝ≥0} (p : 0 < t)
    (oφ : B.Order c φ) (oψ : B.Order a ψ) (nested : φ ≤ ψ) (l : c + (a' + t • b) + d ≤ a) :
    ∑ i ∈ s, (M.mult a (ψ ⊓ (φ + e ⊓ g i)) - M.mult a φ) ≤ M.mult a ψ - M.mult a φ := by
  obtain ⟨n, big⟩ := exists_nat_gt (s.card / t)
  have n0 : (0 : ℝ≥0) < n := zero_le.trans_lt big
  let δ : ℝ≥0 := (n : ℝ≥0)⁻¹
  let x (j : ℕ) := (j * δ) • e
  let P (f) := M.mults a {φ + f, ψ}
  let Q (i f) := M.mults a {φ + f, φ + g i, ψ}
  have one : ∀ h ∈ ({ψ} : Finset _), B.Order a h := by simpa
  have shift {f} (o : B.Order (a' + t • b) f) := (oφ.add o).mono (le_self_add.trans l)
  have og {i} (m : i ∈ s) := ((oφ.mono le_self_add).add (o i m)).mono l
  have le {j : ℕ} (h : j ≤ n) : (j * δ) • a' ≤ a' := fun X => mul_le_of_le_one_left zero_le (mul_inv_le_one_of_le₀ (mod_cast h) zero_le)
  have ox {j} (h : j ≤ n) : B.Order (a' + t • b) (x j) := (oe.smul _).mono ((le h).trans le_self_add)
  have succ (j) : x (j + 1) = x j + δ • e := by simp [x, add_mul, add_smul]
  have step (j) (h : j < n) : ∑ i ∈ s, (Q i (x (j + 1)) - Q i (x j)) ≤ P (x (j + 1)) - P (x j) := by
    let y (u : Finset I) := x j + δ • (e ⊓ ∑ i ∈ u, G i)
    have oy {u} (m : u ⊆ s) : B.Order (a' + t • b) (y u) := by
      refine ((oe.smul _).add ((oe.inf_add (.sum fun i c => (z i (m c)).1)).smul δ)).mono ?_
      rw [smul_add, ← add_assoc, ← add_smul, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]
      refine add_le_add (by simpa [add_mul] using le (j := j + 1) h) fun X => mul_le_mul_left ((inv_mul_le_iff₀ n0).2 ?_) _
      exact (Nat.cast_le.2 (Finset.card_le_card m)).trans ((div_lt_iff₀ p).1 big).le
    have my : Monotone y := fun u v m w => by
      simp only [y, Pi.add_apply, Pi.smul_apply, Pi.inf_apply, Finset.sum_apply, ENNReal.smul_def, smul_eq_mul]; gcongr
    have sum (u) (m : u ⊆ s) : ∑ i ∈ u, (Q i (x (j + 1)) - Q i (x j)) ≤ P (y u) - P (x j) := by
      induction u using Finset.induction with
      | empty => simp [y, inf_eq_right.2 (show 0 ≤ e from fun _ => zero_le)]
      | insert i u c ih =>
        have ⟨mi, mu⟩ := Finset.insert_subset_iff.1 m
        have h₁ : Q i (y (insert i u)) - Q i (y u) ≤ P (y (insert i u)) - P (y u) :=
          M.mults_layer fin one (shift (oy mu)) (shift (oy m)) (og mi) (add_le_add le_rfl (my (by simp)))
        have h₂ : Q i (x (j + 1)) ≤ Q i (y (insert i u)) := M.mults_mono_on fin one oφ (oy m) (ox h) (o i mi) l fun w q => by
          simp [y, succ, c, ((z i mi).2 w q).2.trans le_self_add]
        have h₃ : Q i (y u) ≤ Q i (x j) := M.mults_mono_on fin one oφ (ox h.le) (oy mu) (o i mi) l fun w q => by
          have : ∑ i ∈ u, G i w = 0 := Finset.sum_eq_zero fun i' m => inf_eq_zero_iff.1 (apart (mu m) mi (by grind)) w ((z i mi).2 w q).1
          simp [y, this]
        rw [Finset.sum_insert c]; linarith [ih mu]
    refine (sum s le_rfl).trans (sub_le_sub_right (M.mults_mono fin one (shift (oy le_rfl)) (shift (ox h)) (add_le_add le_rfl fun w => ?_)) _)
    simp only [y, succ, Pi.add_apply, Pi.smul_apply, Pi.inf_apply, ENNReal.smul_def, smul_eq_mul]; gcongr; exact inf_le_left
  have := Finset.sum_le_sum fun j m => step j (Finset.mem_range.1 m)
  have x0 : x 0 = 0 := by simp [x]
  have xn : x n = e := by simp [x, δ, mul_inv_cancel₀ n0.ne']
  have oa : B.Order a φ := by simpa using shift .bot
  have last := shift (xn ▸ ox le_rfl)
  rw [Finset.sum_range_sub fun j => P (x j), Finset.sum_comm, x0, xn] at this
  refine le_trans (Finset.sum_le_sum fun i m => ?_) (this.trans (sub_le_sub ((M.anti fin (by simp [oψ, last]) (by simp)).trans (M.single fin oψ).le)
    (M.mult_le_mults fin oa (by simp [oa, oψ, nested]))))
  rw [Finset.sum_range_sub fun j => Q i (x j), x0, xn]
  have both := oψ.inf ((oφ.add ((oe.mono le_self_add).inf_add (o i m))).mono ((add_assoc ..).ge.trans l))
  refine sub_le_sub (M.mult_le_mults fin both ?_) ((M.anti fin (by simp [oa, oψ, og m]) (by simp)).trans (M.single fin oa).le)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  exact ⟨⟨last, inf_le_right.trans (add_le_add le_rfl inf_le_left)⟩, ⟨og m, inf_le_right.trans (add_le_add le_rfl inf_le_right)⟩, oψ, inf_le_left⟩

end Sums

theorem sum_layer_le (fin : a.Finite V) {s : Finset I} {g} (z : B.Isolated a' b s g) (o : ∀ i ∈ s, B.Order d (g i)) {t : ℝ≥0} (p : 0 < t)
    (oφ : B.Order c φ) (oψ : B.Order a ψ) (nested : φ ≤ ψ) (l : c + (a' + t • b) + d ≤ a) :
    ∑ i ∈ s, (M.mult a (ψ ⊓ (φ + g i)) - M.mult a φ) ≤ M.mult a ψ - M.mult a φ := by
  obtain ⟨e, G, oe, apart, z⟩ := z
  exact le_trans (Finset.sum_le_sum fun i m => by rw [inf_eq_right.2 (z i m).2.1]) (M.sum_inf_layer_le fin oe apart
    (fun i m => ⟨(z i m).1, fun w q => ⟨ne_bot_of_le_ne_bot q (((z i m).2.1 w).trans ((z i m).2.2 w q)), (z i m).2.2 w q⟩⟩) o p oφ oψ nested l)

theorem sum_inf_le_volume (fin : a.Finite V) {s : Finset I} {g G : I → B.Arc → ℝ≥0∞} (oe : B.Order a' e) (apart : (s : Set I).Pairwise fun i j => G i ⊓ G j = 0)
    (z : ∀ i ∈ s, B.Order b (G i) ∧ ∀ w, g i w ≠ 0 → G i w ≠ 0 ∧ e w ≤ G i w) (o : ∀ i ∈ s, B.Order d (g i)) (l : a' + b + d ≤ a) :
    ∑ i ∈ s, M.mult a (e ⊓ g i) ≤ a.cls V ⬝ a.cls V := by
  have x := oe.mono (le_self_add.trans (le_self_add.trans l))
  refine le_trans ?_ (M.le_volume fin x)
  simpa only [M.zero fin, sub_zero, zero_add, inf_left_idem] using M.sum_inf_layer_le fin oe apart z o one_pos .zero x (fun _ => zero_le) (by simpa)

theorem sum_le_of_isolated (fin : a.Finite V) {s : Finset I} {g} (z : B.Isolated a' b s g) (o : ∀ i ∈ s, B.Order d (g i)) {t : ℝ≥0} (p : 0 < t)
    (l : a' + t • b + d ≤ a) (y : B.Order a u) : ∑ i ∈ s, M.mult a (u ⊓ g i) ≤ M.mult a u := by
  simpa only [M.zero fin, sub_zero, zero_add] using M.sum_layer_le fin z o p .zero y (fun _ => zero_le) (by simpa)

theorem sum_le_volume (fin : a.Finite V) {s : Finset I} {g} (z : B.Isolated a' b s g) (o : ∀ i ∈ s, B.Order d (g i)) {t : ℝ≥0} (p : 0 < t)
    (l : a' + t • b + d ≤ a) : ∑ i ∈ s, M.mult a (g i) ≤ a.cls V ⬝ a.cls V := by
  have ⟨e, _, oe, _, h⟩ := z
  replace oe := oe.mono (le_self_add.trans (le_self_add.trans l))
  exact le_trans (Finset.sum_le_sum fun i m => by rw [inf_eq_right.2 (h i m).2.1]) ((M.sum_le_of_isolated fin z o p l oe).trans (M.le_volume fin oe))

variable {M} in
theorem Fills.scale {Γ : Cell F} {m : ℝ} (h : M.Fills Γ m) (v : Γ.Valid V.toPolarised) {t : ℝ≥0} (p : 0 < t) : M.Fills (.smul t Γ) (t ^ 2 * m) := by
  intro B y a fin l
  have le : Γ.letters ≤ t⁻¹ • a := fun X => (le_inv_mul_iff₀ p).2 (l X)
  have := M.smul t (fin.smul t⁻¹) ((v.isOrder y).mono le)
  rw [smul_inv_smul₀ p.ne'] at this
  exact (mul_le_mul_of_nonneg_left (h B y _ (fin.smul _) le) (by positivity)).trans this.ge

end Multiplicity
end SteinbergRankThree.Gauss
