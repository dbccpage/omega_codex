import Gln.GaussianModel.SteinbergForms.Canonical.Forms.FormAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.GenericSections

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter GaussianFoundations GaussianFoundations.Laurent

variable {m : ℕ} {A : Type} [Ring A] [Sited A] [Filtered A]

omit [Filtered A] in
theorem exists_commuting {I J : Type} [Countable I] [Countable J] (z : I → A) (x : J → A) :
    ∃ g : I → Laurent.Sym, ∀ j, (∀ i, Commute (g j • z j) (x i)) ∧ ∀ i, Commute (g j • z j) (g i • z i) := by
  obtain ⟨U, cU, o⟩ := exists_lies z
  obtain ⟨V, cV, l⟩ := exists_lies x
  obtain ⟨g, copies, off⟩ := exists_copies I Set.countable_empty cU cV (by simp)
  exact ⟨g, fun j => ⟨fun i => Sited.commute (((o.apply j).image _).apart (l.apply i) (off j).symm), fun i =>
    (eq_or_ne j i).elim (· ▸ .refl _) fun n => Sited.commute (((o.apply j).image _).apart ((o.apply i).image _) (copies.pairwise n))⟩⟩

structure Len.Monomials (L : Len m A) where
  Is : Fin (m + 1) → Width → A → Prop
  nef {i w x} : Is i w x → 0 ≤ w
  mem {i w x} : Is i w x → x ∈ form w
  smul {i w x} (g : Laurent.Sym) : Is i w x → Is i w (g • x)
  one {w} : 0 ≤ w → Is 0 w 1
  out (i) {w} : 0 ≤ w → ∃ x, Is i w x
  rest {k} {i : Fin k → _} {w : Fin k → _} {x : Fin k → A} : (∀ j, Is (i j) (w j) (x j)) → Pairwise (fun j l => i j = i l → w j * w l = 0) → L.rest w x = drop m (.ofFn w)
  full {s} {t : _ → ℝ} {x v} : (∀ i, Is i (Pi.single s (t i)) (x i)) → ∑ i, t i ≤ v s → L.rest (Pi.single s <| t ·) x v ≤ 0

namespace Len.Monomials
variable {L : Len m A} (M : L.Monomials)
include M

theorem onto {v w : Width} (p : ∀ k, 0 < v k) (z : 0 ≤ w) : ∀ᶠ N in atTop, ∃ x : Fin N → A, (∀ i, x i ∈ form w) ∧ vol m (v + w) ≤ L.row v x := by
  let P : AddSubmonoid Width :=
    { carrier := {w | 0 ≤ w ∧ ∃ (ι : Type) (_ : Fintype ι) (x : ι → A), (∀ i, x i ∈ form w) ∧ ∀ u ≥ v, vol m (u + w) ≤ L.row u x}
      zero_mem' := ⟨le_rfl, Unit, inferInstance, 1, fun _ => one_form, fun u _ => by rw [add_zero]; exact (L.unit u).ge⟩
      add_mem' := fun ⟨p, _, _, y, h, l⟩ ⟨q, _, _, x, k, n⟩ => ⟨add_nonneg p q, _, inferInstance, _, fun i : _ × _ => mul_form (k i.1) (h i.2), fun u o => by
        have := L.row_mul u x fun _ => h
        grw [sum_const, ← l u o, ← n _ (le_add_of_le_of_nonneg o p)] at this; simpa [add_assoc] using this⟩ }
  obtain ⟨-, ι, _, x, h, l⟩ : w ∈ P := univ_sum_single w ▸ sum_mem fun s _ => by
    obtain ⟨N, n, l⟩ := ((eventually_gt_atTop 0).and <| (tendsto_const_div_atTop_nhds_zero_nat (m * w s)).eventually_le_const (p s)).exists
    have o : 0 ≤ (Pi.single s (w s / N) : Width) := Pi.single_nonneg.2 (div_nonneg (z s) N.cast_nonneg)
    choose x h using (M.out · o)
    convert P.nsmul_mem ⟨o, _, inferInstance, x, (M.mem <| h ·), fun u k => ?_⟩ N
    · rw [← Pi.single_smul', nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    have := M.full (t := fun _ => w s / N) (v := u + Pi.single s (w s / N)) h (by simpa [add_mul, mul_div, add_div] using l.trans (k s))
    exact (sub_nonpos.1 this).trans (L.mono _ fun _ => by simp)
  filter_upwards [eventually_ge_atTop (Fintype.card ι)] with N n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (n.trans (Fintype.card_fin N).ge)
  exact ⟨Function.extend e x 0, fun _ => by classical rw [Function.extend_def]; split <;> simp [h], (l v le_rfl).trans (L.sub id e fun _ => e.injective.extend_apply _ _)⟩

theorem toric [NeZero m] : L.Toric where
  onto := M.onto
  pair {w} z := (M.out 1 z).imp fun x h => ⟨M.mem h, fun v => by
    have e := congrFun (M.rest (i := ![1, 0]) (w := fun _ => w) (x := ![x, 1]) (by simp [h, M.one z]) (by simp [Pairwise, NeZero.ne m])) (v + w)
    have : L.row v ![x, 1] ≤ L.row v (cond · x 1) := L.sub id ![true, false] (by simp)
    simp [Len.rest, drop] at e; linarith⟩
  chain := by
    classical
    let Done {k} (w : Fin k → Width) (x : Fin k → A) := ∀ v ≥ ∑ i, w i, L.rest w x v ≤ 0 ∧ drop m (.ofFn w) v = 0
    let Open {k} (w : Fin k → Width) (x : Fin k → A) := ∃ (e : Fin k ↪ Fin 2 × Fin (m + 1)) (t : _ → ℝ), ∀ j, w j = Pi.single (e j).1 (t j) ∧ M.Is (e j).2 (w j) (x j)
    have eq {k w x} : @Open k w x → L.rest w x = drop m (.ofFn w) := fun ⟨e, t, h⟩ => M.rest (h · |>.2) fun j l n k => by
      have : (e j).1 ≠ (e l).1 := fun h => n (e.injective (Prod.ext h k))
      ext s; simp [(h _).1, Pi.single_apply]; grind
    refine ⟨fun w x => Done w x ∨ Open w x, .inr ⟨.ofIsEmpty, 0, by simp⟩, fun {k w x} h =>
      ⟨fun v l => h.elim (fun h => (h v l).1.trans (h v l).2.ge) fun h => (eq h).le v, fun s t z => ?_⟩⟩
    replace z : 0 ≤ (Pi.single s t : Width) := Pi.single_nonneg.2 z
    by_cases d : Done w x
    · refine ⟨0, zero_mem _, fun g => .inl fun v l => ?_⟩
      rw [Fin.sum_univ_succ] at l
      have i := d v ((le_add_of_nonneg_left z).trans l)
      exact ⟨i.1.trans' (sub_le_sub_left (L.sub id Fin.succ fun _ _ => rfl) _), by
        rw [List.ofFn_succ]; exact sub_eq_zero.2 (i.2.trans (d _ (le_sub_iff_add_le'.2 l)).2.symm)⟩
    replace eq := eq (h.resolve_left d)
    obtain ⟨e, u, h⟩ := h.resolve_left d
    by_cases! full : ∃ i, (s, i) ∉ Set.range e
    · obtain ⟨i, n⟩ := full
      obtain ⟨y, p⟩ := M.out i z
      exact ⟨y, M.mem p, fun g => .inr ⟨⟨_, Fin.cons_injective_of_injective n e.2⟩, vecCons t u, Fin.cases ⟨rfl, M.smul g p⟩ h⟩⟩
    choose j p using full
    refine (d fun v l => ?_).elim
    have q i := p i ▸ h (j i)
    have : L.rest w x v ≤ 0 := (M.full (s := s) (t := u ∘ j) (fun i => (q i).1 ▸ (q i).2) (le_trans (by
      rw [Finset.sum_apply]
      exact sum_le_sum_of_injOn j (fun a _ b _ k => by simpa [p] using congr(e $k)) (by simp) (by simp [(q _).1]) fun i _ _ => M.nef (h i).2 s) (l s))).trans'
        (sub_le_sub_left (L.sub id j (fun _ _ => rfl) (by simp [(q _).1])) _)
    exact ⟨this, eq ▸ this.antisymm (by simpa [Len.rest] using L.le_target (u := fun _ : Unit => v) (v := (v - w ·)) (f := of fun _ => x) fun _ j => widen (M.mem (h j).2))⟩

end Len.Monomials
end SteinbergForms.Canonical.Forms
