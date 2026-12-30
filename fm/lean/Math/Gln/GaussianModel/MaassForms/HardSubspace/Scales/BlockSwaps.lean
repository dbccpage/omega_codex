import Gln.GaussianModel.MaassForms.HardSubspace.Scales.SimultaneousFarFlags
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.DoublingTower

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations Set Lin.Sub Filter Function
variable {L : Lin} [World L] {M J i a m : ℕ} {c l : ℝ}

def block (a m : ℕ) : Set (Fin M) := {p | a ≤ p ∧ p < a + m}

@[simp, grind =] theorem mem_block {p : Fin M} : p ∈ block a m ↔ a ≤ p ∧ p < a + m := .rfl

def swapNat (M a m p : ℕ) : ℕ := if m ≤ a ∧ a + m ≤ M then if p < m then p + a else if a ≤ p ∧ p < a + m then p - a else p else p

def blockSwap (a m : ℕ) : Fin M ↪ Fin M := ⟨fun p => ⟨swapNat M a m p, by grind [swapNat]⟩, fun _ _ => by grind [swapNat]⟩

@[grind =] theorem blockSwap_val (p : Fin M) : (blockSwap a m p).1 = swapNat M a m p := rfl

theorem Lowers.close {y : SubspaceFlag₂ L (Bits M)} (h : Lowers y (.pull (· ∘ blockSwap a m)) l) : Close (y.map (push (blockSwap a m))) y l :=
  have i : Involutive (blockSwap (M := M) a m) := fun p => Fin.ext (by simp only [blockSwap_val, swapNat]; grind)
  close_of_le i fun t v k => (mem_push_equiv (e := i.toPerm)).2 (by simpa using h t v k)

theorem close_of_units {P : Type} [Finite P] [DecidableEq P] {y : SubspaceFlag₂ L (P → Bool)} {p : P}
    (h : ∀ a b t, ∀ v ∈ y t, (fun u => if u p = a then v (update u p b) else 0) ∈ y (t - l)) :
    Close (y.map (push (side ∅))) (y.map (push (side {p}))) l := by
  have {e f : P ↪ P ⊕ P} (A : Apart {p} e f) t : push e (y t) ≤ push f (y (t - l)) := fun v m => mem_push.2 fun z => by
    convert sum_mem (t := .univ) fun a _ => h a (z (e p)) t _ (mem_push.1 m (update z (f p) a)) with u
    simp only [Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; congr 1
    have n q : e q ≠ f p := by simp [A q p]
    refine extend_eq (fun q => ?_) fun q k => ?_
    · rcases eq_or_ne q p with rfl | o
      · rw [extend_apply' _ _ _ (by simpa), update_self]
      · rw [← (A q q).2 ⟨rfl, o⟩, extend_at, update_of_ne o]
    by_cases o : ∃ r, e r = q
    · obtain ⟨r, rfl⟩ := o
      obtain rfl : r = p := by_contra fun o => k ⟨r, ((A r r).2 ⟨rfl, o⟩).symm⟩
      simp
    · rw [extend_apply' _ _ _ o, update_of_ne fun o => k ⟨p, o.symm⟩]
  exact fun t => ⟨this (apart_base _) t, this (apart_base _).symm t⟩

structure Long (c : ℝ) (g : ℕ → Mat (Bits (2 ^ J)) (Bits (2 ^ J))) (y : SubspaceFlag₂ L (Bits (2 ^ J))) : Prop where
  neutral (t) : Neutral (y t)
  bounded : Bounded y
  far : c * √2 ^ J ≤ exchangeDisplacement y univ
  bit : Close (y.map (push (side ∅))) (y.map (push (side {0}))) 9
  half (i : ℕ) : Close (y.map (push (blockSwap (2 ^ i) (2 ^ i)))) y ((i + 1) * 9)
  lowers (j : ℕ) : Lowers y (g j) ((j + 1) * 9)

theorem exists_interleave {F X : Type} [Finite F] [Nonempty F] (g : ℕ → F → X) : ∃ s : ℕ → X, ∀ (i : ℕ) f, ∃ j : ℕ, (j + 1 : ℝ) ≤ (i + 1) * Nat.card F ∧ s j = g i f := by
  have : NeZero (Nat.card F) := ⟨Nat.card_pos.ne'⟩
  let e := (Nat.divModEquiv _).trans ((Equiv.refl ℕ).prodCongr (Finite.equivFin F).symm)
  refine ⟨uncurry g ∘ e, fun i f => ⟨e.symm (i, f), ?_, by simp⟩⟩
  norm_cast; simp [e, add_mul]

theorem whole_eq {P : Type} [Finite P] (y : SubspaceFlag₂ L (P → Bool)) : whole y = exchangeDisplacement y univ := by
  have a (u : P → Bool) (z : P ⊕ P → Bool) : extend Embedding.inr u z = Sum.elim (z ∘ .inl) u := extend_eq (by simp) (by simp)
  have b (u : P → Bool) (z : P ⊕ P → Bool) : extend Embedding.inl u z = Sum.elim u (z ∘ .inr) := extend_eq (by simp) (by simp)
  rw [exchangeDisplacement, ← Apart.gap_eq (e := .inr) (f := .inl) (by simp [Apart]), ← gap_rename (Equiv.sumArrowEquivProdArrow ..), whole]
  congr 2 <;> ext t v <;> simp only [GaussianFoundations.Flag.map_apply, mem_spread, mem_rename, mem_push, a, b] <;> refine ⟨fun h z => ?_, fun h z => h (Sum.elim z z)⟩
  exacts [h (z ∘ .inl), h (z ∘ .inr)]

theorem exists_long [HasFlags] : ∃ c > (0 : ℝ), ∀ (ρ : Type) [Finite ρ] [Nonempty ρ], ∀ᶠ J : ℕ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (g : ρ → ℕ → Mat (Bits (2 ^ J)) (Bits (2 ^ J))), ExistsAdmissibleModel K fun L _ => ∀ r, ∃ y : SubspaceFlag₂ L _, Long c (g r) y := by
  obtain ⟨c, p, H⟩ := exists_far
  refine ⟨c, p, fun ρ _ _ => (H ρ).mono fun J H K _ _ g => ?_⟩
  choose s h using fun r => exists_interleave fun i => Sum.elim
    (fun a : Bool × Bool => .of fun v u => if u 0 = a.1 then v (update u 0 a.2) else 0) fun b => cond b (g r i) (.pull (· ∘ blockSwap (2 ^ i) (2 ^ i)))
  refine (H K s).imp' fun L _ _ H r => (H r).imp fun y ⟨n, b, f, k⟩ => ?_
  choose j o e using h r
  replace k (i : ℕ) f := e i f ▸ (k (j i f)).mono (m := (i + 1) * 9) (by have := o i f; norm_num at this; linarith [i.cast_nonneg (α := ℝ)])
  exact ⟨n, b, whole_eq y ▸ f, close_of_units fun a b => by simpa [Lowers] using k 0 (.inl (a, b)), fun i => (k i (.inr false)).close, fun i => k i (.inr true)⟩

theorem ex_block (y : SubspaceFlag₂ L (Bits M)) (o : (a + 1) * m ≤ M) : ex y (block (a * m) m) = ex (y.map (push (blockSwap (a * m) m))) (block 0 m) := by
  have : a * m = 0 ∨ m ≤ a * m := by cases a <;> simp [add_mul]
  rw [ex_push]; congr 1; rw [add_mul] at o; generalize a * m = b at *; grind [swapNat]

namespace Long
variable {g : ℕ → Mat (Bits (2 ^ J)) (Bits (2 ^ J))} {y : SubspaceFlag₂ L (Bits (2 ^ J))} (h : Long c g y) (o : i ≤ J)
include h o

theorem doublingTower_blockSwap : IsDoublingTower y (fun i => block 0 (2 ^ i)) (fun i => blockSwap (2 ^ i) (2 ^ i)) i 9 where
  pos := by norm_num
  succ j k := by have := Nat.pow_le_pow_right two_pos (k.trans_le o); ext; simp only [mem_symmDiff]; grind [swapNat]
  sub := by have := i.two_pow_pos; grind
  fix j k p n := Fin.ext (by have := Nat.pow_le_pow_right two_pos k; simp only [blockSwap_val, swapNat, mem_block] at n ⊢; split_ifs <;> omega)
  zero := by convert h.bit; ext; simp
  half j _ := h.half j

theorem upper : exchangeDisplacement y (block 0 (2 ^ i)) ≤ 279 * √2 ^ i := (h.doublingTower_blockSwap o).tower.upper.trans_eq (by ring)

theorem lower : c * √2 ^ i ≤ exchangeDisplacement y (block 0 (2 ^ i)) + (i + 1) * 270 := by
  have := (h.doublingTower_blockSwap le_rfl).tower.le o
  rw [show block 0 (2 ^ J) = (univ : Set (Fin (2 ^ J))) by grind] at this
  grw [← h.far, ← le_add_of_nonneg_right (a := c * _) (by positivity), mul_div_cancel_right₀ _ (by positivity), le_div_iff₀ (by positivity)] at this
  linarith [i.cast_nonneg (α := ℝ)]

theorem thin (k : (a + 1) * 2 ^ i ≤ 2 ^ J) (e : Close (y.map (push (blockSwap (a * 2 ^ i) (2 ^ i)))) y l) (s : l ≤ 27 * √2 ^ i) :
    Thin (ex y (block (a * 2 ^ i) (2 ^ i))) (109368 * √2 ^ i) := by
  have p : 0 < √2 ^ i := by positivity
  rw [ex_block y k, show 109368 * √2 ^ i = 4 * (49 * (62 * 9 * √2 ^ i)) by ring]
  exact Thin.close (h.doublingTower_blockSwap o).thin ((h.upper o).trans (by linarith)) (by positivity) ((e.mono (by linarith)).map _) ((e.mono (by linarith)).map _)

end Long
end Maass.HardSubspace₂.Scales
