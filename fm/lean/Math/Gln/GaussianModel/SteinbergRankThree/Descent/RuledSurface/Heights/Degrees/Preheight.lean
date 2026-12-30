import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.ConstantFactor
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.CostMonotonicity

noncomputable section
namespace SteinbergRankThree.Descent.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
open RankTwoForms.Hybrid.Narrow (IsCorankMultiplicativeCost)
variable {L : Lin} [Tensor L] {k : SubField L} {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {B : L.Sub Unit}

structure Preheight (k : SubField L) where
  fin : Class L
  c : L.Sub Unit → ℝ
  cost : IsCorankMultiplicativeCost k fin c
  sup {X Y : L.Sub Unit} : fin X → fin Y → Indep X Y → c (X ⊔ Y) = (1 - rk Y) * c X + (1 - rk X) * c Y
  fin_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : fin X → fin (perm g X)
  c_perm (g X) : c (perm g X) = c X
  dense (ι : Type) [Finite ι] : Dense {X : L.Sub ι | fin X}
  lower {Y ε} : fin Y → 0 < ε → ∀ᶠ X in 𝓝 Y, fin X → c Y ≤ c X + ε

namespace Preheight
variable (P : Preheight k)

theorem fin_const (c : k X) : P.fin X := P.cost.le c

include P in
theorem exists_packing (κ : Type) [Finite κ] [Nonempty κ] {R : Set Site} (c : R.Countable) : ∃ Φ : L.Sub (κ ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On Rᶜ Φ :=
  let ⟨Φ, p, n⟩ := P.cost.rich.packings κ; let ⟨g, o⟩ := exists_on_compl c Φ; ⟨_, p.perm g, k.perm_mem g n, o⟩

open Classical in
def t (Y : L.Sub ι) : ℝ := if h : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ Indep Y Φ then Nat.card ι * P.c (pack h.choose Y) else 0

theorem t_of_isEmpty [IsEmpty ι] (Y : L.Sub ι) : P.t Y = 0 := by simp [t]

theorem t_nonneg (Y : L.Sub ι) : 0 ≤ P.t Y := by
  unfold t; split
  exacts [mul_nonneg (Nat.cast_nonneg _) (P.cost.nonneg _), le_rfl]

theorem t_const (y : k Y) : P.t Y = 0 := by
  unfold t; split
  next h => rw [P.cost.const (Class.pack _ h.choose_spec.2.1 y), mul_zero]
  rfl

variable [Complete L] {P}

theorem t_eq {Φ} (y : P.fin Y) (p : IsPacking Φ) (c : k Φ) (i : Indep Y Φ) : P.t Y = Nat.card ι * P.c (pack Φ Y) := by
  have h : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ Indep Y Φ := ⟨Φ, p, c, i⟩
  have ⟨q, d, j⟩ := h.choose_spec
  rw [t, dite_eq_left h, P.cost.pack_congr y p q c d i j]

theorem t_unit (b : P.fin B) : P.t B = P.c B := by
  obtain ⟨Φ, p, c, i⟩ := RankTwoForms.Hybrid.Narrow.exists_indep_packing P.cost.rich Unit B
  simp [t_eq b p c i, show pack Φ B = B by simpa using p.packs.pack_pow i.symm]

theorem t_perm (y : P.fin Y) (g) : P.t (perm g Y) = P.t Y := by
  cases isEmpty_or_nonempty ι
  · simp [t_of_isEmpty]
  obtain ⟨Φ, p, c, i⟩ := RankTwoForms.Hybrid.Narrow.exists_indep_packing P.cost.rich ι Y
  rw [t_eq y p c i, t_eq (P.fin_perm g y) (p.perm g) (by simpa) (i.perm g), ← Hom.map_pack, P.c_perm]

theorem t_submod (x : P.fin X) (y : P.fin Y) : P.t (X ⊔ Y) + P.t (X ⊓ Y) ≤ P.t X + P.t Y := by
  cases isEmpty_or_nonempty ι
  · simp [t_of_isEmpty]
  obtain ⟨Φ, p, c, i⟩ := RankTwoForms.Hybrid.Narrow.exists_indep_packing P.cost.rich ι (X.prod Y)
  have ⟨i, j⟩ := RankTwoForms.Change.indep_prod.1 i
  rw [t_eq x p c i, t_eq y p c j, t_eq (Class.sup _ x y) p c (i.sup_left j), t_eq (Class.inf _ x y) p c (i.inf_left j),
    p.packs.pack_inf, p.packs.pack_sup i.base j.base, ← mul_add, ← mul_add]
  gcongr _ * ?_
  exact P.cost.submodular (Class.pack _ (P.fin_const c) x) (Class.pack _ (P.fin_const c) y)

theorem t_relImage {R : L.Sub (ι ⊕ κ)} (r : k R) (y : P.fin Y) : P.t (R.relImage Y) ≤ P.t Y := by
  cases isEmpty_or_nonempty ι
  · simp [show Y = ⊥ from le_bot_iff.1 fun _ _ => Lin.Sub.mem_bot.2 (Subsingleton.elim ..), P.t_const (Class.relImage _ r (Class.bot _)), t_nonneg]
  cases isEmpty_or_nonempty κ
  · exact (P.t_of_isEmpty _).trans_le (P.t_nonneg _)
  obtain ⟨Φ, p, c, i⟩ := RankTwoForms.Hybrid.Narrow.exists_indep_packing P.cost.rich ι Y
  obtain ⟨Ψ, q, d, j⟩ := RankTwoForms.Hybrid.Narrow.exists_indep_packing P.cost.rich κ (R.relImage Y)
  rw [t_eq y p c i, t_eq (Class.relImage _ (P.fin_const r) y) q d j]
  exact P.cost.pack_le ⟨R, r, rfl⟩ y p q c d i j

theorem t_sup_pow (x : P.fin X) (b : P.fin B) (d : Indep X B) : P.t (X ⊔ B.pow ι) = (1 - rk B) * P.t X + (Nat.card ι - rk X) * P.t B := by
  cases isEmpty_or_nonempty ι
  · simp [t_of_isEmpty, show X = ⊥ from le_bot_iff.1 fun _ _ => Lin.Sub.mem_bot.2 (Subsingleton.elim ..)]
  obtain ⟨Φ, p, c, i⟩ := RankTwoForms.Hybrid.Narrow.exists_indep_packing P.cost.rich ι (X.prod B)
  have ⟨i, j⟩ := RankTwoForms.Change.indep_prod.1 i
  have j' : Indep (B.pow ι) Φ := (Apart Φ).pow j
  have := Nat.card_pos (α := ι)
  rw [t_eq x p c i, t_eq (Class.sup _ x (Class.pow _ b)) p c (i.sup_left j'), p.packs.pack_sup i.base j'.base,
    show pack Φ (B.pow ι) = B by simpa using p.packs.pack_pow j.symm, P.sup (Class.pack _ (P.fin_const c) x) b ((Apart B).pack j.symm d), p.rk_pack i, t_unit b]
  field_simp

theorem t_inf_pow (x : P.fin X) (b : k B) (d : Indep X B) : P.t (X ⊓ B.pow ι) = rk B * P.t X := by
  cases isEmpty_or_nonempty ι
  · simp [t_of_isEmpty]
  obtain ⟨Φ, p, c, i⟩ := RankTwoForms.Hybrid.Narrow.exists_indep_packing P.cost.rich ι (X.prod B)
  have ⟨i, j⟩ := RankTwoForms.Change.indep_prod.1 i
  rw [t_eq x p c i, t_eq (Class.inf _ x (Class.pow _ (P.fin_const b))) p c (i.inf_left ((Apart Φ).pow j)), p.packs.pack_inf_pow j.symm, mul_left_comm,
    ← P.cost.inf (Class.pack _ (P.fin_const c) x) b ((Apart B).pack j.symm d)]
  simp

end Preheight
end SteinbergRankThree.Descent.Heights
