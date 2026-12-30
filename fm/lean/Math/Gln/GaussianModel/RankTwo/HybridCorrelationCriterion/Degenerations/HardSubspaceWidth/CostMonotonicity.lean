import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.CostMonotonicity

noncomputable section
namespace RankTwoForms.Hybrid.Narrow
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
open Change (indep_prod)

variable {Ω : Lin} [Tensor Ω] {K : SubField Ω} {P : Class Ω} {c : Ω.Sub Unit → ℝ} {ι κ : Type} [Finite ι] [Finite κ] {Y : Ω.Sub ι} {N A N' A' Q : Ω.Sub Unit}

theorem exists_indep_packing (r : K.Rich) (κ : Type) [Finite κ] [Nonempty κ] (Y : Ω.Sub ι) : ∃ Φ : Ω.Sub (κ ⊕ Unit), IsPacking Φ ∧ K Φ ∧ Indep Y Φ :=
  have ⟨Φ, p, c⟩ := r.packings κ
  have ⟨g, i⟩ := exists_indep Y Φ
  ⟨_, p.perm g, K.perm_mem g c, i⟩

variable (K) in
def Reaches (Y : Ω.Sub ι) (Z : Ω.Sub κ) : Prop := ∃ R, K R ∧ relImage R Y = Z

theorem Reaches.trans {μ : Type} [Finite μ] {Z : Ω.Sub κ} {W : Ω.Sub μ} : Reaches K Y Z → Reaches K Z W → Reaches K Y W :=
  fun ⟨_, r, e⟩ ⟨_, s, f⟩ => ⟨_, Class.relComp _ s r, by simp [e, f]⟩

theorem reaches_inf {C} (c : K C) (Y : Ω.Sub ι) : Reaches K Y (Y ⊓ C) := ⟨relOfMat 1 ⊓ C.comap .snd, Class.inf _ (by simp) (Class.comap _ c), by ext; simp⟩

variable (K P c) in
structure IsCorankMultiplicativeCost : Prop where
  rich : K.Rich
  le : K.toClass ≤ P
  nonneg (A : _) : 0 ≤ c A
  const {Q : Ω.Sub Unit} : K Q → c Q = 0
  submodular {A B : Ω.Sub Unit} : P A → P B → c (A ⊔ B) + c (A ⊓ B) ≤ c A + c B
  sup {A Q : Ω.Sub Unit} : P A → K Q → Indep A Q → c (A ⊔ Q) = (1 - rk Q) * c A

namespace IsCorankMultiplicativeCost
variable (h : IsCorankMultiplicativeCost K P c)
include h

theorem sup_le (a : P A) (q : K Q) : c (A ⊔ Q) ≤ c A := by linarith [h.submodular a (h.le q), h.const q, h.nonneg (A ⊓ Q)]

theorem inf_le (a : P A) (q : K Q) : c (A ⊓ Q) ≤ c A := by linarith [h.submodular a (h.le q), h.const q, h.nonneg (A ⊔ Q)]

theorem reaches (r : Reaches K A A') (a : P A) : c A' ≤ c A := by
  obtain ⟨R, r, rfl⟩ := r
  obtain ⟨Φ, p, k, i⟩ := exists_indep_packing h.rich (Unit ⊕ Unit) (A.prod R)
  have ⟨ia, ir⟩ := indep_prod.1 i
  have key {B} (b : P B) (i : Indep B Φ) (e : Unit → Unit ⊕ Unit) : c (pack Φ (comap (.pull e) B)) = 2⁻¹ * c B := by
    have z : K (pack Φ (ker (.pull e))) := Class.pack _ k (by in_class)
    have m (B : Ω.Sub Unit) : (B.pow _).map (.pull e) = B := Lin.Sub.ext fun x =>
      ⟨fun m => by obtain ⟨y, n, rfl⟩ := mem_map.1 m; simpa using mem_pow.1 n (e ()), fun m => mem_map.2 ⟨fun _ => x (), mem_pow.2 fun _ => m, by simp⟩⟩
    have r := rk_exact (.pull e) (⊤ : Ω.Sub _)
    rw [top_inf_eq, show map (.pull e) (⊤ : Ω.Sub _) = ⊤ by simpa using m ⊤] at r
    rw [show comap (.pull e) B = B.pow _ ⊔ ker (.pull e) by rw [← Lin.Sub.comap_map, m], p.packs.pack_sup (.base (by sites)) (.base (by sites)), p.packs.pack_pow i.symm,
      Cut.pow_unit, h.sup b z (by sites), p.rk_pack (by sites), eq_sub_of_add_eq r]
    norm_num
  have x : P (pack Φ (A.comap .fst)) := Class.pack _ (h.le k) (Class.comap _ a)
  have y := Class.pack _ k r
  have z : K (pack Φ (ker .snd)) := Class.pack _ k (by in_class)
  have l := (h.sup_le (Class.inf _ x (h.le y)) z).trans (h.inf_le x y)
  rw [← p.packs.pack_inf, ← p.packs.pack_sup (.base (by sites)) (.base (by sites)), ← Lin.Sub.comap_map, ← relImage, key (Class.relImage _ (h.le r) a) (by sites), key a ia] at l
  linarith

variable [Complete Ω]

theorem inf (a : P A) (q : K Q) (i : Indep A Q) : c (A ⊓ Q) = rk Q * c A := by
  obtain ⟨R, U, r, -, _, _, _⟩ := i.exists_countable
  obtain ⟨C, k, _, e⟩ := h.rich.exists_isCompl_off (le_baseConstantPart q) r (by sites)
  have l := h.sup_le (Class.inf _ a (h.le q)) k
  rw [show A ⊓ Q ⊔ C = A ⊔ C by rw [← sup_of_le_right (inf_le_right (a := A) (b := C)), ← sup_assoc, ← i.inf_sup (by sites), e.sup_eq_top]; simp,
    h.sup a k (by sites), show rk C = 1 - rk Q by simpa [eq_sub_iff_add_eq'] using rk_add_of_isCompl e] at l
  linarith [h.submodular a (h.le q), h.const q, h.sup a q i]

private theorem pack_le_aux {R : Ω.Sub (ι ⊕ κ)} {Φ Ψ} (r : K R) (y : P Y) (p : IsPacking Φ) (q : IsPacking Ψ) (k : K Φ) (d : K Ψ)
    (i : Indep Y Φ ∧ Indep R Φ ∧ Indep Y Ψ ∧ Indep R Ψ ∧ Indep Φ Ψ) : Nat.card κ * c (pack Ψ (R.relImage Y)) ≤ Nat.card ι * c (pack Φ Y) := by
  obtain ⟨_, _, _, _, _⟩ := i
  have a := Class.pack _ (h.le k) y
  have b := Class.pack _ (h.le d) (Class.relImage _ (h.le r) y)
  have k' := Class.packBase _ k
  have d' := Class.packBase _ d
  have pw (μ : Type) [Finite μ] : (packBase Φ ⊓ packBase Ψ).pow μ = (packBase Φ).pow μ ⊓ (packBase Ψ).pow μ := by ext; simp [forall_and]
  have e {Q} (i : Indep (Y.comap .fst ⊓ R) Q) : R.relImage (Y ⊓ pow ι Q) ⊓ Q.pow κ = R.relImage Y ⊓ Q.pow κ := by
    refine le_antisymm (by gcongr; simp) (le_inf ?_ inf_le_right)
    rw [relImage, ← map_inf_pow i]
    exact Lin.Sub.map_mono _ fun x => by simp +contextual
  have l : Reaches K (pack Φ Y ⊓ packBase Ψ) (pack Ψ (R.relImage Y) ⊓ packBase Φ) := by
    refine .trans (Z := Y ⊓ (packBase Φ ⊓ packBase Ψ).pow ι) ⟨_, Class.relSymm _ k, ?_⟩
      (.trans ⟨R, r, rfl⟩ ((reaches_inf (Class.pow _ (Class.inf _ k' d')) _).trans ⟨Ψ, d, ?_⟩))
    · rw [relImage_relSymm, relPreimage, inf_comm, ← unpack, pw, ← inf_assoc, ← p.packs.unpack_pack, ← p.packs.unpack_inf_pow (.base ‹_›), Cut.pow_unit]
    · rw [e (by unfold packBase; sites), relImage, inf_comm, ← pack, pw, ← inf_assoc, q.packs.pack_inf_base, q.packs.pack_inf_pow (.base (by sites)), Cut.pow_unit]
  replace l := h.reaches l (Class.inf _ a (h.le d'))
  have := p.nonempty; have := q.nonempty
  rw [h.inf a d' (.base (by sites)), h.inf b k' (.base (by sites)), p.rk_base, q.rk_base, inv_mul_eq_div, inv_mul_eq_div,
    div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)] at l
  linarith

theorem pack_congr {Φ Ψ} (y : P Y) (p : IsPacking Φ) (q : IsPacking Ψ) (k : K Φ) (d : K Ψ) (i : Indep Y Φ) (j : Indep Y Ψ) : c (pack Ψ Y) = c (pack Φ Y) := by
  have := p.nonempty
  have key {Φ Ψ} (p : IsPacking Φ) (q : IsPacking Ψ) (k : K Φ) (d : K Ψ) (i : Indep Y Φ) (j : Indep Y Ψ) (l : Indep Φ Ψ) : c (pack Ψ Y) ≤ c (pack Φ Y) := by
    simpa using h.pack_le_aux (Class.relOfMat (f := 1) _) y p q k d ⟨i, (Apart Φ).relOfMat, j, (Apart Ψ).relOfMat, l⟩
  obtain ⟨Θ, t, e, l⟩ := exists_indep_packing h.rich ι (Y.prod (Φ.prod Ψ))
  obtain ⟨l, a, b⟩ := by simpa only [indep_prod] using l
  exact ((key t q e d l j b.symm).trans (key p t k e i l a)).antisymm ((key t p e k l i a.symm).trans (key q t d e j l b))

theorem pack_le {Z : Ω.Sub κ} {Φ Ψ} (r : Reaches K Y Z) (y : P Y) (p : IsPacking Φ) (q : IsPacking Ψ) (k : K Φ) (d : K Ψ) (i : Indep Y Φ) (j : Indep Z Ψ) :
    Nat.card κ * c (pack Ψ Z) ≤ Nat.card ι * c (pack Φ Y) := by
  obtain ⟨R, r, rfl⟩ := r
  have := p.nonempty; have := q.nonempty
  obtain ⟨Φ', p', k', a⟩ := exists_indep_packing h.rich ι (Y.prod R)
  obtain ⟨Ψ', q', d', b⟩ := exists_indep_packing h.rich κ (Y.prod (R.prod Φ'))
  simp only [indep_prod] at a b
  rw [h.pack_congr y p' p k' k a.1 i, h.pack_congr (Class.relImage _ (h.le r) y) q' q d' d ((Apart Ψ').relImage b.2.1 b.1) j]
  exact h.pack_le_aux r y p' q' k' d' ⟨a.1, a.2, b⟩

end IsCorankMultiplicativeCost
end RankTwoForms.Hybrid.Narrow
