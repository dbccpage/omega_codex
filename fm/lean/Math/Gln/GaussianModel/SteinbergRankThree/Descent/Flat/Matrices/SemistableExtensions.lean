import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.Mixture
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.NaturalTests

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {K F : Lin} [Tensor K] [Tensor F] {κ : Type} [Finite κ] {α : Type*} [Fintype α] {P : Set Site} {a b δ η : ℝ} {X : F.Sub κ} {g : Perm Site}

theorem rk_down_inf {S : Set Site} {M : F.Sub Unit} (c : Cancel S ⊥ M) {Y} (x : On c.newᶜ X) (y : On (S ∪ c.new)ᶜ Y) :
    rk M * rk (c.down X ⊓ Y) = rk (X ⊓ Y ⊓ M.pow κ) := by
  rw [← c.down_inf_off y (by simp), c.rk_down (by sites)]
  simpa [rk_bot] using mul_div_cancel₀ _ c.pos.ne'

theorem exists_cancelled [Complete F] [IsRich F] (p : P.Countable) {Q B : F.Sub Unit} (q : On Pᶜ Q) (l : B ≤ Q) :
    ∃ C : F.Sub Unit, rk Q * rk C = rk B ∧ (∀ R ⊆ P, On Rᶜ B → On Rᶜ C) ∧
      ∀ ⦃κ : Type⦄ [Finite κ] ⦃X : F.Sub κ⦄, On P X → rk Q * rk (X ⊓ C.pow κ) = rk (X ⊓ B.pow κ) := by
  obtain rfl | n := eq_bot_or_bot_lt Q
  · exact ⟨⊥, by simp [le_bot_iff.1 l, rk_bot]⟩
  obtain ⟨S, sub, s, q⟩ := On.exists_countable q
  obtain ⟨T, t, k⟩ := exists_on B
  obtain ⟨c, d⟩ := exists_cancel n s (Class.bot _) q (p.union t)
  refine ⟨c.down B, by simpa [l] using rk_down_inf (X := B) c (by sites) (Class.top _), fun R r o => by sites [c.on_down o], fun κ _ X x => ?_⟩
  have e : (c.down B).pow κ = c.down (B.pow κ) := by ext; simpa [Cancel.mem_down] using forall_comm
  rw [e, inf_comm, rk_down_inf c (by sites) (by sites), inf_comm _ X, inf_assoc, ← pow_inf, inf_eq_left.2 l]

namespace Stable

theorem mono (h : Stable P a δ X) (l : a ≤ b) (k : δ ≤ η) : Stable P b η X := fun B o => (h o).trans (by have := rk_nonneg B; gcongr)

theorem image (h : Stable P a δ X) (g : Perm Site) : Stable (g '' P) a δ (perm g X) := fun B o => by
  have := h (B := perm g⁻¹ B) (by rwa [← on_image_perm (g := g), perm_perm_inv, Set.image_compl_eq g.bijective])
  rwa [← (perm g).rk_eq, Hom.map_inf, Lax.map_pow, perm_perm_inv, Emb.rk_eq] at this

protected theorem perm (h : Stable P a δ X) (f : ∀ s ∈ P, g s = s) : Stable P a δ (perm g X) := Site.image_of_fix f ▸ h.image g

theorem of_events {Q : Partition F α} {X : α → F.Sub κ} {δ : α → ℝ} (q : Q.In (On Pᶜ))
    (h : ∀ l, ∀ B ≤ Q l, On Pᶜ B → rk (X l ⊓ B.pow κ) ≤ a * rk B + δ l) : Stable P a (∑ l, δ l) (Q.mix X) := by
  suffices k : ∀ s : Finset α, ∀ B ≤ s.sup Q, On Pᶜ B → rk ((s.sup fun l => X l ⊓ (Q l).pow κ) ⊓ B.pow κ) ≤ a * rk B + ∑ l ∈ s, δ l from
    fun B => k univ B (by simp)
  intro s
  induction s using Finset.cons_induction with
  | empty => simp [rk_bot]
  | cons l s n ih =>
    intro B le o
    have r : On Pᶜ (s.sup Q) := Class.finsetSup _ fun l _ => q l
    have d : Q l ⊓ s.sup Q = ⊥ := by simpa using (Q.disjoint_sup (disjoint_singleton_left.2 n)).eq_bot
    have y : (s.sup fun l => X l ⊓ (Q l).pow κ) ≤ (s.sup Q).pow κ := Finset.sup_le fun l m => inf_le_of_right_le (by gcongr; exact le_sup m)
    rw [sup_cons] at le; rw [sup_cons, sum_cons]
    generalize s.sup Q = R at *; generalize (s.sup fun l => X l ⊓ (Q l).pow κ) = Y at *
    have lo := ih (B ⊓ R) inf_le_right (Class.inf _ o r)
    have hi := h l ((B ⊔ R) ⊓ Q l) inf_le_right (Class.inf _ (Class.sup _ o r) (q l))
    have size : rk ((B ⊔ R) ⊓ Q l) + rk (B ⊓ R) = rk B := by
      have := rk_sup_add_inf (B ⊔ R) (Q l)
      rw [show B ⊔ R ⊔ Q l = Q l ⊔ R by order] at this
      linarith [rk_sup_add_inf B R, rk_sup_add_inf (Q l) R, rk_eq_zero.2 d]
    have z : (Q l).pow κ ⊓ R.pow κ = ⊥ := by rw [← pow_inf, d, pow_bot]
    have k : (X l ⊓ (Q l).pow κ ⊔ Y) ⊓ R.pow κ = Y := by rw [sup_comm, sup_inf_assoc_of_le _ y, inf_assoc, z]; simp
    have e : exc ((X l ⊓ (Q l).pow κ ⊔ Y) ⊓ B.pow κ) (R.pow κ) ≤ rk (X l ⊓ ((B ⊔ R) ⊓ Q l).pow κ) := calc
      _ ≤ exc ((R.pow κ ⊔ X l ⊓ (Q l).pow κ) ⊓ (B ⊔ R).pow κ) (R.pow κ) := excess_mono₃ (inf_le_inf (by order) (by gcongr; simp)) le_rfl
      _ ≤ _ := by
        rw [sup_inf_assoc_of_le _ (by gcongr; simp)]
        grw [excess_sup_le₂, excess_self₃, zero_add, excess_le_rk₂, pow_inf]
        exact rk_mono (by order)
    rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, k] at e
    rw [pow_inf, ← inf_assoc, inf_right_comm, inf_eq_left.2 y] at lo
    rw [← size]; linarith

variable [Complete F] [IsRich F]

theorem rk_inf_pow_le_of_indep (h : Stable P a δ X) (p : P.Countable) {Q B : F.Sub Unit} (i : Indep X Q) (q : On Pᶜ Q) (l : B ≤ Q) (o : On Pᶜ B) :
    rk (X ⊓ B.pow κ) ≤ a * rk B + rk Q * δ := by
  obtain ⟨S, T, s, -, d, x, t⟩ := i.exists_countable
  obtain ⟨C, r, c, k⟩ := exists_cancelled (p.union s) (by sites) l
  grw [← k (On.inr x), ← r, h (c _ (by simp) o)]
  exacts [by linarith, rk_nonneg _]

protected theorem mix {Q : Partition F α} {X : α → F.Sub κ} {δ : α → ℝ} (p : P.Countable) (q : Q.In (On Pᶜ)) (x : ∀ l, Q.Off (X l))
    (h : ∀ l, Stable P a (δ l) (X l)) : Stable P a (∑ l, rk (Q l) * δ l) (Q.mix X) := of_events q fun l _ => (h l).rk_inf_pow_le_of_indep p (x l l) (q l)

omit [IsRich F] in
protected theorem map [Complete K] [IsRich K] {X : K.Sub κ} (h : Stable P a δ X) (e : SitedFieldEmbedding K F) : Stable P a δ (e X) := fun B o => by
  cases isEmpty_or_nonempty κ
  · have u := (rk_nonneg _).trans (h (Class.top _)); have v := (rk_nonneg _).trans (h (Class.bot _))
    grw [rk_le_card (e X ⊓ _)]
    simp [rk_bot] at u v ⊢; nlinarith [rk_nonneg B, rk_le_one B]
  obtain ⟨T, t, x, k⟩ := Site.exists_large ((eventually_on X).and (eventually_on B))
  obtain ⟨Φ, p, φ⟩ : ∃ Φ : K.Sub (κ ⊕ Unit), IsPacking Φ ∧ On Tᶜ Φ := by
    obtain ⟨Φ, p, -⟩ := (rich_top (Ω := K)).packings κ
    obtain ⟨g, o⟩ := exists_on_compl t Φ
    exact ⟨_, p.perm g, o⟩
  obtain ⟨R, sub, -, φ⟩ := On.exists_countable φ
  have n : (0 : ℝ) < Nat.card κ := mod_cast Nat.card_pos
  have key := Hall.le_surplus (S := P ∪ R) (Z := B) (by sites) (a / Nat.card κ) (e (pack Φ X))
  rw [Hall.surplus, Hall.crowd_map, ← Hom.map_inf, e.rk_eq, e.rk_eq, Hom.map_pack] at key
  have c := Hall.crowd_off (S := P ∪ R) (c := a / Nat.card κ) (K := pack Φ X)
  generalize Hall.crowd _ _ (pack Φ X) = C at *
  have v {L : Lin} [Tensor L] {Φ} {X : L.Sub κ} {B} (p : IsPacking Φ) (φ : On R Φ) (x : On T X) (b : On Rᶜ B) :
      rk (pack Φ X ⊓ B) = rk (X ⊓ B.pow κ) / Nat.card κ := by rw [← p.rk_pack (by sites), p.packs.pack_inf_pow (by sites), pow_unit]
  rw [v p φ x (by sites), v (p.hom _) (e.on φ) (e.on x) (by sites)] at key
  field_simp at key
  linarith [h (B := C) (by sites)]

end Stable

end SteinbergRankThree.Descent.Matrices
