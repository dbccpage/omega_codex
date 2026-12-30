import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.Basic

noncomputable section

namespace SteinbergRankThree.Correction.Chain
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Lin.Map Maass Including

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} (c : Chain k)

structure Invertible (S : Set Site) (U U' N N' : Ω.Sub Unit) (Λ : ℕ → Ω.Map Unit Unit) : Prop where
  form : c.Form S 1 U N Λ
  countable : S.Countable
  sites : Disjoint c.R S ∧ On S U ∧ On S U' ∧ On S N ∧ On S N'
  le_source : U' ≤ U
  le_target : N' ≤ N
  rank : exc U U' = exc N N'
  image_le {i} : i < c.n → (Λ i).image (c.T i ⊓ U') ≤ N'
  onto {i} : i < c.n → c.T (i + 1) ⊓ N ≤ (Λ i).image (c.T i ⊓ U) ⊔ (c.K (i + 1) ⊔ N')

def Commutes (S : Set Site) (U : Ω.Sub Unit) (Λ : ℕ → Ω.Map Unit Unit) : Prop :=
  ∀ {i} {g : Equiv.Perm Site}, i + 1 < c.n → (∀ s ∈ c.R, g s = s) → Disjoint S (g '' S) →
    ∀ f ∈ c.T i ⊓ U ⊓ perm g U, (perm g).onMap (Λ (i + 1)) (Λ i f) = Λ (i + 1) ((perm g).onMap (Λ i) f)

variable {c} {X Y Z A B Q U U' N N' : Ω.Sub Unit} {S S' : Set Site} {Λ : ℕ → Ω.Map Unit Unit} {i : ℕ}

theorem Commutes.mono (h : c.Commutes S U Λ) (s : S ⊆ S') (u : U' ≤ U) : c.Commutes S' U' Λ :=
  fun l r d f m => h l r (d.mono s (Set.image_mono s)) f ⟨⟨m.1.1, u m.1.2⟩, (perm _).le_iff.2 u m.2⟩

namespace Invertible
variable (h : c.Invertible S U U' N N' Λ)
include h

theorem copy {g : Equiv.Perm Site} (r : ∀ s ∈ c.R, g s = s) :
    c.Invertible (g '' S) (perm g U) (perm g U') (perm g N) (perm g N') fun i => (perm g).onMap (Λ i) where
  form := h.form.copy r
  countable := h.countable.image g
  sites := by rw [← Site.image_of_fix r]; simpa [Set.disjoint_image_iff g.injective] using h.sites
  le_source := (perm g).le_iff.2 h.le_source
  le_target := (perm g).le_iff.2 h.le_target
  rank := by simpa using h.rank
  image_le l := by simpa only [Hom.map_image, Hom.map_inf, On.fixed (c.on_T _) r] using (perm g).le_iff.2 (h.image_le l)
  onto l := by
    simpa only [Hom.map_image, Hom.map_inf, Hom.map_sup, On.fixed (c.on_T _) r, On.fixed (c.on_K _) r] using (perm g).le_iff.2 (h.onto l)

theorem times (o : On (c.R ∪ S)ᶜ Q) (o' : On S' Q) (s : S ⊆ S') (n : S'.Countable) (d : Disjoint c.R S') :
    c.Invertible S' (U ⊓ Q) (U' ⊓ Q) (N ⊓ Q) (N' ⊓ Q) Λ := by
  have ⟨_, _, _, _, _⟩ := h.sites
  have e i {X} (x : On S X) : (Λ i).image (c.T i ⊓ (X ⊓ Q)) = (Λ i).image (c.T i ⊓ X) ⊓ Q := by
    rw [← inf_assoc, image_inf (by sites [h.form.on_sites i]) (by sites [c.on_T i])]
  refine ⟨(h.form.times o).mono s le_rfl le_rfl, n, ⟨d, by sites, by sites, by sites, by sites⟩, inf_le_inf_right _ h.le_source,
    inf_le_inf_right _ h.le_target, ?_, fun l => (e _ ‹_›).trans_le (inf_le_inf_right _ (h.image_le l)), fun {i} l => ?_⟩
  · rw [isProduct_inf.excess_tensor_eq (by sites) (by sites), isProduct_inf.excess_tensor_eq (by sites) (by sites), h.rank]
  have := h.form.on_sites i; have := c.on_T i; have := c.on_K (i + 1)
  grw [e _ ‹On S U›, ← inf_assoc, h.onto l, Indep.sup_inf (by sites) (by sites), Indep.sup_inf (by sites) (by sites)]
  gcongr _ ⊔ (?_ ⊔ _); exact inf_le_left

theorem kernel (l : i < c.n) : c.T i ⊓ U ⊓ (c.K i ⊔ U') = c.T i ⊓ U ⊓ (Λ i).preimage (c.K (i + 1) ⊔ N') := by
  have ⟨_, _, _, _, _⟩ := h.sites; have := c.on_T i; have := c.on_K i
  refine eq_of_le_of_rk_le (le_inf inf_le_left ?_) ?_
  · have : c.T i ⊓ U ⊓ (c.K i ⊔ U') = U ⊓ c.K i ⊔ U' ⊓ c.T i := by
      rw [inf_right_comm, inf_comm (c.T i), sup_inf_assoc_of_le _ (c.le i), inf_comm, inf_sup_assoc_of_le _ (inf_le_left.trans h.le_source)]
    rw [this, ← image_le_iff, image_sup, inf_comm U']
    exact sup_le_sup (image_le_iff.2 fun _ m => mem_preimage.2 (h.form.mem_K l m.2 m.1)) (h.image_le l)
  have := excess_le_of_le_sup₂ (h.onto l)
  rw [c.excess_chain_eq_mul l (by sites) (by sites), ← h.rank, ← c.excess_chain_eq_mul l.le (by sites) (by sites), excess_image_eq_excess_preimage₄, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at this
  linarith

theorem excess_image_eq_mul (l : i < c.n) (x : X ≤ c.T i) (o : On Sᶜ X) (a : On (c.R ∪ S)ᶜ A) :
    exc ((Λ i).image (X ⊓ U)) (c.K (i + 1) ⊔ A ⊔ N') = exc X (c.K i ⊔ A) * exc N N' := by
  have ⟨_, _, _, _, _⟩ := h.sites; have := c.on_T i; have := c.on_K i; have := c.on_K (i + 1); have := h.form.on_sites i
  have key {Y} (y : On (c.R ∪ S) Y) : X ⊓ U ⊓ (Y ⊔ A) = X ⊓ U ⊓ (c.T i ⊓ U ⊓ Y ⊔ A) :=
    le_antisymm (le_inf inf_le_left (le_trans (by gcongr) (inf_sup_le (by sites) (by sites)))) (by gcongr; exact inf_le_right)
  rw [← h.rank, ← excess_inf_sup_of_on_compl₂ o (by sites) (by sites) (by sites), Including.excess_image_eq_excess_preimage₄, sup_right_comm, preimage_sup (by sites) (by sites),
    sup_right_comm, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, key (by sites), ← h.kernel l, ← key (by sites)]

theorem surplus_le (m : c.Commutes S U Λ) (b : On S B) (lb : N' ≤ B) {p : ℝ} (z : 0 < exc N N') (hp : exc N B = p * exc N N') {t : ℝ} (t0 : 0 ≤ t) (j : ℕ) :
    ∀ {i X Y A} (s : ℝ), i + j < c.n → X ≤ c.T i → X ≤ c.K i ⊔ Y → On Sᶜ X → On (c.R ∪ S)ᶜ Y → On (c.R ∪ S)ᶜ A →
      4 * t * j * (p * exc N N' * exc X (c.K i ⊔ A) - exc ((Λ i).image (X ⊓ U)) (c.K (i + 1) ⊔ A ⊔ B)) ≤
        exc N N' * (4 * t * s * exc X (c.K i ⊔ A) + c.ρ * exc Y A * ((t - s) ^ 2 + j)) := by
  have ⟨_, _, _, _, _⟩ := h.sites
  induction j with intro i X Y A s l x y ox oy oa
  | zero =>
    have : exc X (c.K i ⊔ A) ≤ c.ρ * exc Y A := by
      refine (excess_le_of_le_sup₂ ((le_inf y x).trans ?_)).trans (c.excess_chain_eq_mul l.le (by sites) (by sites)).le
      rw [sup_inf_assoc_of_le _ (c.le i), sup_comm, inf_comm]; exact sup_le_sup_left le_sup_left _
    rw [Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg z.le (by nlinarith [mul_nonneg (exc_nonneg X (c.K i ⊔ A)) (sq_nonneg (t + s)), mul_nonneg (sub_nonneg.2 this) (sq_nonneg (t - s))])
  | succ j ih =>
  obtain ⟨V, _, v, ov⟩ := On.exists_countable_family (S := Sᶜ) (X := ![X, Y, A]) fun a => by fin_cases a <;> dsimp <;> sites
  have vx : On V X := ov 0; have : On V Y := ov 1; have va : On V A := ov 2
  obtain ⟨g, r, d⟩ := exists_copy (c.countable.union v) h.countable ((c.countable.union v).union h.countable) (by sites)
  have h' := h.copy fun s m => r s (.inl m)
  have comm := m (i := i) (by omega) (fun s m => r s (.inl m)) (d.mono_left Set.subset_union_right)
  have b' := On.image b g
  have ⟨_, _, _, _, _⟩ := h'.sites; have := c.on_K (i + 1); have := h.form.on_sites i; have := h'.form.on_sites i
  clear ov; generalize g '' S = S' at *
  obtain ⟨Z, e⟩ : ∃ Z, Z = ((perm g).onMap (Λ i)).image (X ⊓ perm g U) := ⟨_, rfl⟩
  have oz : On Sᶜ Z := by rw [e]; sites
  have ⟨zt, zn⟩ : Z ≤ c.T (i + 1) ∧ Z ≤ perm g N := e ▸ le_inf_iff.1 (h'.form.image_le (by omega) x)
  have zy : Z ≤ c.K (i + 1) ⊔ Y ⊓ perm g N := by
    rw [← sup_inf_sup (by sites) (by sites)]
    exact le_inf (e ▸ h'.form.image_K (by omega) ‹_› (by sites) y) (le_sup_of_le_right zn)
  have lb' := (perm g).le_iff.2 lb
  have top := ih (A := A ⊔ perm g B) (s + 1 - p) (by omega) zt zy oz (by sites) (by sites)
  have bot := ih (X := Z ⊓ (c.K (i + 1) ⊔ (A ⊔ perm g B))) (Y := Y ⊓ perm g N ⊓ (A ⊔ perm g B)) (A := A ⊔ perm g N') (s - p) (by omega)
    (inf_le_left.trans zt) ((inf_le_inf_right _ zy).trans (sup_inf_sup (by sites) (by sites)).le) (by sites) (by sites) (by sites)
  simp only [← sup_assoc] at top bot
  have x₂ : exc Z (c.K (i + 1) ⊔ A ⊔ perm g B) = exc ((Λ i).image (X ⊓ U)) (c.K (i + 1) ⊔ A ⊔ B) := by
    rw [← (perm g).excess_hom_eq _ (_ ⊔ B)]
    simp only [Hom.map_image, Hom.map_inf, Hom.map_sup, On.fixed (On.inr vx) r, On.fixed (On.inr va) r, On.fixed (On.inl (c.on_K _)) r, e]
  have x₁ := excess_eq_add_excess_inf₂ (sup_le_sup_left lb' (c.K (i + 1) ⊔ A)) Z
  rw [x₂, e, h'.excess_image_eq_mul (by omega) x (by sites) (by sites), ← e, Emb.excess_hom_eq] at x₁
  have w {B} (b : On S' (perm g B)) : exc (Y ⊓ perm g N) (A ⊔ perm g B) = exc Y A * exc N B := by
    rw [excess_inf_sup_of_on_compl₂ ‹On V Y› va (by sites) (by sites), Emb.excess_hom_eq]
  have w₁ := excess_eq_add_excess_inf₂ (sup_le_sup_left lb' A) (Y ⊓ perm g N)
  rw [w b', w ‹_›] at w₁
  have swap : (Λ (i + 1)).image (Z ⊓ U) = ((perm g).onMap (Λ (i + 1))).image ((Λ i).image (X ⊓ U) ⊓ perm g U) := by
    rw [e, ← image_inf (by sites) (by sites), ← image_inf (f := Λ i) (by sites) (by sites), inf_right_comm, ← image_comp, ← image_comp]
    ext; simp only [mem_image]
    exact exists_congr fun f => and_congr_right fun m => by simp [comm f ⟨⟨x m.1.1, m.1.2⟩, m.2⟩]
  have e₁ := excess_eq_add_excess_inf₂ (sup_le_sup_right (sup_le_sup_left lb' (c.K (i + 1 + 1) ⊔ A)) B) ((Λ (i + 1)).image (Z ⊓ U))
  conv_lhs at e₁ =>
    rw [swap, sup_right_comm, sup_assoc _ A, h'.excess_image_eq_mul (by omega) ((h.form.image_le (by omega) x).trans inf_le_left) (by sites) (by sites), Emb.excess_hom_eq,
      ← sup_assoc]
  have e₂ : (Λ (i + 1)).image (Z ⊓ (c.K (i + 1) ⊔ A ⊔ perm g B) ⊓ U) ≤ (Λ (i + 1)).image (Z ⊓ U) ⊓ (c.K (i + 1 + 1) ⊔ A ⊔ perm g B ⊔ B) := by
    refine le_inf (by gcongr; exact inf_le_left) (le_sup_of_le_left ?_)
    simp only [sup_assoc]; exact h.form.image_K (by omega) ‹_› (by sites) inf_le_right
  replace e₂ := (excess_mono₃ e₂ le_rfl).trans (eq_sub_of_add_eq' e₁.symm).le
  rw [x₂, w b', hp] at top
  rw [eq_sub_of_add_eq' x₁.symm, eq_sub_of_add_eq' w₁.symm, hp] at bot
  have := c.pos
  refine le_of_mul_le_mul_left ?_ z
  push_cast
  linarith [mul_le_mul_of_nonneg_left e₂ (show 0 ≤ 4 * t * j by positivity),
    show 0 ≤ exc N N' ^ 2 * c.ρ * exc Y A * ((p - 1 / 2) ^ 2 + 3 / 4) by have := exc_nonneg Y A; positivity]

theorem hall_condition_le_excess (m : c.Commutes S U Λ) (b : On S B) (lb : N' ≤ B) (z : 0 < exc N N') {t : ℕ} (t0 : 0 < t) (l : t ^ 2 < c.n) (x : X ≤ c.T 0) (o : On Sᶜ X) :
    exc N B * exc X (c.K 0) ≤ exc ((Λ 0).image (X ⊓ U)) (c.K 1 ⊔ B) + c.ρ * exc N N' / t := by
  have p : (0 : ℝ) < t := by positivity
  have := h.surplus_le m b lb z (div_mul_cancel₀ _ z.ne').symm p.le (t ^ 2) (Y := ⊤) (A := ⊥) 0 (by omega) x (by simp) o (by sites) (by sites)
  simp only [div_mul_cancel₀ _ z.ne', sup_bot_eq, excess_bot₂, zero_add, Nat.cast_pow, show rk (⊤ : Ω.Sub Unit) = 1 by simp] at this
  rw [← sub_le_iff_le_add', le_div_iff₀ p]
  refine le_of_mul_le_mul_left ?_ (pow_pos p 2)
  linarith [mul_pos (mul_pos c.pos z) (pow_pos p 2)]

end Invertible
end SteinbergRankThree.Correction.Chain
