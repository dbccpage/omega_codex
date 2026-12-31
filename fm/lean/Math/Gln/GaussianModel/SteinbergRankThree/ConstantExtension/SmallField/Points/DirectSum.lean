import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.DirectSums
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra

namespace SteinbergRankThree.Constants.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset

variable {Ω : Lin} [Tensor Ω] {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] [Fintype α] {T T' : Set Site} {m ε γ : ℝ} {K : α → Ω.Sub κ}
  {A : α → Ω.Sub ι} {Γ : Ω.Sub (κ × ι)} {X : Ω.Sub ι}

theorem exists_near_of_tens {E : SubField Ω} (p : E.HasPackings) {X} {V : Ω.Sub κ} {Y : Ω.Sub ι} (x : E X) (i : Indep V Y)
    (h : dist X (V.tens Y) < γ * rk V) : ∃ U, E U ∧ dist Y U < γ := by
  have : Nonempty κ := by
    by_contra! n
    simp [(rk_nonneg V).antisymm' (by simpa using rk_le_card V), dist_nonneg.not_gt] at h
  obtain ⟨R, r, oX, oV, oY⟩ := Site.exists_large ((eventually_on X).and ((eventually_on V).and (eventually_on Y)))
  obtain ⟨Φ, q, m⟩ := p κ
  obtain ⟨g, o⟩ := exists_on_compl r Φ
  replace q := q.perm g; replace m := E.perm_mem g m
  generalize perm g Φ = Φ at *
  have e : Y.tens V = (V.tens Y).reindex (.prodComm ..) := by ext; simp [and_comm]
  refine E.cancel (C := pack (packAlong ι Φ) (X.reindex (.prodComm ..))) (E := pack Φ V) ?_ (E.pack (E.packAlong m) (E.reindex x)) ?_
  · have : Indep Y Φ := by sites
    have := i.symm
    unfold pack; indep
  rw [← q.pack_tens (by sites), (q.along ι).dist_pack (Indep.base (by sites)) (Indep.base (by sites)), q.rk_base, q.rk_pack (by sites), e, ← mul_div_assoc]
  exact div_lt_div_of_pos_right ((dist_comap_le ..).trans_lt h) (Nat.cast_pos.2 Nat.card_pos)

theorem Cells.glue_map (h : Cells T m K) (o : ∀ a, On Tᶜ (A a)) (f : Mat ι μ) : (glue K A).map (f.right κ) = glue K fun a => (A a).map f := by
  refine eq_of_le_of_rk_le (fun _ x => Lin.Sub.mem_inter.2 fun a => ?_) ?_
  · have : (glue K A).map (f.right κ) ≤ ((K a).left ι ⊔ (A a).right κ).map (f.right κ) := by gcongr; exact fun _ x => mem_inter.1 x a
    rw [Lin.Sub.map_sup, ← right_map] at this
    exact this.trans (sup_le_sup_right (map_le_iff.2 (left_le_comap _ f)) _) x
  have k : (ker (f.right κ) : Ω.Sub _) = (ker f).right κ := by simp [ker, right_comap]
  have := rk_exact (f.right κ) (glue K A)
  have c : On Tᶜ (ker f : Ω.Sub ι) := by in_class
  rw [k, ← h.glue_const c, h.glue_inf o fun _ => c, h.rk_glue o, h.rk_glue fun a => (On _).inf (o a) c] at this
  rw [h.rk_glue fun a => (On _).map (o a)]
  rw [← sum_congr rfl fun a _ => rk_exact f (A a), sum_add_distrib] at this
  linarith

theorem Cells.exists_compl (h : Cells T m K) {P : Class Ω} (p : ∀ a, P (K a)) (a) :
    ∃ C, P C ∧ On T C ∧ rk C = m ∧ K a ⊔ C = ⊤ ∧ ∀ b ≠ a, C ≤ K b := by
  classical
  let B b := if b = a then ⊤ else K b
  have le b (n : b ≠ a) : inter B ≤ K b := fun _ x => by simpa [B, n] using mem_inter.1 x b
  have bot : K a ⊓ inter B = ⊥ := h.inter_eq ▸ le_antisymm (fun _ x => mem_inter.2 fun b =>
    if e : b = a then e ▸ x.1 else le b e x.2) (h.inter_eq ▸ bot_le)
  have top : (inter fun _ : α => (⊤ : Ω.Sub κ)) = ⊤ := by ext; simp
  have e b : exc ⊤ (B b) = m - if b = a then m else 0 := by unfold B; split_ifs <;> simp [excess_of_ge₂, h.rk_eq]
  have lo := excess_inter_le₂ (fun _ => ⊤) B
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, h.card] at lo
  rw [top, excess_of_ge₂ le_top, rk_top] at lo
  have add := rk_sup_add_inf (K a) (inter B)
  rw [bot, rk_bot, h.rk_eq] at add
  have hi := rk_le_card (K a ⊔ inter B)
  have mem {P : Class Ω} (p : ∀ a, P (K a)) : P (inter B) := P.inter fun b => by unfold B; split_ifs; exacts [P.top, p b]
  exact ⟨inter B, mem p, mem h.on, by linarith, rk_eq_card.1 (by linarith), le⟩

namespace Presents
variable (h : Presents T m ε Γ K A)
include h

theorem image (φ : Emb Ω Ω) (k : ∀ a, On T' (φ (K a))) (o : ∀ a, On T'ᶜ (φ (A a))) : Presents T' m ε (φ Γ) (fun a => φ (K a)) fun a => φ (A a) :=
  ⟨⟨h.pos, h.card, k, by simpa using h.rk_eq, by simpa using congr(φ $h.inter_eq)⟩, o, by simpa [glue] using (φ.dist_eq ..).trans_le h.near⟩

theorem inf_const (o : On Tᶜ X) : Presents T m ε (Γ ⊓ X.right κ) K fun a => A a ⊓ X := by
  refine ⟨h.toCells, fun a => (On _).inf (h.off a) o, ?_⟩
  rw [← h.glue_inf h.off fun _ => o, h.glue_const o]
  exact (dist_inf_inf ..).trans (by simpa using h.near)

theorem map_mat (f : Mat ι μ) : Presents T m ε (Γ.map (f.right κ)) K fun a => (A a).map f :=
  ⟨h.toCells, fun a => (On _).map (h.off a), h.glue_map h.off f ▸ (dist_map_le ..).trans h.near⟩

theorem exists_near {F : SubField Ω} (p : F.HasPackings) (g : F Γ) (k : ∀ a, F (K a)) (l : ε < γ) [Nonempty α] : ∃ a U, F U ∧ dist (A a) U < γ := by
  classical
  by_contra far
  let V (s : Finset α) := (s.inf K).left ι
  let f (s : Finset α) (X : Ω.Sub (κ × ι)) := rk X - rk (X ⊓ V s)
  have key (s : Finset α) : m * ∑ a ∈ s, (γ + rk (A a)) ≤ 2 * f s (Γ ⊔ glue K A) - f s Γ := by
    induction s using Finset.induction with
    | empty => simp [f, V]
    | insert a s n ih =>
    obtain ⟨C, c, o, r, top, le⟩ := h.exists_compl k a
    have i := On.indep_compl o (h.off a)
    let φ (X : Ω.Sub (κ × ι)) := (X ⊓ V s ⊔ (K a).left ι) ⊓ C.left ι
    have step X : rk (φ X) = f (insert a s) X - f s X := by
      have u := rk_sup_add_inf (X ⊓ V s ⊔ (K a).left ι) (C.left ι)
      have v := rk_sup_add_inf (X ⊓ V s) ((K a).left ι)
      rw [sup_assoc, ← left_sup, top, left_top, sup_top_eq, rk_top, rk_left, r, Nat.card_prod, Nat.cast_mul] at u
      rw [inf_assoc, ← left_inf, inf_comm _ (K a), ← inf_insert, rk_left, h.rk_eq] at v
      linear_combination u + v
    have lo : γ * m ≤ dist (φ Γ) (C.tens (A a)) := not_lt.1 fun d => far ⟨a, exists_near_of_tens p
      (F.inf (F.sup (F.inf g (F.left (F.finsetInf fun a _ => k a))) (F.left (k a))) (F.left c)) i (r ▸ d)⟩
    have inside : C.tens (A a) ≤ glue K A := fun _ x => mem_inter.2 fun b => SetLike.le_def.1 (show C.tens (A a) ≤ _ from
      if e : b = a then e ▸ inf_le_right.trans le_sup_right else inf_le_left.trans ((left_mono (le b e)).trans le_sup_left)) x
    have hi : φ Γ ⊔ C.tens (A a) ≤ φ (Γ ⊔ glue K A) := sup_le (by unfold φ; gcongr; exact le_sup_left) <| le_inf (le_sup_of_le_left <|
      le_inf (le_sup_of_le_right inside) (inf_le_left.trans (left_mono (Finset.le_inf fun b m => le b (ne_of_mem_of_not_mem m n))))) inf_le_left
    rw [dist_eq_two_mul_excess, exc, rk_tens i, r] at lo
    rw [sum_insert n]
    linarith [rk_mono hi, step Γ, step (Γ ⊔ glue K A)]
  have bot : univ.inf K = ⊥ := h.inter_eq ▸ by ext; simp
  have := key univ
  have near := h.near
  rw [dist_eq_two_mul_excess, exc, h.rk_glue h.off, ← h.card] at near
  simp only [f, V, bot, left_bot, inf_bot_eq, rk_bot, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  have pos : 0 < Fintype.card α * m := mul_pos (by positivity) h.pos
  nlinarith

end Presents
end SteinbergRankThree.Constants.Points
