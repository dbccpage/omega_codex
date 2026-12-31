import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.LatticeExchange
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FactorwiseInequality

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass RankTwoForms Lin.Sub
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] {r : ℝ} {P P₁ P₂ P₃ Q : K.Sub Unit × K.Sub Unit} {c c' u v : SideOperator K}
set_option linter.unusedSectionVars false

structure Full (r : ℝ) (u : SideOperator K) (P Q : K.Sub Unit × K.Sub Unit) : Prop where
  top : u.image P.1 ≤ Q.1
  bot : u.image P.2 ≤ Q.2
  onto : exc Q.1 (u.image P.1 ⊔ Q.2) ≤ r
  inj : exc (P.1 ⊓ u.preimage Q.2) P.2 ≤ r

theorem exc_eq_exc_sup_add_exc {α : Type} [Finite α] {A B : K.Sub α} (l : B ≤ A) (Z) : exc A Z = exc A (B ⊔ Z) + exc B Z := by simp only [exc, ← sup_assoc, sup_eq_left.2 l]; ring

theorem exc_eq_exc_inf_preimage_add_exc_image {α β : Type} [Finite α] [Finite β] {f : K.Map α β} {Z Z'} (l : f.image Z ≤ Z') (A) : exc A Z = exc (A ⊓ f.preimage Z') Z + exc (f.image A) Z' := by
  have a := f.rk_exact A; have b := f.rk_exact (A ⊓ f.preimage Z')
  rw [Lin.Map.image_inf_preimage, inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le)] at b
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (image_le_iff.1 l)]; linarith

theorem Full.of_rank {s : ℝ} (top : u.image P.1 ≤ Q.1) (bot : u.image P.2 ≤ Q.2) (p : exc P.1 P.2 = s) (q : exc Q.1 Q.2 = s) (h : s - r ≤ exc (u.image P.1) Q.2) : Full r u P Q :=
  ⟨top, bot, by linarith [exc_eq_exc_sup_add_exc top Q.2], by linarith [exc_eq_exc_inf_preimage_add_exc_image bot P.1]⟩

theorem Full.excess_le_add_excess_image (h : Full r u P Q) {A} (l : A ≤ P.1) : exc A P.2 ≤ r + exc (u.image A) Q.2 := by grw [exc_eq_exc_inf_preimage_add_exc_image h.bot, ← h.inj, ← l]

theorem Full.excess_le_two_mul (a : Full r u P Q) (b : Full r c' P₁ P₂) (l : c.image P.2 ≤ P₂.2) (k : v.image P₁.2 ≤ P₃.2) {X : K.Sub Unit}
    (h : ∀ z ∈ X, ∃ x ∈ P.1, ∃ y ∈ P₁.1, u x ∈ Q.2 ∧ c' y - c x ∈ P₂.2 ∧ z - v y ∈ P₃.2) : exc X P₃.2 ≤ 2 * r := by
  have x : exc (P₁.1 ⊓ c'.preimage (c.image (P.1 ⊓ u.preimage Q.2) ⊔ P₂.2)) (P₁.1 ⊓ c'.preimage P₂.2) ≤ r := by
    grw [inf_comm, inf_comm P₁.1, excess_inf_right_le, Lin.Map.excess_preimage_le₄, excess_sup_le₂, excess_self₃, ← l, Lin.Map.excess_image_le₄, a.inj, add_zero]
  have y := (v.excess_image_le₄ ..).trans ((excess_triangle₄ ..).trans (add_le_add x b.inj))
  refine le_trans (excess_mono₃ (fun z m => ?_) (sup_le k le_rfl)) ((excess_sup_right_le _ _ P₃.2).trans (y.trans_eq (two_mul r).symm))
  obtain ⟨x, p, y, q, a, b, c⟩ := h z m
  exact Lin.Sub.mem_sup.2 ⟨_, mem_image.2 ⟨y, ⟨q, mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨_, mem_image.2 ⟨x, ⟨p, mem_preimage.2 a⟩, rfl⟩, _, b, by simp⟩)⟩, rfl⟩, _, c, by simp⟩

theorem excess_agree_row_entry_le {f f' d d' e e' : ι → SideOperator K} (o : ι) (den : Full r c P₂ P₂) (den' : Full r c' P₁ P₂) (num : ∀ i, Full r (f i) P₂ P₂) (num' : ∀ i, Full r (f' i) P₁ P₃)
    (left : ∀ i, Full r (d i) P₂ P₂ ∧ (e i).image P₂.1 ≤ P₂.1 ∧ f i * d i = f o * e i) (right : ∀ i, Full r (d' i) P P₁ ∧ (e' i).image P.1 ≤ P₁.1 ∧ f' i * d' i = f' o * e' i)
    (ratio : ∀ i, exc (agree P₂.2 P₂.1 P.1 (c * d i) (c' * d' i)) (agree P₂.2 P₂.1 P.1 (c * e i) (c' * e' i)) ≤ r) :
    letI σ := P₂.2.prod P₃.2 ⊔ Finset.univ.sup fun i => ((f i).prod (f' i)).image (agree P₂.2 P₂.1 P₁.1 c c')
    exc (σ.relImage ⊥) P₃.2 ≤ (3 * Fintype.card ι + 2) * r ∧ exc (σ.relPreimage ⊥) P₂.2 ≤ (3 * Fintype.card ι + 2) * r := by
  set A := agree P₂.2 P₂.1 P₁.1 c c'
  have app {u : SideOperator K} {X Z x} (h : u.image X ≤ Z) (m : x ∈ X) := h (mem_image.2 ⟨x, m, rfl⟩)
  have one (i) : exc (((f i).prod (f' i)).image A) (((f o).prod (f' o)).image A ⊔ P₂.2.prod P₃.2) ≤ 3 * r := by
    have x : exc A (((d i).prod (d' i)).image (agree P₂.2 P₂.1 P.1 (c * d i) (c' * d' i)) ⊔ P₂.2.prod P₁.2) ≤ r + r := by
      refine le_trans (excess_mono₃ (le_inf inf_le_left le_rfl) (rel_le_iff.2 fun _ _ h => ?_)) ((excess_inf_right_le _ _ A).trans ((excess_prod₂ ..).trans_le (add_le_add (left i).1.onto (right i).1.onto)))
      obtain ⟨⟨⟨_, ⟨x, p, rfl⟩, a, m, rfl⟩, _, ⟨y, q, rfl⟩, b, k, rfl⟩, -, z⟩ := by simpa only [rel_inf, rel_prod, A, rel_agree, Lin.Sub.mem_sup, mem_image] using h
      exact Lin.Sub.mem_sup.2 ⟨_, mem_image.2 ⟨_, rel_agree.2 ⟨⟨p, q⟩, by convert sub_mem z (sub_mem (app den.bot m) (app den'.bot k)) using 1; simp; abel⟩, rfl⟩,
        _, rel_prod.2 ⟨m, k⟩, by ext (_ | _) <;> simp⟩
    have y := (((f i).prod (f' i)).excess_image_le₄ ..).trans ((excess_triangle₄ ..).trans (add_le_add x ((excess_sup_right_le ..).trans ((Lin.Map.excess_image_le₄ ..).trans (ratio i)))))
    refine le_trans (excess_mono₃ le_rfl ?_) (y.trans_eq (by ring))
    rw [Lin.Map.image_sup, Lin.Map.image_prod]
    refine sup_le_sup (image_le_iff.2 (image_prod_le.2 fun x y h => mem_preimage.2 ?_)) (by gcongr; exacts [(num i).bot, (num' i).bot])
    obtain ⟨⟨p, q⟩, z⟩ := rel_agree.1 h
    exact mem_image.2 ⟨_, rel_agree.2 ⟨⟨app (left i).2.1 p, app (right i).2.1 q⟩, by simpa using z⟩, by simpa using congr(Sum.elim ($((left i).2.2) x) ($((right i).2.2) y)).symm⟩
  have all : exc (P₂.2.prod P₃.2 ⊔ Finset.univ.sup fun i => ((f i).prod (f' i)).image A) (((f o).prod (f' o)).image A ⊔ P₂.2.prod P₃.2) ≤ Fintype.card ι * (3 * r) := by
    grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, Twigs.excess_finsetSup_le₂, Finset.sum_le_card_nsmul _ _ _ fun i _ => one i]; simp
  have rel {a b} (h : (((f o).prod (f' o)).image A ⊔ P₂.2.prod P₃.2).Rel a b) : ∃ x ∈ P₂.1, ∃ y ∈ P₁.1, c x - c' y ∈ P₂.2 ∧ a - f o x ∈ P₂.2 ∧ b - f' o y ∈ P₃.2 := by
    obtain ⟨_, m, z, k, e⟩ := Lin.Sub.mem_sup.1 h; obtain ⟨x, r, rfl⟩ := mem_image.1 m; obtain rfl := eq_sub_of_add_eq' e
    obtain ⟨⟨p, q⟩, z⟩ := rel_agree.1 (mem_iff_rel.1 r)
    exact ⟨_, p, _, q, z, by simpa [Pi.sub_def] using k⟩
  constructor
  · refine ((excess_triangle₄ ..).trans (add_le_add ((exc_relImage_le₂ _ _ ⊥ ⊥).trans (add_le_add all le_rfl)) ((num o).excess_le_two_mul den' den.bot (num' o).bot fun z m => ?_))).trans_eq (by simp; ring)
    obtain ⟨x, p, y, q, a, b, c⟩ := rel (a := 0) (by simpa using m)
    exact ⟨x, p, y, q, by simpa using b, by simpa using neg_mem a, c⟩
  refine ((excess_triangle₄ ..).trans (add_le_add ((excess_relPreimage_le _ _ ⊥ ⊥).trans (add_le_add all le_rfl)) ((num' o).excess_le_two_mul den den'.bot (num o).bot fun z m => ?_))).trans_eq (by simp; ring)
  obtain ⟨x, p, y, q, a, b, c⟩ := rel (b := 0) (by simpa using m)
  exact ⟨y, q, x, p, by simpa using c, a, b⟩

end SteinbergForms.Crossing.Diagonal
