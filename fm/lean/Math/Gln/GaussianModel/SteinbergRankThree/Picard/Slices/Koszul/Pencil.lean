import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.LongExactSequence

noncomputable section

namespace SteinbergRankThree.Picard.Graded
open GaussianFoundations Finset

variable {κ S : Type} [CommRing S] {sec : (κ → ℕ) → AddSubgroup S} {D d : κ → ℕ} (E : Graded sec D) (s : Fin 2 → S) (a b c : κ → ℕ)

def defect₀ : ℝ := exc (E.top a ⊓ ((E.act a b (s 0)).preimage (E.bot b) ⊓ (E.act a b (s 1)).preimage (E.bot b))) (E.bot a)

def defect₁ : ℝ := exc ((E.top b).prod (E.top b) ⊓ ((-E.act b c (s 1)).copair (E.act b c (s 0))).preimage (E.bot c))
  (((E.act a b (s 0)).pair (E.act a b (s 1))).image (E.top a) ⊔ (E.bot b).prod (E.bot b))

def defect₂ : ℝ := exc (E.top c) ((E.act b c (s 0)).image (E.top b) ⊔ (E.act b c (s 1)).image (E.top b) ⊔ E.bot c)

structure Short : Prop where
  inj : ∀ x ∈ E.top a, (∀ i, E.act a b (s i) x ∈ E.bot b) → x ∈ E.bot a
  mid : ∀ y ∈ E.top b, ∀ z ∈ E.top b, E.act b c (s 0) z - E.act b c (s 1) y ∈ E.bot c →
    ∃ x ∈ E.top a, y - E.act a b (s 0) x ∈ E.bot b ∧ z - E.act a b (s 1) x ∈ E.bot b
  surj : ∀ w ∈ E.top c, ∃ y ∈ E.top b, ∃ z ∈ E.top b, w - (E.act b c (s 0) y + E.act b c (s 1) z) ∈ E.bot c

variable {s a b c}

theorem short_iff_defects : E.Short s a b c ↔ E.defect₀ s a b = 0 ∧ E.defect₁ s a b c = 0 ∧ E.defect₂ s b c = 0 := by
  simp only [defect₀, defect₁, defect₂, excess_eq_zero₂, sup_assoc, SetLike.le_def, mem_image_sup, Lin.Sub.mem_inf, Lin.Map.mem_preimage,
    Lin.Sub.mem_prod, Lin.Map.copair_apply, Lin.Map.pair_apply, Lin.Map.neg_apply, neg_add_eq_sub, sub_sub]
  exact ⟨fun h => ⟨fun x m => h.inj x m.1 (Fin.forall_fin_two.2 m.2), fun x m => h.mid _ m.1.1 _ m.1.2 m.2, h.surj⟩,
    fun h => ⟨fun x m z => h.1 ⟨m, z 0, z 1⟩, fun y m z k o => @h.2.1 (Sum.elim y z) ⟨⟨m, k⟩, o⟩, h.2.2⟩⟩

variable (h : ∀ i, s i ∈ sec d) (e : a + d = b) (f : b + d = c) (l : c ≤ D)

include e f in
theorem rk_chains_two (X : (κ → ℕ) → E.L.Sub Unit) : rk (chains a d 2 X) = rk (X a) + 2 * rk (X b) + rk (X c) := by
  rw [chains, rk_pi, ← powerset_univ, sum_powerset_apply_card fun i => rk (X (a + i • d))]
  simp only [card_fin, sum_range_succ, two_nsmul, ← add_assoc, e, f]
  simp [e]

include h e f l in
theorem defects_eq : E.defect a d s = E.defect₀ s a b + E.defect₁ s a b c + E.defect₂ s b c ∧
    E.rank a - 2 * E.rank b + E.rank c = E.defect₀ s a b - E.defect₁ s a b c + E.defect₂ s b c := by
  have k : b ≤ D := fun j => le_of_add_le_left ((f ▸ l) j)
  have t : a + 2 • d = c := by rw [two_nsmul, ← add_assoc, e, f]
  rw [E.defect_eq h (t ▸ l), defect₀, defect₁, defect₂]
  set α := (E.act a b (s 0)).pair (E.act a b (s 1))
  set β := (-E.act b c (s 1)).copair (E.act b c (s 0))
  have p : (E.act a b (s 0)).preimage (E.bot b) ⊓ (E.act a b (s 1)).preimage (E.bot b) = α.preimage ((E.bot b).prod (E.bot b)) := by ext; simp [α]
  have q (X) : (E.act b c (s 0)).image X ⊔ (E.act b c (s 1)).image X = β.image (X.prod X) := by
    refine le_antisymm (sup_le ?_ ?_) ?_ <;> refine Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ?_
    · exact Lin.Map.mem_image.2 ⟨Sum.elim 0 x, Lin.Sub.mem_prod.2 ⟨zero_mem _, m⟩, by simp [β]⟩
    · exact Lin.Map.mem_image.2 ⟨Sum.elim (-x) 0, Lin.Sub.mem_prod.2 ⟨neg_mem m, zero_mem _⟩, by simp [β, ← Pi.neg_def]⟩
    · exact mem_image_sup.2 ⟨_, (Lin.Sub.mem_prod.1 m).2, Lin.Map.mem_image.2 ⟨_, neg_mem (Lin.Sub.mem_prod.1 m).1, by simp [β]⟩⟩
  have u (A : E.Sub) : α.image (A.obj a) ≤ (A.obj b).prod (A.obj b) := Lin.Map.image_le_iff.2 fun x m => by simp [α, A.act_mem e k (h _) m]
  have v (A : E.Sub) : β.image ((A.obj b).prod (A.obj b)) ≤ A.obj c := by
    rw [← q]; apply sup_le <;> exact Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (A.act_mem f l (h _) m)
  have w : α.image (E.top a) ≤ β.preimage (E.bot c) := Lin.Map.image_le_iff.2 fun x m => by simp [α, β, act_comm e f e l (h 0) (h 1) m]
  let i : Unit ⊕ (Unit ⊕ Unit) ⊕ Unit ≃ Finset (Fin 2) × Unit :=
    .ofBijective (Sum.elim (∅, ·) (Sum.elim (Sum.elim ({0}, ·) ({1}, ·)) ({0, 1}, ·))) (by decide)
  have z : chains a d 2 E.top ⊓ (E.koszul a d s).preimage (chains a d 2 E.bot) = .reindex i
      ((E.top a ⊓ α.preimage ((E.bot b).prod (E.bot b))).prod (((E.top b).prod (E.top b) ⊓ β.preimage (E.bot c)).prod (E.top c))) := by
    have o {P : Finset (Fin 2) → Prop} : (∀ I, P I) ↔ ∀ I ∈ [∅, {0}, {1}, {0, 1}], P I := ⟨fun h I _ => h I, fun h I => h I (by revert I; decide)⟩
    ext x
    simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage, mem_chains, koszul_apply]
    rw [o, and_comm, o]
    simp only [List.forall_mem_cons, card_pair Fin.zero_ne_one, t]
    simp [i, α, β, diff_pair _ Fin.zero_lt_one, e, f, neg_add_eq_sub, Pi.sub_def]
    tauto
  replace z := congrArg rk z
  rw [p, q, excess_of_ge₂ (le_inf (E.bot_le a) (Lin.Map.image_le_iff.1 (u E.null))), excess_of_ge₂ (sup_le (v E.whole) (E.bot_le c)),
    excess_of_ge₂ (sup_le (le_inf (u E.whole) w) (le_inf (fun x m => Lin.Sub.mem_prod.2 ((Lin.Sub.mem_prod.1 m).imp (E.bot_le b ·) (E.bot_le b ·)))
      (Lin.Map.image_le_iff.1 (v E.null))))]
  simp only [rk_reindex, rk_prod, rk_inf_preimage, exc, E.rk_chains_two e f, rank] at z ⊢
  constructor <;> linarith

include h e f l in
theorem defect_two : E.defect a d s = E.defect₀ s a b + E.defect₁ s a b c + E.defect₂ s b c := (E.defects_eq h e f l).1

include h e f l in
theorem euler_two : E.rank a - 2 * E.rank b + E.rank c = E.defect₀ s a b - E.defect₁ s a b c + E.defect₂ s b c := (E.defects_eq h e f l).2

include h in
theorem exact_iff_short : E.Exact d s ↔ ∀ a, a + d + d ≤ D → E.Short s a (a + d) (a + d + d) := by
  simp only [Exact, two_nsmul, ← add_assoc]
  refine forall₂_congr fun a l => ?_
  rw [defect_nonneg.ge_iff_eq', E.defect_two h rfl rfl l, short_iff_defects, ← and_assoc]
  exact (add_eq_zero_iff_of_nonneg (add_nonneg (exc_nonneg ..) (exc_nonneg ..)) (exc_nonneg ..)).trans
    (and_congr_left' (add_eq_zero_iff_of_nonneg (exc_nonneg ..) (exc_nonneg ..)))

variable {E} in
include h e f l in
theorem Exact.short (k : E.Exact d s) : E.Short s a b c := by subst e f; exact (E.exact_iff_short h).1 k a l

end SteinbergRankThree.Picard.Graded
