import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.KoszulProducts

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {I J m : Type} [Finite m] {ε δ : ℝ} {U : Set Site} {Q R C X Y : Ω.Sub Unit}
set_option linter.unusedSectionVars false

omit [Tensor Ω] [Complete Ω] in
theorem mem_of {A B : Ω.Sub m} {x} (h : x ∈ A) (l : A ≤ B) : x ∈ B := l h

theorem excess_le_of_inf {A A' B B' : Ω.Sub m} (a : A ≤ A') (b : A ⊓ B' ≤ B) : exc A B ≤ exc A' B' :=
  (excess_mono₃ le_rfl b).trans (by simpa [excess_eq_rank_sub_rank_inf₂] using excess_mono₃ a (le_refl B'))

theorem excess_congr_inf {A B B' : Ω.Sub m} (h : A ⊓ B = A ⊓ B') : exc A B = exc A B' := by simp [excess_eq_rank_sub_rank_inf₂, h]

theorem inf_sup_le' (a : On U Q) (b : On U R) (x : On Uᶜ X) (y : On Uᶜ Y) : Q ⊓ X ⊓ (R ⊔ Y) ≤ Q ⊓ R ⊓ X ⊔ Q ⊓ X ⊓ Y := by
  simpa only [pow_unit] using inf_sup_le a b x y

theorem quotRank_inf_sup_eq_prod {Z : I → Set Site} {A B : I → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (Z i) (Z j)) (a : ∀ i, On (Z i) (A i))
    (b : ∀ i, On (Z i) (B i)) (s : Finset I) : exc (s.inf A) (s.sup B) = ∏ i ∈ s, exc (A i) (B i) := by
  induction s using cons_induction with
  | empty => simp
  | cons i s n ih =>
    rw [inf_cons, sup_cons, prod_cons, ← ih, excess_inf_sup_eq_mul₅ (a i) (b i) (Class.finsetInf _ fun j h => On.compl (a j) (d (by grind)))
      (Class.finsetSup _ fun j h => On.compl (b j) (d (by grind)))]

section
variable [DecidableEq I] {A B : Finset I → Ω.Sub Unit} {s s' t : Finset I}

theorem cut_mono (a : ∀ s t, s ⊆ t → A s ≤ A t ⊔ B t) (b : Monotone B) (l : s ⊆ s') : cut A B s t ≤ cut A B s' t :=
  sup_le (le_sup_of_le_left (b l)) <| Finset.sup_le fun i h => (a _ _ (erase_subset_erase i l)).trans <|
    sup_le (le_sup_of_le_right (le_sup_of_le h le_rfl)) (le_sup_of_le_left (b (erase_subset ..)))

theorem class_cut (K : Class Ω) (a : ∀ s, K (A s)) (b : ∀ s, K (B s)) : K (cut A B s t) := K.sup (b s) (K.finsetSup fun _ _ => a _)

variable (a : ∀ s, On U (A s)) (b : ∀ s, On U (B s)) (x : On Uᶜ X) (y : On Uᶜ Y)
include a b x y

theorem inf_cut : X ⊓ cut (A · ⊓ X) (B · ⊔ Y) s t = X ⊓ (cut A B s t ⊔ Y) := by
  refine le_antisymm (inf_le_inf_left _ ?_) (le_inf inf_le_left ?_) <;> unfold cut <;> rw [← finsetSup_inf fun _ => On.indep_compl (a _) x]
  · order
  have h := inf_sup_le' (Class.top _) (class_cut (s := s) (t := t) _ a b) x y
  rw [top_inf_eq, top_inf_eq, cut, Indep.sup_inf (by sites) (by sites)] at h
  exact h.trans (by order)

theorem defect_mul (l : cut A B s t ≤ cut A B s' t) : exc (A s ⊓ X ⊓ cut (A · ⊓ X) (B · ⊔ Y) s' t) (cut (A · ⊓ X) (B · ⊔ Y) s t) =
    exc (A s ⊓ cut A B s' t) (cut A B s t) * exc X Y := by
  rw [← quotRank_inf_sup_eq_mul (a s) (class_cut _ a b) (class_cut _ a b) x y l, inf_assoc, inf_cut a b x y, ← inf_assoc, inf_right_comm]
  exact excess_congr_inf (by rw [inf_assoc, inf_cut a b x y, ← inf_assoc])

theorem Regular.mul (h : Regular A B ε) (ma : ∀ s t, s ⊆ t → A s ≤ A t ⊔ B t) (mb : Monotone B) : Regular (A · ⊓ X) (B · ⊔ Y) (ε * exc X Y) :=
  fun s t c l n => (defect_mul a b x y (cut_mono ma mb (subset_insert ..))).trans_le (mul_le_mul_of_nonneg_right (h s t c l n) (by simp))

omit a b x y in
theorem Regular.le (h : Regular A B ε) (l : ε ≤ δ) : Regular A B δ := fun s t c a b => (h s t c a b).trans l

end

namespace Cx
variable [IsRich Ω] {m : Type} [Fintype m] (Z : Cx m) {A B B' : Ω.Sub m} {P : ℕ → Prop}

theorem coh_congr (a : Z.IsSub A) (l : A ⊓ B = A ⊓ B') : Z.coh A B P ≤ Z.coh A B' P := Z.coh_le (Z.nearly_coh A B' P) fun _ x y z p =>
  have ⟨u, i, j⟩ := p x y (l.le ⟨a.d x, z⟩).2; ⟨u, i, (l.ge (Lin.Sub.mem_inf.2 ⟨sub_mem x (a.d i), j⟩)).2⟩

theorem coh_mul (sa : Z.IsSub A) (sb : Z.IsSub B) (a : On U A) (b : On U B) (x : On Uᶜ X) (y : On Uᶜ Y) :
    Z.coh (A ⊓ X.pow m) (B ⊔ Y.pow m) P ≤ Z.coh A B P * exc X Y := by
  have h := (excess_mul_pow (A := A ⊓ Z.only P ⊓ B.comap Z.d) (B := B ⊔ A.map Z.d) (by unfold only; sites) (by sites) x y).le
  refine Z.coh_le (nearly ((excess_sup_le₂ _ (Y.pow m) _).trans ((add_le_add h (excess_eq_zero₂.2 le_sup_right).le).trans_eq (add_zero _)))) fun v i j k p => ?_
  have l := inf_sup_le (A := A ⊓ Z.only P) (B := B.comap Z.d) (by unfold only; sites) (by sites) x y
    ⟨⟨⟨i.1, Z.mem_only.2 j⟩, i.2⟩, (comap_sup_pow (On.indep_compl b y) Z.d).le k⟩
  have q := inf_sup_le (B := B ⊔ A.map Z.d) a (by sites) x y ⟨i, p (mem_of l (sup_le_sup_left inf_le_right _))⟩
  have r : A ⊓ (B ⊔ A.map Z.d) ⊓ X.pow m ≤ B ⊔ (A ⊓ X.pow m).map Z.d := by
    rw [inf_assoc, sup_inf_pow (by sites) (by sites), map_inf_pow (by sites)]; order
  obtain ⟨_, s, t⟩ := mem_sup_iff.1 ((sup_le_sup r inf_le_right).trans_eq (sup_right_comm ..) q)
  obtain ⟨u, e, rfl⟩ := Lin.Sub.mem_map.1 s
  exact ⟨u, e, t⟩

end Cx

variable (Ω J) in
structure Flags where
  (space one two : J → Ω.Sub Unit)
  w : J → ℝ
  sites : J → Set Site
  apart : Pairwise fun i j => Disjoint (sites i) (sites j)
  on_space (j) : On (sites j) (space j)
  on_one (j) : On (sites j) (one j)
  on_two (j) : On (sites j) (two j)
  one_le : one ≤ two
  two_le : two ≤ space
  pos (j) : 0 < w j
  rk_one (j) : rk (one j) = w j
  rk_two (j) : rk (two j) = 2 * w j

namespace Flags
variable (F : Flags Ω J) {x : J → Ω.Sub Unit} {s t : Finset J} {j : J}

@[simps] def comap (e : I ↪ J) : Flags Ω I :=
  ⟨F.space ∘ e, F.one ∘ e, F.two ∘ e, F.w ∘ e, F.sites ∘ e, fun _ _ n => F.apart (e.injective.ne n), fun _ => F.on_space _, fun _ => F.on_one _,
    fun _ => F.on_two _, fun _ => F.one_le _, fun _ => F.two_le _, fun _ => F.pos _, fun _ => F.rk_one _, fun _ => F.rk_two _⟩

def away (s : Finset J) : Set Site := (⋃ j ∈ s, F.sites j)ᶜ

theorem on_away (h : ∀ j ∈ s, On (F.sites j)ᶜ X) : On (F.away s) X := On.mono (On.iInter fun j : s => h j j.2) (by simp [away, Set.subset_def])
theorem on_near (m : j ∈ s) (h : On (F.sites j) X) : On (F.away s)ᶜ X := On.mono h (by rw [away, compl_compl]; exact Set.subset_biUnion_of_mem m)
theorem on_far (n : j ∉ s) (h : On (F.sites j) X) : On (F.away s) X := F.on_away fun _ m => On.compl h (F.apart (by grind))
theorem on_inf (h : ∀ j, On (F.sites j) (x j)) : On (F.away s)ᶜ (s.inf x) := Class.finsetInf _ fun j m => F.on_near m (h j)
theorem on_sup (l : t ⊆ s) : On (F.away s)ᶜ (t.sup F.one) := Class.finsetSup _ fun j m => F.on_near (l m) (F.on_one j)
theorem prod_pos (s : Finset J) : 0 < ∏ j ∈ s, F.w j := Finset.prod_pos fun j _ => F.pos j

theorem rk_inf_one (s : Finset J) : rk (s.inf F.one) = ∏ j ∈ s, F.w j := by simpa [F.rk_one] using quotRank_inf_sup_eq_prod F.apart F.on_one (fun _ => Class.bot _) s

theorem rk_inf_two [Fintype J] (s : Finset J) : rk (s.inf F.two) ≤ 2 ^ Fintype.card J * ∏ j ∈ s, F.w j := by
  have := quotRank_inf_sup_eq_prod F.apart F.on_two (fun _ => Class.bot _) s
  simp only [sup_bot, excess_bot₂, F.rk_two, prod_mul_distrib, prod_const] at this
  exact this ▸ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two s.card_le_univ) (F.prod_pos s).le

theorem exc_two_one (j) : exc (F.two j) (F.one j) = F.w j := by rw [excess_of_ge₂ (F.one_le j), F.rk_one, F.rk_two]; ring
theorem quotRank_inf_two_sup_one_eq_prod (s : Finset J) : exc (s.inf F.two) (s.sup F.one) = ∏ j ∈ s, F.w j := by simp [quotRank_inf_sup_eq_prod F.apart F.on_two F.on_one, exc_two_one]

variable [Fintype J] [DecidableEq J]

def corner (x : J → Ω.Sub Unit) (s : Finset J) : Ω.Sub Unit := s.inf F.space ⊓ sᶜ.inf x

theorem corner_eq (l : x ≤ F.space) : F.corner x s = univ.inf F.space ⊓ sᶜ.inf x := by
  ext v; have := (l · (x := v)); simp [corner]; grind

theorem corner_mono (l : x ≤ F.space) : Monotone (F.corner x) := fun s t k => by
  rw [F.corner_eq l, F.corner_eq l]; exact inf_le_inf_left _ (inf_mono (compl_subset_compl.2 k))

theorem corner_erase (l : x ≤ F.space) : F.corner x (s.erase j) = F.corner x s ⊓ x j := by
  rw [F.corner_eq l, F.corner_eq l, compl_erase, inf_insert]; ac_rfl

theorem corner_of_notMem (n : j ∉ s) : F.corner x s = s.inf F.space ⊓ x j ⊓ (insert j s)ᶜ.inf x := by
  rw [inf_assoc, ← inf_insert, insert_compl_insert n, corner]

end Flags
end SteinbergForms.Cycle.Split
