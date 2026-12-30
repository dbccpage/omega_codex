import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.DirectSum

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

section Upper

variable {α κ : Type*} {F : Filter α} {f g : α → ℝ} {a b : ℝ}

def UpperLE (F : Filter α) (f : α → ℝ) (a : ℝ) : Prop := ∀ c > a, ∀ᶠ x in F, f x ≤ c

namespace UpperLE

theorem of_eventually (h : ∀ᶠ x in F, f x ≤ a) : UpperLE F f a := fun _ lt => h.mono fun _ le => le.trans lt.le

theorem of_tendsto (h : Tendsto f F (𝓝 a)) : UpperLE F f a := fun _ lt => h.eventually_le_const lt

theorem mono (h : UpperLE F g a) (le : ∀ x, f x ≤ g x) (hab : a ≤ b) : UpperLE F f b :=
  fun c lt => (h c (hab.trans_lt lt)).mono fun x => (le x).trans

theorem of_forall_gt (h : ∀ b > a, UpperLE F f b) : UpperLE F f a := fun c lt =>
  have ⟨b, h₁, h₂⟩ := exists_between lt
  h b h₁ c h₂

theorem add (hf : UpperLE F f a) (hg : UpperLE F g b) : UpperLE F (fun x => f x + g x) (a + b) := fun c lt => by
  filter_upwards [hf (a + (c - a - b) / 2) (by linarith), hg (b + (c - a - b) / 2) (by linarith)] with x _ _
  linarith

theorem sum {s : Finset κ} {f : κ → α → ℝ} {a : κ → ℝ} (h : ∀ k ∈ s, UpperLE F (f k) (a k)) :
    UpperLE F (fun x => ∑ k ∈ s, f k x) (∑ k ∈ s, a k) := by
  induction s using Finset.cons_induction with
  | empty => exact of_eventually (.of_forall fun _ => le_rfl)
  | cons k s hk ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem le [F.NeBot] (h : UpperLE F f a) (lim : Tendsto f F (𝓝 b)) : b ≤ a :=
  le_of_forall_gt_imp_ge_of_dense fun c lt => le_of_tendsto lim (h c lt)

end UpperLE

end Upper

structure Moment (ι : Type) where
  index : ι
  prime : ℕ
  u : ℝ

abbrev Moment.next {ι : Type} (m : Moment ι) : ℝ := m.u + log m.prime

structure PlacePiece (ι : Type) (Λ : DepthSpace) extends Moment ι where
  depth : Λ
  pos : 0 < depth

variable {ι : Type} {κ : Type*} {Λ : DepthSpace} {G : Ground Λ}

namespace PlacePiece

variable (x : PlacePiece ι Λ) (S T U S' T' : G.Sub)

protected theorem size_pos : 0 < size x.depth := FontaineMazurTheory.size_pos x.pos

def rel : ℝ := lengthMod x.depth S T / size x.depth

def touch : ℝ := contact x.depth S T / size x.depth

theorem rel_nonneg : 0 ≤ x.rel S T := div_nonneg (lengthMod_nonneg ..) x.size_pos.le

theorem touch_nonneg : 0 ≤ x.touch S T := div_nonneg (contact_nonneg x.pos.le ..) x.size_pos.le

theorem rel_add_touch : x.rel S T + x.touch S T = relVal S T := by
  rw [rel, touch, ← add_div, lengthMod_eq, sub_add_cancel, mul_div_cancel_left₀ _ x.size_pos.ne']

theorem rel_le : x.rel S T ≤ relVal S T := by linarith [x.rel_add_touch S T, x.touch_nonneg S T]

theorem rel_sub_rel : x.rel S T - x.rel T S = val S - val T := by
  rw [rel, rel, ← sub_div, lengthMod_sub_lengthMod x.pos.le, mul_div_cancel_left₀ _ x.size_pos.ne']

theorem val_sub_le : val S - val T ≤ x.rel S T := by linarith [x.rel_sub_rel S T, x.rel_nonneg T S]

theorem div_le {a b : ℝ} (h : a ≤ b) : a / size x.depth ≤ b / size x.depth := div_le_div_of_nonneg_right h x.size_pos.le

theorem rel_triangle : x.rel S U ≤ x.rel S T + x.rel T U := (x.div_le (lengthMod_triangle ..)).trans_eq (add_div ..)

end PlacePiece

variable {𝓕 : Filter (PlacePiece ι Λ)} {a a' b b' c : Moment ι → G.Sub} {ε ε' : ℝ}

variable (𝓕) in
def ModLE (ε : ℝ) (a b : Moment ι → G.Sub) : Prop := UpperLE 𝓕 (fun x => x.rel (a x.1) (b x.1)) ε

variable (𝓕) in
structure ModSame (a b : Moment ι → G.Sub) : Prop where
  le : ModLE 𝓕 0 a b
  ge : ModLE 𝓕 0 b a

variable (𝓕) in
def ModGood (a b : Moment ι → G.Sub) : Prop := UpperLE 𝓕 (fun x => x.touch (a x.1) (b x.1)) 0

namespace ModLE

theorem of_relVal (h : UpperLE 𝓕 (fun x => relVal (a x.1) (b x.1)) ε) : ModLE 𝓕 ε a b := h.mono (fun x => x.rel_le ..) le_rfl

theorem of_forall (h : ∀ m, relVal (a m) (b m) ≤ ε) : ModLE 𝓕 ε a b := of_relVal (.of_eventually (.of_forall fun _ => h _))

theorem of_le (h : ∀ m, a m ≤ b m) : ModLE 𝓕 0 a b := of_forall fun m => relVal_nonpos_iff.2 (h m)

protected theorem rfl : ModLE 𝓕 0 a a := of_le fun _ => le_rfl

theorem mono (h : ModLE 𝓕 ε a b) (le : ε ≤ ε') : ModLE 𝓕 ε' a b := UpperLE.mono h (fun _ => le_rfl) le

theorem of_forall_gt (h : ∀ ε' > ε, ModLE 𝓕 ε' a b) : ModLE 𝓕 ε a b := UpperLE.of_forall_gt h

theorem filter_mono {𝓕' : Filter (PlacePiece ι Λ)} (h : ModLE 𝓕 ε a b) (le : 𝓕' ≤ 𝓕) : ModLE 𝓕' ε a b := fun c lt => le (h c lt)

theorem trans (h : ModLE 𝓕 ε a b) (h' : ModLE 𝓕 ε' b c) : ModLE 𝓕 (ε + ε') a c :=
  (UpperLE.add h h').mono (fun x => x.rel_triangle ..) le_rfl

theorem trans_zero (h : ModLE 𝓕 ε a b) (h' : ModLE 𝓕 0 b c) : ModLE 𝓕 ε a c := (h.trans h').mono (add_zero _).le

theorem zero_trans (h : ModLE 𝓕 0 a b) (h' : ModLE 𝓕 ε b c) : ModLE 𝓕 ε a c := (h.trans h').mono (zero_add _).le

theorem map (h : ModLE 𝓕 ε a b) (e : ι → Embedding G.toBundle G.toBundle) :
    ModLE 𝓕 ε (fun m => (e m.index).sub (a m)) fun m => (e m.index).sub (b m) := by
  simpa only [ModLE, PlacePiece.rel, Embedding.lengthMod_sub] using h

theorem val_sub (h : ModLE 𝓕 ε a b) : UpperLE 𝓕 (fun x => val (a x.1) - val (b x.1)) ε :=
  UpperLE.mono h (fun x => x.val_sub_le ..) le_rfl

theorem same (h : ModLE 𝓕 0 a b) (le : UpperLE 𝓕 (fun x => val (b x.1) - val (a x.1)) 0) : ModSame 𝓕 a b :=
  ⟨h, (UpperLE.add h le).mono (fun x => by linarith [x.rel_sub_rel (a x.1) (b x.1)]) (add_zero _).le⟩

theorem generic (h : ModLE 𝓕 ε a b) (good : ModGood 𝓕 a b) : UpperLE 𝓕 (fun x => relVal (a x.1) (b x.1)) ε :=
  (UpperLE.add h good).mono (fun x => (x.rel_add_touch ..).ge) (add_zero _).le

theorem sup_le (h : ModLE 𝓕 ε a c) (h' : ModLE 𝓕 ε' b c) (good : ModGood 𝓕 a b) : ModLE 𝓕 (ε + ε') (fun m => a m ⊔ b m) c :=
  ((UpperLE.add h h').add good).mono
    (fun x => (x.div_le (lengthMod_sup_le x.pos.le ..)).trans_eq (by rw [add_div, add_div]; rfl)) (add_zero _).le

theorem le_inf (h : ModLE 𝓕 ε a b) (h' : ModLE 𝓕 ε' a c) (good : ModGood 𝓕 b c) : ModLE 𝓕 (ε + ε') a fun m => b m ⊓ c m :=
  ((UpperLE.add h h').add good).mono
    (fun x => (x.div_le (lengthMod_inf_le x.pos.le ..)).trans_eq (by rw [add_div, add_div]; rfl)) (add_zero _).le

theorem sup (h : ModLE 𝓕 0 a b) (h' : ModLE 𝓕 0 a' b') (good : ModGood 𝓕 a a') :
    ModLE 𝓕 0 (fun m => a m ⊔ a' m) fun m => b m ⊔ b' m :=
  ((h.trans_zero (of_le fun _ => le_sup_left)).sup_le (h'.trans_zero (of_le fun _ => le_sup_right)) good).mono (add_zero _).le

theorem inf (h : ModLE 𝓕 0 a b) (h' : ModLE 𝓕 0 a' b') (good : ModGood 𝓕 b b') :
    ModLE 𝓕 0 (fun m => a m ⊓ a' m) fun m => b m ⊓ b' m :=
  (((of_le fun _ => inf_le_left).trans_zero h).le_inf ((of_le fun _ => inf_le_right).trans_zero h') good).mono (add_zero _).le

theorem tensor_inf (h : ModLE 𝓕 0 a b) (h' : ModLE 𝓕 0 a' b') :
    ModLE 𝓕 0 (fun m => G.tensor.left (a m) ⊓ G.tensor.right (a' m)) fun m => G.tensor.left (b m) ⊓ G.tensor.right (b' m) :=
  inf (G.left_eq ▸ h.map fun _ => _) (G.right_eq ▸ h'.map fun _ => _)
    (.of_eventually (.of_forall fun x => by simp [PlacePiece.touch, G.tensor.contact_left_right x.pos.le]))

theorem tensor_sup (h : ModLE 𝓕 0 a b) (h' : ModLE 𝓕 0 a' b') :
    ModLE 𝓕 0 (fun m => G.tensor.left (a m) ⊔ G.tensor.right (a' m)) fun m => G.tensor.left (b m) ⊔ G.tensor.right (b' m) :=
  sup (G.left_eq ▸ h.map fun _ => _) (G.right_eq ▸ h'.map fun _ => _)
    (.of_eventually (.of_forall fun x => by simp [PlacePiece.touch, G.tensor.contact_left_right x.pos.le]))

theorem cancel {w : ℝ} (h : ModLE 𝓕 (ε * w) (fun m => G.tensor.left (a m) ⊓ G.tensor.right (a' m))
      fun m => G.tensor.left (b m) ⊔ G.tensor.right (b' m)) (good : ModGood 𝓕 a b) (pos : 0 < w)
    (lim : Tendsto (fun x => relVal (a x.1) (b x.1)) 𝓕 (𝓝 w)) : ModLE 𝓕 ε a' b' := by
  intro c lt
  filter_upwards [((UpperLE.add h good).add (.of_tendsto (lim.const_sub w).abs)) (c * w) (by simpa [pos])] with x hx
  refine le_of_mul_le_mul_right (le_trans ?_ hx) pos
  have key := x.div_le (le_lengthMod_inf_sup G.tensor x.pos.le (a x.1) (b x.1) (a' x.1) (b' x.1))
  rw [add_div, mul_div_assoc, mul_div_assoc] at key
  have h₁ := mul_le_of_le_one_left (x.touch_nonneg (a x.1) (b x.1)) (val_le_one' (a' x.1))
  have h₂ := mul_le_mul (le_abs_self (w - relVal (a x.1) (b x.1))) ((x.rel_le (a' x.1) (b' x.1)).trans (relVal_le_one' ..))
    (x.rel_nonneg ..) (abs_nonneg _)
  simp only [PlacePiece.rel, PlacePiece.touch] at h₁ h₂ ⊢
  linarith

end ModLE

namespace ModSame

protected theorem rfl : ModSame 𝓕 a a := ⟨.rfl, .rfl⟩

theorem symm (h : ModSame 𝓕 a b) : ModSame 𝓕 b a := ⟨h.2, h.1⟩

theorem trans (h : ModSame 𝓕 a b) (h' : ModSame 𝓕 b c) : ModSame 𝓕 a c := ⟨h.1.trans_zero h'.1, h'.2.trans_zero h.2⟩

theorem of_neBot (h : 𝓕.NeBot → ModSame 𝓕 a b) : ModSame 𝓕 a b := by
  rcases 𝓕.eq_or_neBot with rfl | ne
  exacts [⟨fun _ _ => eventually_bot, fun _ _ => eventually_bot⟩, h ne]

theorem map (h : ModSame 𝓕 a b) (e : ι → Embedding G.toBundle G.toBundle) :
    ModSame 𝓕 (fun m => (e m.index).sub (a m)) fun m => (e m.index).sub (b m) := ⟨h.1.map e, h.2.map e⟩

theorem tensor (h : ModSame 𝓕 a b) (h' : ModSame 𝓕 a' b') :
    ModSame 𝓕 (fun m => G.tensor.left (a m) ⊓ G.tensor.right (a' m)) fun m => G.tensor.left (b m) ⊓ G.tensor.right (b' m) :=
  ⟨h.1.tensor_inf h'.1, h.2.tensor_inf h'.2⟩

theorem dirSum {s : Finset κ} {Z Z' y y' : Moment ι → κ → G.Sub} (hZ : ∀ k ∈ s, ModSame 𝓕 (Z · k) (Z' · k))
    (hy : ∀ k ∈ s, ModSame 𝓕 (y · k) (y' · k)) (good : UpperLE 𝓕 (fun x => overlapMod x.depth s (Z x.1) / size x.depth) 0) :
    ModSame 𝓕 (fun m => dirSum s (Z m) (y m)) fun m => dirSum s (Z' m) (y' m) := by
  refine ModLE.same (((UpperLE.sum fun k hk => UpperLE.add (hZ k hk).1 (hy k hk).1).add good).mono (fun x => ?_) (by simp))
    (((UpperLE.sum fun k hk => ((hZ k hk).tensor (hy k hk)).2.val_sub).add good).mono (fun x => ?_) (by simp))
  · simp only [PlacePiece.rel, ← add_div, ← Finset.sum_div]
    refine x.div_le ((lengthMod_dirSum_le _ _ _ _ _ x.pos.le).trans ?_)
    gcongr <;> exact mul_le_of_le_one_left (lengthMod_nonneg ..) (val_le_one' _)
  · simp only [G.tensor.val_inf, Finset.sum_sub_distrib]
    linarith [val_dirSum_le s (Z' x.1) (y' x.1), le_val_dirSum s (Z x.1) (y x.1),
      (le_div_iff₀' x.size_pos).2 (mul_overlap_le (s := s) (Z := Z x.1) x.pos.le)]

end ModSame

theorem AsympGrading.upperLE_overlapMod {X : Type} [MeasurableSpace X] {𝔪 : Measure X} [IsProbabilityMeasure 𝔪]
    {Z : Moment ι → Set X → G.Sub} (h : AsympGrading 𝓕 𝔪 fun x => Z x.1) {s : Finset κ} {A : κ → Set X}
    (m : ∀ k ∈ s, MeasurableSet (A k)) (disj : (s : Set κ).PairwiseDisjoint A)
    (good : ∀ k ∈ s, ModGood 𝓕 (Z · (A k)) (Z · (A k)ᶜ)) :
    UpperLE 𝓕 (fun x => overlapMod x.depth s (fun k => Z x.1 (A k)) / size x.depth) 0 := fun c pos => by
  filter_upwards [UpperLE.sum good (c / 2) (by simpa), h.eventually_overlapMod_le m disj (half_pos pos)] with x h₁ h₂
  simp only [PlacePiece.touch, ← Finset.sum_div, div_le_iff₀ x.size_pos] at h₁ ⊢
  linarith [h₂ _ x.pos.le]

end FontaineMazurTheory.Monodromy
