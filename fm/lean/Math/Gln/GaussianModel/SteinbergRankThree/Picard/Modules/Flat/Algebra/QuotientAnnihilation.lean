import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.RegularQuotient

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Lin.Sub Maass Filter Finset

noncomputable section

variable {Ω : Lin} {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {h l J : ℕ} (o : ℕ → Ops Ω h l J) (c : Fin J)

def Ops.words (o : Ops Ω h l J) (e e' : Deg J) : AddSubgroup (Ω.Map Unit Unit) :=
  .ofSub {f | o.Word c e e' f} ⟨0, .zero ..⟩ fun f a g b => sub_eq_add_neg f g ▸ Word.sub a b

def words (e e' : Deg J) : AddSubgroup (UltrafilterGermRing Ω) := .map el.toAddMonoidHom (.pi .univ fun n => (o n).words c e e')

def Elements.Solves (M : Elements Ω J) (g : κ → ι → UltrafilterGermRing Ω) (p : ι → α → UltrafilterGermRing Ω) (t : UltrafilterGermRing Ω) (e : ι → Deg J) (e₁ : κ → Deg J) (e₀ : α → Deg J)
    (u : Deg J → Deg J) : Prop := ∀ x : ι → UltrafilterGermRing Ω, (∀ i, x i ∈ M.T (e i)) → (∀ k, ∑ i, g k i * x i ∈ M.B (e₁ k)) →
  ∃ y : α → UltrafilterGermRing Ω, (∀ a, y a ∈ M.T (u (e₀ a))) ∧ ∀ i, t * x i - ∑ a, p i a * y a ∈ M.B (u (e i))

variable (h) in
structure Deg.Fit (k₀ : Fin J → ℕ) (e : Deg J) : Prop extends e.IsNarrowCorner h c where
  le : k₀ ≤ e.2

structure Obeys (M : ℕ → Elements Ω J) (W : Elements Ω J) (k₀ : Fin J → ℕ) : Prop where
  kills {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {e : ι → Deg J} {e₁ : κ → Deg J} {e₀ : α → Deg J} {g p} (s) :
    (∀ i, (e i).Fit h c k₀) → (∀ k, (e₁ k).Fit h c k₀) → (∀ a, (e₀ a).Fit h c k₀) → (∀ m, (M m).Solves g p 1 e e₁ e₀ id) →
    (∀ k i, g k i ∈ words o c (e i) (e₁ k)) → (∀ i a, p i a ∈ words o c (e₀ a) (e i)) → W.Solves g p (comb o c s 0) e e₁ e₀ (Deg.up c)
  generate {α : Type} [Fintype α] {e : Deg J} {e₀ : α → Deg J} {p : α → UltrafilterGermRing Ω} : e.Fit h c k₀ → (∀ a, (e₀ a).Fit h c k₀) →
    (∀ a, p a ∈ words o c (e₀ a) e) → (∀ m, ∀ x ∈ (M m).T e, ∃ y : α → UltrafilterGermRing Ω, (∀ a, y a ∈ (M m).T (e₀ a)) ∧ x - ∑ a, p a * y a ∈ (M m).B e) →
      ∀ x ∈ W.T (e.up c), ∃ y : α → UltrafilterGermRing Ω, (∀ a, y a ∈ W.T ((e₀ a).up c)) ∧ x - ∑ a, p a * y a ∈ W.B (e.up c)

variable {o c} {b : Fin J} {k₀ : Fin J → ℕ} {e : Deg J}

theorem one_mem_words : 1 ∈ words o c e e := ⟨1, fun _ _ => .one e, rfl⟩

theorem Deg.Fit.base (f : e.Fit h c (k₀ + Pi.single b 1)) : e.Fit h c k₀ := ⟨f.1, le_of_add_le_left f.2⟩

theorem Deg.Fit.down (f : e.Fit h c (k₀ + Pi.single b 1)) : (e.down b).Fit h c k₀ :=
  ⟨⟨f.auxiliary_le, tsub_le_self.trans f.leaf_le, by simp [f.idle]⟩, le_tsub_of_add_le_right f.le⟩

theorem Deg.Fit.eq_one (f : e.Fit h c (k₀ + Pi.single b 1)) : e.2 b = 1 := (f.leaf_le b).antisymm (le_trans (by simp) (f.le b))

theorem Deg.Fit.comb_mem (f : e.Fit h c (k₀ + Pi.single b 1)) (s) : comb o b s 0 ∈ words o c (e.down b) e := by
  refine ⟨_, fun n _ => ((o n).words c _ _).sum_mem fun j _ => zsmul_mem ?_ _, rfl⟩
  have := Ops.Word.leaf (o := o n) (c := c) (c' := b) j f.auxiliary_le f.down.leaf_le (by simp [f.eq_one]) (by grind [f.eq_one, f.idle])
  rwa [tsub_add_cancel_of_le (le_of_add_le_right f.le)] at this

theorem Deg.Fit.mem_cut (f : e.Fit h c (k₀ + Pi.single b 1)) {M : Elements Ω J} {x z} :
    z ∈ (M.cut b x).B e ↔ ∃ w ∈ M.T (e.down b), z - x 0 * w ∈ M.B e := by simp [Flat.mem_cut, f.eq_one]

theorem Deg.Fit.mem_cut_up (f : e.Fit h c (k₀ + Pi.single b 1)) {M : Elements Ω J} {x z} :
    z ∈ (M.cut b x).B (e.up c) ↔ ∃ w ∈ M.T ((e.down b).up c), z - x 0 * w ∈ M.B (e.up c) := by
  simp [Flat.mem_cut, f.eq_one, show b ≠ c by grind [f.eq_one, f.idle], Deg.down, Deg.up, tsub_add_eq_add_tsub (le_of_add_le_right f.le)]

theorem Obeys.cut {M W} (r : Obeys o c M W k₀) (b s) : Obeys o c (M · |>.cut b (comb o b s)) (W.cut b (comb o b s)) (k₀ + Pi.single b 1) where
  kills {ι κ α _ _ _ e e₁ e₀ g p} s' f f₁ f₀ std wg wp x m z := by
    classical
    choose w i z using fun k => (f₁ k).mem_cut.1 (z k)
    refine (r.kills (e := Sum.elim e (e₁ · |>.down b)) (e₁ := e₁) (e₀ := Sum.elim e₀ (Sum.elim (e · |>.down b) (e₁ · |>.down b)))
      (g := fun k => Sum.elim (g k) fun j => if j = k then -comb o b s 0 else 0)
      (p := Sum.elim (fun i => Sum.elim (p i) (Sum.elim (fun j => if j = i then comb o b s 0 else 0) 0))
        fun k => Sum.elim 0 (Sum.elim 0 fun j => if j = k then 1 else 0)) s' (by simp [(f _).base, (f₁ _).down])
      (f₁ · |>.base) (by simp [(f₀ _).base, (f _).down, (f₁ _).down])
      (fun m x t z => ?_) (by simp +contextual [wg, ite_mem, (f₁ _).comb_mem]) (by simp +contextual [wp, ite_mem, (f _).comb_mem, one_mem_words])
      (Sum.elim x w) (Sum.rec m i) (by simpa [sub_eq_add_neg] using z)).elim fun y ⟨t, z⟩ =>
        ⟨y ∘ .inl, fun _ => t (.inl _), fun i => (f i).mem_cut_up.2 ⟨_, t (.inr (.inl i)), by simpa [sub_sub] using z (.inl i)⟩⟩
    obtain ⟨y, j, z⟩ := std m (x ∘ .inl) (fun _ => t (.inl _)) fun k => (f₁ k).mem_cut.2 ⟨_, t (.inr k), by simpa [sub_eq_add_neg] using z k⟩
    choose v i z using fun i => (f i).mem_cut.1 (z i)
    exact ⟨Sum.elim y (Sum.elim v (x ∘ .inr)), Sum.rec j (Sum.rec i fun _ => t (.inr _)), by simpa [sub_sub] using z⟩
  generate {α _ e e₀ p} f f₀ wp std x m := by
    refine (r.generate (e₀ := Option.elim' (e.down b) e₀) (p := Option.elim' (comb o b s 0) p) f.base
      (Option.rec f.down (f₀ · |>.base)) (Option.rec (f.comb_mem s) wp) (fun m x t => ?_) x m).elim fun y ⟨t, z⟩ =>
        ⟨y ∘ some, fun _ => t (some _), f.mem_cut_up.2 ⟨_, t none, by simpa [sub_sub, add_comm] using z⟩⟩
    obtain ⟨y, j, z⟩ := std m x t
    obtain ⟨w, i, z⟩ := f.mem_cut.1 z
    exact ⟨Option.elim' w y, Option.rec i j, by simpa [sub_sub, add_comm] using z⟩

variable [Tensor Ω] [Complete Ω] [IsRich Ω]

theorem mem_bots_finsetSup_iff {μ} {p : ℕ → α → Ω.Map Unit Unit} {Y : ℕ → α → Ω.Sub Unit} {Z : ℕ → Ω.Sub Unit} {x} (s : Finset α) :
    x ∈ (nearlyInSubgroup μ fun n => (s.sup fun a => (p n a).image (Y n a)) ⊔ Z n) ↔
      ∃ y : α → UltrafilterGermRing Ω, (∀ a, y a ∈ exactlyInSubgroup (Y · a)) ∧ x - ∑ a ∈ s, el (p · a) * y a ∈ nearlyInSubgroup μ Z := by
  classical
  induction s using Finset.cons_induction generalizing x with
  | empty => simpa using fun _ => ⟨0, by simp⟩
  | cons a s n ih =>
    simp only [sup_cons, sup_assoc, bots_image_sup_eq, mem_cut, ih, sum_cons, sub_sub]
    refine ⟨fun ⟨w, i, y, j, z⟩ => ⟨Function.update y a w, by grind, ?_⟩, fun ⟨y, j, z⟩ => ⟨_, j a, y, j, z⟩⟩
    rwa [Function.update_self, sum_congr rfl fun b m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)]]

theorem Follows.obeys {X μ W ν} (r : Follows o X μ W ν) (pos : ∀ m, ∀ᶠ n in hyperfilter ℕ, 0 < μ m n) (c) :
    Obeys o c (fun m => graded (μ m) (X m)) (graded ν W) 0 where
  kills {ι κ α _ _ _ e e₁ e₀ g p} s f f₁ f₀ std wg wp x m z := by
    choose g' wg eg using wg
    choose p' wp ep using wp
    obtain rfl := funext₂ eg
    obtain rfl := funext₂ ep
    choose y t k using fun j => (tiny_kernelImageRank (t := fun n => (o n).leaf c 0 j)).1 ((almost_iff r.pos).1 (r.kills (g := fun n k i => g' k i n)
      (p := fun n i a => p' i a n) j (f · |>.1) (f₁ · |>.1) (f₀ · |>.1) (fun n k i => wg k i n trivial) (fun n i a => wp i a n trivial)
      fun m => (almost_iff (pos m)).2 ((tiny_kernelImageRank (t := 1)).2 (std m)))) x m z
    refine ⟨fun a => ∑ j : Fin l, scalar (s · ^ j.1) * y j a, fun a => sum_mem fun j _ => el_mul_mem_tops (.of_forall fun _ => image_intCast ..) (t j a),
      fun i => ?_⟩
    have (j : Fin l) : scalar (s · ^ j.1) * _ ∈ (graded ν W).B ((e i).up c) := el_mul_mem_bots (.of_forall fun _ => image_intCast ..) (k j i)
    convert sum_mem (t := univ) fun j _ => this j using 1
    simp only [comb_eq, sum_mul, mul_sub, mul_sum, sum_sub_distrib, mul_assoc]
    exact congrArg _ (sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (scalar_comm ..).symm.left_comm _))
  generate {α _ e e₀ p} f f₀ wp std x m := by
    choose p' wp ep using wp
    obtain rfl := funext ep
    exact (mem_bots_finsetSup_iff _).1 (tiny_iff_le.1 ((almost_iff r.pos).1 (r.generate (p := fun n a => p' a n) f.1 (f₀ · |>.1) (fun n a => wp a n trivial)
      fun m => (almost_iff (pos m)).2 (tiny_iff_le.2 fun x t => (mem_bots_finsetSup_iff _).2 (std m x t)))) m)

end

end SteinbergRankThree.Picard.Modules.Flat
