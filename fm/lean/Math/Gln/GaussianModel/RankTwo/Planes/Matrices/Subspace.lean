import Gln.GaussianModel.RankTwo.Planes.Matrices.KernelsAndImages

noncomputable section
namespace RankTwoForms.Planes.Acts
open GaussianFoundations Maass Filter Matrix Topology Module
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {Q : Width τ} {ι ι' : τ → Type} {κ κ' : Type} [Finite κ] [Finite κ'] [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]
  {R : (τ → Qbar) → Prop} {L L' : Lin} {𝒜 : Acts Q R L} {A : Space Q ι κ} {B : Space Q ι' κ'} {a : ∀ i, Matrix (ι' i) (ι i) Qbar}
  {Y Y' : ∀ i, Submodule Qbar (ι i → Qbar)} {X X' : L.Sub κ} {t : ℝ}

variable (𝒜 A Y X) in
inductive Rep : Prop
  | mk {α β : τ → Type} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] {μ ν : Type} [Finite μ] [Finite ν] (C : Space Q α μ) (D : Space Q β ν)
    {c : ∀ i, Matrix (ι i) (α i) Qbar} {d : ∀ i, Matrix (β i) (α i) Qbar} : Entries R c → Entries R d →
    (∀ᶠ i in τ.𝒰, ∀ y, y ∈ Y i ↔ ∃ x, d i *ᵥ x = 0 ∧ c i *ᵥ x = y) → (∀ y, y ∈ X ↔ ∃ x, 𝒜.op C D d x = 0 ∧ 𝒜.op C A c x = y) → Rep

private theorem exists_pair {α β M : Type} {p : (α ⊕ β → M) → Prop} : (∃ x, p x) ↔ ∃ x y, p (Sum.elim x y) :=
  ⟨fun ⟨x, h⟩ => ⟨_, _, (Sum.elim_comp_inl_inr x).symm ▸ h⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

private theorem elim_zero {α β M : Type} [Zero M] {x : α → M} {y : β → M} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by simp [funext_iff]

namespace Rep

theorem congr (h : 𝒜.Rep A Y X) (e : ∀ᶠ i in τ.𝒰, Y i = Y' i) : 𝒜.Rep A Y' X := by
  obtain ⟨C, D, c, d, y, x⟩ := h
  exact ⟨C, D, c, d, (e.and y).mono fun _ h => h.1 ▸ h.2, x⟩

variable [RingClosed R]

theorem le_sub (h : 𝒜.Rep A Y X) : X ≤ 𝒜.sub A := fun v m => by
  obtain ⟨C, D, c, -, -, x⟩ := h
  obtain ⟨v, -, rfl⟩ := (x v).1 m
  exact 𝒜.op_mem C A c v

variable (𝒜 A B) in
theorem ker (h : Entries R a) : 𝒜.Rep A (fun i => LinearMap.ker (a i).mulVecLin) (𝒜.sub A ⊓ (𝒜.op A B a).ker) := by
  classical
  refine ⟨A, B, .one, h, by simp, fun y => ⟨fun m => ⟨y, by simpa using m.2, (𝒜.mem_sub A).1 m.1⟩, ?_⟩⟩
  rintro ⟨x, z, rfl⟩
  simpa [𝒜.op_mem A A .one, 𝒜.op_op A A B h .one]

variable (𝒜 A) in
theorem top : 𝒜.Rep A (fun _ => ⊤) (𝒜.sub A) := by convert ker 𝒜 A A .zero <;> ext <;> simp

variable (B) in
theorem image (h : 𝒜.Rep A Y X) (k : Entries R a) : 𝒜.Rep B (fun i => (Y i).map (a i).mulVecLin) ((𝒜.op A B a).image X) := by
  obtain ⟨C, D, c, d, y, x⟩ := h
  exact ⟨C, D, k.mul c A.poly, d, y.mono fun i y => by simp [y], by simp [x, 𝒜.op_op C A B k c]⟩

variable (𝒜 A B) in
theorem range (h : Entries R a) : 𝒜.Rep B (fun i => LinearMap.range (a i).mulVecLin) (𝒜.op A B a).range := by
  simpa [𝒜.image_sub A B h] using (top 𝒜 A).image B h

variable (𝒜 A) in
theorem bot : 𝒜.Rep A (fun _ => ⊥) ⊥ := by simpa using range 𝒜 A A .zero

theorem sup (h : 𝒜.Rep A Y X) (h' : 𝒜.Rep A Y' X') : 𝒜.Rep A (fun i => Y i ⊔ Y' i) (X ⊔ X') := by
  obtain ⟨⟨C, D, c, d, y, x⟩, C', D', c', d', y', x'⟩ := And.intro h h'
  refine ⟨C.sum C', D.sum D', c.fromCols c', (d.fromCols .zero).fromRows (.fromCols .zero d'), ?_, fun v => ?_⟩
  · filter_upwards [y, y'] with i y y' v
    simp [Submodule.mem_sup, y, y', exists_pair, elim_zero, and_assoc, fromBlocks_mulVec]
  rw [op_fromRows _ _ _ _ (d.fromCols .zero) (.fromCols .zero d'), op_fromCols _ _ _ _ d .zero, op_fromCols _ _ _ _ .zero d', op_fromCols _ _ _ _ c c']
  simp [Lin.Sub.mem_sup, x, x', exists_pair, elim_zero, and_assoc]

theorem inf_preimage {Y' X'} (h : 𝒜.Rep A Y X) (h' : 𝒜.Rep B Y' X') (k : Entries R a) :
    𝒜.Rep A (fun i => Y i ⊓ (Y' i).comap (a i).mulVecLin) (X ⊓ (𝒜.op A B a).preimage X') := by
  obtain ⟨⟨C, D, c, d, y, x⟩, C', D', c', d', y', x'⟩ := And.intro h h'
  have p := (k.mul c A.poly).neg
  refine ⟨C.sum C', (D.sum D').sum B, c.fromCols .zero, ((d.fromCols .zero).fromRows (.fromCols .zero d')).fromRows (p.fromCols c'), ?_, fun v => ?_⟩
  · filter_upwards [y, y'] with i y y' v
    simp [y, y', exists_pair, elim_zero, neg_mulVec, fromBlocks_mulVec, neg_add_eq_zero, ← mulVec_mulVec]; grind
  rw [op_fromRows _ _ _ _ ((d.fromCols .zero).fromRows (.fromCols .zero d')) (p.fromCols c'), op_fromRows _ _ _ _ (d.fromCols .zero) (.fromCols .zero d'),
    op_fromCols _ _ _ _ d .zero, op_fromCols _ _ _ _ .zero d', op_fromCols _ _ _ _ c .zero, op_fromCols _ _ _ _ p c', op_neg _ _ _ (k.mul c A.poly), ← 𝒜.op_comp C A B k c]
  simp [x, x', exists_pair, elim_zero, neg_add_eq_zero]; grind

theorem inf (h : 𝒜.Rep A Y X) (h' : 𝒜.Rep A Y' X') : 𝒜.Rep A (fun i => Y i ⊓ Y' i) (X ⊓ X') := by
  classical
  convert h.inf_preimage h' .one using 1
  · simp
  · ext x; simpa using fun m => by rw [(𝒜.mem_sub A).1 (h.le_sub m)]

theorem finsetSup {α : Type} {s : Finset α} {Y : α → ∀ i, Submodule Qbar (ι i → Qbar)} {X : α → L.Sub κ} (h : ∀ k ∈ s, 𝒜.Rep A (Y k) (X k)) :
    𝒜.Rep A (fun i => s.sup (Y · i)) (s.sup X) := by
  induction s using Finset.cons_induction with
  | empty => exact bot 𝒜 A
  | cons k s _ n => rw [Finset.forall_mem_cons] at h; simpa using h.1.sup (n h.2)

theorem finsetInf {α : Type} {s : Finset α} {Y : α → ∀ i, Submodule Qbar (ι i → Qbar)} {X : α → L.Sub κ} (h : ∀ k ∈ s, 𝒜.Rep A (Y k) (X k)) :
    𝒜.Rep A (fun i => s.inf (Y · i)) (𝒜.sub A ⊓ s.inf X) := by
  induction s using Finset.cons_induction with
  | empty => simpa using top 𝒜 A
  | cons k s _ n => rw [Finset.forall_mem_cons] at h; simpa [inf_left_comm] using h.1.inf (n h.2)

variable [Ranked L] [𝒜.Faithful]

theorem ratio (h : 𝒜.Rep A Y X) : Q.Ratio (fun i => finrank Qbar (Y i)) (rk X) := by
  obtain @⟨_, _, _, _, _, _, _, _, C, D, c, d, hc, hd, y, x⟩ := h
  have k := 𝒜.ratio_ker C (D.sum A) (hd.fromRows hc)
  rw [𝒜.op_fromRows C D A hd hc, show ((𝒜.op C D d).pair (𝒜.op C A c)).ker = (𝒜.op C D d).ker ⊓ (𝒜.op C A c).ker by ext; simp [elim_zero], ← inf_assoc] at k
  have : X = (𝒜.op C A c).image (𝒜.sub C ⊓ (𝒜.op C D d).ker) := Lin.Sub.ext fun v => by
    classical
    rw [x, Lin.Map.mem_image]
    exact ⟨fun ⟨w, h⟩ => ⟨𝒜.op C C (fun _ => 1) w, by simpa [𝒜.op_mem C C .one, 𝒜.op_op C C D hd .one, 𝒜.op_op C C A hc .one]⟩, .imp (by simp +contextual)⟩
  rw [this, eq_sub_of_add_eq' ((𝒜.op C A c).rk_exact _)]
  refine ((𝒜.ratio_ker C D hd).sub k).congr' (y.mono fun i y => ?_)
  have := ((c i).mulVecLin.domRestrict (LinearMap.ker (d i).mulVecLin)).finrank_range_add_finrank_ker
  rw [show LinearMap.range _ = Y i by ext; simp [y], ← Submodule.finrank_map_subtype_eq,
    show Submodule.map _ _ = LinearMap.ker (fromRows (d i) (c i)).mulVecLin by ext; simp [elim_zero, and_comm]] at this
  simp [← this, add_div]

theorem rk_eq (h : 𝒜.Rep A Y X) (r : Q.Ratio (fun i => finrank Qbar (Y i)) t) : rk X = t := tendsto_nhds_unique h.ratio r

theorem le (h : 𝒜.Rep A Y X) (h' : 𝒜.Rep A Y' X') (l : ∀ᶠ i in τ.𝒰, Y i ≤ Y' i) : X ≤ X' :=
  inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (h.rk_eq ((h.inf h').congr (l.mono fun _ => inf_eq_left.2)).ratio).le)

theorem unique (h : 𝒜.Rep A Y X) (h' : 𝒜.Rep A Y' X') (e : ∀ᶠ i in τ.𝒰, Y i = Y' i) : X = X' :=
  (h.le h' (e.mono fun _ => le_of_eq)).antisymm (h'.le h (e.mono fun _ => ge_of_eq))

end Rep
end RankTwoForms.Planes.Acts
