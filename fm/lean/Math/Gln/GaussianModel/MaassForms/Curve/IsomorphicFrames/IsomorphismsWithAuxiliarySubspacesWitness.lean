import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace Maass.Copying

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω Ω' : Lin} {ι κ μ I J : Type} [Finite ι] [Finite κ] [Finite μ]

@[simp] theorem pow_unit (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext x; exact mem_pow.trans ⟨fun h => h (), fun h _ => h⟩

section

variable {Θ : Ω.Sub (ι ⊕ κ)} {M : Ω.Sub ι} {M' : Ω.Sub κ} {Z : Ω.Sub Unit}

theorem iso_iff : GraphIso Θ ⊥ M ⊥ M' ↔ (∀ x, x ∈ M ↔ ∃ y, Θ.Rel x y) ∧ (∀ y, y ∈ M' ↔ ∃ x, Θ.Rel x y) ∧ ∀ x y, Θ.Rel x y → (x = 0 ↔ y = 0) := by
  refine ⟨fun h => ⟨fun _ => h.mem_source, fun _ => h.mem_target, fun x y r => ?_⟩, fun ⟨a, b, c⟩ => ?_⟩
  · exact ⟨fun e => mem_bot.1 (h.mem_slack.2 (e ▸ r)), fun e => mem_bot.1 (h.mem_kernel.2 (e ▸ r))⟩
  · have := Rel.zero (R := Θ)
    constructor <;> ext x <;> simp only [mem_map_fst, mem_map_snd, mem_comap_inl, mem_comap_inr, a, b, Lin.Sub.mem_bot] <;> grind

variable (h : GraphIso Θ ⊥ M ⊥ M')
include h

theorem iso_comp {Ψ : Ω.Sub (κ ⊕ μ)} {M''} (h' : GraphIso Ψ ⊥ M' ⊥ M'') : GraphIso (Ψ.relComp Θ) ⊥ M ⊥ M'' := by
  constructor <;> simp only [← relPreimage_top, ← relPreimage_bot, ← relImage_top, ← relImage_bot, relImage_relComp, relPreimage_relComp]
  · simpa [relPreimage_top, h'.source] using h.symm.relImage_source
  · simp only [relPreimage_bot, h.kernel, h'.kernel]
  · rw [relImage_top, h.target, h'.relImage_source]
  · rw [h.relImage_kernel, h'.relImage_kernel]

theorem iso_restrict (Y : Ω.Sub ι) : GraphIso (Θ ⊓ Y.comap .fst) ⊥ (M ⊓ Y) ⊥ (Θ.relImage (M ⊓ Y)) := by
  simp only [iso_iff, rel_inf, rel_comap_fst, mem_relImage, Lin.Sub.mem_inf] at *; grind

variable [Tensor Ω]

theorem iso_mem_pow (i : Indep Θ Z) {x y} (r : Θ.Rel x y) (m : x ∈ Z.pow ι) : y ∈ Z.pow κ := by
  obtain ⟨z, a, b⟩ := mem_map_fst.1 ((map_inf_pow i .fst).ge ⟨mem_map_fst.2 ⟨y, r⟩, m⟩)
  obtain rfl : y = z := sub_eq_zero.1 (mem_bot.1 (h.mem_slack.2 (by simpa using r.sub a)))
  exact mem_pow.2 fun k => mem_pow.1 b (.inr k)

theorem iso_inf_pow (i : Indep Θ Z) (Y) : Θ.relImage (Y ⊓ Z.pow ι) = Θ.relImage Y ⊓ Z.pow κ := by
  have a := @iso_mem_pow _ _ _ _ _ _ _ _ _ h _ i
  have b := @iso_mem_pow _ _ _ _ _ _ _ _ Z h.symm _ ((Apart Z).relSymm i)
  ext y; simp only [mem_relImage, Lin.Sub.mem_inf, rel_relSymm] at *; grind

end

variable [Tensor Ω] [Tensor Ω'] {F : SubField Ω} {N N' N'' Q Q' Q'' Z : Ω.Sub Unit} {X X' X'' : I → Ω.Sub Unit} {Θ Ψ : Ω.Sub (Unit ⊕ Unit)}
  {δ δ' : ℝ} {S A : Set Site}

theorem iso_inf (h : GraphIso Θ ⊥ N ⊥ N') (i : Indep Θ Z) (Y) : Θ.relImage (Y ⊓ Z) = Θ.relImage Y ⊓ Z := by simpa using iso_inf_pow h i Y

theorem dist_inf (i : Indep N Q) (i' : Indep N' Q) : dist (N ⊓ Q) (N' ⊓ Q) = dist N N' * rk Q := by simpa using dist_inf_pow i i'

theorem rk_pos {Y : Ω.Sub ι} : 0 < rk Y ↔ Y ≠ ⊥ := by simp [(rk_nonneg Y).lt_iff_ne']

theorem inf_ne_bot (i : Indep N Q) (n : N ≠ ⊥) (q : Q ≠ ⊥) : N ⊓ Q ≠ ⊥ := by rw [← rk_pos] at *; rw [i.rk_inf]; positivity

theorem exists_into {B : Set Site} (c : S.Countable) (b : B.Countable) (a : A.Infinite) (d : Disjoint S A) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ ∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι}, On B Y → On (S ∪ A) (perm g Y) ∧ (On Sᶜ Y → On A (perm g Y)) := by
  have u : (B \ S).Countable := b.mono Set.sdiff_subset
  obtain ⟨w, inj⟩ := Set.countable_iff_exists_injOn.1 u
  obtain ⟨g, e⟩ := Site.exists_extend u ((Subtype.val_injective.comp a.natEmbedding.injective).comp_injOn inj)
  have l : g '' (B \ S) ⊆ A := Set.forall_mem_image.2 fun s m => by simp [e s m]
  obtain ⟨k, f, q⟩ := Site.exists_glue₂ c u 1 g Set.disjoint_sdiff_right (by simpa using d.mono_right l)
  rw [← Set.image_congr q] at l
  exact ⟨k, f, fun o => ⟨On.mono (On.copy (T := B \ S) (On.mono o (by simp)) f) (Set.union_subset_union_right _ l),
    fun o' => On.mono (On.image (On.inter o o') k) l⟩⟩

theorem exists_infinite (c : S.Countable) : ∃ A : Set Site, A.Countable ∧ A.Infinite ∧ Disjoint S A := by
  obtain ⟨u, i, n⟩ := Site.exists_new ℕ c
  exact ⟨.range u, Set.countable_range u, Set.infinite_range_of_injective i, Set.disjoint_right.2 (Set.forall_mem_range.2 n)⟩

structure Witness (F : SubField Ω) (δ : ℝ) (N : Ω.Sub Unit) (X : I → Ω.Sub Unit) (N' : Ω.Sub Unit) (X' : I → Ω.Sub Unit) (Q Q' : Ω.Sub Unit)
    (Θ : Ω.Sub (Unit ⊕ Unit)) : Prop where
  mem : F Q ∧ F Q' ∧ F Θ
  ne : Q ≠ ⊥ ∧ Q' ≠ ⊥
  iso : GraphIso Θ ⊥ (N ⊓ Q) ⊥ (N' ⊓ Q')
  near (i) : dist (Θ.relImage (X i ⊓ Q)) (X' i ⊓ Q') ≤ δ * rk (N ⊓ Q)

namespace Witness

variable (h : Witness F δ N X N' X' Q Q' Θ)
include h

theorem rk_eq : rk (N' ⊓ Q') = rk (N ⊓ Q) := by simpa using h.iso.rk_sub.symm

theorem symm (l : ∀ i, X i ≤ N) : Witness F δ N' X' N X Q' Q Θ.relSymm :=
  ⟨⟨h.mem.2.1, h.mem.1, F.toClass.relSymm h.mem.2.2⟩, h.ne.symm, h.iso.symm, fun i => by
    have := dist_relPreimage Θ Θ (Θ.relImage (X i ⊓ Q)) (X' i ⊓ Q')
    rw [h.iso.relPreimage_relImage, inf_eq_left.2 (inf_le_inf_right Q (l i)), sup_bot_eq, dist_self, zero_add, dist_comm] at this
    rw [relImage_relSymm, h.rk_eq]; exact this.trans (h.near i)⟩

theorem comp (h' : Witness F δ' N' X' N'' X'' Q' Q'' Ψ) : Witness F (δ + δ') N X N'' X'' Q Q'' (Ψ.relComp Θ) :=
  ⟨⟨h.mem.1, h'.mem.2.1, F.toClass.relComp h'.mem.2.2 h.mem.2.2⟩, ⟨h.ne.1, h'.ne.2⟩, iso_comp h.iso h'.iso, fun i => by
    grw [relImage_relComp, dist_triangle _ (Ψ.relImage (X' i ⊓ Q')), h'.near, dist_relImage, h.near, h.rk_eq]
    simp [add_mul]⟩

theorem times (z : F Z) (n : Z ≠ ⊥) (t : Indep Θ Z) (q : Indep Q Z) (q' : Indep Q' Z) (x : ∀ i, Indep (X i) Z) (x' : ∀ i, Indep (X' i) Z) :
    Witness F δ N X N' X' (Q ⊓ Z) (Q' ⊓ Z) (Θ ⊓ Z.comap .fst) := by
  refine ⟨⟨F.inf h.mem.1 z, F.inf h.mem.2.1 z, F.inf h.mem.2.2 (F.comap z)⟩, ⟨inf_ne_bot q h.ne.1 n, inf_ne_bot q' h.ne.2 n⟩, ?_, fun i => ?_⟩
  · have := iso_restrict h.iso Z
    rwa [iso_inf h.iso t, h.iso.relImage_source, inf_assoc, inf_assoc] at this
  have e : (Θ ⊓ Z.comap .fst).relImage (X i ⊓ (Q ⊓ Z)) = Θ.relImage (X i ⊓ Q ⊓ Z) := by
    ext y; simp only [rel_inf, rel_comap_fst, mem_relImage, Lin.Sub.mem_inf]; grind
  have j : Indep (N ⊓ Q) Z := h.iso.source ▸ (Apart Z).map t
  rw [e, iso_inf h.iso t, ← inf_assoc, dist_inf ((Apart Z).relImage t ((x i).inf_left q)) ((x' i).inf_left q'), ← inf_assoc, j.rk_inf, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.near i) (rk_nonneg _)

theorem map (j : Emb Ω Ω') {F' : SubField Ω'} (m : ∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι}, F Y → F' (j Y)) :
    Witness F' δ (j N) (fun i => j (X i)) (j N') (fun i => j (X' i)) (j Q) (j Q') (j Θ) :=
  ⟨⟨m h.mem.1, m h.mem.2.1, m h.mem.2.2⟩, by simpa only [← rk_pos, j.rk_eq] using h.ne, by simpa using h.iso.hom j.toHom,
    fun i => by simpa only [← j.map_inf, ← j.map_relImage, j.dist_eq, j.rk_eq] using h.near i⟩

theorem perm {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) (o : On S N ∧ ∀ i, On S (X i)) (o' : On S N' ∧ ∀ i, On S (X' i)) :
    Witness F δ N X N' X' (perm g Q) (perm g Q') (perm g Θ) := by
  simpa only [On.fixed o.1 f, On.fixed o'.1 f, On.fixed (o.2 _) f, On.fixed (o'.2 _) f] using h.map (Sited.perm g) (F.perm_mem g)

theorem into (c : S.Countable) (o : On S N ∧ ∀ i, On S (X i)) (o' : On S N' ∧ ∀ i, On S (X' i)) (q : On Sᶜ Q) (q' : On Sᶜ Q') (a : A.Infinite)
    (d : Disjoint S A) : ∃ Q Q' Θ, On A Q ∧ On A Q' ∧ On (S ∪ A) Θ ∧ Witness F δ N X N' X' Q Q' Θ := by
  obtain ⟨B, b, x, y, z⟩ := Site.exists_large ((eventually_on Q).and ((eventually_on Q').and (eventually_on Θ)))
  obtain ⟨g, f, m⟩ := exists_into (Ω := Ω) c b a d
  exact ⟨_, _, _, (m x).2 q, (m y).2 q', (m z).1, h.perm f o o'⟩

end Witness

inductive LatPoly {L : Type} [Lattice L] : ((J → L) → L) → Prop
  | var (a : J) : LatPoly fun x => x a
  | sup {f g} : LatPoly f → LatPoly g → LatPoly fun x => f x ⊔ g x
  | inf {f g} : LatPoly f → LatPoly g → LatPoly fun x => f x ⊓ g x

namespace LatPoly

variable {f : (J → Ω.Sub Unit) → Ω.Sub Unit} (p : LatPoly f)
include p

omit [Tensor Ω] in
theorem finsetInf (s : Finset I) {g : I → (J → Ω.Sub Unit) → Ω.Sub Unit} (h : ∀ i, LatPoly (g i)) : LatPoly fun x => f x ⊓ s.inf (g · x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using p
  | cons a s _ ih => simpa only [Finset.inf_cons, inf_left_comm] using (h a).inf ih

omit [Tensor Ω] in
theorem mem (C : Class Ω) {x : J → Ω.Sub Unit} (h : ∀ a, C (x a)) : C (f x) := by
  induction p with
  | var a => exact h a
  | sup _ _ a b => exact C.sup a b
  | inf _ _ a b => exact C.inf a b

omit [Tensor Ω] in
theorem le {x : J → Ω.Sub Unit} (h : ∀ a, x a ≤ N) : f x ≤ N := by
  induction p with
  | var a => exact h a
  | sup _ _ a b => exact sup_le a b
  | inf _ _ a _ => exact inf_le_left.trans a

theorem lipschitz : ∃ (s : Finset J) (k : ℝ), ∀ x y e, (∀ a ∈ s, dist (x a) (y a) ≤ e) → dist (f x) (f y) ≤ k * e := by
  classical
  induction p with
  | var a => exact ⟨{a}, 1, by simp⟩
  | sup _ _ a b | inf _ _ a b =>
    obtain ⟨s, k, a⟩ := a; obtain ⟨t, l, b⟩ := b
    refine ⟨s ∪ t, k + l, fun x y e h => ?_⟩
    rw [Finset.forall_mem_union] at h
    grw [add_mul, ← a x y e h.1, ← b x y e h.2]
    simp only [dist_sup_sup, dist_inf_inf]

theorem relImage (h : GraphIso Θ ⊥ (N ⊓ Q) ⊥ N') {x : J → Ω.Sub Unit} (l : ∀ a, x a ≤ N) (i : ∀ a, Indep (x a) Q) :
    f (fun a => Θ.relImage (x a ⊓ Q)) = Θ.relImage (f x ⊓ Q) := by
  induction p with
  | var a => rfl
  | sup p q a b => simp only [a, b, Indep.sup_inf (p.mem (Apart Q) i) (q.mem (Apart Q) i), h.relImage_sup (inf_le_inf_right Q (p.le l))]
  | inf _ _ a b => simp only [a, b]; rw [← h.relImage_inf bot_le, ← inf_inf_distrib_right]

theorem times {x : J → Ω.Sub Unit} (i : ∀ a, Indep (x a) Q) : f (fun a => x a ⊓ Q) = f x ⊓ Q := by
  induction p with
  | var a => rfl
  | sup p q a b => simp only [a, b, Indep.sup_inf (p.mem (Apart Q) i) (q.mem (Apart Q) i)]
  | inf _ _ a b => simp only [a, b, ← inf_inf_distrib_right]

theorem abs_rk_sub : ∃ (s : Finset J) (k : ℝ), ∀ {N N' Q Q' : Ω.Sub Unit} {Θ e} (x y Z : J → Ω.Sub Unit), GraphIso Θ ⊥ (N ⊓ Q) ⊥ N' → (∀ a, x a ≤ N) →
    (∀ a, Indep (x a ⊓ Z a) Q) → (∀ a, Indep (y a ⊓ Z a) Q') → (∀ a, Indep Θ (Z a)) → (∀ a ∈ s, dist (Θ.relImage (x a ⊓ Q)) (y a ⊓ Q') ≤ e) →
      |rk (f fun a => x a ⊓ Z a) * rk Q - rk (f fun a => y a ⊓ Z a) * rk Q'| ≤ k * e := by
  obtain ⟨s, k, n⟩ := p.lipschitz
  refine ⟨s, k, fun {N N' Q Q' Θ e} x y Z h l i i' z d => ?_⟩
  have l (a) : x a ⊓ Z a ≤ N := inf_le_left.trans (l a)
  have := (abs_rk_sub_le ..).trans <| n (fun a => Θ.relImage (x a ⊓ Z a ⊓ Q)) (fun a => y a ⊓ Z a ⊓ Q') e fun a m => by
    grw [inf_right_comm, iso_inf h (z a), inf_right_comm (y a), dist_inf_inf, d a m]; simp
  rw [p.relImage h l i, p.times i', h.rk_relImage, inf_eq_left.2 (inf_le_inf_right Q (p.le l))] at this
  simpa [Indep.rk_inf (p.mem (Apart Q) i), Indep.rk_inf (p.mem (Apart Q') i')] using this

end LatPoly

end Maass.Copying
