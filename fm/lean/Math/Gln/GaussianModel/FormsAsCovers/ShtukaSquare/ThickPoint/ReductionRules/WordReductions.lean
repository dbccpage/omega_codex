import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.ValuesAtPoles

noncomputable section

namespace FormsAsCovers.Blur.Thick.Rules
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent MulOpposite
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open Grand.Variety (Consts emb)
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F J : Type} [OpField K] [OpField F] [Consts K F] {δ δ' : ℝ} {Z Z' P U N N' N'' C X : Set F} {D D' : Set K} {S S' R T : Set Site} {k k' l l' : ℕ}

variable (K F J) in
structure Pair where
  E : Type
  [field : VField E]
  V : View K F E
  θ : Far.Pos
  B : Option J → (lin E).Sub Unit

attribute [instance] Pair.field

variable (K F J) in
structure Alphabet where
  Λ : Option J → Set Site
  count (j) : (Λ j).Countable
  pairs : Set (Pair K F J)
  on : ∀ z ∈ pairs, ∀ j, Lies (Λ j) (z.B j)

variable (𝒜 : Alphabet K F J) {w w' : List (Option J × 𝔖)}

def Pair.word (z : Pair K F J) (w : List (Option J × 𝔖)) : (lin z.E).Sub Unit := w.foldr (fun l => (perm l.2 (z.B l.1) ⊔ ·)) ⊥

theorem Pair.word_append (z : Pair K F J) : z.word (w ++ w') = z.word w ⊔ z.word w' := by induction w <;> simp_all [word, sup_assoc]

theorem mul_emb {M : Submodule Kᵐᵒᵖ F} {x : F} (m : x ∈ M) (c : K) : x * emb K F c ∈ M := M.smul_mem (op c) m

theorem exists_fresh {x : F} (m : x ∈ span Kᵐᵒᵖ X) : ∃ S : Set Site, S.Countable ∧ ∀ p : F, Lies Sᶜ p → x * p ∈ span Kᵐᵒᵖ ((· * p) '' X) := by
  induction m using Submodule.span_induction with
  | mem x m => exact ⟨∅, by simp, fun _ _ => subset_span ⟨x, m, rfl⟩⟩
  | zero => exact ⟨∅, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨⟨S, c, a⟩, T, d, b⟩ := a, b
    exact ⟨_, c.union d, fun p l => add_mul x y p ▸ add_mem (a p (l.mono (by grind))) (b p (l.mono (by grind)))⟩
  | smul e x _ a =>
    obtain ⟨⟨S, c, a⟩, T, d, b⟩ := a, exists_lies (emb K F e.unop)
    exact ⟨_, c.union d, fun p l => by rw [Variety.smul_eq, (Apart.commute ⟨T, b, l.mono (by grind)⟩).right_comm]; exact mul_emb (a p (l.mono (by grind))) _⟩

namespace Alphabet

def sites (w : List (Option J × 𝔖)) : Set Site := ⋃ l ∈ w, l.2 '' 𝒜.Λ l.1

@[simp] theorem sites_nil : 𝒜.sites [] = ∅ := by simp [sites]
theorem sites_cons (l) : 𝒜.sites (l :: w) = l.2 '' 𝒜.Λ l.1 ∪ 𝒜.sites w := by simp only [sites, List.mem_cons, Set.iUnion_iUnion_eq_or_left]
theorem sites_append : 𝒜.sites (w ++ w') = 𝒜.sites w ∪ 𝒜.sites w' := by simp only [sites, List.mem_append, Set.iUnion_or, Set.iUnion_union_distrib]
theorem subset_sites {l} (m : l ∈ w) : l.2 '' 𝒜.Λ l.1 ⊆ 𝒜.sites w := Set.subset_iUnion₂_of_subset l m subset_rfl
theorem countable (w) : (𝒜.sites w).Countable := w.finite_toSet.countable.biUnion fun _ _ => (𝒜.count _).image _

theorem on_word {z} (m : z ∈ 𝒜.pairs) : ∀ w, Lies (𝒜.sites w) (z.word w)
  | [] => (On _).bot
  | l :: w => 𝒜.sites_cons l ▸ lies_sup ((𝒜.on z m l.1).image l.2) (on_word m w)

structure Cert (P : Set F) (w : List (Option J × 𝔖)) (δ : ℝ) (D : Set K) (Z : Set F) : Prop where
  apart : w.Pairwise fun l l' => Disjoint (l.2 '' 𝒜.Λ l.1) (l'.2 '' 𝒜.Λ l'.1)
  finite : D.Finite
  finite' : Z.Finite
  sits : Sits (𝒜.sites w) D
  subset : Z ⊆ span Kᵐᵒᵖ P
  dim : ∀ z ∈ 𝒜.pairs, z.V.Dim z.θ P (𝒜.sites w) (z.word w) (2 * δ) Z
  onto : ∀ z ∈ 𝒜.pairs, Onto z.θ (z.word w) δ (z.V.κ '' D)

def Has (P : Set F) (k k' : ℕ) (δ : ℝ) (N N' : Set F) (S R : Set Site) : Prop := ∃ w D Z, 𝒜.Cert P w δ D Z ∧ w.length ≤ k + k' ∧ w.countP (·.1.isNone) ≤ k' ∧
  Disjoint S (𝒜.sites w) ∧ Sits Rᶜ Z ∧ ∀ x ∈ N, ∀ p ∈ D, x * emb K F p ∈ span Kᵐᵒᵖ (Z ∪ N')

def Step (U : Set F) (k k' : ℕ) (δ : ℝ) (N N' : Set F) : Prop :=
  ∃ T : Set Site, T.Countable ∧ ∀ S R : Set Site, S.Countable → R.Countable → Disjoint R T → 𝒜.Has U k k' δ N N' S R

variable {𝒜}

theorem Cert.weaken (h : 𝒜.Cert P w δ D Z) (l : δ ≤ δ') : 𝒜.Cert P w δ' D Z :=
  { h with dim z m := (h.dim z m).weaken (by linarith), onto z m := (h.onto z m).mono l subset_span }

theorem Cert.of_dvd {y : F} (f : Z.Finite) (s : Z ⊆ span Kᵐᵒᵖ P) (h : ∀ z ∈ Z, y ∣ z) : 𝒜.Cert P [] (‖y‖ / 2) 1 Z :=
  ⟨.nil, Set.finite_one, f, .one, s, fun _ _ => (View.Dim.of_dvd f s h).weaken (by linarith),
    fun _ _ => Onto.one.mono (by positivity) (Set.one_subset.2 (subset_span ⟨1, rfl, map_one _⟩))⟩

theorem int_image (z : Pair K F J) : z.V.κ '' D ⊆ integers z.E := Set.image_subset_iff.2 fun _ _ => z.V.int _

namespace Step

theorem mono (a : k ≤ l) (b : k' ≤ l') (c : δ ≤ δ') : 𝒜.Step U k k' δ N N' → 𝒜.Step U l l' δ' N N' := .imp fun _ => .imp_right fun h S R s r d =>
  let ⟨w, D, Z, h, x, y, rest⟩ := h S R s r d; ⟨w, D, Z, h.weaken c, by omega, by omega, rest⟩

theorem union (X) : 𝒜.Step U k k' δ N N' → 𝒜.Step U k k' δ (N ∪ X) (N' ∪ X) := .imp fun _ => .imp_right fun h S R s r d =>
  let ⟨w, D, Z, h, a, b, c, d, e⟩ := h S R s r d
  ⟨w, D, Z, h, a, b, c, d, fun x m p k => m.elim (fun m => Submodule.span_mono (by grind) (e x m p k)) fun m => mul_emb (subset_span (by simp [m])) _⟩

theorem span (l : N' ⊆ span Kᵐᵒᵖ N'') : 𝒜.Step U k k' δ N N' → 𝒜.Step U k k' δ N N'' := .imp fun _ => .imp_right fun h S R s r d =>
  let ⟨w, D, Z, h, a, b, c, d, e⟩ := h S R s r d
  ⟨w, D, Z, h, a, b, c, d, fun x m p k => by have := e x m p k; rw [Submodule.span_union] at this ⊢; exact sup_le_sup_left (span_le.2 l) _ this⟩

end Step

theorem step_of_dvd {y : F} (f : N.Finite) (h : ∀ x ∈ N, ∃ z ∈ span Kᵐᵒᵖ U, y ∣ z ∧ x - z ∈ span Kᵐᵒᵖ N') : 𝒜.Step U 0 0 (‖y‖ / 2) N N' := by
  choose! z a b c using h
  obtain ⟨T, t, s⟩ := exists_sits (f.image z)
  refine ⟨T, t, fun S R _ _ d => ⟨_, _, _, .of_dvd (f.image z) (Set.image_subset_iff.2 a) (Set.forall_mem_image.2 b), le_rfl, le_rfl, by simp, s.mono d.subset_compl_left,
    fun x m p _ => mul_emb ?_ p⟩⟩
  rw [Submodule.span_union, ← add_sub_cancel (z x) x]; exact Submodule.add_mem_sup (subset_span ⟨x, m, rfl⟩) (c x m)

theorem Cert.widen (h : 𝒜.Cert U w δ D Z) (f : U.Finite) (s : Sits (𝒜.sites w ∪ 𝒜.sites w')ᶜ U) (d : Disjoint (𝒜.sites w) (𝒜.sites w')) (o : Sits (𝒜.sites w')ᶜ Z) {z}
    (m : z ∈ 𝒜.pairs) : z.V.Dim z.θ U (𝒜.sites w ∪ 𝒜.sites w') (z.word w ⊔ z.word w') (2 * δ) Z := by
  simpa only [mul_one] using (h.dim z m).mul (.one (P := 1) subset_span) f Set.finite_one h.finite' Set.finite_one (𝒜.countable w) (𝒜.countable w') (𝒜.on_word m w)
    (𝒜.on_word m w') d.subset_compl_right (by simp) (s.mono (by grind)) .one o .one

theorem Step.trans (u : U.Finite) (f : N.Finite) : 𝒜.Step U k k' δ N N' → 𝒜.Step U l l' δ' N' N'' → 𝒜.Step U (l + k) (l' + k') (δ' + δ) N N'' := by
  rintro ⟨T, t, h⟩ ⟨T', t', h'⟩
  obtain ⟨A, a, on⟩ := exists_sits u
  refine ⟨_, t.union t', fun S R s r d => ?_⟩
  obtain ⟨w, D, Z, h, len, num, off, sits, sub⟩ := h _ R (s.union (a.union t')) r (d.mono_right Set.subset_union_left)
  choose! X cx fresh using fun x m p k => exists_fresh (sub x m p k)
  obtain ⟨Y, cy, on'⟩ := exists_sits h.finite'
  obtain ⟨W, cw, le⟩ : ∃ W : Set Site, W.Countable ∧ ∀ x ∈ N, ∀ p ∈ D, X x p ⊆ W :=
    ⟨_, f.countable.biUnion fun x m => h.finite.countable.biUnion (cx x m), fun x m p k => Set.subset_iUnion₂_of_subset x m (Set.subset_biUnion_of_mem k)⟩
  obtain ⟨w', D', Z', h', len', num', off', sits', sub'⟩ := h' _ _ (s.union (a.union (cy.union (cw.union (𝒜.countable w))))) (r.union (𝒜.countable w))
    (by simp only [Set.disjoint_union_left, Set.disjoint_union_right] at d off ⊢; exact ⟨d.2, off.2.2.symm⟩)
  simp only [Set.disjoint_union_left] at off off'
  obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := off'
  have out := on.mono (off.2.1.union_right o₂).subset_compl_right
  refine ⟨w ++ w', D * D', Z ∪ Z', ⟨List.pairwise_append.2 ⟨h.apart, h'.apart, fun _ x _ y => o₅.mono (𝒜.subset_sites x) (𝒜.subset_sites y)⟩, h.finite.mul h'.finite,
    h.finite'.union h'.finite', 𝒜.sites_append ▸ (h.sits.mono Set.subset_union_left).mul (h'.sits.mono Set.subset_union_right), Set.union_subset h.subset h'.subset,
    fun z m => ?_, fun z m => ?_⟩, by rw [List.length_append]; omega, by rw [List.countP_append]; omega, 𝒜.sites_append ▸ off.1.union_right o₁,
    sits.union (sits'.mono (Set.compl_subset_compl.2 Set.subset_union_left)), fun x m => Set.forall_mem_image2.2 fun p k p' k' => ?_⟩
  · rw [sites_append, z.word_append, add_comm, mul_add]
    refine (h.widen u out o₅ (on'.mono o₃.subset_compl_right) m).union ?_
    rw [Set.union_comm, sup_comm]
    exact h'.widen u (Set.union_comm .. ▸ out) o₅.symm (sits'.mono (Set.compl_subset_compl.2 Set.subset_union_right)) m
  · simpa only [z.word_append, one_mul, Set.union_empty, Set.image_mul] using (h.onto z m).step (h'.onto z m) .none (h.finite.image _) (h'.finite.image _) Set.finite_empty
      (int_image z) (int_image z) (by simp) (𝒜.countable w') ((𝒜.on_word m w).mono o₅.subset_compl_right) (𝒜.on_word m w') ((h.sits.mono o₅.subset_compl_right).image _)
      (h'.sits.image _) .empty
  rw [map_mul, ← mul_assoc]
  refine span_le.2 (Set.image_subset_iff.2 fun y n => ?_) (fresh x m p k _ ((OpHom.lies_iff _).2 ((h'.sits p' k').mono (o₄.mono_left (le x m p k)).subset_compl_left)))
  exact n.elim (fun n => mul_emb (subset_span (by simp [n])) _) fun n => Submodule.span_mono (Set.union_subset_union_left _ Set.subset_union_right) (sub' y n p' k')

theorem step_mul (u : U.Finite) (f : P.Finite) (c : C.Finite) (t : T.Countable) (p : Sits T P) (o : Sits Tᶜ C) (n : N ⊆ P) (n' : N' ⊆ P) {d : F} (le : {d} * P * C ⊆ span Kᵐᵒᵖ U)
    (h : ∀ S R : Set Site, S.Countable → R.Countable → Disjoint R T → 𝒜.Has P k k' δ N N' S R) : 𝒜.Step U k k' δ ({d} * N * C) ({d} * N' * C) := by
  obtain ⟨A, a, on⟩ := exists_sits (u.union (Set.finite_singleton d))
  obtain ⟨Y, sub, y, on'⟩ := (o.val c).exists_countable
  replace on' : Sits Y C := fun x m => on'.apply ⟨x, m⟩
  have ld : Sits A {d} := fun x m => on x (.inr m)
  refine ⟨_, t.union (a.union y), fun S R s r dis => ?_⟩
  simp only [Set.disjoint_union_right] at dis
  obtain ⟨w, D, Z, h, len, num, off, sits, mem⟩ := h _ _ (s.union (t.union (a.union y))) (r.union y) (dis.1.union_left (Set.subset_compl_iff_disjoint_right.1 sub))
  simp only [Set.disjoint_union_left] at off
  obtain ⟨o₁, o₂, o₃, o₄⟩ := off
  have z₁ := sits.mono (Set.compl_subset_compl.2 Set.subset_union_right)
  have p₁ := p.mono (Set.subset_compl_comm.1 sub)
  rw [mul_assoc] at le
  refine ⟨w, D, {d} * (Z * C), ⟨h.apart, h.finite, (Set.finite_singleton _).mul (h.finite'.mul c), h.sits, ?_, fun z m => ?_, h.onto⟩, len, num, o₁,
    (ld.mono dis.2.1.subset_compl_left).mul ((sits.mono (Set.compl_subset_compl.2 Set.subset_union_left)).mul (on'.mono dis.2.2.subset_compl_left)), ?_⟩
  · rintro _ ⟨d, rfl, _, ⟨z, m, x, k, rfl⟩, rfl⟩
    exact mul_span (View.mul_mem_span f (h.subset m) (subset_span k) p₁ (z₁ z m) (by simpa using on' x k)) fun y m => le (Set.mul_mem_mul rfl m)
  · have := (h.dim z m).mul (.one (Λ := ∅) (B := ⊥) subset_span) f c h.finite' c (𝒜.countable w) Set.countable_empty (𝒜.on_word m w) (On _).bot o₄.subset_compl_left (by simp)
      (fun x m => (p₁ x m).inter ((p x m).mono o₂.subset_compl_right)) (by simpa) z₁ (by simpa)
    rw [Set.union_empty, sup_bot_eq, mul_one] at this
    exact (this.left d).mono le u ((ld.mono o₃.subset_compl_right).mul ((p.mono o₂.subset_compl_right).mul (on'.mono o₄.subset_compl_right)))
      fun x m => (on x (.inl m)).mono o₃.subset_compl_right
  rintro _ ⟨_, ⟨d, rfl, x, m, rfl⟩, y, k, rfl⟩ q l
  have comm {x : F} (l : Lies Yᶜ x) : y * x = x * y := Apart.commute ⟨Y, on' y k, l⟩
  dsimp only
  rw [mul_assoc d, ← comm (p₁ x (n m)), ← mul_assoc d, mul_assoc (d * y)]
  refine mul_span (mem x m q l) fun z m => subset_span ?_
  rw [mul_assoc d, comm (m.elim (z₁ z) fun m => p₁ z (n' m)), mul_assoc]
  exact m.imp (fun m => Set.mul_mem_mul rfl (Set.mul_mem_mul m k)) fun m => Set.mul_mem_mul rfl (Set.mul_mem_mul m k)

end Alphabet
end FormsAsCovers.Blur.Thick.Rules
