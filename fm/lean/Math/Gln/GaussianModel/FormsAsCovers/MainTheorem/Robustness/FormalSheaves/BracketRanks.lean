import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.FormalLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.SiteConjugation

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R Λ Ω Ω' ι : Type} [Sections R] [Ring Λ] [Fintype Ω] [Fintype Ω'] [Fintype ι] [DecidableEq ι] {k : ℕ} {e w : ℚ}

abbrev Row.single (i : ι) (x : Row R k Unit) : Row R k ι := ⟨x.src, x.deg, Pi.single i (x.q ())⟩

abbrev Formal.pi (e : ℚ) (A C : ι → Set (Row R k Unit)) : Formal R k := ⟨e, ⋃ i, Row.single i '' A i, ⋃ i, Row.single i '' C i⟩

omit [Fintype ι] in
theorem Rows.single {A : Set (Row R k Unit)} (h : Rows A) (i : ι) : Rows (Row.single i '' A) := h.image (fun _ => id) fun x h j l => by
  obtain rfl | ne := eq_or_ne j i
  exacts [by simpa using h () l, by simp [ne]]

theorem Formal.Fits.change {A A' C C' : Set (Row R k Ω)} (h : (Formal.mk e A C).Fits (sections R) w) (sub : A' ⊆ A) (c : Rows C') : (Formal.mk e A' C').Fits (sections R) w :=
  fits_iff.2 ⟨h.gen.mono sub, c, fun _ m => h.low (sub m)⟩

theorem Row.one_mul [DecidableEq Ω] : (fun x : Row R k Ω => x.mul (e - e) fun i j : Ω => if i = j then 1 else 0) = id := by funext x; simp [Row.mul]

open Classical in
abbrev Formal.Arrow.id {A A' C C' : Set (Row R k Ω)} (a : A ⊆ A') (c : C ⊆ C') : (Formal.mk e A C).Arrow ⟨e, A', C'⟩ (sections R) :=
  ⟨fun i j : Ω => if i = j then 1 else 0, le_rfl, fun _ _ => by split_ifs; exacts [Graded.one_mem' .., zero_mem _], by simpa [Row.mul], by simpa [Row.mul]⟩

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} (M : Presentation X.Lim Λ k) (G : Gauge Λ) (𝓓 : Finset ℚ)

abbrev rank (σ : Formal X.Lim k → ℝ) (P : Formal X.Lim k) : ℝ := P.mass M G 𝓓 + σ P

variable {M G 𝓓} {σ : Bool → Formal X.Lim k → ℝ} {P P' : Formal X.Lim k} {A B C A' C' : Set (Row X.Lim k Ω)} (h : IsBracket M G 𝓓 w σ) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)

include fin in
theorem Within.mass (h : Within M A B) (a : Rows A) (b : Rows B) : (Formal.mk e A B).mass M G 𝓓 = 0 := Finset.sum_eq_zero fun _ _ => h.len fin a b

namespace IsBracket

include h

omit [NeZero d] in
theorem rank_arrow (f : P.Arrow P' (sections _)) (p : P.Fits (sections _) w) (p' : P'.Fits (sections _) w) (i) :
    rank M G 𝓓 (σ i) P' ≤ rank M G 𝓓 (σ i) P + 2 * f.coker.mass M G 𝓓 := by unfold rank; linarith [h.near f p p' i]

include fin

theorem rank_ext (p : (Formal.mk e (A ∪ B) C).Fits (sections _) w) (i) : rank M G 𝓓 (σ i) ⟨e, A ∪ B, C⟩ ≤ rank M G 𝓓 (σ i) ⟨e, A, B ∪ C⟩ + rank M G 𝓓 (σ i) ⟨e, B, C⟩ := by
  simp only [rank, Formal.mass, len_union fin (rows_union.1 p.gen).1 (rows_union.1 p.gen).2 p.rel, Finset.sum_add_distrib]; linarith [h.ext p i]

theorem rank_onto (f : P.Arrow P' (sections _)) (p : P.Fits (sections _) w) (p' : P'.Fits (sections _) w) (onto : P'.gen ⊆ (·.mul (P.e - P'.e) f.u) '' P.gen) (i) :
    rank M G 𝓓 (σ i) P' ≤ rank M G 𝓓 (σ i) P := by
  have : f.coker.mass M G 𝓓 = 0 := (within_of_subset (onto.trans subset_union_right)).mass fin p'.gen (rows_union.2 ⟨p'.rel, p'.gen.mono f.gen⟩)
  linarith [h.rank_arrow f p p' i]

theorem rank_near (p : (Formal.mk e A C).Fits (sections _) w) (p' : (Formal.mk e A' C').Fits (sections _) w) (inside : Within M A (A' ∪ C')) (i) :
    rank M G 𝓓 (σ i) ⟨e, A', C'⟩ ≤ rank M G 𝓓 (σ i) ⟨e, A, C⟩ + 2 * (Formal.mk e A' (A ∪ C')).mass M G 𝓓 + 2 * (Formal.mk e C C').mass M G 𝓓 := by
  have a : Rows A := p.gen; have c : Rows C := p.rel; have a' : Rows A' := p'.gen; have c' : Rows C' := p'.rel
  have q : (Formal.mk e (A' ∪ A) (C ∪ C')).Fits (sections _) w := Formal.fits_iff.2 ⟨by simp [a, a'], by simp [c, c'], fun _ m => m.elim p'.low p.low⟩
  have one := h.rank_arrow (.id subset_union_right subset_union_left) p q i
  have two := h.quot (.id subset_union_left subset_union_right) p' q
  simp only [Formal.Arrow.coker, Row.one_mul, image_id] at one two
  replace two := two (fun t => ((within_of_subset subset_union_right).union (inside.mono (by grind))).len fin q.gen (by simp [a', c, c'])) i
  have x : (Formal.mk e (A' ∪ A) (C ∪ C' ∪ A)).mass M G 𝓓 ≤ (Formal.mk e A' (A ∪ C')).mass M G 𝓓 := Finset.sum_le_sum fun t _ => by
    rw [len_union fin a' a (by simp [a, c, c']), (within_of_subset subset_union_right).len fin a (by simp [a, c, c']), add_zero]
    exact len_mono fin a' (by simp [a, c, c']) a' (by simp [a, c']) (within_of_subset le_rfl) (within_of_subset (by grind))
  have y : (Formal.mk e A' C').mass M G 𝓓 ≤ (Formal.mk e (A' ∪ A) (C ∪ C')).mass M G 𝓓 + (Formal.mk e C C').mass M G 𝓓 :=
    (Finset.sum_le_sum fun t _ => (len_triangle fin a' c c').trans (add_le_add (len_mono fin a' q.rel q.gen q.rel (within_of_subset subset_union_left)
      (within_of_subset le_rfl)) le_rfl)).trans Finset.sum_add_distrib.le
  unfold rank at *; linarith

theorem rank_le_of_within (p : (Formal.mk e A C).Fits (sections _) w) (p' : (Formal.mk e A' C').Fits (sections _) w) (a : Within M A (A' ∪ C')) (a' : Within M A' (A ∪ C'))
    (c : Within M C C') (i) : rank M G 𝓓 (σ i) ⟨e, A', C'⟩ ≤ rank M G 𝓓 (σ i) ⟨e, A, C⟩ := by
  have := h.rank_near fin p p' a i
  rwa [a'.mass fin p'.gen (rows_union.2 ⟨p.gen, p'.rel⟩), c.mass fin p.rel p'.rel, mul_zero, add_zero, add_zero] at this

theorem rank_empty (i) : rank M G 𝓓 (σ i) (.mk (Ω := Ω) e ∅ ∅) = 0 := by
  have p : (Formal.mk (R := X.Lim) (k := k) (Ω := Ω) e ∅ ∅).Fits (sections _) w := by simp [Formal.fits_iff]
  have a := h.rank_onto fin (P := .mk (Ω := Ω) e ∅ ∅) (P' := .prod (.mk (Ω := Ω) e ∅ ∅) (.mk (Ω := Ω) e ∅ ∅)) ⟨0, le_rfl, fun _ _ => zero_mem _, by simp, by simp⟩ p (p.prod p rfl) (by simp) i
  have b := h.rank_onto fin (P' := .mk (Ω := Ω) e ∅ ∅) (P := .prod (.mk (Ω := Ω) e ∅ ∅) (.mk (Ω := Ω) e ∅ ∅)) ⟨0, le_rfl, fun _ _ => zero_mem _, by simp, by simp⟩ (p.prod p rfl) p (by simp) i
  simp only [rank, Formal.mass, len_prod fin p p rfl, h.prod p p rfl, Finset.sum_add_distrib] at a b ⊢; linarith

theorem rank_le (p : P.Fits (sections _) w) (i) : rank M G 𝓓 (σ i) P ≤ 2 * P.mass M G 𝓓 := by
  simpa only [h.rank_empty fin, zero_add, Formal.Arrow.coker, image_empty, union_empty] using
    h.rank_arrow (.id (empty_subset _) (empty_subset _)) (p.change (empty_subset _) rows_empty) p i

theorem rank_nonneg (p : P.Fits (sections _) w) (i) : 0 ≤ rank M G 𝓓 (σ i) P := by
  have q := p.change le_rfl (rows_union.2 ⟨p.gen, p.rel⟩)
  have a := h.rank_ext fin (A := P.gen) (B := P.gen) (p.change (union_self _).le p.rel) i
  have b := h.rank_le_of_within fin p q (within_of_subset subset_union_left) (within_of_subset subset_union_left) (within_of_subset subset_union_right) i
  rw [union_self] at a; linarith

theorem rank_rows (u : Ω' → Ω → Prop) [∀ i j, Decidable (u i j)] {A' C'} (p : (Formal.mk e A C).Fits (sections _) w) (p' : (Formal.mk e A' C').Fits (sections _) w)
    (a : (·.mul (e - e) fun i j => if u i j then 1 else 0) '' A = A') (c : (·.mul (e - e) fun i j => if u i j then 1 else 0) '' C = C') (i) :
    rank M G 𝓓 (σ i) ⟨e, A', C'⟩ ≤ rank M G 𝓓 (σ i) ⟨e, A, C⟩ :=
  h.rank_onto fin (P := ⟨e, A, C⟩) (P' := ⟨e, A', C'⟩) ⟨fun (i : Ω') (j : Ω) => if u i j then 1 else 0, le_rfl, fun _ _ => by split_ifs; exacts [Graded.one_mem' .., zero_mem _], a.le, c.le⟩ p p' a.ge i

theorem rank_pi {A C : ι → _} (p : ∀ j, (Formal.mk e (A j) (C j)).Fits (sections _) w) (i) :
    rank M G 𝓓 (σ i) (.pi e A C) = ∑ j, rank M G 𝓓 (σ i) ⟨e, A j, C j⟩ := by
  let U (A : ι → Set (Row X.Lim k Unit)) (s : Finset ι) := ⋃ j ∈ s, Row.single j '' A j
  have q (s) : (Formal.mk e (U A s) (U C s)).Fits (sections _) w := Formal.fits_iff.2 ⟨rows_iUnion fun j => rows_iUnion fun _ => (p j).gen.single j,
    rows_iUnion fun j => rows_iUnion fun _ => (p j).rel.single j, fun x m => by obtain ⟨j, -, x, l, rfl⟩ := mem_iUnion₂.1 m; exact (p j).low l⟩
  suffices ∀ s, rank M G 𝓓 (σ i) ⟨e, U A s, U C s⟩ = ∑ j ∈ s, rank M G 𝓓 (σ i) ⟨e, A j, C j⟩ by simpa only [U, Finset.mem_univ, iUnion_true] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simpa only [U, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty] using h.rank_empty fin i
  | insert j s new ih =>
  rw [Finset.sum_insert new, ← ih]
  have r := (p j).prod (q s) rfl
  have one (A : ι → _) : (·.mul (e - e) fun (i : ι) (l : Unit ⊕ ι) => if l = .inr i ∨ l = .inl () ∧ i = j then 1 else 0) '' (Row.inl '' A j ∪ Row.inr '' U A s) = U A (insert j s) := by
    rw [image_union, image_image, image_image]
    refine .trans (congrArg₂ _ (image_congr fun x _ => ?_) ((image_congr fun x _ => ?_).trans (image_id _))) (Finset.set_biUnion_insert j s fun j => Row.single j '' A j).symm <;>
      simp [Row.mul, funext_iff, Pi.single_apply, ite_apply]
  have two (A : ι → _) : (·.mul (e - e) fun (l : Unit ⊕ ι) (i : ι) => if l = if i = j then .inl () else .inr i then 1 else 0) '' U A (insert j s) =
      Row.inl '' A j ∪ Row.inr '' U A s := by
    simp only [U]; rw [Finset.set_biUnion_insert, image_union, image_image, image_iUnion₂, image_iUnion₂]; simp only [image_image]
    refine congrArg₂ _ (image_congr fun x _ => ?_) (iUnion₂_congr fun i m => image_congr fun x _ => ?_)
    · simp [Row.mul, funext_iff, Pi.single_apply, ite_apply]
    · simp [Row.mul, funext_iff, Pi.single_apply, ite_apply, ne_of_mem_of_not_mem m new]
  refine ((h.rank_rows fin _ r (q _) (one A) (one C) i).antisymm (h.rank_rows fin _ (q _) r (two A) (two C) i)).trans ?_
  change Formal.mass M G 𝓓 ((Formal.mk e (A j) (C j)).prod ⟨e, U A s, U C s⟩) + σ i ((Formal.mk e (A j) (C j)).prod ⟨e, U A s, U C s⟩) = _
  simp only [rank, Formal.mass, len_prod fin (p j) (q s) rfl, h.prod (p j) (q s) rfl, Finset.sum_add_distrib]; ring

end IsBracket

omit [Fintype Ω] in
theorem Rows.along {A : Set (Row R k Ω)} {φ : R → R} (h : Rows A) (mem : ∀ {a s}, s ∈ (sections R).sec a → φ s ∈ (sections R).sec a) : Rows ((·.along φ) '' A) :=
  h.image (fun _ => id) fun _ h ω i => mem (h ω i)

theorem Formal.Fits.along {P : Formal R k} {φ : R → R} (h : P.Fits (sections R) w) (mem : ∀ {a s}, s ∈ (sections R).sec a → φ s ∈ (sections R).sec a) :
    (P.along φ).Fits (sections R) w := fits_iff.2 ⟨h.gen.along mem, h.rel.along mem, forall_mem_image.2 fun x m => h.low (x := x) m⟩

theorem full_sections : HasConsts (sections R) := fun _ m => by simpa [sections] using Sections.const_mem m

include fin

theorem move_le {J J' : Site ↪ Site} (j : ∀ s, J (even s) = even s) (j' : ∀ s, J' (even s) = even s) (p : P.Fits (sections _) w) :
    (∀ t, (P.along (moveHom J')).len M G t ≤ (P.along (moveHom J)).len M G t) ∧
      ∀ {𝓓 σ}, IsBracket M G 𝓓 w σ → ∀ i, rank M G 𝓓 (σ i) (P.along (moveHom J')) ≤ rank M G 𝓓 (σ i) (P.along (moveHom J)) := by
  classical
  have := p.finite.to_subtype
  obtain ⟨θ, off, e⟩ := exists_reindexSites (Z := (range even)ᶜ) odd J J' (by simp) (fun s => by
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s
    exacts [.inl ((j s).trans (j' s).symm), .inr ⟨fun ⟨t, e⟩ => by simpa using J.injective ((j t).trans e), fun ⟨t, e⟩ => by simpa using J'.injective ((j' t).trans e)⟩])
    fun z : ↥(P.gen ∪ P.rel) × P.Ω × Fin k => z.1.1.q z.2.1 z.2.2
  let u (i j : P.Ω) : X.Lim := if i = j then θ.1.1 else 0
  have const (c : consts X.Lim) {a : ℚ} (z : a = 0) : c.1 ∈ (sections X.Lim).sec a := z ▸ full_sections _ c.2
  have mem (i j) : u i j ∈ (sections X.Lim).sec (P.e - P.e) := by unfold u; split_ifs; exacts [const _ (sub_self _), zero_mem _]
  have q (J) := p.along (φ := moveHom J) (full_sections.move J)
  let f (A : Set (Row X.Lim k P.Ω)) := (·.mul (P.e - P.e) u) '' ((·.along (moveHom J)) '' A)
  have r : (Formal.mk P.e (f P.gen) (f P.rel)).Fits (sections _) w := Formal.fits_iff.2 ⟨(q J).gen.mul (by simp) mem, (q J).rel.mul (by simp) mem,
    forall_mem_image.2 fun _ m => by simpa using (q J).low m⟩
  have both {A} (a : Rows A) (sub : A ⊆ P.gen ∪ P.rel) : Within M (f A) ((·.along (moveHom J')) '' A) ∧ Within M ((·.along (moveHom J')) '' A) (f A) := by
    have a (J) := a.along (φ := moveHom J) (full_sections.move J)
    have b := (a J).mul (by simp) mem
    have e {x} (m : x ∈ A) (ω i) : ∑ j, u ω j * moveHom J (x.q j i) = moveHom J' (x.q ω i) * θ.1.1 := by simpa [u] using e (⟨x, sub m⟩, ω, i)
    refine ⟨b.within (a J') ?_, (a J').within b ?_⟩
    · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨_, ⟨x, m, rfl⟩, _, const θ.1 (by simp), .inr ⟨rfl, off⟩, e m⟩
    rintro _ ⟨x, m, rfl⟩
    refine ⟨_, ⟨_, ⟨x, m, rfl⟩, rfl⟩, _, const θ⁻¹.1 (by simp), .inr ⟨rfl, lies_inv off⟩, fun ω i => ?_⟩
    dsimp only; rw [e m, mul_assoc, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, mul_one]
  have a := both p.gen subset_union_left; have b := both p.rel subset_union_right
  exact ⟨fun t => (len_mono fin (q J').gen (q J').rel r.gen r.rel a.2 b.1).trans (len_mul fin (q J).gen (q J).rel le_rfl mem), fun h i =>
    (h.rank_le_of_within fin r (q J') (a.1.mono subset_union_left) (a.2.mono subset_union_left) b.1 i).trans
      (h.rank_onto fin (P := P.along (moveHom J)) (P' := ⟨P.e, f P.gen, f P.rel⟩) ⟨u, le_rfl, mem, le_rfl, le_rfl⟩ (q J) r le_rfl i)⟩

omit fin in
theorem Formal.along_refl (P : Formal R k) : P.along (moveHom (.refl _)) = P := by
  simp [Formal.along, Row.along, fun s : R => QuaternionForms.move_eq_self (.refl _) (Nominal.lies s) fun _ _ => rfl]

theorem len_move {J : Site ↪ Site} (j : ∀ s, J (even s) = even s) (p : P.Fits (sections _) w) (t) : (P.along (moveHom J)).len M G t = P.len M G t :=
  (((move_le fin (J := .refl _) (fun _ => rfl) j p).1 t).antisymm ((move_le fin (J' := .refl _) j (fun _ => rfl) p).1 t)).trans (by rw [P.along_refl])

include h in
theorem IsBracket.move {J : Site ↪ Site} (j : ∀ s, J (even s) = even s) (p : P.Fits (sections _) w) (i) : σ i (P.along (moveHom J)) = σ i P := by
  simpa only [P.along_refl, rank, Formal.mass, len_move fin j p, add_right_inj] using
    ((move_le fin (J := .refl _) (fun _ => rfl) j p).2 h i).antisymm ((move_le fin (J' := .refl _) j (fun _ => rfl) p).2 h i)

end FormsAsCovers.Summit.Robustness
