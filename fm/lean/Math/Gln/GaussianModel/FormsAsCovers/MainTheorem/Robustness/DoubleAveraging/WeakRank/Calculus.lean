import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Defs

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {Λ Ω Ω' ι K : Type} [Ring Λ] [Fintype Ω] [Fintype Ω'] [Fintype ι] [DecidableEq ι] [OpField K] {d k : ℕ} [NeZero d] {e v w : ℚ} {X : Polarised K Unit d}
  {M : Presentation X.Lim Λ k} {G : Gauge Λ} {𝓓 : Finset ℚ} {ρ : Formal X.Lim k → ℝ} {P : Formal X.Lim k} {A B C S T T' : Set (Row X.Lim k Ω)} (h : IsWeak M G 𝓓 w ρ)
  (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)

namespace IsWeak

include fin in
theorem of_bracket {σ} (h : IsBracket M G 𝓓 w σ) (i) : IsWeak M G 𝓓 w (rank M G 𝓓 (σ i)) where
  nonneg p := h.rank_nonneg fin p i
  le p := h.rank_le fin p i
  ext p := h.rank_ext fin p i
  prod p p' e := by simp only [rank, Formal.mass, len_prod fin p p' e, h.prod p p' e, Finset.sum_add_distrib]; ring
  onto f p p' o := h.rank_onto fin f p p' o i
  within p p' a b c := h.rank_le_of_within fin p p' a b c i

include fin in
theorem of_len {t} (m : t ∈ 𝓓) : IsWeak M G 𝓓 w (·.len M G t) where
  nonneg p := len_nonneg fin p.gen p.rel
  le {P} p := by
    have z (t) : 0 ≤ P.len M G t := len_nonneg fin p.gen p.rel
    linarith [Finset.single_le_sum (fun t _ => z t) m, z t]
  ext p := (len_union fin (rows_union.1 p.gen).1 (rows_union.1 p.gen).2 p.rel).le
  prod p p' e := len_prod fin p p' e
  onto f p p' o := (len_mono fin p'.gen p'.rel (p'.gen.mono f.gen) (p'.rel.mono f.rel) (within_of_subset o) (within_of_subset f.rel)).trans (len_mul fin p.gen p.rel f.le f.mem)
  within {_ _ e A C A' C'} p p' _ b c := by
    refine (len_mono fin p'.gen p'.rel (rows_union.2 ⟨p.gen, p'.rel⟩) p'.rel b (within_of_subset subset_rfl)).trans ?_
    rw [len_union fin p.gen p'.rel p'.rel, (within_of_subset subset_rfl).len fin p'.rel p'.rel, add_zero, union_self]
    exact len_mono fin p.gen p'.rel p.gen p.rel (within_of_subset subset_rfl) c

include h

theorem twist (pos : 0 ≤ v) : IsWeak M G (𝓓.image (· - v)) (w - v) fun P => ρ (P.twist v) where
  nonneg p := h.nonneg (p.twist pos)
  le p := by rw [mass_twist]; exact h.le (p.twist pos)
  ext p := h.ext (p.twist pos)
  prod p p' e := h.prod (p.twist pos) (p'.twist pos) (congrArg (· + v) e)
  onto {P P'} f p p' o := h.onto (P := P.twist v) (P' := P'.twist v) ⟨f.u, add_le_add_left f.le v, by simpa only [add_sub_add_right_eq_sub] using f.mem,
    by simpa only [add_sub_add_right_eq_sub] using f.gen, by simpa only [add_sub_add_right_eq_sub] using f.rel⟩ (p.twist pos) (p'.twist pos)
      (by simpa only [add_sub_add_right_eq_sub] using o)
  within p p' := h.within (p.twist pos) (p'.twist pos)

theorem anti (p : (Formal.mk e B T).Fits (sections _) w) (t : Rows T') (sub : T ⊆ T') : ρ ⟨e, B, T'⟩ ≤ ρ ⟨e, B, T⟩ :=
  h.within p (p.change subset_rfl t) (within_of_subset subset_union_left) (within_of_subset subset_union_left) (within_of_subset sub)

theorem more (p : (Formal.mk e B T).Fits (sections _) w) (s : (Formal.mk e S T).Fits (sections _) w) (inside : Within M S (B ∪ T)) :
    ρ ⟨e, B, T⟩ ≤ ρ ⟨e, B, S ∪ T⟩ + ρ ⟨e, S, T⟩ := by
  have q : (Formal.mk e (B ∪ S) T).Fits (sections _) w := Formal.fits_iff.2 ⟨rows_union.2 ⟨p.gen, s.gen⟩, p.rel, fun _ m => m.elim p.low s.low⟩
  exact (h.within q p ((within_of_subset subset_union_left).union inside) (within_of_subset (subset_union_left.trans subset_union_left))
    (within_of_subset subset_rfl)).trans (h.ext q)

include fin in
theorem empty : ρ (.mk (Ω := Ω) e ∅ ∅) = 0 := by
  have p : (Formal.mk (R := X.Lim) (k := k) (Ω := Ω) e ∅ ∅).Fits (sections _) w := by simp [Formal.fits_iff]
  exact ((h.le p).trans (by rw [(within_of_subset subset_rfl).mass fin rows_empty rows_empty, mul_zero])).antisymm (h.nonneg p)

theorem rows (u : Ω' → Ω → Prop) [∀ i j, Decidable (u i j)] {A' C'} (p : (Formal.mk e A C).Fits (sections _) w) (p' : (Formal.mk e A' C').Fits (sections _) w)
    (a : (·.mul (e - e) fun i j => if u i j then 1 else 0) '' A = A') (c : (·.mul (e - e) fun i j => if u i j then 1 else 0) '' C = C') :
    ρ ⟨e, A', C'⟩ ≤ ρ ⟨e, A, C⟩ :=
  h.onto (P := ⟨e, A, C⟩) (P' := ⟨e, A', C'⟩) ⟨fun (i : Ω') (j : Ω) => if u i j then 1 else 0, le_rfl, fun _ _ => by split_ifs; exacts [Graded.one_mem' .., zero_mem _], a.le, c.le⟩ p p' a.ge

include fin in
theorem pi {A C : ι → _} (p : ∀ j, (Formal.mk e (A j) (C j)).Fits (sections _) w) :
    ρ (.pi e A C) = ∑ j, ρ ⟨e, A j, C j⟩ := by
  let U (A : ι → Set (Row X.Lim k Unit)) (s : Finset ι) := ⋃ j ∈ s, Row.single j '' A j
  have q (s) : (Formal.mk e (U A s) (U C s)).Fits (sections _) w := Formal.fits_iff.2 ⟨rows_iUnion fun j => rows_iUnion fun _ => (p j).gen.single j,
    rows_iUnion fun j => rows_iUnion fun _ => (p j).rel.single j, fun x m => by obtain ⟨j, -, x, l, rfl⟩ := mem_iUnion₂.1 m; exact (p j).low l⟩
  suffices ∀ s, ρ ⟨e, U A s, U C s⟩ = ∑ j ∈ s, ρ ⟨e, A j, C j⟩ by simpa only [U, Finset.mem_univ, iUnion_true] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simpa only [U, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty] using h.empty fin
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
  exact ((h.rows _ r (q _) (one A) (one C)).antisymm (h.rows _ (q _) r (two A) (two C))).trans (h.prod (p j) (q s) rfl)

theorem move_le {J J' : Site ↪ Site} (j : ∀ s, J (even s) = even s) (j' : ∀ s, J' (even s) = even s) (p : P.Fits (sections _) w) :
    ρ (P.along (moveHom J')) ≤ ρ (P.along (moveHom J)) := by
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
  exact (h.within r (q J') (a.1.mono subset_union_left) (a.2.mono subset_union_left) b.1).trans
    (h.onto (P := P.along (moveHom J)) (P' := ⟨P.e, f P.gen, f P.rel⟩) ⟨u, le_rfl, mem, le_rfl, le_rfl⟩ (q J) r le_rfl)

end IsWeak

end FormsAsCovers.Summit.Robustness.Second
