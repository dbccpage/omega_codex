import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FormalModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FormalSheafThick

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 600000

section
variable {R R₂ Λ Ω Ω' ι : Type} [Sections R] [OpField R₂] [Ring Λ] {k : ℕ} {y : R → R₂} {𝓢 : Graded (ℚ × ℚ) R₂} {Φ Φ' : ℚ × ℚ → ℚ × ℚ → R₂ → R} {a e s T T' : ℚ} {D E : ℚ × ℚ}
  {A B : Set (Row R k Ω)} {𝔞 𝔟 : Set ((ℚ × ℚ) × R₂)}

theorem union_boxed : boxed y Φ T (A ∪ B) 𝔞 = boxed y Φ T A 𝔞 ∪ boxed y Φ T B 𝔞 := image2_union_left

theorem boxed_union : boxed y Φ T A (𝔞 ∪ 𝔟) = boxed y Φ T A 𝔞 ∪ boxed y Φ T A 𝔟 := image2_union_right

theorem boxed_iUnion (𝔞 : ι → Set _) : boxed y Φ T A (⋃ i, 𝔞 i) = ⋃ i, boxed y Φ T A (𝔞 i) := image2_iUnion_right ..

theorem boxed_mono (h : A ⊆ B) : boxed y Φ T A 𝔞 ⊆ boxed y Φ T B 𝔞 := image2_subset_right h

variable (y 𝓢 A) in
abbrev RowsAreSections : Prop := ∀ x ∈ A, ∀ ω i, moveHom relationSites (y (x.q ω i)) ∈ 𝓢.sec (0, x.deg)

theorem boxed_congr (same : ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Φ' a b f = Φ a b f) (has : RowsAreSections y 𝓢 A) (sub : 𝔞 ⊆ 𝓢.all) : boxed y Φ' T A 𝔞 = boxed y Φ T A 𝔞 :=
  image2_congr fun x mx p mp => by
    simp only [boxRow, fun ω i => same _ _ _ (Graded.mem_sub (p := ((0, x.deg) + p.1, _)) (𝓢.mul_mem (has x mx ω i) (sub mp)) (0, T))]

theorem smear_prod (zero : y 0 = 0) (rep : IsRep 𝓢 Φ) {P P' : Formal R k} (e : P.e = P'.e) : smear y Φ T 𝔞 (P.prod P') = (smear y Φ T 𝔞 P).prod (smear y Φ T 𝔞 P') := by
  have l (T A 𝔞) : boxed y Φ T (Row.inl '' A) 𝔞 = Row.inl (k := k) (Ω := P.Ω) (Ω' := P'.Ω) '' boxed y Φ T A 𝔞 := image2_image_left_comm fun x p =>
    congrArg (Row.mk _ _) (funext₂ (Sum.rec (fun _ _ => rfl) fun _ _ => by simp only [Sum.elim_inr, Pi.zero_apply, zero, map_zero, zero_mul, rep.zero]))
  have r (T A 𝔞) : boxed y Φ T (Row.inr '' A) 𝔞 = Row.inr (k := k) (Ω := P'.Ω) (Ω' := P.Ω) '' boxed y Φ T A 𝔞 := image2_image_left_comm fun x p =>
    congrArg (Row.mk _ _) (funext₂ (Sum.rec (fun _ _ => by simp only [Sum.elim_inl, Pi.zero_apply, zero, map_zero, zero_mul, rep.zero]) fun _ _ => rfl))
  simp only [smear, productSubquotient, Formal.prod, union_boxed, l, r, image_union, e]
  rw [union_union_union_comm]

theorem smear_image (M : Presentation R Λ k) (φ : R → R) (mem) {θ} (fixed : moveHom relationSites (y (φ θ)) = y (φ θ)) :
    smear y Φ (T - s) 𝔞 (((Formal.image M a θ).along φ).twist e) = .blur y Φ (⟨M.W, M.const, M.deg, fun r i => φ (M.q r i), mem, M.rel⟩ : Presentation R Λ k) a (φ θ) (T - e - s) 𝔞 := by
  rw [Formal.image, Grading.along_plain]
  simp only [smear, productSubquotient, boxed, boxRow, Formal.blur, Row.direct, image2_singleton_left, image2_singleton_right, image_singleton, ← range_comp, Function.comp_def, fixed,
    add_zero, mul_one, Prod.fst_add, zero_add, Prod.fst_zero, show T - s - (-a + e) = T - e - s + a by ring]

variable (Φ T D) in
abbrev shiftedSiteImage (f : R₂) : R := moveHom paritySiteEmbedding (moveHom berth (Φ ((0, T) - D) (0, T) f))

variable (y 𝓢 Φ) in
structure IsImage : Prop where
  hom : ∃ f : R →+* R₂, f = y
  rep : IsRep 𝓢 Φ
  mul {D E f g} (T : ℚ) : f ∈ 𝓢.sec D → g ∈ 𝓢.sec E → Φ ((0, T) - (D + E)) (0, T) (f * g) = Φ ((0, T) - D) (0, T) f * Φ ((0, T - D.2) - E) (0, T - D.2) g
  mem {D f} (T : ℚ) : f ∈ 𝓢.sec D → shiftedSiteImage Φ T D f ∈ (sections R).sec D.1

variable (h : IsImage y 𝓢 Φ) [Fintype Ω] (has : RowsAreSections y 𝓢 A) (sub : 𝔞 ⊆ 𝓢.all)
include h has sub

theorem IsImage.matrix {u : Ω' → Ω → R} (mem : ∀ ω' ω, moveHom relationSites (y (u ω' ω)) ∈ 𝓢.sec (0, a)) (eq : T - a = T') :
    (·.mul (0 - 0) fun ω' ω => shiftedSiteImage Φ T (0, a) (moveHom relationSites (y (u ω' ω)))) '' boxed y Φ T' A 𝔞 = boxed y Φ T ((·.mul a u) '' A) 𝔞 := by
  have sum {D} {f : Ω → R₂} (m : ∀ ω, f ω ∈ 𝓢.sec D) (s : Finset Ω) : Φ ((0, T) - D) (0, T) (∑ ω ∈ s, f ω) = ∑ ω ∈ s, Φ ((0, T) - D) (0, T) (f ω) := by
    replace m (ω) := Graded.mem_sub (p := (D, _)) (m ω) (0, T)
    induction s using Finset.cons_induction with
    | empty => exact h.rep.zero ..
    | cons ω s _ i => rw [Finset.sum_cons, Finset.sum_cons, h.rep.add (m ω) (sum_mem fun ω _ => m ω), i]
  rw [boxed, boxed, image_image2, image2_image_left]
  refine image2_congr fun x mx p mp => congrArg₂ (Row.mk x.src) (by simp) (funext₂ fun ω' i => ?_)
  have m (ω) := 𝓢.mul_mem (has x mx ω i) (sub mp)
  obtain ⟨y, rfl⟩ := h.hom
  dsimp only
  simp only [map_sum y, map_sum (moveHom relationSites), map_mul y, map_mul (moveHom relationSites), Finset.sum_mul, mul_assoc]
  rw [show (0, a + x.deg) + p.1 = (0, a) + ((0, x.deg) + p.1) by simp [← add_assoc], sum fun ω => 𝓢.mul_mem (mem ω' ω) (m ω)]
  simp only [fun ω => h.mul T (mem ω' ω) (m ω), map_sum, map_mul, eq]

theorem IsImage.scalar [DecidableEq Ω] {χ : R₂} (mem : χ ∈ 𝓢.sec (s, s)) (comm : ∀ f, Commute χ (moveHom relationSites f)) (eq : T - s = T') :
    (·.mul (0 + s - 0) fun ω' ω : Ω => if ω' = ω then shiftedSiteImage Φ T (s, s) χ else 0) '' boxed y Φ T' A 𝔞 = boxed y Φ T A ((fun p => ((s, s) + p.1, χ * p.2)) '' 𝔞) := by
  rw [boxed, boxed, image_image2, image2_image_right]
  refine image2_congr fun x mx p mp => congrArg₂ (Row.mk x.src) (by simp) (funext₂ fun ω i => ?_)
  dsimp only
  rw [add_left_comm, ← (comm _).left_comm, h.mul T mem (𝓢.mul_mem (has x mx ω i) (sub mp))]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_mul, eq]

end

variable {K Λ Ω ι : Type} [OpField K] [Ring Λ] [Fintype Ω] [Fintype ι] {d k : ℕ} [NeZero d] {X : Polarised K Unit d} {G : Gauge Λ} {M : Presentation X.Lim Λ k} {P : Formal X.Lim k}
  {w u τ e t : ℚ} {𝓓 : Finset ℚ} {σ : Bool → Formal X.Lim k → ℝ} {A C A' C' : Set (Row X.Lim k Ω)}

omit [NeZero d] in
theorem fits_mono (p : P.Fits (sections _) w) (le : w ≤ u) : P.Fits (sections _) u := ⟨p.1, p.2, fun m => Icc_subset_Icc_right le (p.3 m)⟩

omit [NeZero d] in
theorem bracket_mono (h : IsBracket M G 𝓓 u σ) (le : w ≤ u) : IsBracket M G 𝓓 w σ := ⟨fun p => h.1 (fits_mono p le), fun p q => h.2 (fits_mono p le) (fits_mono q le),
  fun f p q => h.3 f (fits_mono p le) (fits_mono q le), fun f p q => h.4 f (fits_mono p le) (fits_mono q le)⟩

variable (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
include fin

theorem Under.len (h : Under M τ A C) (a : Rows A) (b : Rows C) (l : t ≤ τ) : (Formal.mk 0 A C).len M G t = 0 := by
  obtain ⟨μ, e, h⟩ := ((a.len fin b 0 t).and h).exists
  rw [e, sub_zero, G.eq_zero (h t l)]; simp

variable (h : IsBracket M G 𝓓 w σ)
include h

theorem rank_null (p : (Formal.mk e A C).Fits (sections _) w) (p' : (Formal.mk e A' C').Fits (sections _) w) (inside : ∀ t, (Formal.mk e A (A' ∪ C')).len M G t = 0) (i) :
    rank M G 𝓓 (σ i) ⟨e, A', C'⟩ ≤ rank M G 𝓓 (σ i) ⟨e, A, C⟩ + 2 * (Formal.mk e A' (A ∪ C')).mass M G 𝓓 + 2 * (Formal.mk e C C').mass M G 𝓓 := by
  have a : Rows A := p.gen; have a' : Rows A' := p'.gen; have c' : Rows C' := p'.rel
  have q : (Formal.mk e (A ∪ A') C').Fits (sections _) w := Formal.fits_iff.2 ⟨by simp [a, a'], c', fun _ m => m.elim p.low p'.low⟩
  have drop {A B : Set (Row X.Lim k Ω)} (a : Rows A) (b : Rows B) (t) : (Formal.mk e (A ∪ B) (B ∪ C')).len M G t = (Formal.mk e A (B ∪ C')).len M G t := by
    rw [len_union fin a b (by simp [b, c']), (within_of_subset subset_union_left).len fin b (by simp [b, c']), add_zero, ← union_assoc, union_self]
  have one := h.rank_near fin p q (within_of_subset (by grind)) i
  have two := h.quot (.id subset_union_right subset_rfl) p' q
  simp only [Formal.Arrow.coker, Row.one_mul, image_id] at two
  replace two := two (fun t => by rw [union_comm C', drop a a', inside]) i
  have x : (Formal.mk e (A ∪ A') C').mass M G 𝓓 = (Formal.mk e A' C').mass M G 𝓓 := Finset.sum_congr rfl fun t _ => by rw [len_union fin a a' c', inside, zero_add]
  have y : (Formal.mk e (A ∪ A') (A ∪ C')).mass M G 𝓓 = (Formal.mk e A' (A ∪ C')).mass M G 𝓓 := Finset.sum_congr rfl fun t _ => by rw [union_comm A A', drop a' a]
  unfold rank at *; linarith

theorem smear_matrix {R₂ : Type} [OpField R₂] {y : X.Lim → R₂} {𝓢 Φ T 𝔟 P'} (is : IsImage y 𝓢 Φ) (f : P.Arrow P' (sections _)) (gen : RowsAreSections y 𝓢 P.gen) (rel : RowsAreSections y 𝓢 P.rel)
    (sub : 𝔟 ⊆ 𝓢.all) (mem : ∀ ω' ω, moveHom relationSites (y (f.u ω' ω)) ∈ 𝓢.sec (0, P.e - P'.e)) (p : (smear y Φ T 𝔟 P).Fits (sections _) w)
    (p' : (smear y Φ T 𝔟 P').Fits (sections _) w) (onto : P'.gen ⊆ (·.mul (P.e - P'.e) f.u) '' P.gen) (i) :
    rank M G 𝓓 (σ i) (smear y Φ T 𝔟 P') ≤ rank M G 𝓓 (σ i) (smear y Φ T 𝔟 P) := by
  have one : {(0, 1)} ⊆ 𝓢.all := singleton_subset_iff.2 𝓢.one_mem
  have eq {A 𝔞} (a : RowsAreSections (k := k) y 𝓢 A) (b : 𝔞 ⊆ 𝓢.all) := is.matrix (T := T - P'.e) (T' := T - P.e) a b mem (by ring)
  refine h.rank_onto fin (P := smear y Φ T 𝔟 P) (P' := smear y Φ T 𝔟 P') ⟨fun ω' ω => shiftedSiteImage Φ (T - P'.e) (0, P.e - P'.e) (moveHom relationSites (y (f.u ω' ω))), le_rfl, fun ω' ω => ?_, ?_, ?_⟩
    p p' ?_ i <;> dsimp only
  · rw [sub_self]; exact (is.mem (T - P'.e) (mem ω' ω) :)
  · rw [eq gen one]; exact boxed_mono f.gen
  · rw [image_union, eq rel one, eq gen sub]; exact union_subset_union (boxed_mono f.rel) (boxed_mono f.gen)
  rw [eq gen one]; exact boxed_mono onto

theorem smear_scalar {R₂ : Type} [OpField R₂] {y : X.Lim → R₂} {𝓢 Φ T 𝔟 χ s} (is : IsImage y 𝓢 Φ) (gen : RowsAreSections y 𝓢 P.gen) (rel : RowsAreSections y 𝓢 P.rel) (sub : 𝔟 ⊆ 𝓢.all)
    (mem : χ ∈ 𝓢.sec (s, s)) (comm : ∀ f, Commute χ (moveHom relationSites f)) (pos : 0 ≤ s) (p : (smear y Φ (T - s) 𝔟 P).Fits (sections _) (w - s)) (i) :
    letI f (p : (ℚ × ℚ) × R₂) := ((s, s) + p.1, χ * p.2); letI g := boxed (k := k) (Ω := P.Ω) y Φ (T - P.e)
    letI Q := Formal.mk 0 (g P.gen (f '' {(0, 1)})) (g P.rel (f '' {(0, 1)}) ∪ g P.gen (f '' 𝔟))
    Q.Fits (sections _) w → rank M G 𝓓 (σ i) Q ≤ rank M G 𝓓 (σ i) ((smear y Φ (T - s) 𝔟 P).twist s) := fun q => by
  classical
  have one : {(0, 1)} ⊆ 𝓢.all := singleton_subset_iff.2 𝓢.one_mem
  have eq {A 𝔞} (a : RowsAreSections (k := k) (Ω := P.Ω) y 𝓢 A) (b : 𝔞 ⊆ 𝓢.all) := is.scalar a b mem comm (sub_right_comm T P.e s)
  refine h.rank_onto fin (P := (smear y Φ (T - s) 𝔟 P).twist s) (P' := .mk (Ω := P.Ω) 0 _ _)
    ⟨fun ω' ω : P.Ω => if ω' = ω then shiftedSiteImage Φ (T - P.e) (s, s) χ else 0, add_nonneg le_rfl pos, fun _ _ => ?_, ?_, ?_⟩ (p.twist pos) q ?_ i <;> dsimp only
  · rw [zero_add, sub_zero]; split_ifs; exacts [(is.mem (T - P.e) mem :), zero_mem _]
  · rw [eq gen one]
  · rw [image_union, eq rel one, eq gen sub]
  rw [eq gen one]

theorem rank_iUnion {A C : ι → Set (Row X.Lim k Ω)} (p : ∀ j, (Formal.mk e (A j) (C j)).Fits (sections _) w) (i) :
    (Formal.mk e (⋃ j, A j) (⋃ j, C j)).Fits (sections _) w ∧ rank M G 𝓓 (σ i) ⟨e, ⋃ j, A j, ⋃ j, C j⟩ ≤ ∑ j, rank M G 𝓓 (σ i) ⟨e, A j, C j⟩ := by
  classical
  have c : Rows (⋃ j, C j) := rows_iUnion (p · |>.rel)
  have fits (s : Finset ι) : (Formal.mk e (⋃ j ∈ s, A j) (⋃ j, C j)).Fits (sections _) w :=
    Formal.fits_iff.2 ⟨rows_iUnion fun j => rows_iUnion fun _ => (p j).gen, c, fun x m => have ⟨j, _, m⟩ := mem_iUnion₂.1 m; (p j).low m⟩
  suffices ∀ s : Finset ι, rank M G 𝓓 (σ i) ⟨e, ⋃ j ∈ s, A j, ⋃ j, C j⟩ ≤ ∑ j ∈ s, rank M G 𝓓 (σ i) ⟨e, A j, C j⟩ by
    simpa only [Finset.mem_univ, iUnion_true] using And.intro (fits .univ) (this .univ)
  intro s
  induction s using Finset.induction with
  | empty => exact (h.rank_le fin (fits ∅) i).trans (by rw [(within_of_subset (by simp)).mass fin (fits ∅).gen c]; simp)
  | insert j s n k =>
    have q := fits (insert j s)
    rw [Finset.set_biUnion_insert] at q ⊢; rw [Finset.sum_insert n]
    exact (h.rank_ext fin q i).trans (add_le_add (Grading.rank_anti h fin i (p j) (rows_union.2 ⟨(fits s).gen, c⟩) ((subset_iUnion C j).trans subset_union_right)) k)

end FormsAsCovers.Summit.Robustness.Second
