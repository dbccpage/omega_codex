import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.ParametrisedIdeals
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Monomials
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Values.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Monomials

variable {F : Lin} [Tensor F] {k : SubField F} {P : Type} {S : P → Set Site} {T T' : Set Site} {I : FibrewiseSubspaceMap k P} {B : Fibre k}
  {y : P → B.κ.Sub Unit} {N : F.Sub Unit}

theorem Poly.mono (h : Poly S T I) (l : T ⊆ T') : Poly S T' I := by
  induction h with
  | const n o => exact const n (On.mono o l)
  | var g p s => exact var g p (s.trans l)
  | sup _ _ a b => exact (a l).sup (b l)
  | inf a b d s => exact a.inf b d (s.trans l)

theorem Poly.on (h : Poly S T I) (o : ∀ p, On (S p) (y p)) : On T (I B y) := by
  induction h with
  | const n o => exact B.c.on n o
  | var g p s => exact On.mono (On.image (o p) g) s
  | sup _ _ a b => exact (On _).sup a b
  | inf _ _ _ s a b => exact On.mono ((On _).inf (On.inl a) (On.inr b)) s

theorem Poly.move (h : Poly S T I) (g : Equiv.Perm Site) : Poly S (g '' T) fun B y => perm g (I B y) := by
  induction h with
  | const n o => exact (funext₂ fun (B : Fibre k) (_ : P → B.κ.Sub Unit) => B.c.map_perm g n) ▸ const (k.perm_mem g n) (On.image o g)
  | var g' p s => simpa only [perm_mul] using var (k := k) (g * g') p ((Set.image_comp g g' _).trans_subset (Set.image_mono s))
  | sup _ _ a b => simpa [Pi.sup_def] using a.sup b
  | inf _ _ d s a b =>
    simpa [Pi.inf_def] using a.inf b ((Set.disjoint_image_iff g.injective).2 d) (Set.image_union g .. ▸ Set.image_mono s)

private theorem source_mem {X : Sys F} (l : Layout X T) (c : k l.N) (n : k N) (m) : k (l.source m N) :=
  k.inf c (k.finsetInf fun _ _ => k.perm_mem _ n)

private theorem source_on {X : Sys F} (l : Layout X T) (o : On T N) (m) : On (l.S ∪ ⋃ i < m, l.g i '' T) (l.source m N) :=
  (On _).inf (On.inl l.on_N) <| On.inr <| (On _).finsetInf fun i r =>
    On.mono (On.image o _) (Set.subset_iUnion₂ (s := fun i _ => l.g i '' T) i (Finset.mem_range.1 r))

private theorem disjoint_next {X : Sys F} (l : Layout X T) (m) : Disjoint (l.S ∪ ⋃ i < m, l.g i '' T) (l.g m '' T) :=
  (l.copies.shared m).union_left (Set.disjoint_iUnion₂_left.2 fun _ r => l.copies.pairwise r.ne)

private theorem inf_layer {X Y Y' Q : F.Sub Unit} (x : Indep X Q) (y : Indep Y' Q) (l : Y' ≤ Y) :
    X ⊓ (Y' ⊔ Y ⊓ Q) = X ⊓ Y' ⊔ X ⊓ Y ⊓ Q := by
  have e : X ⊓ Y' ⊔ Q = (X ⊔ Q) ⊓ (Y' ⊔ Q) := by simpa using inf_sup_pow x y
  rw [inf_comm _ Q, inf_comm _ Q, ← sup_inf_assoc_of_le _ l, ← sup_inf_assoc_of_le _ (inf_le_inf_left X l), e]
  order

theorem Poly.poly_parametrisedWords {X : Sys F} (h : Poly S T I) (l : Layout X T) (c : k l.N) (n : k N) (o : On T N) (m j) :
    Poly S (l.S ∪ ⋃ i < m, l.g i '' T) (l.parametrisedWords N I m j) := by
  have z (m) : Poly S (l.S ∪ ⋃ i < m, l.g i '' T) (l.parametrisedWords N I m 0) := by
    rw [Layout.parametrisedWords]; exact const (source_mem l c n m) (source_on l o m)
  induction m generalizing j with
  | zero => cases j; exacts [z 0, by simpa [Layout.parametrisedWords, Pi.bot_def] using const (S := S) (T := l.S) k.bot (On _).bot]
  | succ m ih =>
    obtain _ | j := j
    · exact z _
    have s : (l.S ∪ ⋃ i < m, l.g i '' T) ∪ l.g m '' T ⊆ l.S ∪ ⋃ i < m + 1, l.g i '' T := by rw [Set.biUnion_lt_succ, Set.union_assoc]
    exact ((ih _).inf (const (k.perm_mem _ n) (On.image o _)) (disjoint_next l m) s).sup ((ih _).inf (h.move _) (disjoint_next l m) s)

theorem Layout.specialised_ideal_words_eq_words {X : Sys F} (l : Layout X T) (c : k l.N) (n : k N) (o : On T N) (i : On T (I B y)) (le : I B y ≤ B.c N) (m j) :
    l.parametrisedWords N I m j B y = l.words m B N (I B y) j := by
  induction m generalizing j with
  | zero => cases j <;> simp [parametrisedWords, words]
  | succ m ih =>
    obtain _ | j := j
    · simp [parametrisedWords, words]
    have d := disjoint_next l m
    have p (a) (r : a ∈ Finset.range m) := l.copies.indep i i (Finset.mem_range.1 r).ne
    have e : B.c (l.source (m + 1) N) = B.c (l.source m N) ⊓ B.c (perm (l.g m) N) := by
      rw [← B.c.map_inf_of_indep (source_mem l c n m) (k.perm_mem _ n) (On.indep (source_on l o m) (On.image o _) d), source, source,
        Finset.range_add_one, Finset.inf_insert, inf_comm (perm _ N), inf_assoc]
    have q : perm (l.g m) (I B y) ≤ B.c (perm (l.g m) N) := ((perm _).mono le).trans (B.c.map_perm _ n).ge
    simp only [parametrisedWords, Pi.sup_apply, Pi.inf_apply, ih, words]
    rw [e, Finset.range_add_one, atLeast_insert_indep (B := fun a => perm (l.g a) (I B y)) Finset.notMem_range_self p,
      inf_right_comm _ (B.c _), inf_layer (On.indep (B.c.on (source_mem l c n m) (source_on l o m)) (On.image i _) d) (.atLeast p)
      (atLeast_antitone _ _ j.le_succ), sup_comm, sup_comm (B.c _ ⊓ _), sup_inf_assoc_of_le _ (inf_le_right.trans q)]

theorem Poly.map (h : Poly S T I) (z : B.Pt) : I z.fibre (fun p => z.j (y p)) = z.j (I B y) := by
  induction h with
  | const n => exact z.const n
  | var g => exact (z.j.map_perm g _).symm
  | sup _ _ a b => simp [a, b]
  | inf _ _ _ _ a b => simp [a, b]

theorem Poly.sums {K : Lin} [Tensor K] {k' : SubField K} {B' : Fibre k} {j : SitedFieldEmbedding K B'.κ} {c : Maass.PPoint k' B.κ} {Q} {A : Q → _} {Y}
    {y' : P → B'.κ.Sub Unit} (h : Poly S T I) (hc : ∀ N : F.Sub Unit, k N → Cut j c A Y (B'.c N) (B.c N))
    (hv : ∀ g p, Cut j c A Y (perm g (y' p)) (perm g (y p))) (r : ∀ p, rk (y p) = rk (y' p)) (o : ∀ p, On (S p) (y p))
    (o' : ∀ p, On (S p) (y' p)) : Sums j c A Y T (I B' y') (I B y) := by
  induction h with
  | const n o => exact .one (hc _ n) ((B.c.rk_eq n).trans (B'.c.rk_eq n).symm) (B'.c.on n o) (B.c.on n o)
  | var g p s => exact .one (hv g p) (by simp [r]) ((var (k := k) g p s).on o') ((var (k := k) g p s).on o)
  | sup _ _ a b => exact a.sup b
  | inf _ _ d s a b => exact (a.inf b d).mono s

theorem Poly.rk_le_of_leOn {s : Set (F.Sub Unit)} {S} {I : FibrewiseSubspaceMap k (B.κ.Sub Unit ⊕ s)} (h : Poly S T I) {z z' : B.Pt} (l : z.LeOn s z')
    (o : ∀ Y, On (S (.inl Y)) Y) (a : ∀ C : s, On (S (.inr C)) (z.x C.1)) (a' : ∀ C : s, On (S (.inr C)) (z'.x C.1)) :
    rk (I z.fibre (Sum.elim (z.j ·) (z.x ·.1))) ≤ rk (I z'.fibre (Sum.elim (z'.j ·) (z'.x ·.1))) := by
  refine (h.sums (j := z'.j) (c := z.j.toPoint.toPPoint ⊤) (A := fun q : _ × s => perm q.1 (z'.x q.2.1))
    (Y := fun q => perm q.1 (z.x q.2.1)) (B := z.fibre) (B' := z'.fibre) (fun N n => ?_) (fun g => ?_) (by simp)
    (Sum.forall.2 ⟨fun Y => z.j.on (o Y), a⟩) (Sum.forall.2 ⟨fun Y => z'.j.on (o Y), a'⟩)).rk_le ⟨by simp, fun {α} _ g X _ => ?_⟩
  · change Cut _ _ _ _ (z'.x N) (z.x N); rw [z.const n, z'.const n]; exact .const trivial
  · rintro (Y | C)
    · change Cut _ _ _ _ (perm g (z'.j Y)) (perm g (z.j Y)); rw [← z.j.map_perm, ← z'.j.map_perm]; exact .const trivial
    · exact .var (g, C)
  · have := l α (fun a => (g a).2) (fun a => (g a).1) X fun a => (g a).2.2
    rwa [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rk_pi_congr (X' := fun a => perm (g a).1 (z'.x (g a).2.1)) (by simp), sub_le_sub_iff_left] at this

variable (k) in
abbrev Fibre.HasGeneric : Prop := KeepsPackings ((SitedFieldEmbedding.id F).toPoint.toPPoint k)

instance (V : Hodge.Polarised F) : Fibre.HasGeneric V.const := ⟨fun ι _ _ => (V.packings ι).imp fun _ h => ⟨h.1, h.2, h.1⟩⟩

variable [Complete F] [IsRich F] [Fibre.HasGeneric k]

variable (k) in
abbrev Fibre.generic : Fibre k := { κ := F, c := (SitedFieldEmbedding.id F).toPoint.toPPoint k }

theorem Poly.rk_le_of_partial {A : P → F.Sub Unit} (h : Poly S T I) (l : B.IsPartial A y) (o : ∀ p, On (S p) (y p)) (a : ∀ p, On (S p) (A p)) :
    rk (I B y) ≤ rk (I (.generic k) A) :=
  (h.sums (j := .id F) (c := B.c) (A := fun q : _ × P => perm q.1 (A q.2)) (Y := fun q => perm q.1 (y q.2)) (B' := .generic k)
    (fun _ => .const) (fun g p => .var (g, p)) l.rk_eq o a).rk_le ⟨by simp [l.rk_eq], fun g _ => l.le (fun a => (g a).1) fun a => (g a).2⟩

omit [Complete F] [IsRich F] [Fibre.HasGeneric k] in
theorem Fibre.Rat.isPartial (y : B.Rat) (A : P → F.Sub Unit) : B.IsPartial A fun p => y.x (A p) :=
  ⟨by simp, fun p g X m => by simpa [y.const m] using y.x.le_rk_inf (.pi fun a => perm (p a) (A (g a))) X⟩

end SteinbergRankThree.Gauss
