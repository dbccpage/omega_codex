import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Shearer
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.ColengthLimit

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Finset Equiv

variable {F : Lin} [Tensor F] {S T U : Set Site} {g : ℕ → Perm Site}

private theorem inf_range {α : Type*} [SemilatticeInf α] [OrderTop α] (n) (f : ℕ → α) : (range n).inf f = univ.inf fun i : Fin n => f i :=
  eq_of_forall_le_iff fun _ => by simp [Fin.forall_iff]

private theorem sup_range {α : Type*} [SemilatticeSup α] [OrderBot α] (n) (f : ℕ → α) : (range n).sup f = univ.sup fun i : Fin n => f i :=
  inf_range (α := αᵒᵈ) n f

theorem Layout.exists_shift {P : Sys F} (l : Layout P U) (d : Pairwise fun a b => Disjoint (g a '' T) (g b '' T)) (s : ∀ a, Disjoint S (g a '' T))
    (u : S ⊆ U) (t : ∀ a, g a '' T ⊆ U) {m n : ℕ} [NeZero m] (c : Fin n → Fin m) : ∃ u,
    (∀ {L : Lin} [Sited L] {Q N : L.Sub Unit} {X : Fin m → Fin n → L.Sub Unit}, On l.S Q → On S N → (∀ b r, On T (X b r)) →
      perm u (Q ⊓ univ.inf fun b : Fin m => perm (l.g b) (N ⊓ univ.inf fun r : Fin n => perm (g r) (X (b + c r) r))) =
        Q ⊓ univ.inf fun b : Fin m => perm (l.g b) (N ⊓ univ.inf fun r : Fin n => perm (g r) (X b r))) ∧
      ∀ {A₀ A : F.Sub Unit}, On S A₀ → On T A →
        perm u (l.kernel m (A₀ ⊔ (range n).sup fun r => perm (g r) A)) = l.kernel m (A₀ ⊔ (range n).sup fun r => perm (g r) A) := by
  let Z (i : Option (Fin m × Fin n)) := i.elim (l.S ∪ ⋃ b, l.g b '' S) fun p => l.g p.1 '' (g p.2 '' T)
  have one (b r : ℕ) : Disjoint (l.S ∪ ⋃ b, l.g b '' S) (l.g b '' (g r '' T)) := by
    refine Disjoint.union_left ((l.copies.shared b).mono_right (Set.image_mono (t r))) (Set.disjoint_iUnion_left.2 fun a => ?_)
    obtain rfl | e := eq_or_ne a b
    exacts [Set.disjoint_image_of_injective (l.g a).injective (s r), (l.copies.pairwise e).mono (Set.image_mono u) (Set.image_mono (t r))]
  have all : Pairwise fun i j => Disjoint (Z i) (Z j) := by
    rintro (_ | ⟨a, r⟩) (_ | ⟨b, r'⟩) e
    · exact (e rfl).elim
    · exact one ..
    · exact (one ..).symm
    obtain rfl | e := eq_or_ne a b
    exacts [Set.disjoint_image_of_injective (l.g a).injective (d (by grind)), (l.copies.pairwise (by grind)).mono (Set.image_mono (t r)) (Set.image_mono (t r'))]
  have count {X} (h : X ⊆ U) (b) := (l.countable'.mono h).image (l.g b)
  obtain ⟨u, e⟩ := Site.exists_glue (T := Z) (by rintro (_ | p); exacts [l.countable.union (Set.countable_iUnion (count u)), count (t _) _])
    (·.elim 1 fun p => l.g (p.1 + c p.2).1 * (l.g p.1)⁻¹) all fun i j e => by
      have := all ((Option.map_injective (prodCongrLeft fun r => Equiv.addRight (c r)).injective).ne e)
      rcases i with _ | ⟨a, r⟩ <;> rcases j with _ | ⟨b, r'⟩ <;> simpa [Z, Set.image_image] using this
  have h₁ {L : Lin} [Sited L] {X : L.Sub Unit} (o : On l.S X) : perm u X = X := On.fixed o fun x m => e none x (.inl m)
  have h₂ {L : Lin} [Sited L] {X : L.Sub Unit} (o : On S X) (b) : perm u (perm (l.g b) X) = perm (l.g b) X :=
    On.fixed (On.image o _) fun x m => e none x (.inr (Set.mem_iUnion_of_mem b m))
  have h₃ {L : Lin} [Sited L] {X : L.Sub Unit} (o : On T X) (b : Fin m) (r : Fin n) :
      perm u (perm (l.g b) (perm (g r) X)) = perm (l.g (b + c r).1) (perm (g r) X) := by
    simpa [perm_mul] using On.congr (On.image (On.image o _) _) (e (some (b, r)))
  have shift (p : Fin m → Fin n → Prop) : (∀ b r, p (b + c r) r) ↔ ∀ b r, p b r := ⟨fun h b r => by simpa using h (b - c r) r, fun h _ _ => h ..⟩
  refine ⟨u, fun {L _ Q N X} q n x => eq_of_forall_le_iff fun Z => ?_, fun {A₀ A} a₀ a => eq_of_forall_ge_iff fun Z => ?_⟩
  · simp [h₁ q, h₂ n, h₃ (x ..), forall_and, shift fun b r => Z ≤ perm (l.g b) (perm (g r) (X b r))]
  · simp [kernel, sup_range, h₁ l.on_A, h₂ a₀, h₃ a, forall_and, shift fun b r => perm (l.g b) (perm (g r) A) ≤ Z]

variable [Complete F] {V : Hodge.Variety F} (B : Fibre V.const) [DecidableEq (B.κ.Sub Unit × ℝ)] {ε δ : ℝ}

theorem Fibre.colengths_split (e : 0 < ε) (p : 0 < δ) : ∃ q > 0, ∃ ε' > 0, ∀ {S T : Set Site} {g : ℕ → Perm Site} {N₀ A₀ N A N' A' : F.Sub Unit}
    {I J G G' : B.κ.Sub Unit} {L}, S.Countable → T.Countable → (Pairwise fun a b => Disjoint (g a '' T) (g b '' T)) → (∀ a, Disjoint S (g a '' T)) →
      On S N₀ → On S A₀ → On T N → On T A → On T I → On T J → V.const N₀ → V.const N → I ≤ B.c N → J ≤ B.c N →
      N' = N₀ ⊓ (range (6 * q)).inf (fun r => perm (g r) N) → A' = A₀ ⊔ (range (6 * q)).sup (fun r => perm (g r) A) → V.Finite (sys N' A') →
      (∀ t ⊆ range (6 * q), q ≤ #t → B.c N₀ ⊓ (range (6 * q)).inf (fun r => perm (g r) (if r ∈ t then I else J)) ≤ G ∧
        B.c N₀ ⊓ (range (6 * q)).inf (fun r => perm (g r) (if r ∈ t then J else I)) ≤ G') → (G, ε) ∈ L → (G', ε) ∈ L →
      B.colengths N' A' L ≤ B.colengths N' A' (insert (B.c N₀ ⊓ (range (6 * q)).inf fun r => perm (g r) (I ⊔ J), ε') L) +
        δ * (V.cls (sys N' A') ⬝ V.cls (sys N' A')) := by
  obtain ⟨q, q0, ε', e', most⟩ := ShearerInequality.exists_shift e p
  refine ⟨q, q0, ε', e', fun {S T g N₀ A₀ N A N' A' I J G G' L} cS cT d off n₀ a₀ n a i j k₀ k li lj eN eA fin mono mG mG' => ?_⟩
  generalize 6 * q = w at *
  let Y (x : Option Bool) := x.elim (B.c N) (cond · I J)
  let M (f : Fin w → Option Bool) := B.c N₀ ⊓ univ.inf fun r : Fin w => perm (g r) (Y (f r))
  have oY (x) : On T (Y x) := by rcases x with _ | _ | _; exacts [B.c.on k n, j, i]
  have o₀ := B.c.on k₀ n₀
  have whole : B.c N' = M fun _ => none := by
    rw [eN, B.c.map_inf_of_indep k₀ (V.const.finsetInf fun _ _ => V.const.perm_mem _ k) (Indep.finsetInf fun r _ => On.indep (On.image n _) n₀ (off r).symm).symm,
      B.c.map_finsetInf (fun _ => V.const.perm_mem _ k) fun _ _ e => On.indep (On.image n _) (On.image n _) (d e), inf_range]
    simp only [B.c.map_perm _ k]; rfl
  have inside (f) : M f ≤ B.c N' :=
    whole ▸ inf_le_inf_left _ (inf_mono_fun fun r _ => (perm _).mono (by rcases f r with _ | _ | _; exacts [le_rfl, lj, li]))
  have good {k f} (h : ShearerInequality.Good q k f) : M f ≤ cond k G G' := by
    have := mono (.map Fin.valEmbedding {r | f r = some k}) (by simp [subset_iff]) (by simpa using h.2)
    simp only [inf_range] at this
    cases k <;> [refine le_of_eq_of_le ?_ this.2; refine le_of_eq_of_le ?_ this.1] <;> unfold M <;> congr! 4 with r <;> have := h.1 r <;>
      rcases e : f r with _ | _ | _ <;> simp [e, Y, Fin.val_inj] at this ⊢
  obtain ⟨K, eK⟩ : ∃ K, K = B.c N₀ ⊓ (range w).inf fun r => perm (g r) (I ⊔ J) := ⟨_, rfl⟩
  have expand : K ≤ Finset.sup {f | ∀ r, f r ≠ none} M := by
    refine le_of_eq_of_le (by simp [eK, inf_range, Y]) (ShearerInequality.inf_sup_le (d.comp_of_injective Fin.val_injective) (s := univ) (D := fun _ => {some true, some false})
      (fun _ x => On.image (oY x) _) (fun r _ => On.compl o₀ (off r).symm) fun f h => le_sup (f := M) (by grind))
  obtain ⟨U, cU, oL⟩ := Site.exists_large (L.eventually_all.2 fun p _ => eventually_on p.1)
  obtain ⟨U, cU, sU, tU, oL⟩ : ∃ U : Set Site, U.Countable ∧ S ⊆ U ∧ (∀ r, g r '' T ⊆ U) ∧ ∀ p ∈ L, On U p.1 :=
    ⟨U ∪ S ∪ ⋃ r, g r '' T, (cU.union cS).union (Set.countable_iUnion fun _ => cT.image _), by grind, fun r _ m => .inr (Set.mem_iUnion_of_mem r m),
      fun p m => On.inl (On.inl (oL p m))⟩
  have on {L : Lin} [Sited L] {α : Type} {s : Finset α} {r : α → ℕ} {X : L.Sub Unit} {Y : α → L.Sub Unit} (x : On S X) (y : ∀ a, On T (Y a)) :
      On U (X ⊓ s.inf fun a => perm (g (r a)) (Y a)) := Class.inf _ (On.mono x sU) (Class.finsetInf _ fun a _ => On.mono (On.image (y a) _) (tU _))
  have oK : On U K := eK ▸ on o₀ fun _ => Class.sup _ i j
  have Γ := Sections.of fin cU (eN ▸ on n₀ fun _ => n) (eA ▸ Class.sup _ (On.mono a₀ sU) (Class.finsetSup _ fun r _ => On.mono (On.image a _) (tU r)))
  rw [← eK]
  refine Γ.colengths_le_add ((forall_mem_insert ..).2 ⟨oK, oL⟩) fun c lt => ?_
  filter_upwards [Γ.eventually, Γ.eventually_corank (B := B) ((lt_div_iff₀' p).2 lt), (tendsto_stage_index_atTop V).eventually_ne_atTop 0] with s ⟨_, _, pad, min⟩ size m0
  suffices exc (Γ.words s K ε') (Γ.sum s L ⊔ B.c (Γ.relations s)) ≤ δ * exc (B.c (Γ.source s)) (B.c (Γ.relations s)) by
    grw [this, ← (le_div_iff₀' p).1 (size ⊥).2]; simp [Sections.corank, mul_div_assoc]
  have : NeZero s.m := ⟨m0⟩
  let l := Γ.layout s
  let X (p : Fin s.m → Fin w → Option Bool) := B.c l.N ⊓ univ.inf fun b : Fin s.m => perm (l.g b) (M (p b))
  let few : Finset (Fin s.m → Fin w → Option Bool) := {p | ∀ r, #{b | p b r = none} ≤ ε' * s.m}
  let even := {p ∈ few | ∃ k, #{b | ¬ShearerInequality.Good q k (p b)} ≤ ε * s.m}
  have source : B.c (Γ.source s) = _ := l.c_source pad (Sys.source_mem_sys.1 fin.over.source) Γ.on_N s.m
  have top (p) : X p ≤ B.c (Γ.source s) := by rw [source, inf_range]; exact inf_le_inf_left _ (inf_mono_fun fun _ _ => (perm _).mono (inside _))
  have h₁ : Γ.words s K ε' ≤ few.sup X := by
    have o (b) (_ : b ∈ range s.m) := On.compl (B.c.on pad l.on_N) (l.copies.shared b).symm
    refine (inf_le_inf_right _ source.le).trans <| ShearerInequality.words_le l.copies.pairwise (fun _ => On.image (whole ▸ on o₀ fun _ => oY _) _) (fun _ => On.image oK _)
      (fun _ => (perm _).mono (expand.trans (Finset.sup_le fun f _ => inside f))) o fun t sub big => ?_
    refine le_trans (le_inf (by order) (Finset.le_inf fun b m => ?_)) (ShearerInequality.inf_sup_le l.copies.pairwise (X := fun b f => perm (l.g b) (M f))
      (D := fun b => {f | b ∈ t → ∀ r, f r ≠ none}) (fun _ _ => On.image (on o₀ fun _ => oY _) _) o fun f h =>
        le_sup_of_le (b := (f ·)) (mem_filter.2 ⟨mem_univ _, fun r => ?_⟩) (by rw [inf_range]))
    · by_cases h : b ∈ t
      · exact inf_le_of_right_le (inf_le_of_le h (by simpa only [h, true_implies, Hom.map_finsetSup] using (perm (l.g b)).mono expand))
      · exact inf_le_of_left_le (inf_le_of_right_le (inf_le_of_le m (le_sup_of_le (by simp [h]) ((perm _).mono whole.le))))
    grw [card_le_card_of_injOn (t := range s.m \ t) Fin.val (fun b m => by have := h b; grind) Fin.val_injective.injOn, cast_card_sdiff sub, ← Nat.ceil_le.1 big]
    simp [sub_mul]
  have h₂ : even.sup X ≤ Γ.sum s L := Finset.sup_le fun p m => by
    obtain ⟨k, h⟩ := (mem_filter.1 m).2
    refine le_sup_of_le (b := (cond k G G', ε)) (by cases k <;> assumption) (le_inf (top p) (inf_le_of_right_le
      (le_trans ?_ (inf_le_atLeast (t := .map Fin.valEmbedding {b | ShearerInequality.Good q k (p b)}) (forall_mem_map.2 fun b _ => mem_range.2 b.2) ?_))))
    · rw [inf_map]; exact Finset.le_inf fun b m => inf_le_of_le (mem_univ b) ((perm _).mono (good (mem_filter.1 m).2))
    rw [filter_not, cast_card_sdiff (subset_univ _), card_fin] at h
    rw [Nat.ceil_le, card_map]; linarith only [h]
  have h₃ (c : Fin w → Fin s.m) : exc ({p ∈ few | ∃ k, #{b | ¬ShearerInequality.Good q k fun r => p (b + c r) r} ≤ ε * s.m}.sup X) (B.c (Γ.relations s)) ≤
      exc (even.sup X) (B.c (Γ.relations s)) := by
    obtain ⟨u, h, k⟩ := l.exists_shift d off sU tU c
    have := min.perm u
    rw [show perm u (Γ.source s) = Γ.source s by simpa only [Sections.source, Layout.source, eN, inf_range] using h l.on_N n₀ fun _ _ => n,
      show perm u (Γ.kernel s) = Γ.kernel s by simpa only [Sections.kernel, eA] using k a₀ a] at this
    rw [← (perm u).excess_hom_eq (even.sup X), ← B.c.map_perm u min.mem]
    refine excess_mono₃ (Finset.sup_le fun p m => (h (B.c.on pad l.on_N) o₀ fun b r => oY (p b r)).ge.trans
      ((perm u).mono (le_sup (f := X) (b := fun b r => p (b + c r) r) ?_))) (B.c.mono this.mem min.mem this.le_minimiser)
    simp only [even, few, mem_filter, mem_univ, true_and] at m ⊢
    exact ⟨fun r => le_of_eq_of_le (congrArg _ (card_equiv (.addRight (c r)) (by simp))) (m.1 r), m.2⟩
  have := (ShearerInequality.le_sum X (B.c (Γ.relations s)) _ (s := few) fun p m => most s.m p (mem_filter.1 m).2).trans (sum_le_card_nsmul _ _ _ fun c _ => h₃ c)
  replace : (1 - δ) * exc (few.sup X) (B.c (Γ.relations s)) ≤ exc (even.sup X) (B.c (Γ.relations s)) :=
    le_of_mul_le_mul_left (a := (s.m : ℝ) ^ w) (by simpa [mul_left_comm, mul_assoc] using this) (by positivity)
  grw [h₁, ← h₂, sup_comm, Hulls.exc_sup_eq_sub_of_le (sup_mono (filter_subset ..)), ← Finset.sup_le (s := few) fun p _ => top p]
  linarith only [this]

end SteinbergRankThree.Gauss
