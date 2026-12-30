import Gln.GaussianModel.SteinbergForms.Descent.Transport.CountableConstants
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.CoinSubspaceClasses
import Gln.GaussianModel.SteinbergForms.Descent.WildLangton

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Transport

variable {k K F F' : Lin} [Tensor k] [Tensor K] [Tensor F] [Tensor F'] {I ι : Type} [DecidableEq I] [Fintype I] [Finite ι] {i : SitedFieldEmbedding k F} {Q Q' : Class k}
  {P P' R : Set Site} {X : F.Sub ι}

abbrev CoinSiteAssignment.tame (C : CoinSiteAssignment k I) (i : SitedFieldEmbedding k F) (P : Set Site) : Class F := plain i (C.cls .univ ⊓ On Pᶜ) P

namespace Transport

theorem moves_fixes {A Z : Set Site} (c : Z.Countable) : ∀ᶠ g in moves A, (∀ s ∈ Z, s ∉ A → g s = s) ∧ (A ⊆ Z → ∀ s ∈ Z, g s ∉ A) :=
  ⟨Z, c, fun g f d => ⟨fun s m n => f s ⟨m, n⟩, fun l s m h => by
    by_cases a : s ∈ A
    exacts [Set.disjoint_left.1 d ⟨s, a, rfl⟩ (l h), a (f s ⟨m, a⟩ ▸ h)]⟩⟩

theorem exists_apart {p : I → Set Site → Prop} (h : ∀ j, ∀ R : Set Site, R.Countable → ∃ T : Set Site, T.Countable ∧ Disjoint T R ∧ p j T) :
    ∃ T : I → Set Site, (Pairwise fun j l => Disjoint (T j) (T l)) ∧ ∀ j, (T j).Countable ∧ p j (T j) := by
  suffices ∀ s : Finset I, ∃ T : I → Set Site, (∀ j ∈ s, ∀ l ≠ j, Disjoint (T j) (T l)) ∧ ∀ j, (T j).Countable ∧ p j (T j) from
    (this .univ).imp fun _ h => ⟨fun j l n => h.1 j (by simp) l n.symm, h.2⟩
  intro s
  induction s using Finset.induction with
  | empty => choose T c _ k using fun j => h j ∅ (by simp); exact ⟨T, by simp, fun j => ⟨c j, k j⟩⟩
  | insert a s _ ih =>
    obtain ⟨T, d, k⟩ := ih
    obtain ⟨U, c, e, q⟩ := h a _ (Set.countable_iUnion fun j => (k j).1)
    rw [Set.disjoint_iUnion_right] at e
    refine ⟨fun j => if j = a then U else T j, fun j m l n => ?_, fun j => ?_⟩ <;> dsimp only <;> split_ifs with u
    exacts [(n (‹l = a›.trans u.symm)).elim, e l, (e j).symm, d j (Finset.mem_of_mem_insert_of_ne m u) l n, ⟨c, u ▸ q⟩, k j]

end Transport

namespace CoinSiteAssignment
variable (C : CoinSiteAssignment k I) (c : P.Countable) (d : Disjoint P C.all)

omit [Fintype I] in
theorem cls_perm {g : Equiv.Perm Site} (f : ∀ s ∈ C.all, g s = s) {S} {Y : k.Sub ι} (y : C.cls S Y) : C.cls S (perm g Y) := C.cls_iff.2 fun j => by
  obtain ⟨⟨o, V, v, e⟩, n⟩ := C.cls_iff.1 y j
  have f (s m) := f s (C.subset_all j m)
  exact ⟨⟨off_perm (fun s m => f s (.inr m)) o, _, off_perm (fun s m => f s (.inl m)) v, by simp [← e, turn, On.fixed (C.on_swap j) f]⟩,
    fun h => off_perm (fun s m => f s (.inl m)) (n h)⟩

include c d

theorem tame_off {S} (x : plain i (C.cls S ⊓ On Pᶜ) P X) (o : On Rᶜ X) (r : R.Countable) (e : Disjoint R (P ∪ C.all)) : plain i (C.cls S ⊓ On Pᶜ ⊓ On Rᶜ) P X :=
  plain_off x o r (c.union C.countable_all) Set.subset_union_left e fun _ f _ _ _ y =>
    ⟨C.cls_perm (fun s m => f s (.inr m)) y.1, off_perm (fun s m => f s (.inl m)) y.2⟩

theorem moves_plain (j) : ∀ᶠ g in moves (C.sites j), ∀ ⦃S⦄ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, plain i (C.cls (insert j S) ⊓ On Pᶜ) P X →
    On (C.sites j)ᶜ (perm g X) → plain i (C.cls S ⊓ On Pᶜ) P (perm g X) := by
  filter_upwards [C.moves_cls j, moves_fixes (c.union C.countable_all)] with g cls ⟨fix, off⟩ S ι _ X x o
  have f (s) (m : s ∈ P) := fix s (.inl m) fun h => Set.disjoint_left.1 d m (C.subset_all j (.inl h))
  have := C.tame_off c d (R := g ⁻¹' C.sites j) x (by simpa [← perm_mul, Equiv.image_symm_eq_preimage] using On.image o g⁻¹)
    ((C.countable_sites j).preimage g.injective) (Set.disjoint_right.2 (off fun _ h => .inr (C.subset_all j (.inl h))))
  refine plain_mono le_rfl (Set.EqOn.image_eq_self f).le (plain_perm this g fun _ _ Y y => ?_)
  exact ⟨cls inferInstance y.1.1 (On.mono (On.image y.2 g) (Set.image_preimage_subset g (C.sites j)ᶜ)), off_perm f y.1.2⟩

theorem movable_tame (j) : Movable (C.sites j) (C.tame i P) := (C.moves_plain (i := i) c d j).mono fun _ h _ _ _ x => h (by simpa using x)

theorem plain_of_tame {S : Finset I} (x : C.tame i P X) (o : ∀ j ∉ S, On (C.sites j)ᶜ X) : plain i (C.cls S ⊓ On Pᶜ) P X := by
  induction S using WellFoundedGT.induction with | _ S ih
  by_cases! h : ∀ j, j ∈ S
  · rwa [Finset.eq_univ_of_forall h]
  obtain ⟨j, n⟩ := h
  have := moves_neBot (C.countable_sites j)
  obtain ⟨g, h, e⟩ := ((C.moves_plain (i := i) c d j).and (moves_fix (o j n))).exists
  exact e ▸ h (ih _ (Finset.ssubset_insert n) fun l m => o l (mt Finset.mem_insert_of_mem m)) (e.symm ▸ o j n)

end CoinSiteAssignment

theorem Transport.exists_fitting [Laurent.Products k] {A : I → Set Site} {μ : I → ℝ} (a : ∀ j, (A j).Countable) (d : Pairwise fun j l => Disjoint (A j) (A l))
    (m : ∀ j, 0 < μ j ∧ μ j ≤ 1) (r : R.Countable) (Y : ℕ → Σ n, k.Sub (Fin n)) :
    ∃ C : CoinSiteAssignment k I, C.sites = A ∧ C.μ = μ ∧ (∀ j, Disjoint (C.spare j) R) ∧ ∀ n, C.cls .univ (Y n).2 := by
  obtain ⟨Z, cZ, o, zR, zA⟩ := exists_large ((eventually_countable_forall.2 fun n => large_on (Y n).2).and
    ((large_subset r).and (eventually_all.2 fun j => large_subset (a j))))
  obtain ⟨T, apart, h⟩ := exists_apart (p := fun j T => Disjoint T Z ∧ ∃ (Θ : _) (p : IsPacking Θ), On (A j ∪ T) Θ ∧ ∀ n, turned p (A j) (Y n).2) fun j U cU => by
    have c := (cZ.union cU).mono (Set.sdiff_subset (t := A j))
    obtain ⟨g, f, off⟩ := exists_perm_disjoint c cZ (a j) Set.disjoint_sdiff_right
    obtain ⟨Θ, -, ⟨V, s, cV, fix⟩, p, t⟩ := (Laurent.Products.out (L := k)).swaps g⁻¹ _ (fun n => perm g (Y n).2) c
      (fun s m => g.symm_apply_eq.2 (f s m).symm) fun _ => trivial
    exact ⟨V \ A j, cV.mono Set.sdiff_subset, Set.disjoint_left.2 fun _ m n => s m.1 ⟨.inr n, m.2⟩, Set.disjoint_left.2 fun _ m n => s m.1 ⟨.inl n, m.2⟩,
      Θ, p, ⟨V, by simp, cV, fix⟩,
      fun n => ⟨_, On.mono (On.image (o n) g) off.subset_compl_left, by simp [t, ← perm_mul]⟩⟩
  choose cT dT Θ p oΘ t using h
  have e (j l) := (dT j).mono_right (zA l)
  exact ⟨⟨A, T, μ, Θ, fun j => (a j).union (cT j), fun j => (e j j).symm, fun j l n => ((d n).union_right (e l j).symm).union_left ((e j l).union_right (apart n)),
    fun j => (m j).1, fun j => (m j).2, p, oΘ⟩, rfl, rfl, fun j => (dT j).mono_right zR,
    fun n => (CoinSiteAssignment.cls_iff _).2 fun j => ⟨⟨On.mono (o n) (dT j).subset_compl_left, t j n⟩, by simp⟩⟩

theorem Transports.exists_coins [Complete F] {e : SitedFieldEmbedding K F} (T : Transports e) {A : I → Set Site} {μ : I → ℝ} (a : ∀ j, (A j).Countable)
    (d : Pairwise fun j l => Disjoint (A j) (A l)) (m : ∀ j, 0 < μ j ∧ μ j ≤ 1) (p : P.Countable) (off : ∀ j, Disjoint P (A j)) (r : R.Countable)
    {s : Set (F.Sub ι)} (c : s.Countable) (t : ∀ X ∈ s, tame e P X) :
    ∃ (C : CoinSiteAssignment T.k I) (P' : Set Site), C.sites = A ∧ C.μ = μ ∧ (∀ j, Disjoint (C.spare j) R) ∧ P'.Countable ∧ Disjoint P' C.all ∧ P' ∩ R ⊆ P ∧
      ∀ X ∈ s, ∀ S, (∀ j ∉ S, On (A j)ᶜ X) → (C.map (e.comp T.const)).within (C.tame (e.comp T.const) P') S X := by
  have h : tame e P ≤ often (large Site) fun Z => ⨅ U : {U : Set Site // U.Countable ∧ U.Infinite ∧ Disjoint Z U}, Descent.plain (e.comp T.const) (On (P ∪ U)ᶜ) (P ∪ U) :=
    sInf_le ⟨closed_often _ fun _ => Class.closed_iInf fun _ => closed_plain,
      fun _ _ _ o => .of_forall fun _ => Class.iInf_apply.2 fun _ => plain_of_on (On.inl o),
      fun _ _ X o => (large_on X).mono fun Z z => Class.iInf_apply.2 fun ⟨U, c, i, d⟩ => T.plain (p.union c) (i.mono Set.subset_union_right)
        (On.mono (On.inter o z) (by clear * - d; grind))⟩
  obtain ⟨Z, cZ, h, zR, zA⟩ := exists_large (((eventually_countable_ball c).2 fun X m => h (t X m)).and
    ((large_subset r).and (eventually_all.2 fun j => large_subset (a j))))
  obtain ⟨U, sub, cU, iU⟩ := Set.Infinite.exists_subset_countable_infinite (s := Zᶜ) fun f => Set.not_countable_univ (by simpa using cZ.union f.countable)
  obtain ⟨Y, cY, h⟩ := exists_large <| (eventually_countable_ball c).2 fun X m =>
    plain_eventually (R := fun Y : Set (Σ n, T.k.Sub (Fin n)) => sInf {Q : Class T.k | ∀ y ∈ Y, Q y.2} ⊓ On (P ∪ U)ᶜ)
      (Class.iInf_apply.1 (h X m) ⟨U, cU, iU, Set.subset_compl_iff_disjoint_left.1 sub⟩) fun ι _ Y o =>
      (large_subset (Set.countable_singleton ⟨_, Y.reindex (Finite.equivFin ι)⟩)).mono fun _ m => ⟨fun Q q => by
        convert Q.reindex (e := (Finite.equivFin ι).symm) (q _ (m rfl)); ext; simp, o⟩
  obtain ⟨y, all⟩ := (@Set.countable_iff_exists_subset_range _ ⟨⟨0, ⊤⟩⟩ Y).1 cY
  obtain ⟨C, rfl, rfl, spare, fits⟩ := exists_fitting a d m (r.union (p.union cU)) y
  have dP : Disjoint (P ∪ U) C.all := Set.disjoint_iUnion_right.2 fun j => .union_right
    ((off j).union_left ((Set.subset_compl_iff_disjoint_right.1 sub).mono_right (zA j))) ((spare j).mono_right Set.subset_union_right).symm
  refine ⟨C, P ∪ U, rfl, rfl, fun j => (spare j).mono_right Set.subset_union_left, p.union cU, dP, fun s m => m.1.resolve_right (sub · (zR m.2)), fun X m S o => ?_⟩
  have x : C.tame (e.comp T.const) (P ∪ U) X :=
    plain_mono (fun _ _ _ h => by exact ⟨h.1 (C.cls _) fun _ m => (all m).elim fun n e => e ▸ fits n, h.2⟩) le_rfl (h X m)
  refine ⟨(CoinSiteAssignment.cls_iff _).2 fun j => ⟨plain_le (Q := C.cls .univ ⊓ On (P ∪ U)ᶜ) (R := (C.map (e.comp T.const)).fits j) ((On.closed _).inf ?_) (fun _ _ _ o => CoinSiteAssignment.fits_of_off _
    (On.mono o (dP.mono_right (C.subset_all j)).subset_compl_right)) (fun _ _ _ y => ((CoinSiteAssignment.cls_iff _).1 (CoinSiteAssignment.cls_map y.1 _) j).1) x, o j⟩, x⟩
  obtain ⟨φ, k⟩ := Hall.exists_emb ((C.map (e.comp T.const)).packing j)
  intro ι _; simp only [turned, k]; exact (On.closed _).image φ ι

end SteinbergForms.Descent
