import Gln.GaussianModel.Foundations.CompactLieGroups.Basic

noncomputable section
namespace GaussianFoundations.Lie
open Filter Topology Set Function Subgroup
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {S : Subgroup G}

theorem Exp_mem_component (X : Alg G) : Exp X ∈ connectedComponentOfOne G :=
  (isPreconnected_range continuous_Exp).subset_connectedComponent ⟨0, Exp_zero⟩ ⟨X, rfl⟩

variable (G) in
theorem isOpen_component : IsOpen (connectedComponentOfOne G : Set G) := isOpen_of_Exp_mem Exp_mem_component

instance finite_components : Finite (G ⧸ connectedComponentOfOne G) := quotient_finite_of_isOpen _ (isOpen_component G)

theorem relIndex_Exp (k : IsClosed (S : Set G)) : (Subgroup.closure (Exp '' (subAlg S).toSubmodule)).relIndex S ≠ 0 := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 k.isCompact
  refine index_ne_zero_iff_finite.2 (quotient_finite_of_isOpen _ (isOpen_of_mem_nhds _ (g := 1) ?_))
  filter_upwards [(continuous_subtype_val.tendsto (1 : S)).eventually ((Log_mem_subAlg S).and Exp_Log)] with g h
  exact Subgroup.subset_closure ⟨_, h.1 g.2, h.2⟩

theorem wellFounded_closed : WellFounded fun S T : Subgroup G => IsClosed (S : Set G) ∧ IsClosed (T : Set G) ∧ S < T := by
  refine Subrelation.wf (fun {S T} ⟨s, t, l⟩ => ?_) (InvImage.wf (fun S : Subgroup G =>
    toLex (Module.finrank ℝ (subAlg S).toSubmodule, (Subgroup.closure (Exp '' (subAlg S).toSubmodule)).relIndex S)) wellFounded_lt)
  have m : (subAlg S).toSubmodule ≤ (subAlg T).toSubmodule := subAlg_mono l.le
  refine Prod.Lex.toLex_lt_toLex'.2 ⟨Submodule.finrank_mono m, fun e => ?_⟩
  have n := relIndex_Exp t
  have h := relIndex_mul_relIndex (.closure (Exp '' (subAlg S).toSubmodule)) S T
    ((closure_le _).2 (image_subset_iff.2 fun _ => Exp_mem s)) l.le
  dsimp only at e ⊢
  rw [← Submodule.eq_of_le_of_finrank_eq m e, ← h] at n ⊢
  have := mt relIndex_eq_one.1 l.not_ge
  rw [mul_ne_zero_iff] at n
  exact lt_mul_of_one_lt_right (by omega) (by omega)

theorem exists_minimal {P : Subgroup G → Prop} (k : ∀ S, P S → IsClosed (S : Set G)) (h : P S) : ∃ S, Minimal P S :=
  have ⟨S, s, h⟩ := wellFounded_closed.has_min {S | P S} ⟨S, h⟩
  ⟨S, minimal_iff_forall_lt.2 ⟨s, fun T l t => h T t ⟨k T t, k S s, l⟩⟩⟩

instance instWellFoundedLTClosedSubgroup : WellFoundedLT (ClosedSubgroup G) :=
  (InvImage.wf ClosedSubgroup.toSubgroup (wellFounded_closed (G := G))).mono fun S T l => ⟨S.isClosed', T.isClosed', l⟩

theorem exists_least {ι : Type*} [Nonempty ι] (S : ι → Subgroup G) (k : ∀ i, IsClosed (S i : Set G)) (d : Directed (· ≥ ·) S) :
    ∃ i, ∀ j, S i ≤ S j := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := exists_minimal (P := (· ∈ range S)) (forall_mem_range.2 k) ⟨Classical.arbitrary ι, rfl⟩
  exact ⟨i, fun j => have ⟨l, a, b⟩ := d i j; (h ⟨l, rfl⟩ a).trans b⟩

theorem exists_finset_inf {ι : Type*} (S : ι → Subgroup G) (k : ∀ i, IsClosed (S i : Set G)) :
    ∃ s : Finset ι, ∀ g, (∀ i ∈ s, g ∈ S i) → ∀ i, g ∈ S i := by
  obtain ⟨s, h⟩ := exists_least (fun s : Finset ι => ⨅ i ∈ s, S i) (fun s => by simpa using isClosed_biInter (s := (s : Set ι)) fun i _ => k i)
    (Antitone.directed_ge fun _ _ h => biInf_mono h)
  exact ⟨s, fun g m i => by simpa using @h {i} g (by simpa [mem_iInf])⟩

theorem map_eq_of_le (f : G →* G) (c : Continuous f) (i : Injective f) (k : IsClosed (S : Set G)) (h : S.map f ≤ S) : S.map f = S := by
  induction S using (wellFounded_closed (G := G)).induction with | _ S ih
  have k' : IsClosed (S.map f : Set G) := c.isClosedMap _ k
  exact h.eq_or_lt.elim id fun l => Subgroup.map_injective i (ih _ ⟨k', k, l⟩ k' (Subgroup.map_mono h))

theorem conj_mem_iff (k : IsClosed (S : Set G)) {g : G} (h : ∀ s ∈ S, g * s * g⁻¹ ∈ S) {s : G} : g * s * g⁻¹ ∈ S ↔ s ∈ S := by
  nth_rw 1 [← map_eq_of_le (MulAut.conj g).toMonoidHom (IsTopologicalGroup.continuous_conj g) (MulEquiv.injective _) k (Subgroup.map_le_iff_le_comap.2 h)]
  exact mem_map_iff_mem (f := (MulAut.conj g).toMonoidHom) (MulEquiv.injective _)

theorem IsLie.of_surjective {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (f : G →* H) (c : Continuous f)
    (s : Surjective f) : IsLie H := by
  have := s.compactSpace c
  choose K i₁ i₂ i₃ i₄ i₅ π l k o h using fun h : {h : H // 1 ≠ h} => Galois.exists_lie H (compl_singleton_mem_nhds h.2)
  have : ∀ i : {h : H // 1 ≠ h}, IsLie (K i) := fun i => ⟨l i⟩
  obtain ⟨t, m⟩ := exists_finset_inf (fun i => ((π i).comp f).ker) fun i => isClosed_singleton.preimage ((k i).comp c)
  exact .of_family (fun i : t => π i) (fun i => k i) <| s.forall.2 fun g e => by_contra fun n =>
    h ⟨f g, .symm n⟩ _ (m g (fun i m => e ⟨i, m⟩) _) rfl

instance IsLie.quotient [S.Normal] [T2Space (G ⧸ S)] : IsLie (G ⧸ S) :=
  .of_surjective (QuotientGroup.mk' S) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective S)

variable (G) in
theorem exists_finset_dense : ∃ s : Finset G, Dense (Subgroup.closure (s : Set G) : Set G) := by
  obtain ⟨b, e⟩ := Module.Finite.fg_top (R := ℝ) (M := Alg G)
  let s := image2 (fun (t : ℝ) (X : Alg G) => Exp (t • X)) {√2, 1} b
  let T := (Subgroup.closure s).topologicalClosure
  have k : IsClosed (T : Set G) := isClosed_closure
  have : ⊤ ≤ (subAlg T).toSubmodule := e ▸ Submodule.span_le.2 fun X x => (mem_subAlg k).2 <| by
    refine (dense_addSubgroupClosure_pair_iff.2 ((div_one √2).symm ▸ irrational_sqrt_two)).induction (fun t m => ?_)
      (k.preimage (f := fun t : ℝ => Exp (t • X)) (by fun_prop))
    induction m using AddSubgroup.closure_induction with
    | mem t m => exact le_topologicalClosure _ (Subgroup.subset_closure ⟨t, m, X, x, rfl⟩)
    | zero => simp
    | add _ _ _ _ a b => rw [Exp_add_smul]; exact mul_mem a b
    | neg => simpa
  have := T.quotient_finite_of_isOpen (isOpen_of_Exp_mem fun X => Exp_mem k (this trivial))
  obtain ⟨u, e⟩ := ((Finite.image2 _ (toFinite _) b.finite_toSet : s.Finite).union (finite_range fun x : G ⧸ T => x.out)).exists_finset_coe
  refine ⟨u, fun g => show g ∈ (Subgroup.closure (u : Set G)).topologicalClosure from ?_⟩
  obtain ⟨t, h⟩ := QuotientGroup.mk_out_eq_mul T g
  rw [e]
  exact (mul_mem_cancel_right (topologicalClosure_mono (Subgroup.closure_mono subset_union_left) t.2)).1
    (le_topologicalClosure _ (Subgroup.subset_closure (.inr ⟨_, h⟩)))

end GaussianFoundations.Lie
