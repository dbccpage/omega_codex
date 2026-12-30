import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Cancellation.Quotients
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.LimitTerms
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.FlatRoots

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι Λ : Type} [DecidableEq ι]
  {W : Windows v ι Λ} {𝓛 : LeafFamily v} {β : Profile G} {u : ℕ → ℝ} {M : ℕ → Sheaves v ι Λ} {a : Λ} {t : Finset ι} {X X₀ : ℕ → Ω.Sub Unit}

variable (𝓛 u β M a t X) in
def HasExactLeafNetsOn : Prop := ∀ B : ι → ThinBranchSequence 𝓛 u, (∀ n, ∀ i ∈ t, Disjoint (M n).sites ((B i).b n).sites) →
  (∀ n, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint ((B i).b n).sites ((B j).b n).sites) → ∀ i ∈ t, ∀ A, B i = A → ∀ j, ∀ᶠ n in hyperfilter ℕ,
    Exact (fun d => ((A.b n).leaf j).op (A.k j + d)) (fun d => X n ⊓ ((A.b n).space (A.k + Pi.single j d) ⊓ (t.erase i).inf fun l => ((B l).b n).space (B l).k))
      (fun d => (A.b n).branchRelations (A.k + Pi.single j d) ((M n).frame a i) (u n • β) ⊔ (t.erase i).sup fun l => ((B l).b n).branchRelations (B l).k ((M n).frame a l) (u n • β)) 0

variable [Fintype ι]

theorem HasExactLeafNetsOn.cancel (x : HasExactLeafNetsOn 𝓛 β u M a univ X₀) (z : β ≠ 0) (p : ∀ n, 0 < u n) (e : ∀ᶠ n in hyperfilter ℕ, ∃ Y ≠ ⊥, X₀ n = X n ⊓ Y ∧
    On (⋃ i ∈ t, ((M n).frame a i).sites) (X n) ∧ On (⋃ i ∉ t, ((M n).frame a i).sites) Y) : HasExactLeafNetsOn 𝓛 β u M a t X := by
  rintro B off dis i mem _ rfl j
  choose L l dL using fun n => v.exists_frames_off ((M n).countable.union (Set.countable_iUnion fun i => ((B i).b n).countable)) fun _ : ι => p n
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at l
  have ex (i) : ∃ C : ThinBranchSequence 𝓛 u, ∀ n, (C.b n).sites = (L n i).sites ∧ (C.b n).space C.k = (L n i).space ∧ ∀ T ψ, (C.b n).branchRelations C.k T ψ = (L n i).D T ψ :=
    ⟨⟨0, fun n => ⟨L n i, nofun, nofun, (l n i).1, nofun, nofun, nofun, nofun⟩, ⟨fun n => (l n i).2.1, nofun, nofun, nofun, nofun⟩, 0⟩,
      by simp [Branch.sites, Branch.space, Branch.branchRelations, Stars.spaces, Stars.starRelations₂]⟩
  choose C c using ex
  obtain ⟨B', old, new⟩ : ∃ B' : ι → ThinBranchSequence 𝓛 u, (∀ i ∈ t, B' i = B i) ∧ ∀ i ∉ t, B' i = C i := ⟨t.piecewise B C, by simp +contextual⟩
  have si (n i) : ((B' i).b n).sites = if i ∈ t then ((B i).b n).sites else (L n i).sites := by split; exacts [by rw [old i ‹_›], by rw [new i ‹_›, (c i n).1]]
  filter_upwards [e, x B' (by simp only [si]; grind [Disjoint.symm]) (by simp only [si, Pairwise] at dL ⊢; grind [Disjoint.symm]) i (mem_univ _) _ (old i mem) j]
    with n ⟨Y, ne, eq, o, o'⟩ x
  have split : univ.erase i = t.erase i ∪ tᶜ := by ext; simp; grind
  let R := ⋃ i ∈ t, ((M n).frame a i).sites ∪ ((B i).b n).sites
  have sub {i} (m : i ∈ t) : ((M n).frame a i).sites ⊆ R ∧ ((B i).b n).sites ⊆ R := Set.union_subset_iff.1 fun _ s => Set.mem_biUnion m s
  have space {i} (m : i ∈ t) (k) := On.mono (((B i).b n).on_space k) (sub m).2
  have ties {i} (m : i ∈ t) (k) : On R (((B i).b n).branchRelations k ((M n).frame a i) (u n • β)) := Class.sup _
    (On.mono (Frame.on_D ..) (Set.union_subset ((Branch.root_le _).trans (sub m).2) (sub m).1)) (On.mono (Branch.on_inner ..) (sub m).2)
  have dF (i j) := (l n i).2.2.1.mono_right ((M n).sites_le a j)
  have bare (i) : Disjoint R (L n i).sites := Set.disjoint_iUnion₂_left.2 fun j _ => ((dF i j).union_right ((l n i).2.2.2 j)).symm
  have frame (i) (k : i ∉ t) : Disjoint R ((M n).frame a i).sites := Set.disjoint_iUnion₂_left.2 fun j m =>
    ((M n).disjoint a (ne_of_mem_of_not_mem m k)).union_left ((off n j m).symm.mono_right ((M n).sites_le a i))
  refine Exact.cancel (R := R) (x.of_eq le_rfl (fun _ _ => rfl) (fun d _ => ?_) fun d _ => ?_)
    (fun _ _ => On.mono (Leaf.on_op ..) ((Branch.leaf_le _ j).trans (sub mem).2))
    (fun _ => Class.inf _ (On.mono o (Set.iUnion₂_subset fun _ m => (sub m).1)) (Class.inf _ (space mem _) (Class.finsetInf _ fun _ m => space (mem_of_mem_erase m) _)))
    (fun _ => Class.sup _ (ties mem _) (Class.finsetSup _ fun _ m => ties (mem_of_mem_erase m) _))
    (Class.inf _ (On.compl o' (Set.disjoint_iUnion₂_right.2 frame)) (Class.finsetInf _ fun i _ => On.compl (L n i).on_space (bare i)))
    (Class.finsetSup _ fun i m => On.compl (Frame.on_D ..) ((bare i).union_right (frame i (mem_compl.1 m))))
    (not_inf_le_D (ψ := u n • β) (fun i => v.subset ((M n).mem a i)) (fun i => v.subset (l n i).1) ?_ dF ((M n).disjoint a) (dL n)
      (fun i => On.compl o' (Set.disjoint_iUnion₂_right.2 fun j _ => dF i j)) ne tᶜ)
  · simp only [eq, split, inf_union, inf_assoc, inf_left_comm Y, inf_comm Y]
    congr 3; exacts [inf_congr rfl fun k m => by rw [old k (mem_of_mem_erase m)], congrArg (· ⊓ Y) (inf_congr rfl fun k m => by rw [new k (mem_compl.1 m), (c k n).2.1])]
  · simp only [split, sup_union, sup_assoc]
    congr 2; exacts [sup_congr rfl fun k m => by rw [old k (mem_of_mem_erase m)], sup_congr rfl fun k m => by rw [new k (mem_compl.1 m), (c k n).2.2]]
  · rw [← Divisor.area_pos] at z ⊢; simpa [(p n).le] using mul_pos (pow_pos (p n) 2) z

theorem Windows.HasExactLeafNets.leafyOn (x : W.HasExactLeafNets 𝓛) : ∀ᶠ β in thin G, ∀ a ∈ W.good, ∀ᶠ D in atTop, ∀ {u}, Tendsto u (hyperfilter ℕ) atTop →
    HasExactLeafNetsOn 𝓛 β u (fun n => W.sheaves D (u n)) a univ fun n => (W.sheaves D (u n)).space a := by
  refine x.exact.mono fun β x a m => (x a m).mono fun D x u top => ?_
  rintro B off dis i - _ rfl j
  obtain ⟨C, N, m, x⟩ := x fun i => (B i).I
  filter_upwards [top.eventually x, eventually_all.2 fun i => ((B i).thin.peaks C).and (eventually_all.2 fun j =>
    ((B i).thin.start j).choose_spec.and ((((B i).thin.long j).eventually_ge_atTop ((B i).k j + 𝓛.h)).and ((B i).thin.thin j m)))] with n x y
  refine (x (fun i => (B i).b n) ⟨fun i => (B i).thin.root n, fun i j => ((y i).2 j).2.2, fun i j => ((y i).1.1 j).trans ((y i).2 j).1.1,
    fun i => (off n i (mem_univ _)).symm, fun i j => dis n i (mem_univ _) j (mem_univ _)⟩ _ (fun i j => ((y i).2 j).2.1) i j).of_eq le_rfl (fun _ _ => rfl)
      (fun d _ => ?_) fun d _ => ?_
  · rw [Sheaves.forest, iInf_split_single _ i]; simp +contextual [Finset.inf_eq_iInf]
  · rw [Sheaves.sheafRelations, iSup_split_single _ i]; simp +contextual [Finset.sup_eq_iSup]

theorem Windows.HasExactLeafNets.frames (x : W.HasExactLeafNets 𝓛) : ∀ᶠ β in thin G, ∀ a ∈ W.good, ∀ᶠ D in atTop, ∀ {u : ℕ → ℝ}, (∀ n, 1 ≤ u n) → Tendsto u (hyperfilter ℕ) atTop → ∀ t,
    HasExactLeafNetsOn 𝓛 β u (fun n => W.sheaves D (u n)) a t fun n => t.inf fun i => ((W.sheaves D (u n)).frame a i).space := by
  filter_upwards [x.leafyOn, thin_ne_zero] with β y z a m
  obtain ⟨b, m, e⟩ := x.whole a m
  filter_upwards [y b m, e] with D y e u p top t
  refine HasExactLeafNetsOn.cancel (X₀ := fun n => ⨅ i, ((W.sheaves D (u n)).frame a i).space) (fun B off dis i m A eq j => ?_) z (fun n => one_pos.trans_le (p n))
    (.of_forall fun n => ⟨_, finsetInf_ne_bot ((W.sheaves D (u n)).disjoint a) (fun _ => Frame.on_space _) (fun _ => Frame.space_ne_bot _) tᶜ,
      by rw [← inf_union, union_compl, inf_univ_eq_iInf], ?_, ?_⟩)
  · filter_upwards [y top B off dis i m A eq j, top.eventually e] with n y e
    simpa only [e] using y
  all_goals exact Class.finsetInf _ fun i m => On.mono (Frame.on_space _) fun _ s => Set.mem_iUnion₂.2 ⟨i, by simpa using m, s⟩

end SteinbergRankThree.Picard.Modules
