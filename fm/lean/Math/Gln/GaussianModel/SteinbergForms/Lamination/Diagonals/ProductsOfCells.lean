import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ThickEdgeKernels
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.Frames

noncomputable section

namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal
open GaussianFoundations.Galois

theorem Diag.iInf_biSup_of_on {K : Lin} [Tensor K] [Complete K] {ι I : Type} [Nonempty I] {S : ι → Set Site}
    (d : Pairwise fun a b => Disjoint (S a) (S b)) {X : ι → I → K.Sub Unit} (o : ∀ a k, On (S a) (X a k)) (E : Finset ι) :
    ⨅ c : ι → I, ⨆ a ∈ E, X a (c a) = ⨆ a ∈ E, ⨅ k, X a k := by
  classical
  refine le_antisymm ?_ (le_iInf fun c => iSup₂_mono fun a _ => iInf_le ..)
  induction E using Finset.induction with
  | empty => simp
  | insert a E n i =>
    have k (c : ι → I) : On (S a)ᶜ (⨆ b ∈ E, X b (c b)) :=
      on_iSup fun b => on_iSup fun m => On.mono (o b _) (d (ne_of_mem_of_not_mem m n)).subset_compl_right
    grw [Finset.iSup_insert, ← i]
    rw [iInf_sup_of_indep fun j => On.indep (o a j) (on_iInf k) disjoint_compl_right]
    refine le_iInf fun j => ?_
    rw [sup_comm, iInf_sup_of_indep fun c => On.indep (k c) (o a j) disjoint_compl_left]
    refine le_iInf fun c => iInf_le_of_le (update c a j) ?_
    rw [Finset.iSup_insert, update_self, sup_comm]
    gcongr with b m; rw [update_of_ne (ne_of_mem_of_not_mem m n)]

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι : Type} [Fintype V] [DecidableEq V]

namespace Diag

def leaves (x : LeafGroup × Hs₂) (ψ : Cell 𝔾) (c : D'ˣ × Width) : Set LeafGroup := {g | (shift x.1 g c.1, c.2) ∈ ψ}

theorem measurable_leaves (x ψ c) : MeasurableSet (leaves x ψ c) :=
  (ψ.isOpen.preimage ((continuous_shift continuous_const continuous_id c.1).prodMk continuous_const)).measurableSet

abbrev boxPoly (x : LeafGroup × Hs₂) (c : D'ˣ × Width) : σ → (Hs₂ → Cl) → Hs₂ → Cl := both Slot.pi (fun j _ => (unitMat c.1 • x.2) j) c.2 0

theorem isBox_leaf (y : Hs₂) : IsBox Slot.pi (fun j _ => y j) fun j (z : Hs₂) => gap (y j) (z j) := ⟨Cells.isAxis_point y, by simp +contextual⟩

theorem cellKer_eq (L : Cuts K Hs₂ LeafGroup) (x : LeafGroup × Hs₂) (ψ : Cell 𝔾) :
    cellKer L (place x.1 x.2) (SetLike.coe ψ) = ⨅ c, LinearMap.ker (L.only (leaves x ψ c) * L.app (boxPoly x c)) := by
  ext s
  simp only [mem_cellKer, Submodule.mem_iInf, ← (isBox_leaf _).comap_eq (measurable_leaves ..), Submodule.mem_comap]
  have e (δ g) : onLeaf (toTranslationGroup δ * LeafGroup.toTranslationGroup x.1) g = shift x.1 g δ := (mul_assoc ..).symm
  refine ⟨fun h c => h (toTranslationGroup c.1 * LeafGroup.toTranslationGroup x.1) (unitMat c.1 • x.2) (by simp [place, mul_smul, point_smul]) _ _ (measurable_leaves ..)
    fun g k => by rwa [e], fun h u z k t Z o l => ?_⟩
  obtain ⟨δ, rfl, rfl⟩ := smul_place_eq_iff (g' := 1) (z' := z) |>.1 (k.trans (by simp [place]))
  have := only_mem_boxIdeal o (h (δ, t))
  rwa [only_only o (measurable_leaves ..), Set.inter_eq_left.2 fun g k => ?_] at this
  have := l g k
  rwa [shift, map_one, inv_one, one_mul, e] at this

theorem onFactor_boxPoly (a : V) (x c) : (fun i : σ => onFactor (P := fun _ => Hs₂) a (boxPoly x c i)) = atPoint a (unitMat c.1 • x.2) c.2 0 := by
  ext; simp [onFactor, both, Slot.poly, Slot.pi]

theorem measurable_forall (l : List V) {Z : V → Set LeafGroup} (h : ∀ a, MeasurableSet (Z a)) : MeasurableSet {g : V → LeafGroup | ∀ a ∈ l, g a ∈ Z a} :=
  MeasurableSet.pi (s := {a | a ∈ l}) (Set.to_countable _) fun a _ => h a

variable (T : DisjointFramings K V) (x : V → LeafGroup × Hs₂) (ψ : V → Cell 𝔾)

def boxJets (l : List V) (c : V → D'ˣ × Width) : T.label.End :=
  (l.reverse.map fun a => T.label.only (eval a ⁻¹' leaves (x a) (ψ a) (c a)) * T.label.app fun i => onFactor a (boxPoly (x a) (c a) i)).prod

theorem boxJets_eq_zero {l : List V} (n : l.Nodup) (c) {s} (e : T.label.only .univ s = s) : boxJets T x ψ l c s = 0 ↔
    T.label.only {g | ∀ a ∈ l, g a ∈ leaves (x a) (ψ a) (c a)} s ∈ ⨆ a ∈ l, T.label.boxIdeal (Edge.dist ⟨.inr (x a), a⟩ (c a).1) (c a).2 := by
  induction l generalizing s with
  | nil => simp [boxJets, e]
  | cons a l ih =>
    rw [List.nodup_cons] at n
    have b := isBox_point a (unitMat (c a).1 • (x a).2)
    have o : MeasurableSet (eval a ⁻¹' leaves (x a) (ψ a) (c a) : Set (V → LeafGroup)) := measurable_pi_apply a (measurable_leaves ..)
    have p (l) := measurable_forall l fun a => measurable_leaves (x a) (ψ a) (c a)
    rw [boxJets, List.reverse_cons, List.map_append, List.prod_append, Module.End.mul_apply, ← boxJets, List.map_singleton, List.prod_singleton,
      Module.End.mul_apply, ih n.2 (only_univ_cut o _), only_only (p l) o, onFactor_boxPoly, only_app _ (b.isOper ..),
      ← b.mem_sup_iff (fun s k => map_mem_biSup _ k fun v k s r => mem_biSup v k (b.app_mem r (by simp) (by
        simp [Edge.dist, Edge.base, ne_of_mem_of_not_mem k n.1]) _ _)) (only_univ_cut ((p l).inter o) s)]
    simp only [List.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, forall_eq_or_imp]; rw [Set.inter_comm]; rfl

theorem sub_boxJets {l : List V} (n : l.Nodup) :
    T.source.sub (⨅ c, LinearMap.ker (boxJets T x ψ l c)) = T.source.space ⊓ ⨆ a ∈ l, (T a).frame.K (place (x a).1 (x a).2) (ψ a) := by
  let X (a c) := (T a).source.sub (LinearMap.ker ((T a).label.only (leaves (x a) (ψ a) c) * (T a).label.app (boxPoly (x a) c)))
  have k (a) : (T a).frame.K (place (x a).1 (x a).2) (ψ a) = ⨅ c, X a c := by
    rw [Framing.frame_K, cellKer_eq, Label.Source.sub_iInf _ fun _ => .ker _, inf_iInf]; simp [X, Label.Source.sub_le]
  have d := iInf_biSup_of_on T.disjoint (X := X) (fun a p => (T a).source.on_sub_ker_app (measurable_leaves ..) ((isBox_leaf _).isOper ..)) l.toFinset
  simp only [List.mem_toFinset, ← k] at d
  rw [T.source.sub_iInf fun _ => .ker _, ← d, inf_iInf, inf_iInf]
  exact iInf_congr fun c => (inf_eq_right.2 (T.source.sub_le _)).trans <|
    (Label.Source.sub_ker_prod (fun a => (T a).source) T.disjoint (List.nodup_reverse.2 n) (fun a _ => measurable_leaves (x a) (ψ a) (c a))
    fun a _ => (isBox_leaf (unitMat (c a).1 • (x a).2)).isOper (c a).2 0).trans (congrArg _ (by simp only [List.mem_reverse]; rfl))

end Diag

namespace DisjointFramings
open Diag
variable (T : DisjointFramings K V)

theorem space_eq : T.source.space = ⨅ a, (T a).source.space := Label.Source.space_pi ..

theorem space_le (a) : T.source.space ≤ (T a).source.space := T.space_eq ▸ iInf_le ..

theorem sub_jointKer_cells {v : ι → V} (h : Injective v) (x : ι → LeafGroup × Hs₂) (ψ : ι → Cell 𝔾) :
    T.source.sub (jointKer T.label.toCuts (fun k => ⟨.inr (x k), v k⟩) fun k => (SetLike.coe (ψ k))) =
      T.source.space ⊓ ⨆ k, (T (v k)).frame.K (place (x k).1 (x k).2) (ψ k) := by
  obtain ⟨x, rfl⟩ := h.surjective_comp_right x
  obtain ⟨ψ, rfl⟩ := h.surjective_comp_right ψ
  obtain ⟨l, n, r⟩ : ∃ l : List V, l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ Set.range v := ⟨_, (Set.range v).toFinite.toFinset.nodup_toList, by simp⟩
  refine .trans ?_ ((sub_boxJets T x ψ n).trans (by simp only [r, iSup_range, comp_apply]))
  rw [← T.source.sub_sections_inf, eq_comm, ← T.source.sub_sections_inf]
  refine congrArg _ (Submodule.ext fun s => and_congr_right fun k => ?_)
  simp only [SetLike.mem_coe, jointKer, Submodule.mem_iInf, LinearMap.mem_ker, boxJets_eq_zero T x ψ n _ (Label.mem_sections.1 k).1, Submodule.mem_comap]
  have p (c : V → _) := measurable_forall l fun a => measurable_leaves (x a) (ψ a) (c a)
  simp only [r, iSup_range, Set.forall_mem_range] at p ⊢
  refine ⟨fun k δ t Z z l => ?_, fun k c => k (fun k => (c (v k)).1) (fun k => (c (v k)).2) _ (p c) fun _ => id⟩
  obtain ⟨δ, rfl⟩ := h.surjective_comp_right δ
  obtain ⟨t, rfl⟩ := h.surjective_comp_right t
  have := only_mem_iSup (fun _ _ => only_mem_boxIdeal z) _ (k fun a => (δ a, t a))
  rwa [only_only z (p fun a => (δ a, t a)), Set.inter_eq_left.2 (by exact l)] at this

theorem sub_ker_cell (x v) (ψ : Cell 𝔾) :
    T.source.sub (Edge.ker ⟨.inr x, v⟩ T.label.toCuts (SetLike.coe ψ)) = T.source.space ⊓ (T v).frame.K (place x.1 x.2) ψ := by
  refine .trans (congrArg _ (Submodule.ext fun s => ?_))
    ((T.sub_jointKer_cells (injective_of_subsingleton fun _ : Unit => v) (fun _ => x) fun _ => ψ).trans (by rw [iSup_const]))
  simp only [Edge.mem_ker, jointKer, Submodule.mem_iInf, iSup_unique, Unique.forall_iff]
  exact ⟨fun h _ _ => h _ _, fun h δ t => h (fun _ => δ) fun _ => t⟩

theorem sub_pairKer {a b} (n : a ≠ b) (x A B) :
    T.source.sub (pairKer T.label.toCuts a b x A B) = T.source.space ⊓ (T a).frame.box (T b).frame (place x.1 x.2) A B := by
  have k {A B S S' : K.Sub Unit} (p : A ≤ S) (q : B ≤ S') : A ⊓ S' ⊔ S ⊓ B = S ⊓ S' ⊓ (A ⊔ B) := by
    rw [inf_right_comm, inf_comm S (A ⊔ B), sup_inf_assoc_of_le _ p, sup_comm A, sup_inf_assoc_of_le _ (inf_le_left.trans q), sup_comm, inf_comm]
  rw [Frame.box, k (Frame.K_le ..) (Frame.K_le ..), ← inf_assoc, inf_eq_left (a := T.source.space) |>.2 (by exact le_inf (T.space_le a) (T.space_le b)), pairKer,
    T.sub_jointKer_cells (by simpa using n.symm), iSup_bool_eq]; rfl

end DisjointFramings
end SteinbergForms.Lam
