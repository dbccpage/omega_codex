import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Kernels
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Main

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half MeasureTheory Function Filter Topology

theorem iInf_biSup_of_on {K : Lin} [Tensor K] [Complete K] {ι : Type} {I : ι → Type} [∀ a, Nonempty (I a)] {S : ι → Set Site}
    (d : Pairwise fun a b => Disjoint (S a) (S b)) {X : ∀ a, I a → K.Sub Unit} (o : ∀ a k, On (S a) (X a k)) (F : Finset ι) :
    ⨅ c : ∀ a, I a, ⨆ a ∈ F, X a (c a) = ⨆ a ∈ F, ⨅ k, X a k := by
  classical
  refine le_antisymm ?_ (le_iInf fun c => iSup₂_mono fun a _ => iInf_le ..)
  induction F using Finset.induction with
  | empty => simp
  | insert a F n i =>
    have k (c : ∀ a, I a) : On (S a)ᶜ (⨆ b ∈ F, X b (c b)) :=
      on_iSup fun b => on_iSup fun m => On.mono (o b _) (d (ne_of_mem_of_not_mem m n)).subset_compl_right
    grw [Finset.iSup_insert, ← i]
    rw [iInf_sup_of_indep fun j => On.indep (o a j) (on_iInf k) disjoint_compl_right]
    refine le_iInf fun j => ?_
    rw [sup_comm, iInf_sup_of_indep fun c => On.indep (k c) (o a j) disjoint_compl_left]
    refine le_iInf fun c => iInf_le_of_le (update c a j) ?_
    rw [Finset.iSup_insert, update_self, sup_comm]
    gcongr with b m; rw [update_of_ne (ne_of_mem_of_not_mem m n)]

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι}

namespace DisjointFramings

variable (T : DisjointFramings K ι)

theorem space_eq : T.source.space = ⨅ a, (T a).source.space := Label.Source.space_pi ..

theorem space_le (a) : T.source.space ≤ (T a).source.space := T.space_eq ▸ iInf_le ..

theorem sub_boxKer {F : List ι} (n : F.Nodup) (x A) :
    T.source.sub (T.label.boxKer F x A) = T.source.space ⊓ ⨆ a ∈ F, (T a).source.sub ((T a).label.cellKer (x a) (A a)) := by
  let I (a) := {p : Set G × Hs × ℝ // a ∈ F → OnCell (x a) (A a) p.1 p.2.1 p.2.2}
  have N (a) : Nonempty (I a) := let ⟨u, z, e⟩ := exists_smul_point (x a); ⟨(∅, z, 0), fun _ => ⟨.empty, u⁻¹, by simp [← e]⟩⟩
  let X (a) (p : I a) := ⨆ _ : a ∈ F, (T a).source.sub (LinearMap.ker ((T a).label.jetsOn p.1.1 p.1.2.1 p.1.2.2))
  have e : T.label.boxKer F x A = ⨅ c : ∀ a, I a, LinearMap.ker (F.map fun a => T.label.pointJets a (c a).1.1 (c a).1.2.1 (c a).1.2.2).prod := by
    ext s; rw [Cuts.mem_boxKer, Submodule.mem_iInf]
    exact ⟨fun h c => h _ _ _ fun a => (c a).2, fun h Z y t k => h fun a => ⟨(Z a, y a, t a), k a⟩⟩
  have k (a) (m : a ∈ F) : (T a).source.sub ((T a).label.cellKer (x a) (A a)) = ⨅ p, X a p := by
    have : (T a).label.cellKer (x a) (A a) = ⨅ p : I a, LinearMap.ker ((T a).label.jetsOn p.1.1 p.1.2.1 p.1.2.2) := by
      ext s; rw [Cuts.mem_cellKer, Submodule.mem_iInf]
      exact ⟨fun h p => let ⟨m, u, e, l⟩ := p.2 m; h u _ e _ _ m l, fun h u z e t Z m l => h ⟨(Z, z, t), fun _ => ⟨m, u, e, l⟩⟩⟩
    rw [this, Label.Source.sub_iInf _ fun _ => .ker _, inf_iInf]; simp [X, m, Label.Source.sub_le]
  have d := iInf_biSup_of_on T.disjoint (X := X)
    (fun a p => on_iSup fun m => (T a).source.on_sub_ker_app (p.2 m).1 (isOper_taylorPoly (.expo _) _)) F.toFinset
  simp only [List.mem_toFinset] at d
  rw [e, T.source.sub_iInf fun _ => .ker _, biSup_congr k, ← d, inf_iInf, inf_iInf]
  exact iInf_congr fun c => (inf_eq_right.2 (T.source.sub_le _)).trans <|
    (Label.Source.sub_ker_prod (fun a => (T a).source) T.disjoint n (fun a m => ((c a).2 m).1)
    fun a _ => isOper_taylorPoly (.expo (c a).1.2.2) (c a).1.2.1).trans (congrArg _ (biSup_congr fun a m => (iSup_pos (f := fun _ => _) m).symm))

end DisjointFramings

end SteinbergRankThree.Lam
