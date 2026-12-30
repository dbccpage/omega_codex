import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SortedCuspidalProduct
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.LinkedSegments
section
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl ClassEmbedsInProduct Cu IsGenericClass Dat)
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.GenericEmbeddingReordering

theorem exists_sorted {α : Type*} (f : α → ℝ) (l : List α) :
    ∃ l' : List α, l'.Perm l ∧ l'.Pairwise fun a b => f a ≤ f b := by
  classical
  let r : α → α → Prop := fun a b => f a ≤ f b
  have : Std.Total r := ⟨fun a b => le_total (f a) (f b)⟩
  have : IsTrans α r := ⟨fun a b c h k => le_trans h k⟩
  exact ⟨l.insertionSort r, List.perm_insertionSort r l, List.pairwise_insertionSort r l⟩

theorem reord {x : Pt} {ψ : AddChar x.K Circle} {φ : Cl x} (G : GoodPsi x ψ) (gφ : IsGenericClass ψ φ) :
    ∀ (L' A L : List (Cl x)), (∀ c ∈ L, Cu c) → L.Pairwise (fun d c => LocalHarmonicAnalysis.ClassTwistDual.twistClass c 1 ≠ d) → L.Perm L' →
      ClassEmbedsInProduct φ (A ++ L) → ClassEmbedsInProduct φ (A ++ L') := by
  intro L'
  induction L' with
  | nil => intro A L _ _ p e; rwa [p.eq_nil] at e
  | cons c t ih =>
    intro A L cu h p e
    obtain ⟨u, w, rfl⟩ := List.append_of_mem (p.mem_iff.2 List.mem_cons_self)
    have hu : ∀ d ∈ u, Cu d ∧ LocalHarmonicAnalysis.ClassTwistDual.twistClass c 1 ≠ d := fun d hd =>
      ⟨cu d (by simp [hd]), (List.pairwise_append.1 h).2.2 d hd c List.mem_cons_self⟩
    have e1 := LocalHarmonicAnalysis.LinkedSegments.move LocalHarmonicAnalysis.DescendingProductExponents.cuspIrr (fun _ _ _ _ _ => LocalHarmonicAnalysis.DescendingProductExponents.gelfand_kazhdan_generic_dual) G gφ (cu c (by simp)) hu A e
    have sub : (u ++ w).Sublist (u ++ c :: w) := by simp
    simpa using ih (A ++ [c]) (u ++ w) (fun d hd => cu d (sub.subset hd)) (h.sublist sub)
      (List.perm_middle.symm.trans p).cons_inv (by simpa using e1)
end WeightedShifting.GenericEmbeddingReordering
end
end
section
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl ClassEmbedsInProduct Cu IsGenericClass Dat IsQuotientOfProduct₂)
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.GenericUnlinkedSegments

theorem generic_iso_ind_unlinked_segments {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} {ψ : AddChar x.K Circle} (n0 : 0 < n) (g : ρ.Good)
    (G : GoodPsi x ψ) (gn : IsGenericClass ψ (cl ρ)) :
    ∃ (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (Δ : Fin β.r → AutomorphicRepresentationsGL.Sg x.v), AutomorphicRepresentationsGL.IsSegmentQuotientFamily β π Δ ∧
      (∀ i j, ¬ (Δ i).Linked (Δ j)) ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct β π) ρ ∧ LocalHarmonicAnalysis.GeometricLemma.IsStandardList (List.ofFn fun i => cl (π i)) := by
  have Z : AutomorphicRepresentationsGL.UnlinkedSegmentsIrreducible := LocalHarmonicAnalysis.ClassTwistDual.unlinkedSegmentsIrreducible_of_cuspIrr LocalHarmonicAnalysis.DescendingProductExponents.cuspIrr fun _ _ _ _ _ => LocalHarmonicAnalysis.DescendingProductExponents.gelfand_kazhdan_generic_dual
  obtain ⟨l0, a0, b0⟩ := LocalHarmonicAnalysis.LinkedSegments.unl _ (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (φ := cl ρ) (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simpa))
  choose Q hQ using fun Δ : AutomorphicRepresentationsGL.Sg x.v => AutomorphicRepresentationsGL.ZelevinskyClassification.seg_ex (k := Δ.k) Δ.sc rfl
  obtain ⟨l, p, s⟩ := WeightedShifting.GenericEmbeddingReordering.exists_sorted (fun Δ => LocalHarmonicAnalysis.GeometricLemma.nx (cl (Q Δ))) l0
  have a : (l.map fun Δ => (LocalHarmonicAnalysis.LinkedSegments.pts Δ : Multiset (Cl x))).sum = LocalHarmonicAnalysis.LinkedSegments.supp (cl ρ) := by
    rw [← a0]; exact (p.map _).sum_eq
  have b : l.Pairwise fun a b => ¬ a.Linked b :=
    (p.pairwise_iff fun k h => k ⟨h.2.1, h.1, h.2.2.imp fun _ h d τ => (h d τ).trans or_comm⟩).2 b0
  have sd : LocalHarmonicAnalysis.GeometricLemma.IsStandardList (l.map fun Δ => cl (Q Δ)) :=
    ⟨List.forall_mem_map.2 fun Δ _ => ⟨_, _, _, _, _, _, hQ Δ, rfl, rfl⟩, List.pairwise_map.2 s⟩
  obtain ⟨β, π, d⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat (L := l.map fun Δ => cl (Q Δ)) (List.forall_mem_map.2 fun Δ _ => by
    rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (hQ Δ).2.1, Fintype.card_fin]; exact LocalHarmonicAnalysis.DescendingProductExponents.seg_pos (hQ Δ)) rfl
  rw [← d.2] at sd
  generalize (List.map LocalHarmonicAnalysis.LinkedSegments.dm _).sum = N at β π d sd
  obtain ⟨Δ, rfl, e⟩ := d.fn
  have q : AutomorphicRepresentationsGL.IsSegmentQuotientFamily β π Δ := fun i => LocalHarmonicAnalysis.LinkedSegments.seg_cl (hQ _) (e i).symm
  have u : ∀ i j, ¬ (Δ i).Linked (Δ j) := fun i j k => by
    rcases lt_trichotomy i j with c | rfl | c
    · exact List.pairwise_ofFn.1 b c k
    · exact k.1 fun _ _ => id
    · exact List.pairwise_ofFn.1 b c ⟨k.2.1, k.1, k.2.2.imp fun _ h d τ => (h d τ).trans or_comm⟩
  have gX : (AutomorphicRepresentationsGL.parabolicProduct β π).Good := ⟨AutomorphicRepresentationsGL.Red.smooth_induced_rep, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.1 (Z x _ β π Δ q u)⟩
  have s : IsQuotientOfProduct₂ (cl (AutomorphicRepresentationsGL.parabolicProduct β π)) _ := ⟨_, _, β, π, gX, rfl, d,
    AutomorphicComparison.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) LinearMap.id Function.surjective_id fun _ _ => rfl⟩
  have := LocalHarmonicAnalysis.LinkedSegments.gu' x ψ _ _ G ⟨_, _, gX, rfl, d.gn G (List.forall_mem_map.2 fun Δ _ =>
    ⟨_, _, (hQ Δ).2.1, rfl, LocalHarmonicAnalysis.DescendingProductExponents.qGen x _ _ _ _ _ ψ G (hQ Δ)⟩)⟩ gn (by
      rw [s.sq.supp, ← a, List.map_map]; exact congrArg _ (List.map_congr_left fun Δ _ => LocalHarmonicAnalysis.LinkedSegments.seg_supp (hQ Δ)))
  obtain rfl : N = n := by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gX] using congrArg LocalHarmonicAnalysis.LinkedSegments.dm this
  exact ⟨β, π, Δ, q, u, LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ gX g this, sd⟩
end WeightedShifting.GenericUnlinkedSegments
end
end
