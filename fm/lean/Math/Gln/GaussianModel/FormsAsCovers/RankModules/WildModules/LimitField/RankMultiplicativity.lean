import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.Basic
import Gln.GaussianModel.Foundations.Galois.Roots.SparseExpectedRank
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Matrix

namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding Free Sparse)
open GaussianFoundations.Nullstellensatz.Spectrum (free_of_indep free_prod)

variable {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] {j : SitedFieldEmbedding k N}

theorem acts_of_keeps (h : ∀ {ι : Type} [Finite ι] {X : N.Sub ι} {S : Set Site} {a : Op k}, On S X → Lies Sᶜ a →
    ∀ v ∈ X, (fun i => a.map j.toHom (v i)) ∈ X) : Acts j := by
  have le {ι κ : Type} [Finite ι] [Finite κ] (X : k.Sub ι) {Y : N.Sub κ} : Indep (j X) Y → rk ((j X).tens Y) ≤ rk (j X) * rk Y := fun ⟨_, x, y⟩ =>
    (Sparse.of_field (R := ∅) (by simp) (j.toPartialRankEmbedding _) (A := X) (by simp) (by simp)) (On.inr x) (On.inr y)
  have both {ι μ : Type} [Finite ι] [Finite μ] {X : k.Sub ι} (x : Free (j X)) (f : Mat ι μ) : Free (j (X ⊓ ker f)) ∧ Free (j (X.map f)) := by
    have key (κ : Type) [Finite κ] (Y : N.Sub κ) (i : Indep (j X) Y) :
        rk ((j (X ⊓ ker f)).tens Y) = rk (j (X ⊓ ker f)) * rk Y ∧ rk ((j (X.map f)).tens Y) = rk (j (X.map f)) * rk Y := by
      have e : j (X ⊓ ker f) = j X ⊓ ker f := by simp
      have a := le (X ⊓ ker f) (Y := Y); have b := le (X.map f) (Y := Y)
      rw [e] at a ⊢; rw [Hom.map_map] at b ⊢
      generalize j X = A at x i a b
      have c := rk_exact (f.left κ) (A.tens Y)
      have d : rk ((A.tens Y).map (f.left κ)) ≤ rk ((A.map f).tens Y) :=
        rk_mono (le_inf (by rw [left_map]; exact map_mono _ inf_le_left) (map_le_iff.2 (inf_le_right.trans (right_le_comap Y f))))
      rw [tens_inf_ker_left, x i, ← rk_exact f A] at c
      constructor <;> linarith [a (by indep), b (by indep)]
    exact ⟨free_of_indep (j X) fun κ _ Y i => (key κ Y i).1, free_of_indep (j X) fun κ _ Y i => (key κ Y i).2⟩
  have pull {ι μ : Type} [Finite ι] [Finite μ] {X : k.Sub ι} {Y} (x : Free (j X)) (y : Free (j Y)) (f : Mat ι μ) : Free (j (X ⊓ comap f Y)) := by
    convert (both (both (X := X.prod Y) (by simpa using free_prod x y) (f.comp .fst - .snd)).1 .fst).2 using 2
    ext v
    simp only [Lin.Sub.mem_map, (Equiv.sumArrowEquivProdArrow ι μ k.M).symm.surjective.exists]
    simp [Equiv.sumArrowEquivProdArrow, sub_eq_zero]
  have top {ι : Type} [Finite ι] : Free (j (⊤ : k.Sub ι)) := by simp [Free]
  refine fun ι _ => have := Fintype.ofFinite ι; mem_of_graphs (P := ⟨fun X => Free (j X), @top, fun x y => by simpa using pull x y 1,
    fun x => (both x _).2, fun {_ _ _ _ f _} x => by simpa using pull (X := ⊤) top x f⟩) fun a κ _ Y i => ?_
  refine (le _ i).antisymm ?_
  obtain ⟨S, o, l⟩ := i.symm
  rw [Emb.rk_eq, Op.rk_graph, one_mul, ← Op.graph_map]
  exact le_trans (rk_mono fun v m => Lin.Sub.mem_map.2 ⟨fun p : (Unit ⊕ Unit) × κ => p.1.elim (fun _ => v p.2) fun _ => a.map j.toHom (v p.2), mem_tens.2
    ⟨fun _ => Tuples.mem_graph.2 rfl, Sum.rec (fun _ => m) fun _ => h o (Op.lies_iff.2 (j.on_iff.1 l)) v m⟩, by simp⟩) (rk_map_le (.pull (.inl (), ·)) _)

end FormsAsCovers.Labels
