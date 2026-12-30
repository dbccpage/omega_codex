import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function
open Galois (SubField SitedFieldEmbedding)
variable {L L' : Lin} {ι κ : Type}

namespace Op
variable [Fintype ι] [Fintype κ] {A : κ → ι → Op L}

def null (A : κ → ι → Op L) : L.Sub ι :=
  inter fun k => relPreimage (inter fun i => (A k i).graph.comap (.prod (.pull fun _ => i) (.pull fun _ => i))) (.ker (.total ι))

@[simp] theorem mem_null {v} : v ∈ null A ↔ ∀ k, ∑ i, A k i (v i) = 0 := by
  have r (X : ι → L.Sub (ι ⊕ ι)) w : (inter X).Rel v w ↔ ∀ i, (X i).Rel v w := mem_inter
  simp [null, r, unit_fun_eq, ← funext_iff]

theorem null_mem {P : Class L} (h : ∀ k i, P (A k i).graph) : P (null A) :=
  P.inter fun k => P.relPreimage (P.inter fun i => P.comap (h k i)) (P.comap P.bot)

theorem exists_matrix {Γ : L.Sub (ι ⊕ κ)} (t : ∀ v, ∃ w, Γ.Rel v w) (s : ∀ w, Γ.Rel 0 w → w = 0) :
    ∃ A : κ → ι → Op L, ∀ v w, Γ.Rel v w ↔ ∀ k, ∑ i, A k i (v i) = w k := by
  classical
  choose f r using t
  have e v w : Γ.Rel v w ↔ f v = w := ⟨fun h => sub_eq_zero.1 (s _ (by simpa using (r v).sub h)), fun h => h ▸ r v⟩
  obtain ⟨f, rfl⟩ : ∃ F : (ι → L.M) →+ κ → L.M, F = f := ⟨.mk' f fun _ _ => (e _ _).1 ((r _).add (r _)), rfl⟩
  have entry k i : ∃ x : Op L, ∀ a, x a = f (Pi.single i a) k :=
    ⟨⟨(Pi.evalAddMonoidHom _ k).comp (f.comp (.single (fun _ => L.M) i)),
      (relOfMat (.pull fun _ => k)).relComp (Γ.relComp (relOfMat (.of fun x j => if j = i then x () else 0))), fun v w => by
        simp [e, ← Pi.single_apply]; rfl⟩, fun _ => rfl⟩
  choose A a using entry
  exact ⟨A, fun v w => by simp only [a, ← Finset.sum_apply, ← map_sum, Finset.univ_sum_single, e, funext_iff]⟩

theorem exists_null [Tensor L] [Complete L] [Products L] (X : L.Sub ι) : ∃ A : ι → ι → Op L, null A = X := by
  obtain ⟨Y, h⟩ := exists_isCompl X
  obtain ⟨A, a⟩ := exists_matrix (Γ := Y.comap .snd ⊓ X.comap (.fst - .snd))
    (fun v => by simpa [Lin.Sub.Rel, Pi.sub_def] using mem_sup_iff_sub.1 (h.symm.sup_eq_top.ge (mem_top (x := v))))
    fun w k => h.symm.inf_eq_bot.le (by simpa [Lin.Sub.Rel, Pi.sub_def] using k)
  exact ⟨A, by ext v; simpa [Lin.Sub.Rel, Pi.sub_def] using (a v 0).symm⟩

def flat {R : Type*} [Ring R] (E : Option (κ ⊕ ι) → Option (κ ⊕ ι) → R) (A : κ → ι → R) : R :=
  ∑ k, E (some (.inl k)) none * ∑ i, A k i * E none (some (.inr i))

theorem map_flat {R R' : Type*} [Ring R] [Ring R'] (φ : R →+* R') (E) (A : κ → ι → R) :
    φ (flat E A) = flat (fun i j => φ (E i j)) fun k i => φ (A k i) := by simp [flat]

theorem rank_flat [Tensor L] [DecidableEq κ] [DecidableEq ι] {E : Option (κ ⊕ ι) → Option (κ ⊕ ι) → Op L}
    (m : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (s : ∑ i, E i i = 1) (a : ∀ k i, A k i ⫫ E none none) :
    1 - ‖flat E A‖ = (Fintype.card κ + 1 + rk (null A)) * ‖E none none‖ := by
  have m' i j k l a : E i j (E k l a) = if j = k then E i l a else 0 := by rw [← mul_apply, m]; split <;> rfl
  let Ψ : L.Sub (Option (κ ⊕ ι) ⊕ Unit) := inter fun i => (E none i).graph.comap (.pair .snd (.pull fun _ => .inl i))
  have r v w : Sum.elim v w ∈ Ψ ↔ (fun i => E none i (w ())) = v := by
    simp only [Ψ, mem_inter, mem_comap]; simp [mem_iff_rel, funext_iff]
  have p : Packs Ψ (E none none).range := by
    refine ⟨fun v => ?_, by simp [r], fun {v w} h => ?_⟩
    · simp only [r, mem_pow, mem_range_idem (show E none none * E none none = E none none by simp [m])]
      exact ⟨by rintro ⟨w, rfl⟩; simp [m'], fun h => ⟨fun _ => ∑ i, E i none (v i), by simp [-Fintype.sum_option, m', h]⟩⟩
    · rw [← (r ..).1 h, unit_fun_eq, funext_iff]
      refine ⟨fun h => (DFunLike.congr_fun s _).symm.trans ?_, by simp +contextual⟩
      rw [sum_apply]; exact Finset.sum_eq_zero fun i _ => by simpa [m'] using congrArg (E i none) (h i)
  let f : Mat (Option (κ ⊕ ι)) ι := .pull fun i => some (.inr i)
  have c k i w j : E none none (A k i (E none j w)) = A k i (E none j w) := by rw [← mul_apply, ← (tensor (a k i)).1]; simp [m']
  rw [← rk_ker, ← p.pack_eq (X := (null A).comap f) (Y := (flat E A).ker), p.rk_pack, rk_comap,
    show Lin.Sub.map f (⊤ : L.Sub _) = ⊤ from top_unique fun v _ => ⟨fun o => o.elim 0 (Sum.elim 0 v), trivial, by simp [f]⟩]
  · simp only [exc, top_sup_eq, rk_top, rk_range]; congr 1; simp; ring
  · exact (GaussianFoundations.Apart _).comap (null_mem fun k i => Indep.symm ((GaussianFoundations.Apart _).map (apart_iff.1 (a k i).symm)))
  · intro v w h; rw [← (r ..).1 h]
    simp only [mem_comap, mem_null, f, Mat.pull_app, mem_ker, flat, sum_apply, mul_apply]
    exact ⟨fun h => by simp [h], fun h k => by simpa [m', c] using congrArg (E none (some (.inl k))) h⟩

end Op

theorem mem_of_graphs [Tensor L] [Complete L] [Products L] [Finite ι] {P : Class L} (h : ∀ x : Op L, P x.graph) (X : L.Sub ι) : P X := by
  have := Fintype.ofFinite ι
  obtain ⟨A, rfl⟩ := Op.exists_null X
  exact Op.null_mem fun _ _ => h _

end GaussianFoundations.Laurent
