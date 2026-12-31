import Gln.GaussianModel.Varieties.Product.IsomorphicProblems
import Gln.GaussianModel.Varieties.Product.SmoothedCycle
import Gln.GaussianModel.Varieties.CycleClasses.ExternalProductSolutions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound GaussianVarieties.Class Function Marked MulOpposite
open GaussianFoundations (Site)

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} [IsHard (lin R)] [AlgClosed R] {B B' : Problem S F Unit}

theorem cast_mul {X} [Embedded X S] (x y : Λ X γ) : Λ.cast γ γ.all (x * y) = Λ.cast γ γ.all x * Λ.cast γ γ.all y :=
  Germs.LimCl.unique (γ := γ.all) (x.lim.mul y.lim) ((Λ.cast γ γ.all x).lim.mul (Λ.cast γ γ.all y).lim) fun _ => rfl

theorem map_emb (W : Problem S F α) (e) : (W.map (copyAlong e)).map γ.emb = (W.map γ.emb).map (copyAlong e) := by
  simp only [map_map]; exact congrArg (Problem.map · W) (funext (Marked.map_copyAlong γ.emb.toOpHom e))

theorem Projection.Multiplies.apart {p : Projection S T} {z} (h : p.Multiplies γ.all (B.map γ.emb) z) (c : B.Countable) :
    ∃ m, ∀ (Y) [Embedded Y T], ∃ z, ∀ {α ν : Type} [Fintype α] [DecidableEq α] [Fintype ν] (ε : Unit × α ≃ ν) {e b N A}, γ.RegularFrom b N → N.LiesOn A → (B.map (copyAlong e)).LiesOn Aᶜ →
      γ.RegularFrom (b + m + 1) (p.cross ε (B.map (copyAlong e)) N) ∧ γ.cl Y (p.cross ε (B.map (copyAlong e)) N) = z * γ.cl Y N := by
  refine h.imp fun m h Y i => ⟨Λ.pull ((T.embedded Qbar).transport i) (Λ.cast γ.all γ z), fun ε e b N A r l k => ?_⟩
  classical
  obtain ⟨s, q⟩ := h ε (regularFrom_all r)
  rw [show p.cross ε ((B.map γ.emb).map evens) ((N.map γ.emb).map odds) = (p.cross ε (B.map evens) (N.map odds)).map γ.emb from ((p.map_cross ε (map_zero _) ..).trans congr(p.cross ε $(map_emb ..) $(map_emb ..))).symm] at s q
  have s' : γ.RegularFrom (b + m + 1) (p.cross ε (B.map evens) (N.map odds)) :=
    ⟨p.countable_cross ε (c.image _) (r.1.image _), fun a l => (defect_all γ ..).symm.trans ((s.mono le_self_add).2 a l)⟩
  obtain ⟨u, v, x, y⟩ := exists_apart ((Equiv.sumComm ..).trans Angles.Exact.halves) k l
  have eq : (p.cross ε (B.map (copyAlong e)) N).map (copyAlong u) = (p.cross ε (B.map evens) (N.map odds)).map (copyAlong v) := by
    rw [p.map_cross ε (map_zero _), p.map_cross ε (map_zero _), x, y]; rfl
  have t : γ.RegularFrom _ (p.cross ε (B.map (copyAlong e)) N) := (regular_copy u (p.countable_cross ε (c.image _) r.1)).1 (eq ▸ (regular_copy v s'.1).2 s')
  refine ⟨t, ?_⟩
  rw [← ((isCycle t).cl_copy Y u).2, eq, ((isCycle s').cl_copy Y v).2, cl_transport Y (isCycle s'), cl_transport Y (isCycle r), ← map_mul]
  exact congrArg _ (((isCycle s').cl_map _ γ.toAll).symm.trans (q.trans ((congrArg _ ((isCycle r).cl_map _ γ.toAll)).trans (cast_mul (γ := γ) z _).symm)))

variable (γ) in
def Flat (B : Problem S F Unit) : Prop := ∃ m, ∀ (X) [Embedded X S] {e b N A}, γ.RegularFrom b N → N.LiesOn A → (B.map (copyAlong e)).LiesOn Aᶜ →
  γ.RegularFrom (b + m + 1) (N ∪ B.map (copyAlong e)) ∧ γ.cl X (N ∪ B.map (copyAlong e)) = γ.cl X B * γ.cl X N

theorem liesOn_univ (W : Problem S F α) : W.LiesOn ∅ᶜ := fun _ _ _ => Set.compl_empty ▸ Nominal.lies _

theorem Flat.regular (h : Flat γ B) : ∃ a, γ.RegularFrom (a + 1) B :=
  have ⟨m, h⟩ := h; ⟨S.room + m, by simpa only [copy_refl, Set.empty_union] using (h (S.var Qbar) (e := (1 : GaussianFoundations.Laurent.Sym).toEmbedding) (A := ∅) (γ.regular_empty _) nofun (liesOn_univ _)).1⟩

theorem Projection.Multiplies.flat {p : Projection S T} {z} (h : p.Multiplies γ.all (B.map γ.emb) z) (c : B.Countable) : Flat γ (Prod.map p.mark id '' B) := by
  have eq (e) (N : Problem T F Unit) : p.cross (.prodPUnit _) (B.map (copyAlong e)) N = N ∪ Problem.map (copyAlong e) (Prod.map p.mark id '' B) := by
    simp only [Projection.cross, Set.univ_unique, Set.image2_singleton_right, Problem.map, Set.image_image, ite_true]
    exact (Set.union_comm ..).trans (congrArg (· ∪ _) (Set.image_id N))
  refine (h.apart c).imp fun m h Y _ e b N A r l k => ?_
  obtain ⟨z, h⟩ := h Y
  have := (h (.prodPUnit _) (e := (1 : GaussianFoundations.Laurent.Sym).toEmbedding) (A := ∅) (γ.regular_empty _) nofun (liesOn_univ _)).2
  rw [eq, copy_refl, Set.empty_union, (γ.cl_empty Y).2, mul_one] at this
  rw [this, ← eq]
  exact h _ r l (Set.forall_mem_image.2 fun w m => k _ ⟨_, ⟨w, m, rfl⟩, rfl⟩)

def Implies (B B' : Problem S F α) : Prop := B ⊆ B' ∧ ∀ w ∈ B', w ∉ B → ∃ f c, (.zero, f) ∈ B ∧ ∀ a, w.2 a = f a * c

theorem Implies.map {F' : Type} [OpField F'] (h : Implies B B') (φ : F →+* F') : Implies (B.map φ) (B'.map φ) :=
  ⟨Set.image_mono h.1, Set.forall_mem_image.2 fun w m n => have ⟨f, c, a, b⟩ := h.2 w m fun k => n ⟨w, k, rfl⟩; ⟨φ ∘ f, φ c, ⟨_, a, rfl⟩, fun k => (congrArg φ (b k)).trans (map_mul ..)⟩⟩

theorem Implies.iso {B B' : Problem S F α} [DecidableEq α] (h : Implies B B') : Omega.Iso B' 1 B := .of_eq fun y z => Submodule.ext fun v => by
  simp only [mem_conds]
  refine and_congr_right' ⟨fun k w m => k w (h.1 m), fun k w m => (em _).elim (k w) fun n => ?_⟩
  obtain ⟨f, c, a, b⟩ := h.2 w m n
  have : y.form f v = 0 := z.le (k _ a)
  rw [show y.form w.2 v = y.act (op c) (y.form f v) by simp [b], this, map_zero]; exact zero_mem _

theorem Projection.Multiplies.of_implies [IsHard (lin F)] [γ.HasSections] {p : Projection S T} {z} (h : p.Multiplies γ B' z) (i : Implies B B') (zero : p.mark .zero = .zero) :
    p.Multiplies γ B z := by
  classical
  obtain ⟨m, h⟩ := h
  refine ⟨m + 1, fun ε b N r => ?_⟩
  have k : Implies (p.cross ε (B.map evens) (N.map odds)) (p.cross ε (B'.map evens) (N.map odds)) := by
    refine ⟨Set.union_subset_union_left _ (Set.image2_subset_right (i.map evens).1), ?_⟩
    rintro w (⟨w, m, a, t, rfl⟩ | m) n
    on_goal 2 => exact (n (.inr m)).elim
    obtain ⟨f, c, x, y⟩ := (i.map evens).2 w m fun k => n (.inl ⟨w, k, a, t, rfl⟩)
    exact ⟨fun k => if (ε.symm k).2 = a then f (ε.symm k).1 else 0, c, .inl ⟨_, x, a, t, Prod.ext zero rfl⟩, by simp [y]⟩
  exact (cl_iso (b := b + m + 1) _ k.iso ((h ε r).1.1.mono k.1) ((h ε r).1.mono le_self_add)).imp_right (·.trans (h ε r).2)

end GaussianVarieties.Product
