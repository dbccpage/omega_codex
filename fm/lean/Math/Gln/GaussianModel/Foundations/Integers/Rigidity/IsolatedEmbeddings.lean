import Gln.GaussianModel.Foundations.Fibres.Defs
import Gln.GaussianModel.Foundations.Curve.PurePlaces

noncomputable section
namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {ι : Type} [Finite ι]

structure Embedding (b : Curve L Z') (c : Curve L Z) extends PartialRankEmbedding b.Alg L where
  const_eq : b.C = c.C
  alg {ι : Type} [Finite ι] {X : L.Sub ι} : b.Alg X → c.Alg (toFun X)
  map_const {ι : Type} [Finite ι] {X : L.Sub ι} : b.C X → toFun X = X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

variable {b : Curve L Z'} {c : Curve L Z} {X : L.Sub ι}

instance : CoeFun (Embedding b c) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι := ⟨fun τ => @PHom.toFun _ _ _ τ.toPHom⟩

theorem exists_embedding (e : b.C = c.C) {A : Z' → L.Sub Unit} (a : ∀ z, c.Alg (A z))
    (s : SameRanks (.id b.C.toClass) (fun p : Equiv.Perm Site × Z' => perm p.1 (b.A p.2)) fun p => perm p.1 (A p.2)) :
    ∃ τ : Embedding b c, ∀ z, τ (b.A z) = A z := by
  obtain ⟨τ, const, gen, out⟩ : ∃ τ : PartialRankEmbedding b.Alg L, (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, b.C X → τ X = X) ∧
      (∀ g z, τ (perm g (b.A z)) = perm g (A z)) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, ¬b.Alg X → τ X = X :=
    ⟨.orElse (P := b.Alg) s.extend fun X => X, fun h => (ite_eq_left (b.alg_of_const h)).trans (s.extend_const h),
      fun g z => (ite_eq_left (by simp)).trans (s.extend_gen (g, z)), fun h => ite_eq_right h⟩
  refine ⟨⟨τ, e, fun h => ?_, const, fun g X => ?_⟩, fun z => by simpa using gen 1 z⟩
  · exact (b.alg_le (τ.closed_preimage b.closed_alg c.closed_alg)
      (fun _ _ _ h => by simp [const h, b.alg_of_const h, c.alg_of_const (e ▸ h)]) (by simp [gen, a]) h).2
  by_cases h : b.Alg X
  · exact b.alg_ext (τ.comp ((perm g).toPartialRankEmbedding _) (by simp)) ((perm g).compPEmb τ)
      (fun X m => show τ (perm g X) = _ by simp [const, m]) (fun k z => show τ (perm g _) = _ by simp [← perm_mul, gen]) h
  · rw [out h, out (by simpa)]

theorem eventually_pure (b : Curve L Z') [MovingDivisors b] [PurePlaces b] : ∀ᶠ y in b.generic, ∃ v s, y.Pure v s := by
  obtain ⟨D, S, m, -, -, p⟩ := b.exists_pure (z := 1) univ_mem
  filter_upwards [p, D.dist_eq 0] with y p e
  by_contra! n
  exact m.ne' (e.trans (integral_eq_zero_of_ae (p.mono fun v h => by simp [h fun ⟨s, _, p⟩ => n v s p])))

namespace Embedding
variable (τ : Embedding b c)
attribute [simp] alg map_const map_perm

def tr (z : Z) : Embedding b c :=
  ⟨(c.tr z).comp τ.toPartialRankEmbedding fun _ _ _ => τ.alg, τ.const_eq, fun h => c.alg_tr z (τ.alg h),
    fun h => show c.tr z (τ _) = _ by rw [τ.map_const h, c.tr_const (τ.const_eq ▸ h)], fun g X => show c.tr z (τ _) = perm g (c.tr z (τ X)) by simp⟩

@[simp] theorem tr_apply (z) : τ.tr z X = c.tr z (τ X) := rfl

def pull {F : Lin} [Tensor F] (x : c.Valued F) : b.Valued F :=
  x.comp (.ofPEmb τ.toPartialRankEmbedding (fun _ _ _ => b.alg_of_const) fun g X _ => τ.map_perm g X)
    (fun _ _ _ h => show c.C (τ _) by rwa [τ.map_const h, ← τ.const_eq]) fun _ _ _ => τ.alg

@[simp] theorem pull_apply {F : Lin} [Tensor F] (x : c.Valued F) : τ.pull x X = x (τ X) := rfl

theorem eq_tr {τ τ' : Embedding b c} {s} (e : ∀ z, τ' (b.A z) = τ (b.A (z * s))) (h : b.Alg X) : τ' X = τ (b.tr s X) :=
  b.alg_ext τ'.toPartialRankEmbedding (τ.toPartialRankEmbedding.comp (b.tr s) fun _ _ _ => b.alg_tr s) (fun X h => show _ = τ (b.tr s X) by simp [h])
    (fun g z => show _ = τ (b.tr s _) by simp [e]) h

theorem eventually {p : b.Point → Prop} (h : ∀ᶠ y in b.generic, p y) :
    ∀ᶠ y : c.Point in c.generic, ∃ y' : b.Point, p y' ∧ ∀ X : L.Sub Unit, y' X = y (τ X) := by
  obtain ⟨P, a, n, h⟩ := h
  obtain ⟨D, G, l, d, g, one, m⟩ := b.exists_over a n
  obtain ⟨Y, gen, ne⟩ := b.exists_generic D G l d g
  obtain ⟨v, s, pure⟩ := nonempty_of_measure_ne_zero ne
  obtain ⟨y₀, dom, -⟩ := b.exists_point l one gen pure
  have := d.members
  have := g.to_subtype
  filter_upwards [eventually_countable_forall.2 fun X : D.Members => c.eventually_dom (τ.alg (b.alg_of_const (l X.2.2))),
    eventually_countable_forall.2 fun g : G => c.eventually_dom_separable (TopologicalSpace.isSeparable_range
      (τ.continuous (X := fun z => perm g.1 (b.A z)) (by simp) (by fun_prop))) (by simp)] with y const code
  have le : y₀.Dom ≤ τ.preimage y.Dom := dom ▸ (τ.closed_preimage b.closed_alg y.closed).span_le.2
    ⟨D.gen_members.ge.trans (Class.gen_le.2 fun X => ⟨b.alg_of_const (l X.2.2), const X⟩), fun p => ⟨by simp, code p.1 _ ⟨p.2, rfl⟩⟩⟩
  exact ⟨{ y₀ with
    emb := y.emb.comp (τ.toPartialRankEmbedding.restrict fun _ _ _ => y₀.alg) fun _ _ _ h => (le h).2
    const _ := τ.const_eq ▸ y.const _
    map_const h := show y (τ _) = _ by rw [τ.map_const h, y.map_const (τ.const_eq ▸ h)]
    map_perm g X := show y (τ _) = perm g (y (τ X)) by simp }, h _ (m.trans dom.ge), fun _ => rfl⟩

end Embedding

theorem isolated (b : Curve L Z') (c : Curve L Z) [MovingDivisors b] [PurePlaces b] [Fibres b] {r : ℝ} (pos : 0 < r) :
    ∃ U : Finset Z', ∃ δ > 0, ∀ τ τ' : Embedding b c, (∀ u ∈ U, dist (τ (b.A u)) (τ' (b.A u)) ≤ δ) →
      ∃ s, dist s 1 < r ∧ ∀ z, τ' (b.A z) = τ (b.A (z * s)) := by
  obtain ⟨U, δ, -, d, near⟩ := b.isolation pos
  refine ⟨U, δ, d, fun τ τ' l => ?_⟩
  have dom (τ : Embedding b c) : ∀ᶠ y in c.generic, ∀ z, y.Dom (τ (b.A z)) := by
    simpa using c.eventually_dom_separable (TopologicalSpace.isSeparable_range (τ.continuous b.alg_code b.continuous)) (by simp)
  obtain ⟨y, m, m', ⟨y₁, ⟨v, s, p⟩, e⟩, y₂, near, e'⟩ :=
    ((dom τ).and ((dom τ').and ((τ.eventually (eventually_pure b)).and (τ'.eventually near)))).exists
  obtain ⟨s', p', l⟩ := near v s⁻¹ 1 (by simpa [p _, e, e', y.dist_val v (m _) (m' _)])
  refine ⟨s'⁻¹ * s, by rw [← dist_mul_left s', dist_comm]; simpa using l, fun z => ?_⟩
  rw [← dist_eq_zero, ← y.dist_val v (m' _) (m _), ← e, ← e', ← mul_assoc, ← p, p']; simp

end GaussianFoundations.Integers.Rigid
