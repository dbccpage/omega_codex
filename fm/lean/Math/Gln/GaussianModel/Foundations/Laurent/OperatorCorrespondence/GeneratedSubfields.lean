import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.InfiniteProducts
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main

noncomputable section
namespace GaussianFoundations.Laurent
open Function Set Polynomial
open Galois (SubField SitedFieldEmbedding)
variable {F E R R' : Type} [OpField F] [OpField E] [OpField R] [OpField R'] {I : Type*}

def OpHom.toLin (φ : R →ₒ R') : SitedFieldEmbedding (lin R) (lin R') := ((toOp R').comp (φ.comp (ofOp R))).toSitedFieldEmbedding

@[simp] theorem OpHom.toLin_graph (φ : R →ₒ R') (x : R) : φ.toLin (toOp R x).graph = (toOp R' (φ x)).graph := by simp [toLin]

theorem OpHom.range_toLin (φ : R →ₒ R') {y : R'} : φ.toLin.range (toOp R' y).graph ↔ y ∈ range φ := by
  rw [range_graph_iff, (toOp_surjective (R := R)).exists]; simp [toLin, (toOp R').injective.eq_iff]

theorem OpHom.range_toLin_le (φ : R →ₒ R') {K : SubField (lin R')} (h : ∀ x, K (toOp R' (φ x)).graph) : φ.toLin.range ≤ K :=
  φ.toLin.range_le.2 fun _ _ => mem_of_graphs (P := (K.preimage φ.toLin).toClass) ((toOp_surjective (R := R)).forall.2 (by simpa))

def Generates (x : I → E) : Prop :=
  ∀ {L : Lin} [Tensor L] [Complete L] [Products L] (φ : E →ₒ Op L) (K : SubField L), (∀ i, K (φ (x i)).graph) → ∀ y, K (φ y).graph

theorem generates_of_dense {x : I → E} (d : DenseRange x) : Generates x := fun φ K h y =>
  d.induction_on y ((K.closed _).preimage (Op.continuous_graph.comp φ.continuous)) h

namespace Generates
variable {x : I → E}

theorem ext (h : Generates x) {φ ψ : E →ₒ R} (e : ∀ i, φ (x i) = ψ (x i)) : φ = ψ := OpHom.ext fun y =>
  (toOp R).injective (by simpa using h (toOp E) (.equalizer φ.toLin ψ.toLin) (by simp [e]) y)

theorem mem_range (h : Generates x) (φ : E →ₒ R) (ψ : R' →ₒ R) (e : ∀ i, φ (x i) ∈ range ψ) (y : E) : φ y ∈ range ψ :=
  ψ.range_toLin.1 (h ((toOp R).comp φ) _ (fun i => ψ.range_toLin.2 (e i)) y)

theorem exists_factor (h : Generates x) (φ : E →ₒ R) (ψ : R' →ₒ R) (e : ∀ i, φ (x i) ∈ range ψ) : ∃ χ : E →ₒ R', ψ.comp χ = φ := by
  choose f k using mem_range h φ ψ e
  refine ⟨⟨.mk' ⟨⟨f, ?_⟩, ?_⟩ ?_, ?_, fun y => (ψ.rank_map (f y)).symm.trans (by rw [k, φ.rank_map])⟩, OpHom.ext k⟩ <;>
    intros <;> apply ψ.injective <;> simp [RingHom.mk', k]

theorem extend {A : Type} [Ring A] {a : A →+* E} (h : Generates a) (b : A →+* R) (k : F →+* A) (i : F →ₒ E) (j : F →ₒ R)
    (e : ∀ x, a (k x) = i x ∧ b (k x) = j x) (r : ∀ x, ‖b x‖ = ‖a x‖) (c : ∀ (g : Sym) x, ∃ y, g • a x = a y ∧ g • b x = b y) :
    ∃ φ : E →ₒ R, ∀ x, φ (a x) = b x := by
  obtain ⟨σ, s⟩ := exists_partialFieldEmb_graph_eq ((toOp E).toRingHom.comp a) ((toOp R).toRingHom.comp b) k (by simpa) (by simp [e])
    fun g x => (c g x).imp fun _ h => by simp [← h.1, ← h.2]
  have m {ι : Type} [Finite ι] := mem_of_graphs (ι := ι) ((toOp_surjective (R := E)).forall.2 (h (toOp E) _ (generated_self ((toOp E).toRingHom.comp a))))
  refine ⟨(ofOp R).comp ((OpHom.ofFEmb ⟨σ.compEmb (.id _) fun _ _ => m, fun g X => σ.map_perm g (m X)⟩).comp (toOp E)), fun x => (toOp R).injective ?_⟩
  exact (toOp_ofOp ..).trans (Op.graph_inj.1 ((graph_ofFEmb ..).trans (s x)))

end Generates

theorem exists_of_hasProducts {x : I → R} (h : HasProducts (generated fun i => toOp R (x i))) :
    ∃ (E : Type) (_ : OpField E) (j : E →ₒ R) (y : I → E), Generates y ∧ ∀ i, j (y i) = x i := by
  set K := generated fun i => toOp R (x i)
  have := h.lin
  choose y e using fun i => (range_graph_iff K.incl).1 (K.range_incl.ge (generated_self _ i))
  refine ⟨_, _, (ofOp R).comp (.ofFEmb K.incl), y, fun φ N m z => ?_, by simp [e]⟩
  have l : K ≤ (N.preimage φ.toSitedFieldEmbedding).image K.incl := generated_le.2 fun i => ⟨(y i).graph, by simpa using m i, by simp [← e]⟩
  simpa using l (K.incl_mem z.graph)

theorem exists_generated (i : F →ₒ R) (x : I → R) (l : range i ⊆ range x) (c : ∀ (g : Sym) a, g • x a ∈ range x)
    (h : ∀ (g : Sym) (T : Set Site) (a : ℕ → I), T.Countable → (∀ s ∈ T, g s = s) →
      ∃ θ : F, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, i θ * x (a n) = g • x (a n) * i θ) :
    ∃ (E : Type) (_ : OpField E) (j : E →ₒ R) (y : I → E), Generates y ∧ ∀ a, j (y a) = x a := by
  have : Nonempty I := (l ⟨0, rfl⟩).nonempty
  refine exists_of_hasProducts (hasProducts_generated ((hasProducts_range i.toLin).2 inferInstance).1 (i.range_toLin_le fun f => ?_)
    (fun g a => (c g a).imp fun _ e => by simp [e]) fun g T a d f => ?_)
  · obtain ⟨a, e⟩ := l ⟨f, rfl⟩; exact e ▸ generated_self (fun a => toOp R (x a)) a
  · obtain ⟨θ, u, o, e⟩ := h g T a d f
    exact ⟨toOp R (i θ), i.range_toLin.2 ⟨θ, rfl⟩, (u.map i).map _, by simpa, fun n => by simpa using congrArg (toOp R) (e n)⟩

theorem exists_adjoin (i : F →ₒ R) (s : I → Scalar R) : ∃ (E : Type) (_ : OpField E) (k : F →ₒ E) (t : I → Scalar E) (j : E →ₒ R),
    Generates (Sum.elim k fun a => algebraMap _ E (t a)) ∧ j.comp k = i ∧ ∀ a, j.scalar (t a) = s a := by
  let x := Sum.elim i fun a => algebraMap _ R (s a)
  obtain ⟨E, _, j, y, g, e⟩ := exists_of_hasProducts (x := x) <| ((hasProducts_range i.toLin).2 inferInstance).of_reach
    (i.range_toLin_le fun f => generated_self (fun a => toOp R (x a)) (.inl f)) <| generated_le.2 <| Sum.forall.2
      ⟨fun f => le_reach (i.range_toLin.2 ⟨f, rfl⟩), fun a => reach_of_fixed (Op.lies_iff.1 ((toOp R).lies_iff.2 (s a).2))⟩
  obtain ⟨k, rfl⟩ := Generates.exists_factor (generates_of_dense denseRange_id) i j fun f => ⟨_, e (.inl f)⟩
  choose t q using fun a => exists_scalar (x := y (.inr a)) fun g => j.injective (by simp [e, x])
  obtain rfl : Sum.elim k (fun a => algebraMap _ E (t a)) = y := funext (Sum.forall.2 ⟨fun f => j.injective (e (.inl f)).symm, q⟩)
  exact ⟨E, _, k, t, j, g, rfl, fun a => Subtype.ext (e (.inr a))⟩

def OpHom.evalAt (i : F →ₒ R) (s : Scalar R) : F[X] →+* R := eval₂RingHom' i.toRingHom (algebraMap _ R s) fun _ => (Algebra.commutes ..).symm

@[simp] theorem OpHom.evalAt_C (i : F →ₒ R) (s x) : i.evalAt s (C x) = i x := eval₂_C ..
@[simp] theorem OpHom.evalAt_X (i : F →ₒ R) (s) : i.evalAt s X = algebraMap _ R s := eval₂_X ..

theorem OpHom.map_evalAt (φ : R →ₒ R') (i : F →ₒ R) (s p) : φ (i.evalAt s p) = (φ.comp i).evalAt (φ.scalar s) p := by
  induction p using Polynomial.induction_on' <;> simp [← C_mul_X_pow_eq_monomial, *]

theorem OpHom.smul_evalAt (g : Sym) (i : F →ₒ R) (s p) : g • i.evalAt s p = i.evalAt s (p.map (MulSemiringAction.toRingHom Sym F g)) := by
  induction p using Polynomial.induction_on' <;> simp [← C_mul_X_pow_eq_monomial, *]

theorem Generates.substitute {k : F →ₒ E} {t : Scalar E} (h : Generates (Sum.elim k fun _ : Unit => algebraMap _ E t)) (i : F →ₒ R) (s : Scalar R)
    (r : ∀ p, ‖i.evalAt s p‖ = ‖k.evalAt t p‖) : ∃ φ : E →ₒ R, φ.comp k = i ∧ φ.scalar t = s := by
  obtain ⟨φ, e⟩ := extend (a := k.evalAt t) (fun φ K m => h φ K (Sum.forall.2 ⟨fun x => by simpa using m (C x), fun _ => by simpa using m X⟩))
    (i.evalAt s) C k i (by simp) r fun g p => ⟨_, k.smul_evalAt .., i.smul_evalAt ..⟩
  exact ⟨φ, OpHom.ext fun x => by simpa using e (C x), (algebraMap _ R).injective (by simpa using e X)⟩

theorem exists_rational (i : F →ₒ R) (i' : F →ₒ R') (s : Scalar R) (s' : Scalar R') (r : ∀ p, ‖i'.evalAt s' p‖ = ‖i.evalAt s p‖) :
    ∃ (E : Type) (_ : OpField E) (k : F →ₒ E) (t : Scalar E) (j : E →ₒ R) (j' : E →ₒ R'),
      j.comp k = i ∧ j.scalar t = s ∧ j'.comp k = i' ∧ j'.scalar t = s' := by
  obtain ⟨E, _, k, t, j, g, e, q⟩ := exists_adjoin i fun _ : Unit => s
  obtain ⟨j', h⟩ := Generates.substitute (t := t ()) g i' s' fun p => by rw [← j.rank_map, j.map_evalAt, e, q, r]
  exact ⟨E, _, k, t (), j, j', e, q _, h⟩

end GaussianFoundations.Laurent
