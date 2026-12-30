import Gln.GaussianModel.Ramanujan.Field.DeFinetti.CopiesOfRing
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields
import Mathlib.RingTheory.Jacobson.Ring

noncomputable section
namespace RamanujanBound
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Filter Topology

variable {p : ℕ} {K : Type} [Field K] {F F' : Fld p} {R R' : Type} [OpField R] [OpField R']

def Fld.Embeds (F : Fld p) (R : Type) [OpField R] : Prop := Nonempty (SitedFieldEmbedding F.L (lin R))

theorem Fld.embeds_op {L : Lin} [Tensor L] [Complete L] [Products L] (j : SitedFieldEmbedding F.L L) : F.Embeds (Op L) := ⟨(toOp (Op L)).toSitedFieldEmbedding.comp j⟩

theorem Fld.exists_embeds (F : Fld p) : ∃ (R : Type) (_ : OpField R), F.Embeds R :=
  let ⟨_, _, _, _, ⟨j⟩⟩ := exists_products (IsRich.out (k := F.L)); ⟨_, _, embeds_op j⟩

namespace Fld.Embeds

theorem trans (h : F.Embeds R) (j : R →ₒ R') : F.Embeds R' := h.map j.toLin.comp

theorem mono (h : F'.Embeds R) (l : F ≤ F') : F.Embeds R := ⟨h.some.comp l.some⟩

theorem exists_ringHom (h : F.Embeds R) : ∃ j : Op F.L →+* R, ∀ x, ‖j x‖ = ‖x‖ :=
  ⟨(ofOp R).toRingHom.comp (Op.mapHom h.some.toHom), fun x => ((ofOp R).rank_map _).trans (by simp [← Op.rk_range])⟩

theorem cast_eq_zero (h : F.Embeds R) : (p : R) = 0 := by
  obtain ⟨j, -⟩ := h.exists_ringHom
  simpa using congrArg j (show ((p : ℤ) : Op F.L) = 0 from Op.ext fun a => by rw [Op.intCast_apply]; simp [HasChar.nsmul_eq_zero])

end Fld.Embeds

variable {e : Site ↪ Site} {S : Set Site} {g : Laurent.Sym} {x : R}

def copyAlong (e : Site ↪ Site) : R →+* R := (ofOp R).toRingHom.comp ((moveOp e).comp (toOp R).toRingHom)

theorem lies_copyAlong (e : Site ↪ Site) (x : R) : Lies (Set.range e) (copyAlong e x) := (ofOp R).lies_iff.2 (lies_moveOp e _)

theorem copyAlong_eq (o : Lies S x) (h : ∀ s ∈ S, g s = e s) : copyAlong e x = g • x := (toOp R).injective <| Op.graph_inj.1 <| by
  simpa [-Op.graph_inj, copyAlong, moveOp] using TestsBoundedBy.move_eq (Op.lies_iff.1 ((toOp R).lies_iff.2 o)) h

@[simp] theorem copyAlong_algebraMap [Algebra K R] (a : K) : copyAlong e (algebraMap K R a) = algebraMap K R a :=
  (copyAlong_eq (S := ∅) (g := 1) (lies_algebraMap a) (by simp)).trans (one_smul ..)

variable (R) in
theorem exists_copies (K : Type*) [CommSemiring K] [Algebra K R] (ι : Type) [Countable ι] : ∃ m : ι → R →ₐ[K] R, Pairwise fun i j => ∀ x y, m i x ⫫ m j y := by
  obtain ⟨e⟩ : Nonempty (ι × Site ↪ Site) := (Cardinal.le_def ..).1 <| by
    simpa using Cardinal.mul_le_of_le (Cardinal.aleph0_le_mk Site) (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)) le_rfl
  exact ⟨fun i => ⟨copyAlong ((Function.Embedding.sectR i _).trans e), fun a => (copyAlong_eq (S := ∅) (g := 1) (lies_algebraMap a) (by simp)).trans (one_smul ..)⟩,
    fun i j n x y => (lies_copyAlong _ x).apart (lies_copyAlong _ y) (by simp [Set.disjoint_left, n.symm])⟩

inductive Slots.Trivial {A : Type} [Ring A] : A → ℝ → Prop
  | zero : Trivial 0 0
  | one : Trivial 1 1

theorem Slots.Trivial.prev {A : Type} [Ring A] : ∀ (x : A) r, Trivial x r → ∃ y, Trivial y (1 - r) ∧ x * y = 0
  | _, _, zero => ⟨1, by simp [one]⟩
  | _, _, one => ⟨0, by simp [zero]⟩

theorem Slots.Trivial.indep {A : Type} [Ring A] {N : Lin} [Ranked N] {n : ℕ} (a : Fin n → A →+* Op N) {x : Fin n → A} {r : Fin n → ℝ}
    (t : ∀ i, Trivial (x i) (r i)) : 1 - rk (Finset.univ.sup fun i => (a i (x i)).range) ≤ ∏ i, (1 - r i) := by
  have c {x : A} {r} (t : Trivial x r) : x = 0 ∧ r = 0 ∨ x = 1 ∧ r = 1 := by cases t <;> simp
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons i s n h => rw [Finset.sup_cons, Finset.prod_cons]; obtain e | e := c (t i); simpa [e] using h; simp [e]

theorem exists_local_hom [Fact p.Prime] [CharP K p] (z : (p : R) = 0) (s : Finset K) :
    ∃ f : K → R, f 1 = 1 ∧ ∀ a ∈ s, ∀ b ∈ s, f (a + b) = f a + f b ∧ f (a * b) = f a * f b := by
  classical
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 z
  let _ := ZMod.algebra K p; let _ := ZMod.algebra R p
  have hom (A : Type) [CommRing A] [Nontrivial A] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A] : Nonempty (A →+* R) := by
    obtain ⟨m, _⟩ := Ideal.exists_maximal A
    let _ := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing (ZMod p) (A ⧸ m)
    let b := Module.finBasis (ZMod p) (A ⧸ m)
    have := b.index_nonempty
    obtain ⟨E, e, o, -⟩ := exists_matrix_units R (Fin (Module.finrank (ZMod p) (A ⧸ m)))
    refine ⟨.comp (.mk' ⟨⟨fun M => ∑ i, ∑ j, M i j • E i j, by simpa [Matrix.one_apply]⟩, fun M N => ?_⟩ (by simp [add_smul, Finset.sum_add_distrib]))
      ((Algebra.leftMulMatrix b).toRingHom.comp (Ideal.Quotient.mk m))⟩
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (by simp [Finset.mul_sum, e, smul_smul, mul_comm])
  have := Algebra.FiniteType.adjoin_of_finite (R := ZMod p) s.finite_toSet
  obtain ⟨φ⟩ := hom (Algebra.adjoin (ZMod p) (s : Set K))
  have e := Subtype.val_injective.extend_apply φ 0
  refine ⟨_, (e 1).trans φ.map_one, fun a m b n => ?_⟩
  lift a to Algebra.adjoin (ZMod p) (s : Set K) using Algebra.subset_adjoin m
  lift b to Algebra.adjoin (ZMod p) (s : Set K) using Algebra.subset_adjoin n
  rw [e a, e b]; exact ⟨(e (a + b)).trans (map_add ..), (e (a * b)).trans (map_mul ..)⟩

theorem exists_scalars_of_commute {N : Lin} [Ranked N] (ρ : R →+* Op N) (σ : K →+* Op N) (c : ∀ x a, Commute (ρ x) (σ a)) :
    ∃ (R' : Type) (_ : OpField R') (_ : Algebra K R'), Nonempty (R →ₒ R') :=
  let ⟨R', _, _, j, _⟩ := Slots.exists_field (A := ℤ) (E := fun _ (_ : K) => False) (Test := Slots.Trivial)
    (fun _ => ⟨N, ρ, σ, fun _ => Int.castRingHom _, c, fun _ _ _ => Int.commute_cast .., fun _ _ _ => Int.commute_cast ..,
      fun _ _ _ => Int.commute_cast .., by simp, Slots.Trivial.indep _⟩) .zero Slots.Trivial.prev (Classical.arbitrary _)
  ⟨R', _, ‹_›, ⟨j⟩⟩

theorem Fld.exists_scalars (F : Fld p) (K : Type) [Field K] [Fact p.Prime] [CharP K p] : ∃ (R : Type) (_ : OpField R) (_ : Algebra K R), F.Embeds R := by
  classical
  obtain ⟨R, _, h⟩ := F.exists_embeds
  choose f one e using exists_local_hom (K := K) h.cast_eq_zero
  obtain ⟨m, d⟩ := exists_copies R ℕ Bool
  obtain ⟨N, _, ⟨Λ⟩⟩ := Ultra.exists (.of (atTop : Filter (Finset K))) fun _ => lin R
  obtain ⟨ψ, q⟩ := exists_action_lim Λ (fun s => (toOp R).toRingHom.comp (Pi.evalRingHom (fun _ => R) s)) fun _ => trivial
  have eq {x y} (a b) (h : ∀ s, a ∈ s → b ∈ s → x s = y s) : ψ x = ψ y := Op.graph_inj.1 <| by
    rw [q, q]; exact Λ.lim_congr (Ultrafilter.of_le _ ((eventually_ge_atTop {a, b}).mono fun s l => by simp [h s (l (by simp)) (l (by simp))]))
  let σ : K →+* Op N := .mk' ⟨⟨fun a => ψ fun s => m true (f s a), by simp [one, ← Pi.one_def]⟩,
    fun a b => (eq a b fun s u v => by simp [e s a u b v]).trans (map_mul ..)⟩ fun a b => (eq a b fun s u v => by simp [e s a u b v]).trans (map_add ..)
  obtain ⟨R', _, _, ⟨j⟩⟩ := exists_scalars_of_commute (ψ.comp (RingHom.pi fun _ => (m false).toRingHom)) σ fun x a =>
    (Commute.pi (x := fun _ => m false x) fun s => (d Bool.false_ne_true x (f s a)).commute).map ψ
  exact ⟨R', _, ‹_›, h.trans j⟩

theorem exists_compress (K R : Type) [Field K] [OpField R] [Algebra K R] (s : Site) :
    ∃ (R' : Type) (_ : OpField R') (_ : Algebra K R') (_ : R →ₒ R') (m : R →ₐ[K] R'), ∀ x, Lies {s} (m x) := by
  obtain ⟨m, d⟩ := exists_copies R K (Option ℕ)
  let φ := (toOp R).toRingHom
  obtain ⟨R', _, _, j, m, o, e, -⟩ := Slots.exists_field (E := fun x (c : K) => x = algebraMap K R c) (Test := Slots.Trivial)
    (fun _ => ⟨_, φ.comp (m none).toRingHom, φ.comp (algebraMap K R), fun i => φ.comp (m (some i)).toRingHom,
      fun _ _ => (Algebra.commute_algebraMap_right ..).map φ, fun _ _ _ => (d (by simp) _ _).commute.map φ,
      fun _ _ _ => (Algebra.commute_algebraMap_left ..).map φ, fun _ _ n => (d (by simpa [Fin.val_inj]) _ _).commute.map φ, by simp +contextual,
      Slots.Trivial.indep _⟩) .zero Slots.Trivial.prev s
  exact ⟨R', _, _, j, ⟨m, fun _ => e _ _ rfl⟩, o⟩

theorem Fld.exists_limit {I : Type} (𝒰 : Ultrafilter I) {R : I → Type} [∀ i, OpField (R i)] [∀ i, Algebra K (R i)] (h : ∀ i, F.Embeds (R i)) :
    ∃ (R' : Type) (_ : OpField R') (_ : Algebra K R') (ψ : (∀ i, R i) →ₐ[K] R'), F.Embeds R' ∧ ∀ x, Tendsto (‖x ·‖) 𝒰 (𝓝 ‖ψ x‖) := by
  have s : Site := Classical.arbitrary _
  choose Q _ _ j m o using fun i => exists_compress K (R i) s
  have (i : I) : IsRich (lin (Q i)) := ⟨Products.out.rich⟩
  have lim (x : ∀ i, R i) : HasLim fun i => (toOp _ (m i (x i))).graph :=
    .of_on (Set.countable_singleton s) fun i => Op.lies_iff.1 ((toOp _).lies_iff.2 (o i _))
  obtain ⟨ψ, e⟩ : ∃ ψ : (∀ i, R i) →+* Op (FieldUltraproduct 𝒰 fun i => lin (Q i)), ∀ x, (ψ x).graph = ulim 𝒰 fun i => (toOp _ (m i (x i))).graph :=
    exists_action_lim (FieldUltraproduct.ultra 𝒰 _) (fun i => ((toOp _).toRingHom.comp (m i).toRingHom).comp (Pi.evalRingHom R i)) fun x => (lim x).out
  obtain ⟨L, _, _, _, ⟨τ⟩⟩ := exists_products (IsRich.out (k := FieldUltraproduct 𝒰 fun i => lin (Q i)))
  let _ := algebraOfFixed (((Op.mapHom τ.toHom).comp ψ).comp (algebraMap K _)) fun g a => Op.graph_inj.1 <| by
    simp only [RingHom.comp_apply, Op.mapHom_apply, Op.graph_smul, Op.graph_map, ← τ.map_perm, e]
    rw [← ultralimit_perm]; simp only [← Op.graph_smul, ← map_smul, Pi.algebraMap_apply, AlgHom.commutes, smul_algebraMap]
  refine ⟨Op L, _, ‹_›, ⟨(Op.mapHom τ.toHom).comp ψ, fun _ => rfl⟩, embeds_op (τ.comp ((FieldUltraproduct.ultra 𝒰 _).into fun i => ((h i).trans (j i)).some)), fun x => ?_⟩
  convert tendsto_rk_ultralimit 𝒰 fun i => (toOp _ (m i (x i))).graph.map .snd using 2 with i
  · exact (((toOp _).rank_map _).trans (norm_ringHom (m i).toRingHom _)).symm
  rw [ultralimit_map₂, ← e, ← τ.rk_eq]; exact congrArg rk (Op.range_map _)

end RamanujanBound
