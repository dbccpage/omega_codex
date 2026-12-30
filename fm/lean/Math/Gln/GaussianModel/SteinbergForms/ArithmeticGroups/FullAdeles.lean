import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.InfinitePlaces
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles
import Mathlib.Topology.Algebra.Group.OpenMapping

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

@[to_additive addEquivOfBijective]
def equivOfBijective {A A' : Type*} [Group A] [Group A'] [TopologicalSpace A] [TopologicalSpace A'] [IsTopologicalGroup A] [IsTopologicalGroup A']
    [SigmaCompactSpace A] [LocallyCompactSpace A'] [T2Space A'] (f : A →* A') (c : Continuous f) (b : Bijective f) : A ≃ₜ* A' where
  __ := (Equiv.ofBijective f b).toHomeomorphOfContinuousOpen c (f.isOpenMap_of_sigmaCompact b.2 c)
  map_mul' := f.map_mul

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)} {p : ℕ} [Fact p.Prime] {ι : Type}

section

variable {K : Type} [NormedField K] [ProperSpace K]

instance : LocallyCompactSpace (Mat K) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → K))
instance : SecondCountableTopology (Mat K) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → K))
instance : LocallyCompactSpace SL(n, K) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
instance : SecondCountableTopology SL(n, K) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.secondCountableTopology

end

abbrev FullAdeleRing := Away (∅ : Finset (Place F))

variable (B) in
abbrev Full := Alg B FullAdeleRing

variable (S) in
abbrev FullAdeleRing.away : FullAdeleRing →ₐ[F] Away S := Away.restrict S.empty_subset

theorem Alg.map_surjective {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] {φ : R →ₐ[F] R'} (h : Surjective φ) :
    Surjective (map (B := B) φ) := Alg.induction (h.forall.2 fun r d => ⟨r • of R d, by simp⟩) fun _ _ => (map (B := B) φ).range.add_mem

theorem Away.restrict_surjective {T} (h : S ⊆ T) : Surjective (restrict h) := proj_surjective.forall.2 fun z => ⟨_, restrict_proj h z⟩
@[simp] theorem Away.inf_restrict {T} (h : S ⊆ T) (r) : inf (restrict h r) = inf r := inf_proj _
@[simp] theorem Away.fin_restrict {T} (h : S ⊆ T) {v} (k r) : fin v k (restrict h r) = fin v (fun a => k (h a)) r := fin_proj k _

namespace SplitPrime

variable (P : SplitPrime B p) (h : P.place ∉ S)

abbrev equiv : P.place.adicCompletion F ≃+* ℚ_[p] := SteinbergRankThree.completionEquiv P.emb P.norm_emb

theorem exists_split : ∃ s : Split B (Away S) ℚ_[p], s.val = (P.equiv : _ →+* ℚ_[p]).comp (Away.fin _ h) ∧ ∀ d, s.mat (Alg.of _ d) = P.mat d :=
  Split.exists_of _ (fun a => Scal.single S _ (P.equiv.symm a)) (by simp)
    (fun r => by simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply, map_one]; exact (Scal.factor _ h).single_val r)
    ((SteinbergRankThree.continuous_completionEquiv ..).comp (Away.continuous_fin h)) (by fun_prop) _ fun a => by
      rw [P.mat_algebraMap, RingHom.comp_apply, Away.fin_algebraMap, RingHom.coe_coe, SteinbergRankThree.completionEquiv_algebraMap]

def split : Split B (Away S) ℚ_[p] := (P.exists_split h).choose

theorem split_val (r) : (P.split h).val r = P.equiv (Away.fin _ h r) := DFunLike.congr_fun (P.exists_split h).choose_spec.1 r
@[simp] theorem split_of (d) : (P.split h).mat (Alg.of _ d) = P.mat d := (P.exists_split h).choose_spec.2 d
theorem isAt_split : (P.split h).IsAt P.place := fun r => by rw [split_val, SteinbergRankThree.norm_completionEquiv]; rfl

@[simp] theorem split_algebraMap (a) : (P.split h).val (algebraMap F _ a) = P.emb a := by
  rw [split_val, Away.fin_algebraMap, SteinbergRankThree.completionEquiv_algebraMap]

abbrev full : Split B FullAdeleRing ℚ_[p] := P.split (Finset.notMem_empty _)

@[simp] theorem slAt_of (γ) : (P.split h).slAt (NormOneGroup.of _ γ) = P.toSL γ := Subtype.ext (P.split_of h _)
@[simp] theorem glAt_of (δ) : (P.split h).glAt (Alg.unitOf _ δ) = P.unitMat δ := Units.ext (P.split_of h _)

end SplitPrime

variable (B S ι p) in
structure Removed where
  prime : ι → SplitPrime B p
  injective : Injective fun i => (prime i).place
  mem_iff {v} : v ∈ S ↔ ∃ i, (prime i).place = v

def SplitPrime.removed (P : SplitPrime B p) : Removed B {P.place} p Unit := ⟨fun _ => P, injective_of_subsingleton _, by simp [eq_comm]⟩

namespace Removed

variable (Λ : Removed B S p ι) [Fintype ι]

theorem scal_ext {r r' : FullAdeleRing} (a : FullAdeleRing.away S r = FullAdeleRing.away S r') (b : ∀ i, (Λ.prime i).full.val r = (Λ.prime i).full.val r') : r = r' :=
  Scal.ext (by simpa using congrArg Away.inf a) fun v _ => by
    by_cases h : v ∈ S
    · obtain ⟨i, rfl⟩ := Λ.mem_iff.1 h
      exact ((Λ.prime i).isAt_split _).val_eq_iff.1 (b i)
    · simpa using congrArg (Away.fin v h) a

theorem full_ext {x y : Full B} (a : Alg.map (FullAdeleRing.away S) x = Alg.map (FullAdeleRing.away S) y) (b : ∀ i, (Λ.prime i).full.mat x = (Λ.prime i).full.mat y) : x = y :=
  sub_eq_zero.1 <| Alg.eq_zero_of_reducedTrace_mul fun d => Λ.scal_ext (by rw [← reducedTrace_map₂, map_mul, map_sub, a]; simp) fun i => by
    rw [← Split.trace_mat, map_mul, map_sub, b]; simp

theorem exists_full (y : Alg B (Away S)) (a : ι → Mat ℚ_[p]) : ∃ x, Alg.map (FullAdeleRing.away S) x = y ∧ ∀ i, (Λ.prime i).full.mat x = a i := by
  obtain ⟨x, rfl⟩ := Alg.map_surjective (Away.restrict_surjective S.empty_subset) y
  refine ⟨x + ∑ i, (Λ.prime i).full.single (a i - (Λ.prime i).full.mat x), ?_, fun i => ?_⟩ <;> rw [map_add, map_sum]
  · refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    rw [← Split.idem_smul_single, Alg.map_smul, ((Λ.prime i).isAt_split _).idem_eq, Scal.single, Away.restrict_proj,
      Away.proj_adeleAt (Λ.mem_iff.2 ⟨i, rfl⟩), zero_smul]
  · rw [Fintype.sum_eq_single i fun j h => (((Λ.prime i).isAt_split _).apart ((Λ.prime j).isAt_split _) (Λ.injective.ne h.symm)).mat_single _,
      Split.mat_single, add_sub_cancel]

def equiv : Full B ≃ₜ+ Alg B (Away S) × (ι → Mat ℚ_[p]) :=
  addEquivOfBijective ((Alg.map (FullAdeleRing.away S)).prod (RingHom.pi fun i => (Λ.prime i).full.mat)).toAddMonoidHom
    ((Alg.continuous_map (Away.continuous_restrict _)).prodMk (continuous_pi fun i => (Λ.prime i).full.continuous_mat))
    ⟨fun _ _ e => Λ.full_ext congr(($e).1) fun i => congr(($e).2 i), fun y => (Λ.exists_full y.1 y.2).imp fun _ e => Prod.ext e.1 (funext e.2)⟩

def units : (Full B)ˣ ≃ₜ* (Alg B (Away S))ˣ × (ι → GL (Fin n) ℚ_[p]) :=
  equivOfBijective ((Units.map (Alg.map (FullAdeleRing.away S)).toMonoidHom).prod (MonoidHom.pi fun i => (Λ.prime i).full.glAt))
    ((Units.continuous_map (Alg.continuous_map (Away.continuous_restrict _))).prodMk (continuous_pi fun i => (Λ.prime i).full.continuous_glAt))
    ⟨fun _ _ e => Units.ext (Λ.full_ext congr(($e).1.1) fun i => congr((($e).2 i).1)), fun y => by
      obtain ⟨x, a, b⟩ := Λ.exists_full y.1 (y.2 ·)
      obtain ⟨x', a', b'⟩ := Λ.exists_full y.1⁻¹.1 fun i => (y.2 i)⁻¹.1
      exact ⟨⟨x, x', Λ.full_ext (by simp [a, a']) (by simp [b, b']), Λ.full_ext (by simp [a, a']) (by simp [b, b'])⟩,
        Prod.ext (Units.ext a) (funext fun i => Units.ext (b i))⟩⟩

def sl : NormOneGroup B FullAdeleRing ≃ₜ* NormOneGroup B (Away S) × (ι → SL(n, ℚ_[p])) :=
  equivOfBijective ((NormOneGroup.map (FullAdeleRing.away S)).prod (MonoidHom.pi fun i => (Λ.prime i).full.slAt))
    ((NormOneGroup.continuous_map (Away.continuous_restrict _)).prodMk (continuous_pi fun i => (Λ.prime i).full.continuous_slAt))
    ⟨fun _ _ e => NormOneGroup.ext (Λ.full_ext congr(($e).1.1.1) fun i => congr((($e).2 i).1)), fun y => by
      obtain ⟨x, a, b⟩ := Λ.exists_full y.1.1 fun i => (y.2 i).1
      have e : reducedNorm₂ x = 1 := Λ.scal_ext (by rw [← reducedNorm_map₃, a]; simp) fun i => by rw [← Split.det_mat, b]; simp
      exact ⟨⟨(isUnit_reducedNorm₂.1 (e ▸ isUnit_one)).unit, mem_G.2 e⟩, Prod.ext (NormOneGroup.ext a) (funext fun i => Subtype.ext (b i))⟩⟩

@[simp] theorem equiv_apply (x) : Λ.equiv x = (Alg.map (FullAdeleRing.away S) x, fun i => (Λ.prime i).full.mat x) := rfl
@[simp] theorem units_apply (x) : Λ.units x = (Units.map (Alg.map (FullAdeleRing.away S)).toMonoidHom x, fun i => (Λ.prime i).full.glAt x) := rfl
@[simp] theorem sl_apply (x) : Λ.sl x = (NormOneGroup.map (FullAdeleRing.away S) x, fun i => (Λ.prime i).full.slAt x) := rfl

theorem units_unitOf (δ) : Λ.units (Alg.unitOf _ δ) = (Alg.unitOf _ δ, fun i => (Λ.prime i).unitMat δ) := Prod.ext (Units.ext (by simp)) (by simp)

theorem modulus_eq (x) : modulus x = modulus (Λ.units x).1 * ∏ i, ‖((Λ.units x).2 i).1.det‖ := by
  let z := Away.idele (unitReducedNorm x)
  have q (v) (u) : inorm (atFin (K := F) v u) = ‖u.1‖ := by
    rw [inorm_apply, finprod_eq_single _ v fun w h => by simp [fin_ne h]]; simp
  have e : z = Away.idele (unitReducedNorm (Λ.units x).1) * ∏ v ∈ S, atFin v (fin v z) := by
    have a (v u) : arch (atFin (K := F) v u).1 = 1 := map_one (InfiniteAdeleRing.ringEquiv_mixedSpace F)
    have b {v w} (h : w ≠ v) (u) : ev w (atFin (K := F) v u).1 = 1 := congrArg Units.val (fin_ne h u)
    refine Units.ext (Adele.ext ?_ fun v => ?_) <;> rw [Units.val_mul, Units.coe_prod, map_mul, map_prod]
    · simp only [a]; simp [z, Away.val_idele, Away.restrict_apply]
    by_cases h : v ∈ S
    · rw [Finset.prod_eq_single_of_mem v h fun w _ k => b k.symm _, show ev v (atFin v (fin v z)).1 = ev v z.1 from congrArg Units.val (fin_self _)]
      simp [Away.val_idele, Away.ev_adele h, Away.ev_idem_of_mem h]
    · rw [Finset.prod_eq_one fun w k => b (ne_of_mem_of_not_mem k h).symm _]
      simp [z, Away.val_idele, Away.ev_idem, h, Away.restrict_apply, Away.ev_proj]
  rw [show modulus x = inorm z from rfl, e, map_mul, map_prod]
  refine congrArg _ (Finset.prod_nbij _ (fun i _ => Λ.mem_iff.2 ⟨i, rfl⟩) Λ.injective.injOn (fun v h => by simpa using Λ.mem_iff.1 h) fun i _ => ?_).symm
  rw [q]; show _ = ‖ev _ z.1‖
  simp [(Λ.prime i).isAt_split _ _, z, Away.val_idele, Away.ev_idem]

end Removed

end SteinbergForms
