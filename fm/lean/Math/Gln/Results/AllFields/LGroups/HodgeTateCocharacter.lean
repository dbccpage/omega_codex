import Gln.Results.AllFields.LGroups.Statement
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SatakeLemmas
import Gln.Results.Clauses.AutomorphicForms.Functoriality.GaloisCompatibility
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.SpecialRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL LocalLanglandsTheory FunctorialOperations FunctorialOperations.Galois SatakeAux
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open BaseChangeAndInduction (pE)
namespace CocharAux

theorem conj_diagonal {n : ℕ} (T : ℂˣ →* GL (Fin n) ℂ) (hT : ∀ u, ∃ (z : ℂ) (U : Lift.U n), (T u).val = z • U.val) (p : Fin n → ℤ × ℂ)
    (tr : ∀ u, (T u).val.trace = ∑ b, Arch.ch (p b) u) (u : ℂˣ) (d : GL (Fin n) ℂ) (hd : d.val = diagonal fun b => Arch.ch (p b) u) : ∃ X, d = X * T u * X⁻¹ := by
  let D : ℂˣ →* GL (Fin n) ℂ := MonoidHom.toHomUnits ⟨⟨fun u => diagonal fun b => Arch.ch (p b) u, by simp⟩, fun a b => by simp only [diagonal_mul_diagonal, map_mul]⟩
  let π := zpowersHom ℂˣ u
  obtain ⟨X, hX⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ ℂ _ (T.comp π) (D.comp π) (semisimple_adjoint fun g => by
      obtain ⟨z, U, e⟩ : ∃ (z : ℂ) (U : Lift.U n), (T.comp π g).val = z • U.val := hT _
      refine ⟨star z * z, ?_⟩
      rw [map_inv, ← mul_one (_ᴴ), ← (T.comp π g).mul_inv, ← mul_assoc, e, conjTranspose_smul, smul_mul_smul_comm,
        show U.valᴴ * U.val = 1 from U.2.1, smul_mul_assoc, one_mul])
    (semisimple_cyclic (.ofAdd 1) (Param.Deligne.semisimple_diagonal _) fun g => ⟨g.toAdd, by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩)
    fun g => (tr _).trans (trace_diagonal _).symm
  have := hX (.ofAdd 1)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, show π (.ofAdd 1) = u from zpow_one u] at this
  exact ⟨X, (Units.ext hd).trans this⟩

variable {k : Fld} {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ}

theorem torus {φ : ComplexDualGroup k E n → ℂ}
    (reg : φ ∈ Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : ComplexDualGroup k E n => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c})
    (p : ∀ i, Emb k (E i) → Fin (n i) → ℤ × ℂ) (N : Multiset (ℤ × ℂ)) (ψ : ℤ × ℂ → ℂ) (zero : ψ 0 = 1) (add : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (h : ∀ u d, (∀ i t, (d i t).val = diagonal fun b => Arch.ch (p i t b) u) → φ d = (N.map fun a => Arch.ch a u).sum)
    (g : ComplexDualGroup k E n) (hg : ∀ i t, (g i t).val = diagonal fun b => ψ (p i t b)) : φ g = (N.map ψ).sum := by
  let χ (a : ℤ × ℂ) (x : Option ℂˣ) : ℂ := x.elim (ψ a) (Arch.ch a)
  have χ0 : χ 0 = 1 := funext fun x => by
    rcases x with _ | u
    · exact zero
    · show AutomorphicRepresentationsGL.chC 0 0 u = 1
      simp [AutomorphicRepresentationsGL.chC]
  have χa (a b) : χ (a + b) = χ a * χ b := funext fun x => by
    rcases x with _ | u
    · exact add a b
    · exact Arch.chC_add _ _ _ _ u
  have inv (a b) (e : a + b = 0) (x) : χ a x * χ b x = 1 := (congrFun (χa a b) x).symm.trans (by rw [e, χ0]; rfl)
  let D (x : Option ℂˣ) : ComplexDualGroup k E n := fun i t => ⟨diagonal fun b => χ (p i t b) x, diagonal fun b => χ (-p i t b) x,
    by simp only [diagonal_mul_diagonal, inv _ _ (add_neg_cancel _), diagonal_one], by simp only [diagonal_mul_diagonal, inv _ _ (neg_add_cancel _), diagonal_one]⟩
  have dg {m : ℕ} (q : Fin m → ℤ × ℂ) (i j) : (fun x => diagonal (fun b => χ (q b) x) i j) ∈ Submodule.span ℂ (Set.range χ) := by
    by_cases e : i = j
    · simp only [e, diagonal_apply_eq]
      exact Submodule.subset_span ⟨_, rfl⟩
    · simp only [diagonal_apply_ne _ e]
      exact Submodule.zero_mem _
  have mem : (fun x => φ (D x)) ∈ Submodule.span ℂ (Set.range χ) := by
    refine Algebra.adjoin_induction (p := fun φ _ => (fun x => φ (D x)) ∈ Submodule.span ℂ (Set.range χ)) ?_ (fun c => ?_)
      (fun _ _ _ _ a b => add_mem a b) (fun _ _ _ _ a b => span_mul (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨_, χa a b⟩) a b) reg
    · rintro _ ⟨i, t, b, c, rfl | rfl⟩
      · exact dg (p i t) b c
      · exact dg (fun b => -p i t b) b c
    · simpa [Pi.smul_def] using Submodule.smul_mem _ c (Submodule.subset_span (R := ℂ) (s := Set.range χ) ⟨0, χ0⟩)
  have mem' : (N.map χ).sum ∈ Submodule.span ℂ (Set.range χ) := multiset_sum_mem _ fun a m => by
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 m
    exact Submodule.subset_span ⟨b, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (sub_mem mem mem')
  have val (x) : (c.sum fun a t => t * χ a x) = φ (D x) - (N.map fun a => χ a x).sum := by
    have := congrFun hc x
    rwa [Finsupp.sum, Finset.sum_apply, Pi.sub_apply, Pi.multiset_sum_apply, Multiset.map_map] at this
  have c0 : c = 0 := linearIndependent_iff.1 ((linearIndependent_monoidHom ℂˣ ℂ).comp Arch.ch Arch.ch_injective₂) c (funext fun u => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    exact (val (some u)).trans (sub_eq_zero.2 (h u _ fun _ _ => rfl)))
  have := val none
  rw [c0, Finsupp.sum_zero_index, eq_comm, sub_eq_zero] at this
  obtain rfl : g = D none := funext₂ fun i t => Units.ext (hg i t)
  exact this

theorem along_out (e : Qb →+* ℂ) (K : Fld) (t : Gal k) : along e ((t : Emb k K).out : Gal k) K = along e t K := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal k)) t
  rw [ha]
  exact RingHom.ext fun y => congrArg (fun b => e ((t : GQ) b)) ((K.mem_fixingSubgroup_iff _).1 a.2 y y.2)

variable [NumberField k] [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)}

theorem exists_parameters (L : Lift.LocalParameters k f) (l : Lift.Parameters k f) (w : InfinitePlace k) (e : Qb →+* ℂ) (h : along e 1 k = w.embedding) :
    ∃ l' : Lift.Parameters k f, l'.e w = e := by
  have lies (v) : along (Function.update l.e w e v) 1 k = v.embedding := by
    rcases eq_or_ne v w with rfl | ne
    · rw [Function.update_self, h]
    · rw [Function.update_of_ne ne, l.lies]
  choose q hq using fun e => (L.inf e).1
  choose J hJ using fun v : AutomorphicRepresentationsGL.RP k => ((L.inf _).2 _ (hq (Function.update l.e w e v.1))).2.1 (by rw [lies]; exact InfinitePlace.isReal_iff.1 v.2)
  exact ⟨⟨l.fin, l.isFin, _, lies, _, fun _ => hq _, J, hJ⟩, Function.update_self w e l.e⟩

theorem exists_over (k : Fld) [NumberField k] (e : Qb →+* ℂ) : ∃ (e' : Qb →+* ℂ) (ε : ℂ) (w : InfinitePlace k), along e' 1 k = w.embedding ∧
    ∀ (K : Fld) [NumberField K] (B : Isob K) (t : GQ), ((pE B (along e t K)).map fun q : ℤ × ℂ => -(q.2 + (q.1 : ℂ) / 2)) =
      (pE B (along e' t K)).map fun q : ℤ × ℂ => -(q.2 + ε * q.1 / 2) := by
  rcases InfinitePlace.embedding_mk_eq (along e 1 k) with h | h
  · exact ⟨e, 1, _, h.symm, fun _ _ _ _ => by simp only [one_mul]⟩
  · refine ⟨ComplexEmbedding.conjugate e, -1, _, h.symm, fun K _ B t => ?_⟩
    have : pE B (along (ComplexEmbedding.conjugate e) t K) = (pE B (along e t K)).map fun a => (-a.1, a.2) :=
      (Multiset.bind_congr fun π _ => AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj π.f (along e t K)).trans (Multiset.map_bind ..).symm
    rw [this, Multiset.map_map]
    exact Multiset.map_congr rfl fun q _ => by simp

end CocharAux
open CocharAux

theorem CocharAux.main (C : ComplexLifts) (A : Algebraic) (F : Functorial) : HodgeTateCocharacter := by
  intro k _ s E _ hE ℓ _ c j σ f x ρ τ e u en co P
  obtain ⟨-, L, ⟨l⟩, C⟩ := C k s E f fun i => ⟨hE i, u i⟩
  obtain ⟨e', ε, w, lies, key⟩ := exists_over k (σ.toRingHom.comp e)
  obtain ⟨l, rfl⟩ := exists_parameters L l w e' lies
  have wt (i) (t : Gal k) (h) : Weights (j i) (τ i) (e.comp ((t : GQ) : Qb →+* Qb)) h ↔ h.map (Int.cast : ℤ → ℂ) =
      (pE ((f i).map (normTwist (x i))) (along (l.e w) t (E i))).map fun q : ℤ × ℂ => -(q.2 + ε * q.1 / 2) :=
    (FunctorialOperations.st_weights _ (j i) ℓ _ σ _ _ (co i) _ h).trans (by rw [← key]; rfl)
  let T := Std.twist x (l.inf w) (fun u => 2 * Real.log ‖(u : ℂ)‖) fun a b => by
    rw [Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 a.ne_zero) (norm_ne_zero_iff.2 b.ne_zero), ofReal_add, mul_add]
  have right (u) : (T u).right = 1 := (mul_one _).trans (l.isInf w u).1
  let S (i) (t : Emb k (E i)) : ℂˣ →* GL (Fin (AutomorphicTensorProduct.rank (f i))) ℂ := .mk' (fun u => (T u).left i t) fun a b => by
    rw [map_mul, SemidirectProduct.mul_left, right, map_one]
    rfl
  have tr (i) (t : Gal k) (u) : (S i t u).val.trace = ((pE ((f i).map (normTwist (x i))) (along (l.e w) t (E i))).map fun q => Arch.ch q u).sum :=
    ((C x).1 l).complex w u i t
  constructor
  · have ex (i) (t : Gal k) : ∃ a : Fin (AutomorphicTensorProduct.rank (f i)) → ℤ, Weights (j i) (τ i) (e.comp ((t : GQ) : Qb →+* Qb)) (Finset.univ.val.map a) := by
      obtain ⟨h, own, -⟩ := ((co i).exact.choose_spec.weights (e.comp ((t : GQ) : Qb →+* Qb))).1
      have a := congrArg Multiset.card ((wt i t h).1 own)
      have b := tr i t 1
      simp only [map_one, Units.val_one, trace_one, Multiset.map_const', Multiset.sum_replicate, nsmul_one, Nat.cast_inj] at b
      rw [Multiset.card_map, Multiset.card_map, ← b] at a
      obtain ⟨p, rfl, -⟩ := exists_enum (fun _ => ()) (fun _ : Fin (AutomorphicTensorProduct.rank (f i)) => ()) Finset.univ h (by
        rw [Multiset.map_const', Multiset.map_const', a]
        rfl)
      exact ⟨p, own⟩
    choose a ha using ex
    exact ⟨fun i t => a i t.out, fun i t => (wt i t _).2 (along_out (l.e w) (E i) t ▸ (wt i _ _).1 (ha i _))⟩
  intro a m r h ha alg wh z g hg
  obtain ⟨Y, y, -⟩ := ((C x).2 m r ((A k s E hE _ m r).1 alg)).1
  replace wh := ((FunctorialOperations.st_weights k c ℓ m σ _ Y (((F k s E hE ℓ c j σ f x ρ u ⟨τ, en, co⟩ m r alg).1 Y).2 y) e h).1 wh).trans (key k Y 1)
  rw [lies] at wh
  have ex (i) (t : Emb k (E i)) : ∃ p : Fin (AutomorphicTensorProduct.rank (f i)) → ℤ × ℂ, (∀ u, (S i t u).val.trace = ∑ b, Arch.ch (p b) u) ∧ ∀ b, -((p b).2 + ε * (p b).1 / 2) = a i t b := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
    have := (wt i t _).1 (ha i t)
    rw [Multiset.map_map] at this
    obtain ⟨p, e, hp⟩ := exists_enum _ _ _ _ this.symm
    refine ⟨p, fun u => ?_, fun b => hp b (Finset.mem_univ b)⟩
    rw [tr, e, Multiset.map_map]
    rfl
  choose p hp hq using ex
  have pow (b : ℤ) : (z : ℂ) ^ b = exp (b * log z) := by rw [exp_int_mul, exp_log z.ne_zero]
  have reg := Subalgebra.sum_mem _ (t := Finset.univ) fun b _ => alg.2 b b
  rw [Finset.sum_fn] at reg
  refine (CocharAux.torus (φ := fun g => (r ⟨g, 1⟩).val.trace) reg p (pE Y w.embedding) (fun q => exp (-(q.2 + ε * q.1 / 2) * log z))
    (by simp) (fun q q' => ?_) (fun v d hd => .trans ?_ ((y l).2.2 w v)) g fun i t => ?_).trans ?_
  · rw [← exp_add, Prod.fst_add, Prod.snd_add, Int.cast_add]
    exact congrArg exp (by ring)
  · choose X hX using fun i t => conj_diagonal (S i t) (fun _ => ⟨_, _, mul_central ..⟩) _ (hp i t) v _ (hd i t)
    have : (⟨d, 1⟩ : ComplexLGroup k E _) = .inl X * T v * (SemidirectProduct.inl X)⁻¹ := by
      rw [show T v = .inl (T v).left from SemidirectProduct.ext rfl (right v), ← map_inv, ← map_mul, ← map_mul]
      exact congrArg SemidirectProduct.inl (funext₂ hX)
    rw [this, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj]
    rfl
  · rw [hg]
    exact congrArg diagonal (funext fun b => by rw [hq]; exact pow _)
  · have := congrArg (Multiset.map fun x => exp (x * log z)) wh
    rw [Multiset.map_map, Multiset.map_map] at this
    simp only [pow]
    exact congrArg Multiset.sum this.symm

theorem cocharacter (L : LGroupGaloisRepresentationsTheorem) : HodgeTateCocharacter := CocharAux.main L.1.2.1.2.2.2.2.2.1 L.2.2.2.1 L.2.2.2.2.2.2.2.2.2.1

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
