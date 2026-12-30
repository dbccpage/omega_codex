import Gln.Results.AllFields.Lifts.Reduction
import Gln.Results.AllFields.Lifts.ChartsGaloisGroups
import Gln.Results.AllFields.Lifts.ChartsReindexing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Qb Gal)

variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ)

def chartOf {k : Fld} [NumberField k] {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F} (lies : ∀ a : k, J a = algebraMap F _ (σ a)) {K : Fin s → Fld} [∀ i, NumberField (K i)]
    {le : ∀ i, k ≤ K i} {τ : ∀ i, K i ≃+* E i} (comm : ∀ i (a : k), τ i (AutomorphicRepresentationsGL.incl (le i) a) = algebraMap F (E i) (σ a)) : Chart F E n :=
  ⟨k, σ, J, lies, K, le, τ, comm, groupOf lies comm (φ := FunctorialOperations.galoisPermuteComplexDual k K n) fun _ _ _ _ => rfl, fun a z => galOf_apply lies a.right z, fun a i u _ h =>
    congrArg (a.left i) ((Equiv.symm_apply_eq _).2 (AlgHom.ext ((τ i).surjective.forall.2 fun y => (h y).trans (embOf_apply lies (comm i) u y).symm)))⟩

theorem st_chartOn : St_chartOn := fun _ _ _ _ _ _ _ _ _ _ _ _ n _ _ σ _ _ _ _ comm =>
  let ⟨J, lies⟩ := exists_lies σ
  ⟨J, lies, _, (chartOf n lies comm).right, (chartOf n lies comm).left, ⟨⟨_, rfl⟩⟩⟩

theorem exists_chart [NumberField F] [∀ i, NumberField (E i)] (t : ∀ i, Emb F (E i)) : ∃ C : Chart F E n, ∀ i y, t i (C.τ i y) = C.J y := by
  obtain ⟨f⟩ := nonempty_algHom ℚ F Qb
  obtain ⟨k, _, σ, -⟩ := exists_model f.toRingHom
  obtain ⟨J, lies⟩ := exists_lies σ
  choose K _ τ h using fun i => exists_model (J.symm.toRingHom.comp (t i).toRingHom)
  have fit (i) (y : K i) : t i (τ i y) = J y := J.symm_apply_eq.1 (h i y)
  have up (i) (a : k) : (((τ i).symm (algebraMap F (E i) (σ a)) : K i) : Qb) = a := J.injective (by rw [← fit, (τ i).apply_symm_apply, (t i).commutes, lies])
  have le (i) : k ≤ K i := fun a m => (congrArg (· ∈ K i) (up i ⟨a, m⟩)).mp (Subtype.prop _)
  exact ⟨chartOf n lies (le := le) (τ := τ) fun i a => (τ i).eq_symm_apply.1 (Subtype.ext (up i a).symm), fit⟩

namespace Chart
variable {n} (C : Chart F E n) {m : ℕ} (r : LGroup ℂ F E n →* GL (Fin m) ℂ)

theorem rank [NumberField F] [∀ i, NumberField (E i)] (i) : C.k.relfinrank (C.K i) = Module.finrank F (E i) :=
  (LGroupGaloisRepresentations.LGroupRepresentations.index_eq (C.le i)).symm.trans ((Nat.card_congr (C.emb i)).trans (AlgHom.natCard_of_splits F (E i) _ fun _ => IsAlgClosed.splits _))

theorem Φ_inl (a) : C.Φ ⟨a, 1⟩ = ⟨fun i t => a i ((C.emb i).symm t), 1⟩ := (C.Φ_eq _).trans (SemidirectProduct.ext rfl (map_one C.gal))
theorem Φ_mk (a : Dual ℂ F E n) (g) : C.Φ ⟨fun i t => a i (C.emb i t), C.gal.symm g⟩ = ⟨a, g⟩ :=
  (congrArg C.Φ (C.Φ_symm_eq ⟨a, g⟩)).symm.trans (C.Φ.apply_symm_apply _)
theorem Φ_mk_one (a : Dual ℂ F E n) : C.Φ ⟨fun i t => a i (C.emb i t), 1⟩ = ⟨a, 1⟩ := by rw [← C.Φ_mk a 1, map_one]

theorem holomorphic_iff [CharZero F] : IsHolomorphic r ↔ FunctorialOperations.IsHolomorphic (r.comp C.Φ.toMonoidHom) := by
  have : ∀ i, Finite (Emb F (E i)) := fun i => .of_equiv _ (C.emb i)
  refine ⟨fun ⟨c, h⟩ => ⟨?_, fun p q => ?_⟩, fun ⟨c, h⟩ => ⟨?_, fun p q => ?_⟩⟩
  · exact (c.comp ((continuous_reindex fun i => (C.emb i).symm).prodMap C.continuous_gal)).congr fun a => congrArg r (C.Φ_eq ⟨a.1, a.2⟩).symm
  · exact (hol_reindex (fun i => (C.emb i).symm) (h p q)).imp fun φ x a => ⟨(x a).1, (congrArg (fun b => (r b).val p q) (C.Φ_inl a)).trans (x a).2⟩
  · exact (c.comp ((continuous_reindex fun i => C.emb i).prodMap C.continuous_gal_symm)).congr fun a => congrArg r (C.Φ_mk a.1 a.2)
  · exact (hol_reindex (fun i => C.emb i) (h p q)).imp fun φ x a => ⟨(x a).1, (congrArg (fun b => (r b).val p q) (C.Φ_mk_one a)).symm.trans (x a).2⟩

theorem algebraic_iff [CharZero F] : IsAlgebraicLRepresentation r ↔ LGroupGaloisRepresentations.IsAlgebraicLGroupRep (r.comp C.Φ.toMonoidHom) := by
  refine ⟨fun ⟨c, h⟩ => ⟨?_, fun p q => ?_⟩, fun ⟨⟨N, _, c⟩, h⟩ => ⟨?_, fun p q => ?_⟩⟩
  · obtain ⟨N, fd, x⟩ := LGroupGaloisRepresentations.LGroupRepresentations.exists_field ((c.preimage C.continuous_gal).mem_nhds (show r ⟨1, C.gal 1⟩ = 1 by rw [map_one]; exact map_one r))
    exact ⟨N, fd, fun g mem => (congrArg r (C.Φ_eq ⟨1, g⟩)).trans (x g mem)⟩
  · exact (congrArg (· ∈ _) (funext fun a => congrArg (fun b => (r b).val p q) (C.Φ_inl a))).mpr (alg_reindex (fun i => (C.emb i).symm) (h p q))
  · refine Subgroup.isOpen_of_mem_nhds (r.comp SemidirectProduct.inr).ker (g := 1) (mem_of_superset
      (((N.fixingSubgroup_isOpen.preimage continuous_subtype_val).preimage C.continuous_gal_symm).mem_nhds ?_) fun g hg => (congrArg r (C.Φ_mk 1 g)).symm.trans (c _ hg))
    show (C.gal.symm 1).1 ∈ N.fixingSubgroup
    rw [map_one]
    exact one_mem _
  · exact (congrArg (· ∈ _) (funext fun a => congrArg (fun b => (r b).val p q) (C.Φ_mk_one a))).mp (alg_reindex (fun i => C.emb i) (h p q))

theorem act_iff (a i u t) : act (C.Φ a).right (C.emb i u) = C.emb i t ↔ a.right • u = t := by rw [C.Φ_right, C.act_emb, Equiv.apply_eq_iff_eq]

theorem induced_iff (i) : IsInducedStandard r i ↔ LGroupGaloisRepresentations.IsInducedStandard (r.comp C.Φ.toMonoidHom) i := by
  refine ⟨fun ⟨e, h⟩ => ⟨((C.emb i).prodCongr (.refl _)).trans e, fun a t u p q => ?_⟩, fun ⟨e, h⟩ => ⟨((C.emb i).symm.prodCongr (.refl _)).trans e, fun a t u p q => ?_⟩⟩
  · exact (h (C.Φ a) (C.emb i t) (C.emb i u) p q).trans (ite_eq_ite' (C.act_iff a i u t) (by rw [C.Φ_left]))
  · obtain ⟨a, rfl⟩ := C.Φ.surjective a
    refine (h a ((C.emb i).symm t) ((C.emb i).symm u) p q).trans (ite_eq_ite' ?_ ?_)
    · rw [← C.act_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [← C.Φ_left, Equiv.apply_symm_apply]

theorem asai_iff [NumberField F] [∀ i, NumberField (E i)] (i) (ε : ℤˣ) (c : ε = 1 ∨ Module.finrank F (E i) = 2) : IsAsai r i ε ↔ LGroupGaloisRepresentations.IsAsai (r.comp C.Φ.toMonoidHom) i ε := by
  have x (a) : ε = 1 ∨ ((∀ t : Emb F (E i), act (C.Φ a).right t = t) ↔ a.right.1 ∈ Gal (C.K i)) := c.imp_right fun two =>
    (C.emb i).surjective.forall.trans ((forall_congr' fun t => C.act_iff a i t t).trans (fix_iff_of_two (C.le i) ((C.rank i).trans two) _))
  have y (a) (p q : Emb F (E i) → Fin (n i)) : ∏ᶠ t, (a.left i t).val (p (C.emb i t)) (q (C.emb i (a.right⁻¹ • t))) =
      ∏ᶠ t, ((C.Φ a).left i t).val (p t) (q (act (C.Φ a).right⁻¹ t)) :=
    finprod_eq_of_bijective _ (C.emb i).bijective fun t => by rw [C.Φ_left, C.Φ_right, ← map_inv, C.act_emb]
  let b : (Emb F (E i) → Fin (n i)) ≃ (LocalLanglandsTheory.Emb C.k (C.K i) → Fin (n i)) := (C.emb i).symm.arrowCongr (.refl _)
  refine ⟨fun ⟨e, h⟩ => ⟨b.symm.trans e, fun a p q => ?_⟩, fun ⟨e, h⟩ => ⟨b.trans e, fun a p q => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := b.surjective p
    obtain ⟨q, rfl⟩ := b.surjective q
    rw [Equiv.trans_apply, Equiv.trans_apply, b.symm_apply_apply, b.symm_apply_apply]
    exact (h (C.Φ a) p q).trans (congrArg₂ (· * ·) (sign_eq (x a)) (y a p q).symm)
  · obtain ⟨a, rfl⟩ := C.Φ.surjective a
    exact (h a (b p) (b q)).trans (congrArg₂ (· * ·) (sign_eq (x a)).symm (y a p q))
end Chart

theorem st_chart : St_chart := fun _ _ _ _ F _ _ _ E _ _ _ n =>
  have t (i) : Emb F (E i) := (nonempty_algHom F (E i) _).some
  ⟨⟨(exists_chart n t).choose⟩, ⟨fun i => (exists_closure (t i)).choose⟩, fun C => ⟨C.rank, fun _ _ => C.Φ_inl _, fun _ r =>
    ⟨C.holomorphic_iff r, C.algebraic_iff r, fun i => ⟨C.induced_iff r i, C.asai_iff r i⟩⟩⟩⟩

end SectionsAndComplements.Close.FunctorialLifts
