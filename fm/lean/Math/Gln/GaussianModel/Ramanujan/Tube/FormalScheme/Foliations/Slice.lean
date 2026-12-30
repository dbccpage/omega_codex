import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.InvariantCoordinates

set_option backward.isDefEq.respectTransparency false

namespace RamanujanBound.Tube.Leaves
open Roots
variable {k R S : Type} [Field k] {e d Q : ℕ} {ℒ : Leaves k e d} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

theorem isNilpotent_of_points [IsAlgClosed k] [Algebra.FiniteType k S] {x : S} (h : ∀ g : S →ₐ[k] k, g x = 0) : IsNilpotent x := by
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := k)
  refine (Ideal.radical_eq_jacobson (⊥ : Ideal S)).ge (Ideal.mem_sInf.2 fun m ⟨_, _⟩ => ?_)
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (S ⧸ m)
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero (IsAlgClosed.lift : S ⧸ m →ₐ[k] k)).1 (h (IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k m))))

theorem finiteType_of_point (a : ℒ.Fn →ₐ[k] S) (s : Function.Surjective a) (nil : ∀ f ∈ ℒ.I, IsNilpotent (a (ℒ.of f))) : Algebra.FiniteType k S :=
  .of_surjective (a.comp ℒ.of) (s.forall.2 (CompletedPolynomialRing.exists_eq a.toRingHom nil))

theorem isUnit_of_points [IsAlgClosed k] {f : ℒ.Fn} (h : ∀ a : _ →ₐ[k] k, ℒ.Near a a → a f ≠ 0) : IsUnit f := by
  by_contra n
  obtain ⟨M, max, m⟩ := exists_max_ideal_of_mem_nonunits n
  let a := Ideal.Quotient.mkₐ k M
  have nil (f) (m : f ∈ ℒ.I) : IsNilpotent (a (ℒ.of f)) := ⟨1, (pow_one _).trans <| Ideal.Quotient.eq_zero_iff_mem.2 <|
    Ideal.mem_sInf.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_map_of_mem (algebraMap _ ℒ.Fn) m)) ⟨bot_le, max⟩⟩
  have := finiteType_of_point a (Ideal.Quotient.mkₐ_surjective _ _) nil
  exact not_isNilpotent_one (isNilpotent_of_points (k := k) fun g =>
    (h _ ((near_self.2 nil).map g) ((congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans (map_zero g))).elim)

theorem Near.exists_tangent {a : ℒ.Fn →ₐ[k] k} (h : ℒ.Near a a) (i : Fin d) :
    ∃ t : ℒ.Fn →ₐ[k] DualNumber k, t.comp ℒ.of = tangent (a.comp ℒ.of) i ∧ ∀ f, (t f).fst = a f :=
  (exists_comp_of (ℒ.rel_tangent h i)).imp fun t E => ⟨E, fun f => .symm <|
    CompletedPolynomialRing.hom_ext a.toRingHom ((TrivSqZeroExt.fstHom k k k).comp t).toRingHom (near_self.1 h) (AlgHom.congr_fun <|
      show a.comp ℒ.of = (TrivSqZeroExt.fstHom k k k).comp (t.comp ℒ.of) by
        rw [E]; ext; simp [tangent, apply_ite TrivSqZeroExt.fst, TrivSqZeroExt.algebraMap_eq_inl]) f⟩

theorem snd_tangent {a : Ring k e d →ₐ[k] k} {i} {t : ℒ.Fn →ₐ[k] DualNumber k} (E : t.comp ℒ.of = tangent a i) (j) :
    (t (ℒ.of (.X j))).snd = if j = .inr i then 1 else 0 := by
  rw [← AlgHom.comp_apply, E]
  simp [tangent, apply_ite TrivSqZeroExt.snd, TrivSqZeroExt.algebraMap_eq_inl]

namespace Invariants
variable (ℛ : ℒ.Invariants R) {ρ : Fin e → R}

theorem jac_eq {a h} {t : Fin d → ℒ.Fn →ₐ[k] DualNumber k} (E : ∀ i, (t i).comp ℒ.of = tangent a i) (f) :
    ℛ.jac f a h = Matrix.det (.of fun j i => (t i (ℛ.incl (f j))).snd) := by
  simp only [jac, ← E, ev_eq_comp, AlgHom.comp_apply]

theorem isNilpotent [IsAlgClosed k] [Algebra.FiniteType k S] {a : _ →ₐ[k] S} (h : ℒ.Near a a) {f} (m : f ∈ ℛ.ideal) : IsNilpotent (a (ℛ.incl f)) :=
  isNilpotent_of_points (k := k) fun g => (AlgHom.congr_fun (ℛ.ev_eq_comp (h.map g)) f).symm.trans (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 m _) _)

noncomputable abbrev spec (a : ℒ.Fn →ₐ[k] S) : Roots Q ρ →ₐ[k] Roots Q fun i => a (ℛ.incl (ρ i)) := Roots.map (a.comp ℛ.incl) _ fun _ => rfl

def Slice (Φ : ℒ.Fn →ₐ[k] Roots Q ρ) : Prop :=
  ∀ ⦃S : Type⦄ [CommRing S] [Algebra k S] [Algebra.FiniteType k S] ⦃a : _ →ₐ[k] S⦄, ℒ.Near a a → Over a ((ℛ.spec a).comp Φ)

variable [NeZero Q]

theorem spec_ext {x z : Roots Q ρ}
    (h : ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a : _ →ₐ[k] S), ℒ.Near a a → ℛ.spec a x = ℛ.spec a z) : x = z :=
  (basis Q ρ).ext_elem fun α => sub_eq_zero.1 <| ℛ.eq_zero_of_near fun S _ _ _ a r => by
    simpa [sub_eq_zero] using congrArg ((basis ..).repr · α) (h S a r)

theorem exists_slice (p : ℕ) [Fact p.Prime] [CharP k p] : ∃ (n : ℕ) (ρ : Fin e → R) (Φ : _ →ₐ[k] Roots (p ^ (n + 1)) (ρ ^ p)), ℛ.Slice Φ := by
  obtain ⟨n, ρ, H⟩ := ℛ.exists_near p
  refine ⟨n, ρ, ?_⟩
  replace H (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a : _ →ₐ[k] S) (r : ℒ.Near a a) :
      ∃ b : _ →ₐ[k] Roots (p ^ (n + 1)) fun i => a (ℛ.incl ((ρ ^ p) i)), Over a b := r.exists_over p fun i => by
    simpa [mem_nilradical, pow_succ, pow_mul] using Ideal.mem_of_dvd (nilradical _) (sub_dvd_pow_sub_pow _ _ p) (H S a r i)
  generalize ρ ^ p = ρ at H
  choose b o using H
  have (f : ℒ.Fn) : ∃ x, ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] a r, ℛ.spec a x = b S a r f := by
    obtain ⟨v, h⟩ := ℛ.implicit (fun S _ _ _ a v => ∃ r, v = fun α => (basis ..).repr (b S a r f) α)
      (fun S _ _ _ a r => ⟨_, ⟨r, rfl⟩, fun _ h => h.2⟩) fun S T _ _ _ _ _ _ g a a' v r ⟨h, E⟩ => ⟨r.symm.left, by
        simp [E, ← ((o S a h).map r fun i => ℛ.apply_incl r (ρ i)).unique (o T a' r.symm.left)]⟩
    refine ⟨∑ α, v α • basis _ ρ α, fun S _ _ _ a r => (basis ..).ext_elem fun α => ?_⟩
    rw [repr_map, Module.Basis.repr_sum_self]
    exact congrFun (h S a r).2 α
  choose Φ E using this
  refine ⟨⟨⟨⟨⟨Φ, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, fun c => ?_⟩, fun S _ _ _ a r => by convert o S a r; exact AlgHom.ext fun f => E f S a r⟩
  all_goals exact ℛ.spec_ext fun S _ _ _ a r => by simp [E _ S a r]

namespace Slice
variable {ℛ} {Φ : ℒ.Fn →ₐ[k] Roots Q ρ} (H : ℛ.Slice Φ)
include H

theorem y (i) : Φ (ℒ.y i) = Y Q ρ i := ℛ.spec_ext fun S _ _ _ a r => by simpa using (H r).y i

theorem incl (f) : Φ (ℛ.incl f) = algebraMap R _ f := ℛ.spec_ext fun S _ _ _ a r => by simpa using ℛ.apply_incl (H r).near.symm f

theorem surjective : Function.Surjective Φ := fun x =>
  show x ∈ Φ.range from Roots.ind (fun f => ⟨_, H.incl f⟩) (fun _ _ => add_mem) (fun _ i m => mul_mem m ⟨_, H.y i⟩) x

theorem pow [AddPow (Roots Q ρ) Q] (g) : ∃ f, algebraMap R _ f = Φ g ^ Q ∧ ∀ a : _ →ₐ[k] k, ℒ.Near a a → a (ℛ.incl f) = a g ^ Q := by
  refine (Roots.exists_pow (Φ g)).imp fun f E => ⟨E, fun a r => sub_eq_zero.1 (IsNilpotent.eq_zero ?_)⟩
  refine (IsNilpotent.map_iff (Roots.injective (Q := Q) (c := fun i => a (ℛ.incl (ρ i))))).1 ?_
  have := (H r).near.symm.nil (g ^ Q)
  rw [AlgHom.comp_apply, map_pow Φ, ← E] at this
  simpa using this

theorem nil [AddPow (Roots Q ρ) Q] (φ : R →ₐ[k] S) (nil : ∀ f ∈ ℛ.ideal, IsNilpotent (φ f)) (f) (m : f ∈ ℒ.I) :
    IsNilpotent ((Roots.map φ _ fun _ => rfl).comp Φ (ℒ.of f)) := by
  obtain ⟨g, E, h⟩ := H.pow (ℒ.of f)
  refine .of_pow (m := Q) ?_
  rw [AlgHom.comp_apply, ← map_pow, ← E, Roots.map_algebraMap]
  refine (nil g (Ideal.mem_iInf.2 fun a => Ideal.mem_iInf.2 fun r => ?_)).map _
  obtain ⟨a, rfl⟩ := exists_comp_of r
  simp [ev_eq_comp, h a r, (near_self.1 r f m).eq_zero, NeZero.ne Q]

theorem lift [Algebra.FiniteType k S] {a : _ →ₐ[k] S} (r : ℒ.Near a a) (h) : (Roots.lift (a.comp ℛ.incl) (fun i => a (ℒ.y i)) h).comp Φ = a := by
  refine Near.unique ?_ (by simp [H.y])
  convert (H r).near.symm.map (Roots.lift (.id k S) (fun i => a (ℒ.y i)) h) using 1
  · refine AlgHom.ext fun f => ?_
    simp only [AlgHom.comp_apply]
    induction Φ f using Roots.ind <;> simp [*]
  · exact AlgHom.ext (by simp)

end Slice
end Invariants
end RamanujanBound.Tube.Leaves
