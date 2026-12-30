import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.Coherence

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function RingTheory.Sequence

namespace Duality
variable {R V W U : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]
  {f : V →ₗ[R] W} {g : W →ₗ[R] U}

theorem surjective_of_exact (E : Exact f g) (_ : Subsingleton U) : Surjective f := fun w => (E w).1 (Subsingleton.elim ..)

theorem injective_of_exact (E : Exact f g) (_ : Subsingleton V) : Injective g :=
  (injective_iff_map_eq_zero g).2 fun w z => ((E w).1 z).elim fun v e => by rw [← e, Subsingleton.elim v 0, map_zero]

open Pointwise in
theorem isWeaklyRegular_cons {t : R} (E : Exact (t • · : V → V) f) (hf : Surjective f) (s : List R) :
    IsWeaklyRegular V (t :: s) ↔ IsSMulRegular V t ∧ IsWeaklyRegular W s := by
  have e : t • ⊤ = f.ker := Submodule.ext fun v => by simp [E v, Submodule.mem_smul_pointwise_iff_exists]
  rw [isWeaklyRegular_cons_iff, (Submodule.quotEquivOfEq _ _ e ≪≫ₗ f.quotKerEquivOfSurjective hf).isWeaklyRegular_congr]

variable {k : Type} [Field k] {X : Variety k} (x : X.Point) {M : Type} [AddCommGroup M] [Module X.A M] {a : X.A}

theorem stalkMap_lsmul (a : X.A) : ⇑(x.stalkMap (LinearMap.lsmul X.A M a)) = (a • ·) :=
  funext (LocalizedModule.induction_on fun _ _ => by simp [LocalizedModule.smul'_mk])

theorem finite_stalk (hM : X.Coherent M) : Module.Finite x.Ring (x.Stalk M) := by
  obtain ⟨S, fg, null⟩ := hM
  have := Module.Finite.iff_fg.2 fg
  exact .of_surjective (x.stalkMap S.subtype) (SurjOn.of_null (S := {x}) (by rwa [S.range_subtype]) x rfl)

variable {x} in
theorem nakayama (hM : X.Coherent M) (ha : a ∈ x.ideal) (s : Surjective (a • · : x.Stalk M → x.Stalk M)) : Subsingleton (x.Stalk M) := by
  have := finite_stalk x hM
  by_contra! n
  refine Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (M := x.Stalk M) (IsLocalRing.maximalIdeal_le_jacobson (R := x.Ring) _)
    (le_antisymm (s.forall.2 fun m _ => ?_) le_top)
  rw [← algebraMap_smul x.Ring]
  exact Submodule.smul_mem_smul ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.ideal a).2 ha) trivial

end Duality

open Duality
variable {k : Type} [Field k] {X : Variety k} {M N P Q : X.Mod} {x : X.Point} {t : X.Form} {s : List X.Form} {u : M →ₗ[X.A] N} {v : N →ₗ[X.A] P}

abbrev Mod.DualAt (M : X.Mod) (i : ℕ) (x : X.Point) : Type := x.Stalk (M.dualCohomology i)

abbrev Mod.Shifts.dualAt (hu : M.Shifts N u) (x : X.Point) : x.Stalk N.kDual →ₗ[x.Ring] x.Stalk M.kDual := x.stalkMap hu.dual

theorem Mod.Shifts.exactAt (hu : M.Shifts N u) (hv : N.Shifts P v) (E : Exact u v) (x : X.Point) : Exact (hv.dualAt x) (hu.dualAt x) :=
  ExactOn.of_exact (S := {x}) (hu.exact hv E) x rfl

theorem Coherent.subsingleton_dualAt (hM : X.Coherent M) (hx : x ∉ X.supp M) (i : ℕ) : Subsingleton (M.DualAt i x) := by
  obtain ⟨S, fg, null⟩ := hM
  have := Module.Finite.iff_fg.2 fg
  rw [← null.supp_sub_eq, supp_eq_zeros] at hx
  obtain ⟨a, ha, n⟩ := Set.not_subset.1 hx
  have z : X.mapH i (LinearMap.lsmul X.A M a) = 0 := mapH_eq_zero fun m b hb => (null_quotient.1 null m b hb).imp fun _ e =>
    (smul_comm _ a m).trans (Submodule.mem_annihilator.1 ha _ e)
  refine notMem_supp_iff_stalk.1 (notMem_supp.2 fun f => ⟨a, n, Mod.Functional.ext fun c => ?_⟩)
  exact (congrArg (Mod.Functional.lin f) ((mapH_lsmul a c).symm.trans (LinearMap.congr_fun z c))).trans (map_zero _)

variable (x s M Q) in
structure Duality.Cuts : Prop where
  coherent : X.Coherent M
  regular : IsWeaklyRegular (x.Stalk M) (s.map Form.val)
  quotient : ∃ p : M →ₗ[X.A] Q, M.Shifts Q p ∧ Surjective p ∧ (∀ t ∈ s, ∀ q : Q, t.val • q = 0) ∧
    ∀ m, p m = 0 → ∃ a ∉ x.ideal, a • m ∈ (Ideal.ofList (s.map Form.val) • ⊤ : Submodule X.A M)

variable [X.Projective]

theorem Mod.Shifts.bijective_dualAt (hu : M.Shifts N u) (hM : X.Coherent M) (s : Surjective u) (inj : ∀ m, u m = 0 → ∃ a ∉ x.ideal, a • m = 0)
    (i : ℕ) : Bijective ((hu.mapH i).dualAt x) := by
  have := M.homog_of_proj (S := u.ker) fun g _ z => hu.proj_eq_zero z g
  have E : X.ShortExact (M.incl u.ker).hom u := .of_exact u.ker.injective_subtype u.exact_subtype_ker_map s
  have z := Coherent.subsingleton_dualAt (M := M.sub u.ker) (x := x) (hM.sub _) <| Variety.notMem_supp.2 fun m =>
    (inj m.1 m.2).imp fun _ => And.imp_right fun e => Subtype.ext e
  have hi := (M.incl u.ker).shifts
  exact ⟨injective_of_exact ((hu.mapH i).exactAt (hi.δ hu E i) (E.exact₃ i) x) (z _),
    surjective_of_exact ((hi.mapH i).exactAt (hu.mapH i) (E.exact₂ i) x) (z _)⟩

namespace Duality

variable (x t M N) in
structure Sequence : Prop where
  zero : Surjective (t.val • · : M.DualAt 0 x → M.DualAt 0 x)
  succ (i : ℕ) : ∃ (δ : M.DualAt (i + 1) x →ₗ[x.Ring] N.DualAt i x) (π : N.DualAt i x →ₗ[x.Ring] M.DualAt i x),
    Exact (t.val • · : M.DualAt (i + 1) x → _) δ ∧ Exact δ π ∧ Exact π (t.val • · : _ → M.DualAt i x)

theorem sequence (hM : X.Coherent M) (r : IsSMulRegular (x.Stalk M) t.val) : Sequence M (Mod.coker (M.mul t)) x t := by
  let I := (M.mul t).hom.range
  have hu : M.Shifts (Mod.image (M.mul t)) (M.mul t).hom.rangeRestrict := (M.mul t).shifts
  have hv : (Mod.image (M.mul t)).Shifts M I.subtype := ⟨t.deg, fun _ _ => id⟩
  have hp : M.Shifts (Mod.coker (M.mul t)) I.mkQ := ⟨-t.deg, fun g m hm => ⟨m, by simpa, rfl⟩⟩
  have E : X.ShortExact I.subtype I.mkQ := .sub I
  have b := hu.bijective_dualAt (x := x) hM (LinearMap.surjective_rangeRestrict _) fun m z =>
    Point.injective_iff.1 (stalkMap_lsmul (M := M) x t.val ▸ r) m (congrArg Subtype.val z)
  let e (i) := LinearEquiv.ofBijective _ (b i)
  have comp (i) : (t.val • ·) = e i ∘ (hv.mapH i).dualAt x := by
    rw [← stalkMap_lsmul, ← M.dual_mapCohomology_lsmul]
    refine congrArg DFunLike.coe ((congrArg x.stalkMap ?_).trans (x.stalkMap_comp (hv.mapH i).dual (hu.mapH i).dual))
    ext f c
    exact congrArg f.lin (mapH_mapH I.subtype (M.mul t).hom.rangeRestrict c).symm
  refine ⟨comp 0 ▸ (b 0).2.comp (SurjOn.of_surjective (S := {x}) ((hv.mapH 0).surjective E.injective) x rfl), fun i =>
    ⟨(hv.δ hp E i).dualAt x ∘ₗ (e _).symm.toLinearMap, (hp.mapH i).dualAt x, fun f => ?_, ?_, ?_⟩⟩
  · rw [comp]
    exact ((hv.δ hp E i).exactAt (hv.mapH _) (E.exact₁ i) x _).trans (exists_congr fun _ => (e _).eq_symm_apply)
  · exact (e _).symm.surjective.comp_exact_iff_exact.2 ((hp.mapH i).exactAt (hv.δ hp E i) (E.exact₃ i) x)
  · exact comp i ▸ ((hv.mapH i).exactAt (hp.mapH i) (E.exact₂ i) x).comp_injective _ (e i).injective (map_zero _)

theorem Sequence.subsingleton (S : Sequence M N x t) (hM : X.Coherent M) (ht : t.val ∈ x.ideal) {i : ℕ} (_ : Subsingleton (N.DualAt i x)) :
    Subsingleton (M.DualAt (i + 1) x) := by
  obtain ⟨δ, -, E, -⟩ := S.succ i
  exact nakayama (hM.coherent_dualCohomology _) ht fun f => (E f).1 (Subsingleton.elim ..)

namespace Cuts

theorem nil (C : Cuts M Q x []) (i : ℕ) : Subsingleton (Q.DualAt i x) ↔ Subsingleton (M.DualAt i x) := by
  obtain ⟨p, hp, s, -, inj⟩ := C.quotient
  exact (Equiv.ofBijective _ (hp.bijective_dualAt C.coherent s (by simpa using inj) i)).subsingleton_congr

theorem cons (C : Cuts M Q x (t :: s)) : ∃ N, Sequence M N x t ∧ Cuts N Q x s := by
  obtain ⟨p, ⟨e, he⟩, surj, z, inj⟩ := C.quotient
  let I : Submodule X.A M := (M.mul t).hom.range
  have r := (isWeaklyRegular_cons (t := t.val) (f := (x.stalkMap I.mkQ).restrictScalars X.A)
    (stalkMap_lsmul (M := M) x t.val ▸ ExactOn.of_exact (S := {x}) (LinearMap.exact_map_mkQ_range _) x rfl)
    (SurjOn.of_surjective (S := {x}) I.mkQ_surjective x rfl) _).1 C.regular
  refine ⟨_, sequence C.coherent r.1, C.coherent.quot I, r.2, I.liftQ p ?_, ⟨t.deg + e, ?_⟩, .of_comp (g := I.mkQ) surj,
    fun t ht => z t (.tail _ ht), I.mkQ_surjective.forall.2 fun m hm => (inj m hm).imp fun a => And.imp_right fun ha => ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact (p.map_smul _ m).trans (z t (.head _) _)
  · rintro g _ ⟨m, hm, rfl⟩
    exact add_assoc g _ _ ▸ he _ m hm
  · rw [List.map_cons, Ideal.ofList_cons_smul] at ha
    refine sup_le ?_ (Submodule.smul_top_le_comap_smul_top _ I.mkQ) ha
    rintro _ ⟨m, -, rfl⟩
    exact I.le_comap_mkQ _ ⟨m, rfl⟩

theorem below (C : Cuts M Q x s) (mem : ∀ t ∈ s, t.val ∈ x.ideal) : ∀ i < s.length, Subsingleton (M.DualAt i x) := by
  induction s generalizing M with
  | nil => simp
  | cons t s ih =>
    obtain ⟨N, S, C'⟩ := C.cons
    rw [List.forall_mem_cons] at mem
    rintro (_ | i) hi
    exacts [nakayama (C.coherent.coherent_dualCohomology _) mem.1 S.zero, S.subsingleton C.coherent mem.1 (ih C' mem.2 i (by simpa using hi))]

theorem lower (C : Cuts M Q x s) {D : ℕ} (H : ∀ i < D + s.length, Subsingleton (M.DualAt i x)) : ∀ i < D, Subsingleton (Q.DualAt i x) := by
  induction s generalizing M with
  | nil => exact fun i hi => (C.nil i).2 (H i hi)
  | cons t s ih =>
    obtain ⟨N, S, C'⟩ := C.cons
    refine ih C' fun i hi => ?_
    obtain ⟨δ, π, -, E, -⟩ := S.succ i
    have := H i (Nat.lt_succ_of_lt hi)
    exact (injective_of_exact E (H _ (Nat.succ_lt_succ hi))).subsingleton

theorem top (C : Cuts M Q x s) (mem : ∀ t ∈ s, t.val ∈ x.ideal) (h₀ : Nontrivial (Q.DualAt 0 x)) (h₁ : Subsingleton (Q.DualAt 1 x)) :
    Subsingleton (M.DualAt (s.length + 1) x) ∧ Nontrivial (M.DualAt s.length x) ∧ IsWeaklyRegular (M.DualAt s.length x) (s.map Form.val) := by
  induction s generalizing M with
  | nil => exact ⟨(C.nil 1).1 h₁, not_subsingleton_iff_nontrivial.1 (mt (C.nil 0).2 (not_subsingleton _)), .nil _ _⟩
  | cons t s ih =>
    obtain ⟨N, S, C'⟩ := C.cons
    rw [List.forall_mem_cons] at mem
    obtain ⟨z, n, r⟩ := ih C' mem.2
    obtain ⟨δ, _, E, E', -⟩ := S.succ s.length
    obtain ⟨_, π, -, -, F⟩ := S.succ (s.length + 1)
    have surj := surjective_of_exact E' (C.below (List.forall_mem_cons.2 mem) _ (Nat.lt_succ_self _))
    exact ⟨S.subsingleton C.coherent mem.1 z, surj.nontrivial, (isWeaklyRegular_cons (f := δ.restrictScalars X.A) E surj _).2
      ⟨injective_of_exact (f := π.restrictScalars X.A) (g := LinearMap.lsmul X.A _ t.val) F z, r⟩⟩

end Cuts
end Duality
end RamanujanBound.Variety
