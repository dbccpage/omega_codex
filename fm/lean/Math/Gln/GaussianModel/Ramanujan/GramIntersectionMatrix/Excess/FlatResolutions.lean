import Gln.GaussianModel.Ramanujan.Cycles.Tor.Acyclic
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Hom
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage

noncomputable section
namespace RamanujanBound.Excess
open Function CategoryTheory Variety Variety.Mod
variable {k : Type} [Field k] {X Y : Variety k} {K P : X.Chain} {V : X.Mod} {x : X.Point} {n : ℕ}

theorem lift_linear {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [Module.Projective R M] (u : M →ₗ[R] N) (p : P →ₗ[R] N) (h : ∀ x, ∃ m, p m = u x) : ∃ v : M →ₗ[R] P, ∀ x, p (v x) = u x :=
  (Module.projective_lifting_property _ (u.codRestrict p.range h) p.surjective_rangeRestrict).imp fun _ e x =>
    congrArg Subtype.val (LinearMap.congr_fun e x)

theorem lift_graded {M N P : X.Mod} [Module.Finite X.A M] [Module.Projective X.A M] (u : M ⟶ N) (p : P ⟶ N) (h : ∀ x, ∃ m, p m = u x) :
    ∃ v : M ⟶ P, ∀ x, p (v x) = u x := by
  obtain ⟨v, hv, e⟩ := exists_preimage (ihomMap (𝟙 M) p) (M.homEquiv N u).2 ((lift_linear u.hom p.hom h).imp fun _ e => LinearMap.ext e)
  exact ⟨(M.homEquiv P).symm ⟨v, hv⟩, LinearMap.congr_fun e⟩

theorem exists_chainHom [∀ n, Module.Finite X.A (K.obj n)] [∀ n, Module.Projective X.A (K.obj n)] {e : K.obj 0 ⟶ V} {p : P.obj 0 ⟶ V}
    (z : ∀ m, e (K.d 0 m) = 0) (s : Surjective p.hom) (first : Exact (P.d 0).hom p.hom) (ex : ∀ n, Exact (P.d (n + 1)).hom (P.d n).hom) :
    ∃ u : K.Hom P, ∀ m, p (u.app 0 m) = e m := by
  let T (n : ℕ) := {a : K.obj n ⟶ P.obj n // ∀ x, ∃ m, P.d n m = a (K.d n x)}
  choose b hb using fun n (a : T n) => lift_graded (K.d n ≫ a.1) (P.d n) a.2
  obtain ⟨a, ha⟩ := lift_graded e p fun _ => s _
  let u (n) : T n := n.rec ⟨a, fun x => (first _).1 ((ha _).trans (z x))⟩ fun n a => ⟨b n a, fun x => (ex n _).1 (by simp [hb, K.dd])⟩
  exact ⟨⟨fun n => (u n).1, fun n => hb n (u n)⟩, ha⟩

structure Quasi (u : K.Hom P) (x : X.Point) : Prop where
  zero (p) : ∃ a ∉ x.ideal, ∃ q m, P.d 0 q - u.app 0 m = a • p
  succ {n p z} : z ∈ K.cycles n → P.d n p = u.app n z → ∃ a ∉ x.ideal, ∃ q m, P.d (n + 1) q - u.app (n + 1) m = a • p ∧ -K.d n m = a • z

namespace Quasi
variable {u : K.Hom P}

theorem surj (h : Quasi u x) {p} (hp : p ∈ P.cycles n) : ∃ a ∉ x.ideal, ∃ q, ∃ z ∈ K.cycles n, P.d n q - u.app n z = a • p := by
  cases n with
  | zero => obtain ⟨a, ha, q, m, e⟩ := h.zero p; exact ⟨a, ha, q, m, trivial, e⟩
  | succ n =>
    obtain ⟨a, ha, q, m, e, z⟩ := h.succ (zero_mem (K.cycles n)) (Eq.trans hp (map_zero _).symm)
    exact ⟨a, ha, q, m, show K.d n m = 0 by simpa using z, e⟩

theorem of_resolves {e : K.obj 0 ⟶ V} {p : P.obj 0 ⟶ V} (hK : K.Resolves e {x}) (first : Exact (P.d 0).hom p.hom)
    (ex : ∀ n, Exact (P.d (n + 1)).hom (P.d n).hom) (c : ∀ m, p (u.app 0 m) = e m) : Quasi u x where
  zero q := by
    obtain ⟨a, ha, m, h⟩ := surjOn_iff.1 hK.surj x rfl (p q)
    obtain ⟨r, hr⟩ := (first (a • q - u.app 0 m)).1 (by simp [c, h])
    exact ⟨a, ha, r, -m, by simp [hr]⟩
  succ {n q z} hz d := by
    obtain ⟨a, ha, m, h⟩ : ∃ a ∉ x.ideal, ∃ m, K.d n m = a • z := by
      cases n with
      | zero => exact (exactOn_iff hK.zero).1 hK.first x rfl z (by rw [← c, ← d, first.apply_apply_eq_zero])
      | succ n => exact (exactOn_iff (K.dd n)).1 (hK.exact n) x rfl z hz
    obtain ⟨r, hr⟩ := (ex n (a • q - u.app _ m)).1 (by simp [u.comm, h, d])
    exact ⟨a, ha, r, -m, by simp [hr, h]⟩

theorem pull (f : Map Y X) {y : Y.Point} (h : Quasi u (f.pt y)) [∀ n, Module.Flat X.A (K.obj n)] [∀ n, Module.Flat X.A (P.obj n)] {L : Y.Chain}
    (w : ∀ n, f.pull (K.obj n) ≅ L.obj n) (v : L.Hom (P.pull f))
    (hd : ∀ n m, L.d n ((w _).hom (f.toPull _ m)) = (w n).hom (f.toPull _ (K.d n m)))
    (hv : ∀ n m, v.app n ((w n).hom (f.toPull _ m)) = f.toPull _ (u.app n m)) : Quasi v y := by
  let e (n) := copair (P.d n) (-u.app n)
  let C : X.Chain := ⟨fun n => (P.obj (n + 1)).prod (K.obj n), fun n => Mod.pair (e _) (Mod.snd _ _ ≫ (-K.d n)), fun n m => by simp [e, P.dd, K.dd, u.comm]⟩
  have he (n m) : e n m = P.d n m.1 - u.app n m.2 := (sub_eq_add_neg ..).symm
  have zero (m) : e 0 (C.d 0 m) = 0 := by simp [C, e, P.dd, u.comm]
  have step {n} (m : C.obj n) (z : m.2 ∈ K.cycles n) (q : e n m = 0) : ∃ a ∉ (f.pt y).ideal, ∃ r, C.d n r = a • m := by
    obtain ⟨a, ha, q, r, b, c⟩ := h.succ z (sub_eq_zero.1 ((he ..).symm.trans q))
    exact ⟨a, ha, (q, r), Prod.ext ((he ..).trans b) c⟩
  have r : C.Resolves (e 0) {f.pt y} := by
    refine ⟨zero, surjOn_iff.2 ?_, (exactOn_iff zero).2 ?_, fun n => (exactOn_iff (C.dd n)).2 ?_⟩ <;> rintro _ rfl m
    · obtain ⟨a, ha, q, r, b⟩ := h.zero m
      exact ⟨a, ha, (q, r), (he ..).trans b⟩
    exacts [step m trivial, fun z => step m (neg_eq_zero.1 (congrArg Prod.snd z)) (congrArg Prod.fst z)]
  have ex := (r.acyclic_iff (T := f.rightExact) (U := f.pt ⁻¹' {f.pt y}) (Set.mapsTo_preimage ..)
    fun n => RightExact.acyclic_of_flatOn (flatOn_of_flat.prod flatOn_of_flat) (Set.mapsTo_univ ..)).1 (RightExact.acyclic_of_flat inferInstance)
  obtain ⟨θ, hθ⟩ : ∃ θ : ∀ n, f.Pull (C.obj n) ≃ₗ[Y.A] f.Pull (P.obj (n + 1)) × L.obj n,
      ∀ n m, θ n (f.toPull _ m) = (f.toPull _ m.1, (w n).hom (f.toPull _ m.2)) :=
    ⟨fun n => equiv (f.pullProd _ _) ≪≫ₗ .prodCongr (.refl ..) (equiv (w n)), fun _ _ => rfl⟩
  have one (n m) : f.pullLin (e n).hom m = f.pullLin (P.d n).hom (θ n m).1 - v.app n (θ n m).2 := by
    induction m using Map.Pull.induction f with
    | of m => rw [hθ, f.pullLin_toPull, he, hv, map_sub]; rfl
    | add a b ha hb => simp only [map_add, ha, hb, Prod.fst_add, Prod.snd_add]; abel
    | smul b m h => simp only [map_smul, h, Prod.smul_fst, Prod.smul_snd, smul_sub]
  have two (n m) : θ n (f.pullLin (C.d n).hom m) = (f.pullLin (e _).hom m, -L.d n (θ _ m).2) := by
    induction m using Map.Pull.induction f with
    | of m => rw [f.pullLin_toPull, hθ, hθ, hd, ← map_neg, ← map_neg]; rfl
    | add a b ha hb => simp only [map_add, ha, hb, Prod.snd_add, neg_add, Prod.mk_add_mk]
    | smul b m h => simp only [map_smul, h, Prod.smul_snd, Prod.smul_mk, smul_neg]
  refine ⟨fun p => ?_, fun {n p z} hz d => ?_⟩
  · obtain ⟨a, ha, m, q⟩ := surjOn_iff.1 (r.surj.pull f) y rfl p
    exact ⟨a, ha, _, _, (one 0 m).symm.trans q⟩
  obtain ⟨c, hc⟩ := (θ n).surjective (p, z)
  have e0 : f.pullLin (e n).hom c = 0 := by rw [one, hc]; exact sub_eq_zero.2 d
  obtain ⟨a, ha, m, q⟩ : ∃ a ∉ y.ideal, ∃ m, f.pullLin (C.d n).hom m = a • c := by
    cases n with
    | zero => exact (Point.exact_iff.1 (r.first.pull f r.surj y rfl)).2 c e0
    | succ n => exact (Point.exact_iff.1 (ex n y rfl)).2 c <| (θ n).map_eq_zero_iff.1 <| (two n c).trans <| by rw [hc]; exact Prod.ext e0 (neg_eq_zero.2 hz)
  have := two n m
  rw [q, map_smul, hc, one] at this
  exact ⟨a, ha, _, _, Prod.ext_iff.1 this.symm⟩

end Quasi
end RamanujanBound.Excess
