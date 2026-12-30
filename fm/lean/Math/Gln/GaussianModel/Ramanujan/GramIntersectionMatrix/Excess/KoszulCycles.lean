import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.LineQuotient
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.KoszulHomology
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.FlatResolutions

noncomputable section
namespace RamanujanBound.Excess
open Function CategoryTheory Variety Variety.Mod exteriorPower

theorem eq_zero_of_map {R Z T H : Type} [CommRing R] [AddCommGroup Z] [Module R Z] [AddCommGroup T] [Module R T] [AddCommGroup H] [Module R H] {n : ℕ}
    {π : Z →ₗ[R] T} (s : Surjective π) (L : ⋀[R]^n Z →ₗ[R] H) (h : ∀ v j, π (v j) = 0 → L (ιMulti R n v) = 0) (x) (hx : map n π x = 0) : L x = 0 := by
  have wd (v w : Fin n → Z) (e : ∀ j, π (v j) = π (w j)) : L (ιMulti R n v) = L (ιMulti R n w) := by
    rw [← sub_add_cancel v w, AlternatingMap.map_add_univ, map_sum, Fintype.sum_eq_single ∅, Finset.piecewise_empty]
    intro t ht
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 ht
    exact h _ j (by simp [hj, e])
  choose r hr using s
  have upd [DecidableEq (Fin n)] (t : Fin n → T) (j a z) (e : a = π z) : L (ιMulti R n (r ∘ update t j a)) = L (ιMulti R n (update (r ∘ t) j z)) :=
    wd _ _ fun i => by by_cases q : i = j <;> simp [q, hr, e]
  let A : T [⋀^Fin n]→ₗ[R] H :=
    { toFun t := L (ιMulti R n (r ∘ t))
      map_update_add' t j a b := by rw [upd t j _ (r a + r b) (by simp [hr])]; simp [comp_update]
      map_update_smul' t j c a := by rw [upd t j _ (c • r a) (by simp [hr])]; simp [comp_update]
      map_eq_zero_of_eq' t i j e ne := by rw [AlternatingMap.map_eq_zero_of_eq _ (r ∘ t) (congrArg r e) ne, map_zero] }
  have : alternatingMapLinearEquiv A ∘ₗ map n π = L := by ext v; simpa [A] using wd (r ∘ π ∘ v) v fun _ => hr _
  simp [← this, hx]

variable {k : Type} [Field k] {X V : Variety k} {G G' N : V.Mod} {Q : V.Chain} {n c : ℕ} {y : V.Point}

theorem surjOn_wedge {u : G ⟶ N} {S} (h : V.SurjOn S u.hom) (n : ℕ) : V.SurjOn S (wedgeMap u n).hom := fun x hx => by
  refine (Surjective.of_comp_iff' (locPow N x.ideal.primeCompl n).bijective _).1 ?_
  convert (exteriorPower.map_surjective (h x hx)).comp (locPow G x.ideal.primeCompl n).surjective using 1
  exact funext (locPow_map _ _)

theorem app_mem {φ : G ⟶ V.O} (a : (wedgeChain φ).Hom Q) {z : ⋀[V.A]^n G} (h : ct φ.hom z = 0) : a.app n z ∈ Q.cycles n := by
  cases n
  exacts [trivial, (a.comm _ z).trans ((congrArg (a.app _).hom (Subtype.ext h)).trans (map_zero _))]

def pre {φ : G ⟶ V.O} (j : G' ⟶ G) (a : (wedgeChain φ).Hom Q) : (wedgeChain (j ≫ φ)).Hom Q :=
  ⟨fun n => wedgeMap j n ≫ a.app n, fun n m => (a.comm n _).trans (congrArg (a.app n).hom (down_map j.hom φ.hom m))⟩

section
variable {π : G ⟶ N} {ψ : N ⟶ V.O} {a : (wedgeChain (π ≫ ψ)).Hom Q} {γ : (ker ψ).wedge n ⟶ Q.H n}

variable (π ψ) in
abbrev onKer : ker (π ≫ ψ) ⟶ ker ψ := subMap π _ _ fun _ => id

variable (π a γ) in
def Induces : Prop := ∀ (Z : V.Mod) (i : Z →ₗ[V.A] G) (p : Z →ₗ[V.A] ψ.hom.ker), (∀ z, π (i z) = p z) →
  ∀ u, ∃ z : Q.cycles n, z.1 = a.app n (map n i u) ∧ γ (map n p u) = Q.toH n z

theorem exists_induces (s : Surjective π.hom)
    (kill : ∀ n r (z : ⋀[V.A]^n G), π r = 0 → ct (π ≫ ψ).hom z = 0 → ∃ q, Q.d (n + 1) q = a.app (n + 1) (up r n z)) (n : ℕ) :
    ∃ γ : (ker ψ).wedge n ⟶ Q.H n, Induces π a γ := by
  let θ := Mod.lift (wedgeMap (G.incl (π ≫ ψ).hom.ker) n ≫ a.app n) (Q.cycles n) fun u => app_mem a (contraction_map_ker_eq_zero _ u)
  have s' : Surjective (onKer π ψ).hom := fun t => let ⟨g, e⟩ := s t; ⟨⟨g, (congrArg ψ.hom e).trans t.2⟩, Subtype.ext e⟩
  obtain ⟨γ, e⟩ := exists_desc (θ ≫ Q.toH n) (p := wedgeMap (onKer π ψ) n) (exteriorPower.map_surjective s') <| eq_zero_of_map s' _ fun v j h => by
    cases n with
    | zero => exact j.elim0
    | succ n =>
      rw [AlternatingMap.map_congr_perm _ v (Equiv.swap 0 j), Units.smul_def, map_zsmul]
      refine smul_eq_zero_of_right _ (Q.toH_eq_zero.2 ?_)
      change ∃ q, _ = a.app _ (map _ (π ≫ ψ).hom.ker.subtype _)
      rw [map_apply_ιMulti, ιMulti_succ]
      refine kill _ _ _ (by rw [comp_apply, comp_apply, Equiv.swap_apply_left]; exact congrArg Subtype.val h) ?_
      have := contraction_map_ker_eq_zero (π ≫ ψ).hom (ιMulti V.A n fun i => v (Equiv.swap 0 j i.succ))
      rwa [map_apply_ιMulti] at this
  refine ⟨γ, fun Z i p h u => ?_⟩
  let q := i.codRestrict (π ≫ ψ).hom.ker fun z => (congrArg ψ.hom (h z)).trans (p z).2
  refine ⟨θ (map n q u), congrArg (a.app n).hom (LinearMap.congr_fun (map_comp q (π ≫ ψ).hom.ker.subtype) u).symm, ?_⟩
  rw [← show (onKer π ψ).hom ∘ₗ q = p from LinearMap.ext fun z => Subtype.ext (h z), map_comp]
  exact congr(($e).hom (map n q u))

namespace Induces
variable (h : Induces π a γ)
include h

theorem pre (j : G' ⟶ G) : Induces (ψ := ψ) (Q := Q) (j ≫ π) (pre j a :) γ := fun Z i p e u => by
  have := h Z (j.hom ∘ₗ i) p e u
  rwa [map_comp] at this

theorem self (u) : ∃ z : Q.cycles n, z.1 = a.app n (map n (π ≫ ψ).hom.ker.subtype u) ∧ γ (map n (onKer π ψ).hom u) = Q.toH n z :=
  h (ker (π ≫ ψ)) _ _ (fun _ => rfl) u

theorem smul_eq_zero (s : Surjective π.hom) (m : N) (x) : ψ m • γ x = 0 := by
  obtain ⟨u, rfl⟩ := exteriorPower.map_surjective (f := (onKer π ψ).hom)
    (fun t => let ⟨g, e⟩ := s t; ⟨⟨g, (congrArg ψ.hom e).trans t.2⟩, Subtype.ext e⟩) x
  obtain ⟨g, rfl⟩ := s m
  obtain ⟨z, hz, e⟩ := h.self u
  rw [e, ← map_smul, Q.toH_eq_zero, Submodule.coe_smul, hz, ← map_smul]
  exact ⟨_, (a.comm n _).trans (congrArg (a.app n).hom (down_up (contraction_map_ker_eq_zero _ u) g))⟩

variable (q : Quasi a y)
include q

theorem surj [Module.Free V.A G] (r : Reg y.ideal (π ≫ ψ).hom.range c) (x) : ∃ b ∉ y.ideal, ∃ m, γ m = b • x := by
  obtain ⟨z, rfl⟩ := Q.toH_surjective n x
  obtain ⟨b, hb, p, k, hk, e⟩ := q.surj z.2
  have := Module.free_of_isLocalizedModule (Rₛ := y.Ring) y.ideal.primeCompl (LocalizedModule.mkLinearMap y.ideal.primeCompl G)
  obtain ⟨b', hb', m⟩ := r.cycles (mem_cycles_wedge.1 hk)
  obtain ⟨_, ⟨w, rfl⟩, _, ⟨u, rfl⟩, m⟩ := Submodule.mem_sup.1 m
  obtain ⟨z', hz, g⟩ := h.self u
  refine ⟨_, y.isPrime.mul_notMem hb' hb, -map n (onKer π ψ).hom u, ?_⟩
  rw [map_neg, g, neg_eq_iff_add_eq_zero, ← map_smul, ← map_add, Q.toH_eq_zero]
  refine ⟨b' • p - a.app _ w, ?_⟩
  rw [Submodule.coe_add, Submodule.coe_smul, mul_smul, ← e, hz, eq_sub_of_add_eq' m, map_sub, a.comm]
  simp only [map_smul, map_sub]
  module

theorem inj [IsNoetherianRing V.A] [Module.Finite V.A N] (r : Reg y.ideal ψ.hom.range c) (comm : ∀ a b, ψ a • b = ψ b • a) (s : V.SurjOn {y} π.hom)
    {x} (hx : γ x = 0) : ∃ b ∉ y.ideal, b • x ∈ ψ.hom.range • (⊤ : Submodule V.A (⋀[V.A]^n ψ.hom.ker)) := by
  obtain ⟨b, hb, u, e⟩ := surjOn_iff.1 (surjOn_wedge (u := onKer π ψ) (surjOn_iff.2 fun y hy t =>
    let ⟨b, hb, g, e⟩ := surjOn_iff.1 s y hy t
    ⟨b, hb, ⟨g, by simp [e]⟩, Subtype.ext e⟩) n) y rfl x
  obtain ⟨z, hz, g⟩ := h.self u
  rw [wedgeMap_hom] at e
  obtain ⟨p, hp⟩ := Q.toH_eq_zero.1 (by rw [← g, e, map_smul, hx, smul_zero])
  obtain ⟨b', hb', -, w, -, d⟩ := q.succ (mem_cycles_wedge.2 (contraction_map_ker_eq_zero _ u)) (hp.trans hz)
  obtain ⟨t, ht, ρ, hρ⟩ := r.exists_retraction comm
  refine ⟨_, y.isPrime.mul_notMem hb' (y.isPrime.mul_notMem (y.ideal.primeCompl.pow_mem ht n) hb), ?_⟩
  rw [mul_smul, mul_smul, ← e, ← map_map (π ≫ ψ).hom.ker.subtype (ρ ∘ₗ π.hom) _ fun z => hρ (onKer π ψ z), ← map_smul, ← d, map_neg]
  refine neg_mem ?_
  have := Submodule.smul_top_le_comap_smul_top _ (map n (ρ ∘ₗ π.hom) ∘ₗ pr n) (contraction_mem_range_smul_top (π ≫ ψ).hom w.1)
  rw [Submodule.mem_comap, LinearMap.comp_apply, pr_contraction, exteriorProj_coe] at this
  exact Submodule.smul_mono_left (LinearMap.range_comp_le_range π.hom ψ.hom) this

end Induces
end

variable {F : X.Mod} {φ : F ⟶ X.O} {P : X.Chain} (u : (wedgeChain φ).Hom P)

theorem exists_homotopy [Module.Free X.A F] (ex : ∀ n, Exact (P.d (n + 1)).hom (P.d n).hom) {r : F} (hr : φ r = 0) (n : ℕ) :
    ∃ (h : ⋀[X.A]^n F →ₗ[X.A] P.obj (n + 1 + 1)) (h' : ExteriorAlgebra X.A F →ₗ[X.A] P.obj (n + 1)),
      ∀ x, P.d _ (h x) = u.app _ (up r n x) + h' (ct φ.hom x) := by
  induction n with
  | zero =>
    obtain ⟨h, e⟩ := lift_linear ((u.app 1).hom ∘ₗ up r 0) (P.d 1).hom fun x => (ex 0 _).1 <| (u.comm 0 _).trans <| by
      simp [down_up (contraction_of_degree_zero φ.hom x), hr]
    exact ⟨h, 0, by simpa using e⟩
  | succ n ih =>
    obtain ⟨h, h', e⟩ := ih
    obtain ⟨g, q⟩ := lift_linear ((u.app _).hom ∘ₗ up r (n + 1) + h ∘ₗ down φ.hom n) (P.d _).hom fun x => (ex _ _).1 <| by
      have : down φ.hom _ (up r _ x) = -up r n (down φ.hom n x) := by ext; simp [hr]
      simp [u.comm, e, this]
    exact ⟨g, h ∘ₗ pr n, fun x => by simp [q, pr_contraction]⟩

variable (f : Map V X) {ψ : f.pull F ⟶ V.O} (e : ∀ m, ψ (f.toPull F m) = f.ring (φ m))
include e

theorem exists_pullHom : ∃ a : (wedgeChain ψ).Hom (P.pull f), ∀ n x, a.app n (exteriorPowerSemilinearMap (f.toPull F) n x) = f.toPull _ (u.app n x) := by
  obtain ⟨a, h⟩ : ∃ a : ∀ n, (f.pull F).wedge n ⟶ f.pull (P.obj n), ∀ n x, a n (exteriorPowerSemilinearMap (f.toPull F) n x) = f.toPull _ (u.app n x) :=
    ⟨fun n => (f.pullWedge F n).inv ≫ f.pullMap (u.app n), fun n x => by
      rw [← f.pullWedge_toPull, Mod.hom_comp, LinearMap.comp_apply, inv_hom_apply]; rfl⟩
  refine ⟨⟨a, fun n m => ?_⟩, h⟩
  induction m using ((f.univ_toPull F).univ_exteriorPower (n + 1)).induction with
  | of m => simp [h, down_powerSemilinearMap _ e, u.comm]
  | _ => simp only [map_add, map_smul, *]

theorem exists_boundary [Module.Free X.A F] (ex : ∀ n, Exact (P.d (n + 1)).hom (P.d n).hom) {a : (wedgeChain ψ).Hom (P.pull f)}
    (ha : ∀ n x, a.app n (exteriorPowerSemilinearMap (f.toPull F) n x) = f.toPull _ (u.app n x)) (r) {z : ⋀[V.A]^n (f.Pull F)} (hz : ct ψ.hom z = 0) :
    a.app (n + 1) (up (f.pullLin φ.hom.ker.subtype r) n z) ∈ (f.pullLin (P.d (n + 1)).hom).range := by
  let L : f.Pull F →ₗ[V.A] ⋀[V.A]^(n + 1) (f.Pull F) := ⟨⟨(up · n z), fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp⟩
  refine (f.univ_toPull _).mem ((a.app _).hom ∘ₗ L ∘ₗ f.pullLin φ.hom.ker.subtype) (fun r => ?_) r
  obtain ⟨h, h', q⟩ := exists_homotopy u ex r.2 n
  obtain ⟨g, hg⟩ := (f.univ_toPull F).exists_lift_exteriorSemilinearMap ((f.toPull _).comp h')
  have := ((f.univ_toPull F).univ_exteriorPower n).mem (W := (f.pullLin (P.d (n + 1)).hom).range)
    ((a.app _).hom ∘ₗ up (f.toPull F r) n + g ∘ₗ ct ψ.hom ∘ₗ Submodule.subtype _)
    (fun x => ⟨f.toPull _ (h x), by simp [q, up_powerSemilinearMap, ha, contraction_exteriorSemilinearMap _ e, hg]⟩) z
  simpa [hz, L] using this

end RamanujanBound.Excess
