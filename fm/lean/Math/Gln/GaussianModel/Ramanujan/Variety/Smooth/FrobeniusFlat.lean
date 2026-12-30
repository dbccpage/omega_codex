import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusPowerBases
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Frames
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage

noncomputable section
namespace RamanujanBound.Variety
variable {k : Type} [CommRing k] {X : Variety k} (p : ℕ) [hp : Fact p.Prime] [CharDvd k p] {I : Ideal X.A}

theorem RegularAlong.flatOn_frobenius [X.Projective] [FFinite k p] (h : X.RegularAlong I) (n : ℕ) : (X.frobenius p n).FlatOn (X.zeros I) :=
  Map.flatOn_of_stalks fun x hx => by
    convert (RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat X.A x.Ring)).comp (x.flat_frob p (h x hx) n) using 1
    ext; simp

instance finite_push_frobenius [X.Projective] [FFinite k p] (n : ℕ) (M : X.Mod) [Module.Finite X.A M] :
    Module.Finite X.A ((X.frobenius p n).push M) := by
  have {Y : Variety k} (f : Map Y X) (N : Y.Mod) [Module.Finite Y.A N] (F : f.ring.Finite) (i : Function.Injective f.deg) :
      Module.Finite X.A (f.push N) := by
    algebraize [f.ring]
    let := Module.compHom N f.ring
    have : IsScalarTower X.A Y.A N := .of_algebraMap_smul fun _ _ => rfl
    have := Module.Finite.trans (R := X.A) Y.A N
    exact .of_injective (⟨(f.fromPush N).toAddHom, (f.fromPush N).map_smulₛₗ⟩ : f.push N →ₗ[X.A] N) (f.fromPush_injective N i)
  exact this _ M (X.frobenius_finite p n) (X.frobenius_deg_injective p n)

variable {p} in
def PBasis.vec {d n : ℕ} (B : X.PBasis p d) (α : Fin d → Fin (p ^ n)) : (X.frobenius p n).push X.O :=
  (X.frobenius p n).toPush X.O (d • B.s.deg) ⟨_, B.monomial_mem α⟩

@[simp] theorem PBasis.fromPush_vec {d n : ℕ} (B : X.PBasis p d) (α : Fin d → Fin (p ^ n)) :
    (X.frobenius p n).fromPush X.O (B.vec α) = B.s.monomial B.u α := Map.fromPush_toPush ..

variable {p} in
@[simps] def PBasis.frame {d : ℕ} (B : X.PBasis p d) (n : ℕ) : ((X.frobenius p n).push X.O).Frame (B.s ^ (B.b + d)) (Fin d → Fin (p ^ n)) where
  deg _ := d • B.s.deg
  vec := B.vec
  coord α := ⟨⟨fun f => B.θ α ((X.frobenius p n).fromPush X.O f), by simp⟩, by simp [B.θ_mul]⟩
  vec_mem _ := Map.toPush_mem ..
  coord_mem α g f h := by simpa [add_smul] using B.θ_mem α (g := g) (Map.fromPush_mem _ h)
  sum_coord f := Map.fromPush_injective _ _ (X.frobenius_deg_injective p n) <| by
    induction f using Mod.induction with
    | mem g f h =>
      rw [map_sum, map_smulₛₗ]
      refine (Finset.sum_congr rfl fun α _ => ?_).trans (B.sum_θ n (g := g) (Map.fromPush_mem _ h))
      rw [map_smulₛₗ, B.fromPush_vec]; rfl
    | add f f' a b => simp only [map_add, add_smul, smul_add, Finset.sum_add_distrib, a, b]
  coord_self α := (congrArg (B.θ α) (B.fromPush_vec p α)).trans (by simp [B.θ_monomial])
  coord_ne {α β} h := (congrArg (B.θ α) (B.fromPush_vec p β)).trans (by simp [B.θ_monomial, h])

theorem RegularAlong.flatOn_push_frobenius [X.Projective] [FFinite k p] (h : X.RegularAlong I) (n : ℕ) :
    X.FlatOn (X.zeros I) ((X.frobenius p n).push X.O) := fun x hx =>
  let ⟨_, B, s, _⟩ := x.exists_pBasis p (h x hx)
  (B.frame n).flatOn x (mt (x.isPrime.mem_of_pow_mem _) s)

theorem Point.freeRank_push_frobenius {k : Type} [Field k] [PerfectField k] [CharP k p] {X : Variety k} [X.Projective] [X.Integral] (x : X.Point)
    (h : IsRegularLocalRing x.Ring) (n : ℕ) : x.freeRank ((X.frobenius p n).push X.O) = (p ^ n) ^ X.dim := by
  obtain ⟨d, B, s, -⟩ := x.exists_pBasis p h
  simpa [B.eq_dim s] using (B.frame n).freeRank (x := x) (mt (x.isPrime.mem_of_pow_mem _) s)

end RamanujanBound.Variety
