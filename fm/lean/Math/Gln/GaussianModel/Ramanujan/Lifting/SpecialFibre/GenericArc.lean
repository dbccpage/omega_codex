import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.BaseChangeArcs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.LocalRings

noncomputable section
namespace RamanujanBound.Lift.Special
open Variety Function TensorProduct
open scoped PowerSeries

theorem flat_of_factor {A R S T : Type} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [Algebra R T] [Module.Flat R T] {u : A →+* R}
    (v : R →+* S) (w : S →+* T) (e : w.comp v = algebraMap R T) (h : (v.comp u).Flat) : ((algebraMap R T).comp u).Flat := by
  algebraize [u, v, v.comp u, (algebraMap R T).comp u]
  have : IsScalarTower A R T := .of_algebraMap_eq fun _ => rfl
  have := Module.Flat.trans A S (S ⊗[R] T)
  exact Module.Flat.of_retract ((Algebra.TensorProduct.includeRight (R := R) (A := S)).toLinearMap.restrictScalars A)
    ((Algebra.TensorProduct.productMap ⟨w, fun r => congr($e r)⟩ (.id R T)).toLinearMap.restrictScalars A)
    (LinearMap.ext (Algebra.TensorProduct.productMap_right_apply _ _))

theorem flat_to_field {R K : Type} [CommRing R] [IsDomain R] [Field K] {f : R →+* K} (h : Injective f) : f.Flat := by
  convert (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat (FractionRing R) (nonZeroDivisors R))).comp
    (.of_isField (Field.toIsField _) (IsFractionRing.lift h))
  ext; simp

variable {k : Type} [Field k] {P : Variety k} {ι : Type} [Fintype ι] (F : P.Family ι) {a : ι → k⟦X⟧}

theorem flatOn_arc (ha : AlgebraicIndependent k a) : (F.fibreMap a).FlatOn {y | algebraMap k⟦X⟧ _ .X ∉ y.ideal} := by
  rw [← F.fibreMap_comp_change (MvPolynomial.aeval a) (MvPolynomial.aeval_X a)]
  refine .comp (S := .univ) (Map.flatOn_of_stalks fun y _ => ?_) (Map.flatOn_of_stalks fun y n => ?_) (Set.mapsTo_univ ..)
  · convert (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ ((F.fibreMap MvPolynomial.X).pt y).ideal.primeCompl)).comp
      (.of_bijective (F.bijective_localMap y (MvPolynomial.algebraicIndependent_X ..) fun z => ⟨z, 1, by simp⟩)) using 1
    exact RingHom.ext fun s => (F.localMap_algebraMap y s).symm
  let φ := IsScalarTower.toAlgHom k k⟦X⟧ (FractionRing k⟦X⟧)
  let j := algebraMap (F.fibre a).A y.Ring
  obtain ⟨ψ, hψ⟩ : ∃ ψ : FractionRing k⟦X⟧ →+* y.Ring, ∀ z, ψ (φ z) = j (algebraMap k⟦X⟧ _ z) := by
    refine ⟨_, IsLocalization.lift_eq (M := nonZeroDivisors k⟦X⟧) (g := j.comp (algebraMap k⟦X⟧ _)) fun z => ?_⟩
    obtain ⟨i, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.coe_ne_zero z) PowerSeries.X_irreducible
    rw [e, map_mul, map_pow]
    exact (u.isUnit.map _).mul ((IsLocalization.map_units (M := y.ideal.primeCompl) y.Ring ⟨_, n⟩).pow i)
  obtain ⟨w, l, r⟩ := F.exists_fibre_lift (a := fun i => φ (a i)) ψ (j.comp (F.fibreMap a).ring)
    (fun c => by rw [RingHom.comp_apply, Map.Linear.commutes, ← hψ, φ.commutes]) fun i => by rw [RingHom.comp_apply, F.fibre_num, map_mul, hψ]; rfl
  refine flat_of_factor (F.change φ fun _ => rfl).ring w (F.fibre_ext (fun z => (l _).trans (hψ z)) fun s => (congrArg w (F.change_fibreMap ..)).trans (r s)) ?_
  convert F.flat_change (a := MvPolynomial.X) (φ.comp (MvPolynomial.aeval a)) (fun i => congrArg φ (MvPolynomial.aeval_X a i))
    (flat_to_field ((IsFractionRing.injective ..).comp ha)) using 1
  exact F.fibre_ext (fun _ => rfl) fun s => 
    (congrArg (F.change (a := a) φ fun _ => rfl).ring (F.change_fibreMap _ (MvPolynomial.aeval_X a) s)).trans ((F.change_fibreMap ..).trans (F.change_fibreMap ..).symm)

variable {K : Type} [CommRing K] [Algebra k K] {Y : Variety K}

variable (k Y) in
@[instance_reducible] def ground : Variety k :=
  letI := ((algebraMap K Y.A).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K Y.A := .of_algebraMap_eq fun _ => rfl
  { G := Y.G, A := Y.A, deg g := (Y.deg g).restrictScalars k, irr := Y.irr, irr_fg := Y.irr_fg, irr_homog := Y.irr_homog }

instance [h : IsNoetherianRing Y.A] : IsNoetherianRing (ground k Y).A := h

def fromGround (f : Map Y P) : Map (ground k Y) P := ⟨f.ring, f.deg, f.map_mem, f.irr_le⟩
def toGround (f : Map P Y) : Map P (ground k Y) := ⟨f.ring, f.deg, f.map_mem, f.irr_le⟩

theorem homog_ground (I : Ideal Y.A) [h : Y.Homog I] : (ground k Y).Homog I := ⟨h.out⟩

def groundPoint (y : (ground k Y).Point) : Y.Point := @Point.mk _ _ Y y.ideal y.isPrime ⟨y.homog.out⟩ y.relevant

end RamanujanBound.Lift.Special
