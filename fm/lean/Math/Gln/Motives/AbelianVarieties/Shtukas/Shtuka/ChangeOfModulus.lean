import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Corollaries
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.ProjectionToDivisor
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Vectors

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory.Shtuka
open MeasureTheory Filter Topology TensorProduct ShtukaCorollaries

variable {I : Index} {R O O' M M' : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Ring O']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module.Finite R M] [Module.Finite R M']
  {W : HeightedPlaceSystem} {V : I → GalRep R O} {tr : O →ₗ[R] R} {φ : W.Fibre I}
  {Y Y₁ : I → W.Boxes R M} {Y' : I → W.Boxes R M'} {a : ℝ} {s Δ : I → ℝ}
  [StateTheory] [ElementFunctorNoiseTheory]

theorem Equal.of_le (l : φ.IsLattice Y) (l₁ : φ.IsLattice Y₁) (h : φ.Bdd Y Y₁ (fun _ => .id) 0) : Equal φ Y Y₁ :=
  fun n t x y => same_of_box (l.box n t x y) (l₁.box n t x y) ((h n t t x y y (ratio_self t)).ext (by simp))

theorem ShtukaCorollaries.bdd_symm (l : φ.IsLattice Y) (l' : φ.IsLattice Y') {e : M ≃ₗ[R] M'}
    (h : φ.Bdd Y' Y (fun _ => e.symm.toLinearMap) 0) : φ.Bdd Y Y' (fun _ => e.toLinearMap) 0 := by
  have t := isLattice_transport l e
  have := (Equal.of_le l' t (by simpa only [bdd_transport_right, LinearMap.comp_id] using h)).symm.bdd t
  simpa only [bdd_transport_left, LinearMap.id_comp] using this

variable [HeightAverageLaws] [Chebotarev] [HasCore W] [Module.Free R M]

namespace ShtukaCorollaries

theorem forms (hV : Small V tr) (hs : ∀ i, 0 < s i) (l : W.LowLattice Y s) :
    AtLarge W V fun ω => (W.fibre I ω s).IsLattice Y ∧ (W.fibre I ω s).IsLattice (tensor W V s Y) ∧
      (W.fibre I ω s).Bdd (tensor W V s Y) Y (fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i))))) 0 :=
  have := hV.finite
  have c := HasCore.core hV hs l
  have st := standard_self hs
  .of_forall fun p hp ha => (HoldsAtPlacesOverPrimeSequence.of_nearly (nearly_isLattice l hs st p)).and
    ((HoldsAtPlacesOverPrimeSequence.of_nearly (nearly_isLattice c.low hs st p)).and (c.frob_zero hV hp ha.negligible st.sizeLE))

theorem map [Algebra R O'] {V' : I → GalRep R O'} {tr'} (f : O →ₗ[R] O') (m : ℤ) (hV : Small V tr) (hV' : Small V' tr')
    (hs : ∀ i, 0 < s i) (l : W.LowLattice Y s)
    (h : ∀ᶠ i in I.𝒰, ∀ g ∈ (V' i).G, g ∈ (V i).G ∧ ∀ z, tr' (f z * (V' i).ρ g) = m * tr (z * (V i).ρ g)) :
    (W.generic I).Bdd (tensor W V s Y) (tensor W V' s Y) (fun _ => f.rTensor M) 0 := by
  have := hV.finite
  refine (HasCore.core hV' hs l).into hV' (HasCore.core hV hs l).low (standard_self hs) (AtLarge.atWindow ?_)
  refine (((forms hV hs l).of_le hV (h.mono fun _ h g k => (h g k).1)).and (.goodPlace W V')).mono
    fun ω ⟨k, g, _⟩ => bdd_congr (bdd_zsmul k.2.2 m) ?_
  filter_upwards [h, g.degOne] with i h d
  ext
  simp [(h _ d).2, mul_smul, Int.cast_smul_eq_zsmul]

theorem product [Algebra R O'] {V' : I → GalRep R O'} {T : I → GalRep R (O ⊗[R] O')} {tr' t} (hV : Small V tr)
    (hV' : Small V' tr') (hT : Small T t) (ht : ∀ x y, t (x ⊗ₜ y) = tr x * tr' y) (hs : ∀ i, 0 < s i) (l : W.LowLattice Y s)
    (h : ∀ᶠ i in I.𝒰, ∀ g ∈ (T i).G, g ∈ (V i).G ∧ g ∈ (V' i).G ∧ (T i).ρ g = (V i).ρ g ⊗ₜ (V' i).ρ g) :
    (W.generic I).Bdd (tensor W V s (tensor W V' s Y)) (tensor W T s Y)
      (fun _ => (TensorProduct.assoc R O O' M).symm.toLinearMap) 0 := by
  have := hV'.finite
  have := hV'.free
  have l' := (HasCore.core hV' hs l).low
  refine (HasCore.core hT hs l).into hT (HasCore.core hV hs l').low (standard_self hs) (AtLarge.atWindow ?_)
  refine ((((forms hV hs l').of_le hV (h.mono fun _ h g k => (h g k).1)).and
    ((forms hV' hs l).of_le hV' (h.mono fun _ h g k => (h g k).2.1))).and (.goodPlace W T)).mono
    fun ω ⟨⟨k, k'⟩, g, _⟩ => bdd_congr (after k'.2.2 k.2.2 k.2.1 k.1 k'.1) ?_
  filter_upwards [h, g.degOne] with i h d
  ext
  simp [(h _ d).2.2, ht, mul_smul]

theorem mor_project {R' : Type} [CommRing R'] [Adic R'] [Algebra R' O'] {V' : I → GalRep R' O'} {tr'} (π : R →+* R')
    (f : O →+* O') (hV : Small V tr) (hV' : Small V' tr') (d : Adic.L R' ∣ Adic.L R) (ht : ∀ z, tr' (f z) = π (tr z))
    (h : ∀ᶠ i in I.𝒰, ∀ g ∈ (V' i).G, g ∈ (V i).G ∧ (V' i).ρ g = f ((V i).ρ g)) (hs : ∀ i, 0 < s i)
    {n t : I → ℕ} (hn : I.Modulus n) (le : t ≤ n) :
    (W.generic I).Mor (fun i => Z W V s i (n i) (fewer R R' (t i))) (fun i => Z W V' s i (n i) (t i))
      fun i => project d f.toAddMonoidHom (n i) := by
  have := hV.finite
  have := hV'.finite
  have l := lowLattice_β W R s
  have c' := HasCore.core hV' hs (lowLattice_β W R' s)
  have z : W.LowLattice (Z W V s) s := lowLattice_transport (HasCore.core hV hs l).low _
  have le' : (fun i => fewer R R' (t i)) ≤ n := fun i => (fewer_le d _).trans (le i)
  have b := z.box n _ hn le'
  have b' := (c'.low.box n t hn le).toState
  have m := c'.mor_of_window hV' (f := fun i => (Res.map (n i) (TensorProduct.rid R' O').symm.toLinearMap).comp
      (project d f.toAddMonoidHom (n i))) b (z.low n _ hn le') hn le (standard_self hs) <| AtLarge.atWindow <|
    (((forms hV hs l).of_le hV (h.mono fun _ h g k => (h g k).1)).and (.goodPlace W V')).mono fun ω ⟨k, g, _⟩ => by
      refine ((mor_β_project (φ := W.fibre I ω s) d π le).comp (covec_Z.2 k.2.2 n _ _ hn le' le' (ratio_self _))
        ((W.generic_finer _).state b.toState) (k.1.box n _ hn le').toState
        ((Fibre.isLattice_β R').box n t hn le).toState).of_eq ?_
      filter_upwards [h, g.degOne] with i h e
      refine Res.hom_ext fun x => congrArg (Res.mk R' (n i)) (?_ : π (tr _) = tr' (f x * _) • (1 : R'))
      simp [(h _ e).2, ← ht]
  exact ((b'.mor_move fun i => Res.congr (n i) (TensorProduct.rid R' O')).comp m b.toState b' (b'.move _)).ext
    fun i x => (Res.congr (n i) (TensorProduct.rid R' O')).apply_symm_apply _

theorem vec_project {R' : Type} [CommRing R'] [Adic R'] [Algebra R' O'] {V' : I → GalRep R' O'} {tr'} (π : R →+* R')
    (f : O →+* O') (hV : Small V tr) (hV' : Small V' tr') (d : Adic.L R' ∣ Adic.L R)
    (hf : ∀ (c : R) z, f (c • z) = π c • f z) (ht : ∀ z, tr' (f z) = π (tr z))
    (h : ∀ᶠ i in I.𝒰, ∀ g ∈ (V' i).G, g ∈ (V i).G ∧ (V' i).ρ g = f ((V i).ρ g)) (hs : ∀ i, 0 < s i)
    {x : I → O} (hx : φ.Vec (Z W V s) x a) : φ.Vec (Z W V' s) (fun i => f (x i)) a := by
  intro n t t' hn le le' sz
  have := hV.finite
  have := hV'.finite
  have z : W.LowLattice (Z W V s) s := lowLattice_transport (HasCore.core hV hs (lowLattice_β W R s)).low _
  have z' : W.LowLattice (Z W V' s) s := lowLattice_transport (HasCore.core hV' hs (lowLattice_β W R' s)).low _
  have u : (fun i => fewer R R' (t i)) ≤ n := fun i => (fewer_le d _).trans (le i)
  have u' : (fun i => fewer R R' (t' i)) ≤ n := fun i => (fewer_le d _).trans (le' i)
  have fin := W.generic_finer φ
  have b := ((Fibre.isLattice_β (φ := φ) R).box n _ hn u).toState
  have e := fin.state (z'.box n t' hn le').toState
  refine mor_of_project d π hn le e (((fin.mor (mor_project π f hV hV' d ht h hs hn le')).comp
    (hx n _ _ hn u u' (sizeLE_fewer sz)) b (fin.state (z.box n _ hn u').toState) e).ext fun i =>
    Res.mk_surjective.forall.2 fun c => congrArg (Res.mk R' (n i)) (hf c (x i)))

end ShtukaCorollaries

variable (W) in
theorem changes : Changes W where
  map f m := ShtukaCorollaries.map f m
  restrict hV hV' hs l h := by
    have := hV.finite
    refine .of_le (HasCore.core hV hs l).low.toIsLattice (HasCore.core hV' hs l).low.toIsLattice ?_
    simpa using ShtukaCorollaries.map .id 1 hV hV' hs l (h.mono fun i h g k => ⟨(h g k).1, by simp [(h g k).2]⟩)
  project π f hV hV' d hf ht h hs _ _ := vec_project π f hV hV' d hf ht h hs
  product h₁ h₂ hV ht hs l h := by
    have := h₁.finite
    have := h₂.finite
    have := h₂.free
    have k := ShtukaCorollaries.product h₁ h₂ hV ht hs l h
    exact ⟨bdd_symm (HasCore.core hV hs l).low.toIsLattice
      (HasCore.core h₁ hs (HasCore.core h₂ hs l).low).low.toIsLattice k, k⟩

end ShtukaTheory.Shtuka
