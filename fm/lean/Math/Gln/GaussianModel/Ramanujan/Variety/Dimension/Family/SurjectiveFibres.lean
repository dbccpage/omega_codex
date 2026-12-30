import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.CommonField
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.HorizontalPoints
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

noncomputable section
namespace RamanujanBound.Variety.Family
open Function TensorProduct
variable {k : Type} [Field k] {P X : Variety k} {ι K L : Type} (F : P.Family ι) [CommRing K] [Algebra k K] [CommRing L] [Algebra k L]
  {a : ι → K} {b : ι → L} (f : Map P X) [f.Linear]

theorem fibreTo_algebraMap (z : K) : (F.fibreTo a f).ring (algebraMap K _ z) = algebraMap K _ z := Map.Linear.commutes z
theorem fibreTo_extendMap (s : X.A) : (F.fibreTo a f).ring ((X.extendMap K).ring s) = (F.fibreMap a).ring (f.ring s) := rfl

theorem mem_pt_fibre (y : (F.fibre a).Point) {s : P.A} : s ∈ ((F.fibreMap a).pt y).ideal ↔ (F.fibreMap a).ring s ∈ y.ideal := by
  rw [Map.pt_comp, mem_pt_extendMap, ideal_pt_cut]
  rfl

theorem surjective_change [AddGroup.FG X.G] (φ : K →ₐ[k] L) (e : ∀ i, φ (a i) = b i) (h : Surjective (F.fibreTo a f).pt) :
    Surjective (F.fibreTo b f).pt := by
  intro w
  obtain ⟨y, hy⟩ := h ((X.changeMap φ).pt w)
  have : AddGroup.FG (X.extend K).G := ‹AddGroup.FG X.G›
  obtain ⟨E, _, u, v, χ, hu, hv, one, n, h⟩ := Map.exists_common _ _ hy
  have base (z : K) : u (algebraMap K _ z) = v (algebraMap L _ (φ z)) := by
    rw [← F.fibreTo_algebraMap f, h 0 _ (SetLike.algebraMap_mem_graded ..), one, one_mul, changeMap_algebraMap]
  have o : F.Over (u.comp (F.fibreMap a).ring) ((v.comp (algebraMap L _)).comp (MvPolynomial.aeval b).toRingHom) := by
    convert (F.over_fibre a).comp u using 1
    ext <;> simp [base, e]
  obtain ⟨z, g, -, l, r, m⟩ := o.exists_point (x := (F.fibreMap a).pt y) fun s => (hu _).trans (F.mem_pt_fibre y).symm
  refine ⟨z, Point.ext_forms fun ⟨d, s, hs⟩ => ?_⟩
  have : g ((F.fibreTo b f).ring s) = χ d * v s := by
    refine extend_deg_induction hs (fun z s hs => ?_) fun _ _ a b => by rw [map_add, map_add, map_add, a, b, mul_add]
    rw [map_mul, map_mul, fibreTo_algebraMap, fibreTo_extendMap, l, r, RingHom.comp_apply, RingHom.comp_apply, ← fibreTo_extendMap,
      h d _ ((X.extendMap K).map_mem hs), changeMap_extendMap, map_mul, mul_left_comm]
  rw [Map.mem_pt _ hs, m _ _ (Map.map_mem _ hs), this, mul_eq_zero_iff_left (n d), hv]

theorem surjective_fibreTo [Finite ι] [P.Projective] [X.Projective] [IsAlgClosed k]
    (h : ∀ x, IsMax x → ∃ᶠ c in general k ι, ∃ y ∈ P.zeros (F.ideal c), f.pt y = x) (a : ι → K) : Surjective (F.fibreTo a f).pt := by
  classical
  refine F.surjective_change f (MvPolynomial.aeval a) (MvPolynomial.aeval_X a) fun w => (Map.mem_range_pt _).2 fun s H => ?_
  obtain ⟨t, e⟩ : ∃ t : (ι →₀ ℕ) →₀ X.A, s.val = ∑ m ∈ t.support, algebraMap (MvPolynomial ι k) _ (.monomial m 1) * (X.extendMap _).ring (t m) :=
    (eq_repr_basis_left (MvPolynomial.basisMonomials ι k) s.val).imp fun t e => e.symm.trans (Finset.sum_congr rfl fun _ _ => extend_tmul ..)
  rw [e]
  refine sum_mem fun m hm => Ideal.mul_mem_left _ _ ((mem_pt_extendMap w).1 (by_contra fun n => ?_))
  obtain ⟨v, -, n⟩ := Point.exists_coords_ne n
  let p := ∑ m ∈ t.support, MvPolynomial.monomial m (v.eval (t m))
  have : p ≠ 0 := MvPolynomial.ne_zero_iff.2 ⟨m, by simpa only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hm, ite_true]⟩
  obtain ⟨c, ⟨y, hy, l⟩, n⟩ := ((h _ v.isMax_pt).and_eventually (eventually_general.2 ⟨p, this, fun _ => id⟩)).exists
  obtain ⟨y, rfl⟩ := (range_pt_cut _ _).superset hy
  let g := F.specialise (MvPolynomial.aeval c) (MvPolynomial.aeval_X c)
  have comm (s) : g.ring ((F.fibreTo _ f).ring s) = (f.comp (P.cutMap _)).ring ((X.specialMap (MvPolynomial.aeval c)).ring s) := by
    induction s using extend_induction with
    | mul z s =>
      simp only [map_mul, fibreTo_extendMap, g, specialise_fibreMap, specialMap_algebraMap, specialMap_extendMap]
      rw [fibreTo_algebraMap, specialise_algebraMap, Map.Linear.commutes]
      rfl
    | add _ _ a b => simp only [map_add, a, b]
  have mem := (X.specialMap (MvPolynomial.aeval c)).map_mem s.mem
  have := H (g.pt y)
  rw [Map.mem_pt _ (Map.map_mem _ s.mem), comm, ← Map.mem_pt _ mem, Map.pt_comp, l, v.mem_pt mem, e] at this
  simp only [map_sum, map_mul, specialMap_algebraMap, specialMap_extendMap] at this
  exact n (by simpa [p, MvPolynomial.eval_monomial, mul_comm] using this)

end RamanujanBound.Variety.Family
