import Gln.GaussianModel.Varieties.Jets.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties
open MvPolynomial GaussianCohomology TensorProduct RamanujanBound RamanujanBound.Variety Function

variable {A k : Type} [CommRing A] {S : Blocks}

abbrev Factor.power (X : Factor) (m : ℕ) : Blocks := ⟨fun _ : Fin m => X, fun _ => true⟩

theorem Jets.Jacobian.tower {P : Factor} (h : Jacobian P A) (k : Type) [CommRing k] [Algebra A k] : Jacobian P k := fun K _ _ =>
  letI := Algebra.compHom K (algebraMap A k); h K

theorem Blocks.smooth_of_jacobian [Field k] (h : ∀ i, Jets.Jacobian (S.factor i) k) : (S.var k).IsSmooth ∧ (S.var k).PureDim S.dim := by
  classical
  have onto : Surjective (Sigma.fst : S.Var → S.ι) := fun i => ⟨⟨i, 0⟩, rfl⟩
  have : (S.space k).Integral := integral_spaces onto
  have κ := (Fintype.equivFin (Σ i, Fin (S.factor i).c)).symm
  refine GaussianCohomology.Weil.smooth_of_independent (X := S.space k) (c := Fintype.card (Σ i, Fin (S.factor i).c)) ?_ fun x hx => ?_
  · simpa [Finset.sum_add_distrib, Blocks.dim] using dim_spaces (k := k) onto
  obtain ⟨K, _, _, z, zero⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (z : S.Var → K), ∀ p : S.Poly k, aeval z p = 0 ↔ p ∈ x.ideal :=
    ⟨_, _, _, _, fun p => (DFunLike.congr_fun (aeval_unique (R := k) x.coords.eval) p).symm.congr_left.trans (Ideal.algebraMap_residueField_eq_zero (I := x.ideal))⟩
  let ρ (i) : MvPolynomial (S.factor i).Var ℤ →+* S.Poly k := (aeval fun j => (.X ⟨i, j⟩ : S.Poly k)).toRingHom
  have val (i f) : aeval z (ρ i f) = aeval (fun j => z ⟨i, j⟩) f := by clear zero; induction f using MvPolynomial.induction_on <;> simp_all [ρ]
  have mem (i f) (m : f ∈ (S.factor i).eqs) : ρ i f ∈ S.ideal k := Ideal.subset_span ⟨_, ⟨i, rfl⟩, f, m, rfl⟩
  choose f m ind loc using fun i => h i K (fun j => z ⟨i, j⟩)
    (fun z0 => x.relevant <| (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans <| Ideal.span_le.2 <| by
      rintro _ ⟨⟨_, j⟩, rfl, rfl⟩; exact (zero _).1 ((aeval_X ..).trans congr($z0 j)))
    fun f m => (val ..).symm.trans ((zero _).2 (hx (mem i f m)))
  choose n hn using fun i a => (S.factor i).homogeneous (m i a)
  let t (a : Σ i, Fin (S.factor i).c) := ρ a.1 (f a.1 a.2)
  refine ⟨fun a => ⟨_, t (κ a), Blocks.aeval_mem_forms (hn ..)⟩, fun _ => mem _ _ (m ..), fun a ha => ?_, ?_⟩
  · refine (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl x.Ring _ a).1 (Ideal.mem_comap.1 ((Ideal.span_le.2 ?_) ha))
    rintro _ ⟨_, ⟨i, rfl⟩, g, mg, rfl⟩
    obtain ⟨u, nu, hu⟩ := loc i _ mg
    replace hu := Ideal.mem_map_of_mem (ρ i) hu
    rw [Ideal.map_span, ← Set.range_comp, map_mul] at hu
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl x.Ring ..).2 ⟨ρ i u, fun m => nu ((val ..).symm.trans ((zero _).2 m)),
      Ideal.span_mono (s := .range (ρ i ∘ f i)) (by rintro _ ⟨a, rfl⟩; exact ⟨κ.symm ⟨i, a⟩, congrArg t (κ.apply_symm_apply _)⟩) hu⟩
  have same (i j p) : pderiv (⟨i, j⟩ : S.Var) (ρ i p) = ρ i (pderiv j p) := by
    clear * -; induction p using MvPolynomial.induction_on <;> simp_all [ρ, Pi.single_apply, apply_ite]
  have other (i i' j p) (h : i' ≠ i) : pderiv (⟨i, j⟩ : S.Var) (ρ i' p) = 0 := by
    clear * - h; induction p using MvPolynomial.induction_on <;> simp_all [ρ]
  let _ : Algebra (S.Poly k) K := (aeval z).toAlgebra
  have : IsScalarTower k (S.Poly k) K := .of_algHom (aeval z)
  have : Ideal.IsPrime (α := S.Poly k) x.ideal := x.isPrime
  refine .of_field (A := S.Poly k) (K := K) zero fun c e => funext <| κ.forall_congr_left.2 fun ⟨i, a⟩ =>
    Fintype.linearIndependent_iff.1 (ind i) (fun a => c (κ.symm ⟨i, a⟩)) (funext fun j => ?_) a
  replace e : ∑ b, c b * aeval z (pderiv ⟨i, j⟩ (t (κ b))) = 0 := e ((Algebra.linearMap (S.Poly k) K).compDer (pderiv ⟨i, j⟩))
  rw [← κ.symm.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single i fun i' n => by simp only [κ.apply_symm_apply]; simp [t, other _ _ _ _ n]] at e
  simp only [κ.apply_symm_apply] at e
  simpa [t, same, val] using e

namespace Embedded

theorem smooth_of_jacobian [Field k] {X : Variety k} (e : Embedded X S) (h : ∀ i, Jets.Jacobian (S.factor i) k) : X.IsSmooth ∧ X.PureDim S.dim :=
  have a := (S.embedded k).transport_comp e; have b := e.transport_comp (S.embedded k)
  open GaussianCohomology.Statement Statement.Variety in (Blocks.smooth_of_jacobian h).imp (isSmooth_of_inverse a b) (pureDim_of_inverse a b)

variable [CommRing k] [Algebra A k] {X : Variety A} {Y : Variety k} (e : Embedded X S) (e' : Embedded Y S)

theorem _root_.GaussianVarieties.Blocks.map_ideal : (S.ideal A).map (MvPolynomial.map (algebraMap A k)) = S.ideal k := by
  simp only [Blocks.ideal, Ideal.map_span, Set.image_iUnion, Set.image_image]
  congr! 4 with i f
  exact (comp_aeval_apply _ (MvPolynomial.map (algebraMap A k)).toIntAlgHom f).trans (by simp)

theorem exists_change : ∃ f : Map Y X, (∀ p, f.ring (e.reduce p) = e'.reduce (p.map (algebraMap A k))) ∧ ∀ g, f.deg (e.degree g) = e'.degree g := by
  let r := e.reduce.toRingHom.liftOfSurjective e.surjective ⟨e'.reduce.toRingHom.comp (MvPolynomial.map (algebraMap A k)),
    fun p m => e'.reduce_eq_zero.2 (Blocks.map_ideal.le (Ideal.mem_map_of_mem _ (e.reduce_eq_zero.1 m)))⟩
  have h (p) : r (e.reduce p) = e'.reduce (p.map (algebraMap A k)) := e.reduce.toRingHom.liftOfRightInverse_comp_apply ..
  refine ⟨⟨r, (e.degree.symm.trans e'.degree).toAddMonoidHom, fun {g a} m => ?_, le_trans ?_ Ideal.le_radical⟩, h, by simp⟩
  · obtain ⟨p, w, rfl⟩ := (e.deg_eq (e.degree.symm g)).le (by simpa using m)
    exact h p ▸ e'.reduce_mem fun d n => w (mem_support_iff.1 (support_map_subset _ _ (mem_support_iff.2 n)))
  · rw [e.irr_eq, e'.irr_eq, ← Ideal.mapHom_apply, map_prod]
    simp [Ideal.map_span, ← Set.range_comp, comp_def, h]

def change : Map Y X := (e.exists_change e').choose

@[simp] theorem change_reduce (p) : (e.change e').ring (e.reduce p) = e'.reduce (p.map (algebraMap A k)) := (e.exists_change e').choose_spec.1 p
@[simp] theorem change_degree (g) : (e.change e').deg (e.degree g) = e'.degree g := (e.exists_change e').choose_spec.2 g
@[simp] theorem change_unit (u) : (e.change e').deg (e.unit u) = e'.unit u := e.change_degree e' _
@[simp] theorem change_system (i j) : (e.change e').ring ((e.system i).val j) = (e'.system i).val j := by simp [system]
@[simp] theorem change_axes (u j) : (e.change e').ring ((e.axes u).val j) = (e'.axes u).val j := by simp [axes, Blocks.axes]

instance : (e.change e').Linear := ⟨fun c => by simpa using e.change_reduce e' (C c)⟩

section
variable (s : Surjective (algebraMap A k))
include s

theorem change_surjective : Surjective (e.change e').ring := e'.surjective.forall.2 ((map_surjective _ s).forall.2 fun p => ⟨_, e.change_reduce e' p⟩)

theorem change_eq_zero {p : A} (h : ∀ a, algebraMap A k a = 0 ↔ p ∣ a) {f} : (e.change e').ring f = 0 ↔ ∃ g, p • g = f := by
  refine ⟨fun z => ?_, by rintro ⟨g, rfl⟩; simp [Algebra.smul_def, Map.Linear.commutes, (h p).2]⟩
  obtain ⟨f, rfl⟩ := e.surjective f
  rw [change_reduce, e'.reduce_eq_zero, ← Blocks.map_ideal (A := A), ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ (map_surjective _ s), ker_map,
    show RingHom.ker (algebraMap A k) = .span {p} from SetLike.ext fun a => (h a).trans Ideal.mem_span_singleton.symm, Ideal.map_span, Set.image_singleton,
    sup_comm, Ideal.mem_span_singleton_sup] at z
  obtain ⟨a, b, m, rfl⟩ := z
  exact ⟨e.reduce a, by simp [e.reduce_eq_zero.2 m, Algebra.smul_def, mul_comm]⟩

end

@[simps] def powers (q : ℕ) (i : S.ι) : X.System (S.factor i).Var := ⟨q • (e.system i).deg, ((e.system i).val · ^ q), fun j => X.pow_mem ((e.system i).mem j) q,
  (e.system i).irr_le.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ⟨q, Ideal.subset_span ⟨j, rfl⟩⟩)))⟩

theorem aeval_powers (p n : ℕ) [Fact p.Prime] [CharP A p] (i f) (m : f ∈ (S.factor i).eqs) : aeval (e.powers (p ^ n) i).val f = 0 := by
  have := comp_aeval_apply (fun j => (.X ⟨i, j⟩ : S.Poly A)) (e.reduce.toRingHom.comp (iterateFrobenius _ p n)).toIntAlgHom f
  have z (g) : (e.reduce.toRingHom.comp (iterateFrobenius _ p n)).toIntAlgHom g = e.reduce g ^ p ^ n := map_pow e.reduce g _
  simp only [z, e.reduce_eq_zero.2 (Ideal.subset_span ⟨_, ⟨i, rfl⟩, f, m, rfl⟩)] at this
  exact this.symm.trans (zero_pow (NeZero.ne _))

abbrev frob (p n : ℕ) [Fact p.Prime] [CharP A p] : Map X X := e.lift (e.powers (p ^ n)) (e.aeval_powers p n)

abbrev permute {P : Factor} {m : ℕ} (e : Embedded X (P.power m)) (σ : Equiv.Perm (Fin m)) : Map X X :=
  e.lift (fun i => e.system (σ i)) fun i => e.aeval_system (σ i)

end Embedded
end GaussianVarieties
