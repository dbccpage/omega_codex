import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.LinearPolynomials
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Hyper
variable {k : Type} [CommRing k] {X : Variety k} {σ : Type} [Fintype σ]

private theorem irr_space : (space k σ).irr = .span (.range MvPolynomial.X) :=
  show ∏ _ : Unit, Ideal.span (MvPolynomial.X (R := k) '' .univ) = .span (.range (MvPolynomial.X (R := k) (σ := σ))) by simp

variable (k σ) in
@[simps] def System.coordinates : (space k σ).System σ where
  deg := (1 : ℤ)
  val := MvPolynomial.X
  mem := MvPolynomial.isWeightedHomogeneous_X k _
  irr_le := irr_space.le.trans Ideal.le_radical

namespace System
variable (S : X.System σ)

@[simps] def universal : (X.prod (space k σ)).Form :=
  ⟨(S.deg, (1 : ℤ)), ∑ i, S.val i ⊗ₜ .X i, sum_mem fun i _ => Submodule.apply_mem_map₂ _ (S.mem i) ((coordinates k σ).mem i)⟩

instance : (X.prod (space k σ)).Homog (.span {S.universal.val}) := homog_span _ fun _ h => ⟨_, h ▸ S.universal.mem⟩

abbrev hyper : Variety k := (X.prod (space k σ)).cut (.span {S.universal.val})

abbrev hyperMap : Map S.hyper X := (X.fst _).comp (cutMap _ _)

abbrev dual : S.hyper.System σ := (coordinates k σ).pullback ((X.snd _).comp (cutMap _ _))

omit [Fintype σ] in
theorem exists_val_notMem (x : X.Point) : ∃ i, S.val i ∉ x.ideal := (irr_le_radical_span S.form).1 S.irr_le x

variable (X σ) in
def ofPoly : MvPolynomial σ X.A ≃+* (X.prod (space k σ)).A := (MvPolynomial.algebraTensorAlgEquiv k X.A).symm.toRingEquiv

theorem ofPoly_C (a : X.A) : ofPoly X σ (.C a) = (X.fst _).ring a := (MvPolynomial.algebraTensorAlgEquiv k X.A).symm.commutes a
theorem ofPoly_X (i : σ) : ofPoly X σ (.X i) = (X.snd (space k σ)).ring (.X i) := MvPolynomial.algebraTensorAlgEquiv_symm_X k X.A i

theorem universal_eq : S.universal.val = ∑ i, (X.fst _).ring (S.val i) * (X.snd (space k σ)).ring (.X i) :=
  show ∑ i, S.val i ⊗ₜ[k] (.X i : MvPolynomial σ k) = ∑ i, S.val i ⊗ₜ[k] (1 : MvPolynomial σ k) * (1 : X.A) ⊗ₜ[k] MvPolynomial.X i by simp

theorem ofPoly_linear : ofPoly X σ (linear S.val) = S.universal.val := by simp only [linear, universal_eq, map_sum, map_mul, ofPoly_C, ofPoly_X]

def toHyper : MvPolynomial σ X.A →+* S.hyper.A := (cutMap _ _).ring.comp (ofPoly X σ).toRingHom

theorem toHyper_surjective : Function.Surjective S.toHyper := Ideal.Quotient.mk_surjective.comp (ofPoly X σ).surjective
theorem toHyper_C (a : X.A) : S.toHyper (.C a) = S.hyperMap.ring a := congrArg (Ideal.Quotient.mk _) (ofPoly_C a)
theorem toHyper_X (i : σ) : S.toHyper (.X i) = S.dual.val i := congrArg (Ideal.Quotient.mk _) (ofPoly_X i)

theorem toHyper_eq_zero {G} : S.toHyper G = 0 ↔ linear S.val ∣ G :=
  (Ideal.Quotient.eq_zero_iff_dvd _ (ofPoly X σ G)).trans (by rw [← ofPoly_linear]; exact map_dvd_iff _)

theorem sum_dual : ∑ i, S.hyperMap.ring (S.val i) * S.dual.val i = 0 := by
  simpa only [linear, map_sum, map_mul, toHyper_C, toHyper_X] using S.toHyper_eq_zero.2 dvd_rfl

theorem toHyper_mem_irr {a : X.A} (h : a ∈ X.irr) (i : σ) : S.toHyper (.C a * .X i) ∈ S.hyper.irr :=
  Ideal.mem_map_of_mem (x := ofPoly X σ _) _ <| by
    rw [map_mul, ofPoly_C, ofPoly_X]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ h) (Ideal.mem_map_of_mem _ (irr_space.ge Ideal.mem_span_range_self))

theorem isRegular_universal (x : (X.prod (space k σ)).Point) : IsRegular (algebraMap _ x.Ring S.universal.val) := by
  obtain ⟨i, n⟩ := (S.pullback (X.fst _)).exists_val_notMem x
  refine isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_left.2 fun r z => ?_)
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq x.ideal.primeCompl r
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at z
  obtain ⟨c, z⟩ := z
  obtain ⟨G, e⟩ := (ofPoly X σ).surjective (c * a)
  rw [mul_left_comm, ← e, ← ofPoly_linear, ← map_mul, EmbeddingLike.map_eq_zero_iff] at z
  obtain ⟨j, h⟩ := exists_dvd_of_away (S.val i) (F := 0) (G := G) <| by
    rw [map_zero, zero_dvd_iff]
    exact isRegular_linear (w := fun j => algebraMap _ _ (S.val j)) (IsLocalization.Away.algebraMap_isUnit (S.val i))
      (by rw [← map_linear, ← map_mul, z, map_zero])
  refine (IsLocalization.mk'_eq_zero_iff ..).2 ⟨⟨_, n⟩ ^ j * c, ?_⟩
  simpa [e, mul_assoc, ofPoly_C] using congr(ofPoly X σ $(zero_dvd_iff.1 h))

theorem smoothAlong_hyper [X.Projective] {I : Ideal X.A} [X.Homog I] (h : X.SmoothAlong I) : S.hyper.SmoothAlong (I.map S.hyperMap.ring) := by
  classical
  have := Projective.noetherian X
  have : Algebra.FormallySmooth k (space k σ).A := inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial σ k))
  rw [Map.comp_ring, ← Ideal.map_map]
  refine .cut S.universal ((h.prod (Y := space k σ) (J := ⊥) smoothAlong_of_formallySmooth).mono (zeros_anti (by simp))) fun x _ _ => ?_
  obtain ⟨i, n⟩ := (S.pullback (X.fst _)).exists_val_notMem x
  obtain ⟨D, e⟩ : ∃ D : Derivation k (X.prod (space k σ)).A (X.prod (space k σ)).A, D S.universal.val = (X.fst _).ring (S.val i) := by
    show ∃ D : Derivation k (X.A ⊗[k] MvPolynomial σ k) (X.A ⊗[k] MvPolynomial σ k), D (∑ i, S.val i ⊗ₜ .X i) = S.val i ⊗ₜ 1
    refine ⟨.mk' ((MvPolynomial.pderiv (R := k) i).toLinearMap.lTensor X.A) fun a b => ?_, by simp [Pi.single_apply, tmul_ite]⟩
    induction a with
    | tmul a p => induction b <;> simp_all [mul_add, add_mul, tmul_add, mul_comm, add_add_add_comm]
    | _ => simp_all [mul_add, add_mul, add_add_add_comm]
  exact ⟨(Algebra.linearMap _ x.ideal.ResidueField).compDer D, mt (Ideal.algebraMap_residueField_eq_zero (x := D _)).1 (e ▸ n)⟩

theorem exists_point [Nontrivial σ] {R : Type} [CommRing R] [IsDomain R] (φ : X.A →+* R) {i : σ} (u : IsUnit (φ (S.val i))) {a : X.A}
    (ha : a ∈ X.irr) (n : φ a ≠ 0) : ∃ η : S.hyper.Point, ∀ G, S.toHyper G ∈ η.ideal → (linear S.val).map φ ∣ G.map φ := by
  let q := (Ideal.span {(linear S.val).map φ}).comap (MvPolynomial.map φ)
  have : (Ideal.span {(linear S.val).map φ}).IsPrime := Ideal.isPrime_span_singleton_of_prime (map_linear S.val φ ▸ prime_linear u)
  have l : RingHom.ker S.toHyper ≤ q := fun G h => Ideal.mem_span_singleton.2 (map_dvd _ (S.toHyper_eq_zero.1 h))
  have := Ideal.map_isPrime_of_surjective S.toHyper_surjective l
  have key {G} (h : S.toHyper G ∈ q.map S.toHyper) : (linear S.val).map φ ∣ G.map φ :=
    Ideal.mem_span_singleton.1 (sup_le le_rfl l ((Ideal.comap_map_of_surjective _ S.toHyper_surjective q).le h))
  obtain ⟨j, d⟩ := exists_ne i
  exact ⟨.of (q.map S.toHyper) fun h => n (linear_not_dvd (w := fun i => φ (S.val i)) u d (by simpa using key (h (S.toHyper_mem_irr ha j)))),
    fun G h => key (core_le h)⟩

instance [X.Integral] [Nontrivial σ] : S.hyper.Integral := by
  have chart (x : X.Point) : ∃ s : X.Form, s.val ∈ X.irr ∧ s.val ∉ x.ideal ∧ IsDomain (Localization.Away s.val) ∧
      (∀ a, algebraMap _ (Localization.Away s.val) a = 0 → a ∈ X.generic.ideal) ∧ ∃ i, IsUnit (algebraMap _ (Localization.Away s.val) (S.val i)) := by
    obtain ⟨t, m, n⟩ := x.exists_form
    obtain ⟨i, n'⟩ := S.exists_val_notMem x
    obtain ⟨s, m, n, d⟩ : ∃ s : X.Form, s.val ∈ X.irr ∧ s.val ∉ x.ideal ∧ S.val i ∣ s.val :=
      ⟨t * S.form i, Ideal.mul_mem_right _ _ m, x.isPrime.mul_notMem n n', dvd_mul_left ..⟩
    have dis := (Ideal.disjoint_powers_iff_notMem_of_isPrime (I := X.generic.ideal) s.val).2 fun h => n (generic_le x h)
    have bot : X.generic.ideal.map (algebraMap _ (Localization.Away s.val)) = ⊥ := (Ideal.map_eq_bot_iff_le_ker _).2 fun a h =>
      let ⟨j, e⟩ := X.generic_ideal.le h _ m
      (IsLocalization.map_eq_zero_iff (.powers s.val) _ _).2 ⟨⟨_, j, rfl⟩, e⟩
    have : (⊥ : Ideal (Localization.Away s.val)).IsPrime := bot ▸ IsLocalization.isPrime_of_isPrime_disjoint _ (Localization.Away s.val) _ inferInstance dis
    refine ⟨s, m, n, .of_bot_isPrime _, fun a z => ?_, i, IsLocalization.Away.isUnit_of_dvd s.val d⟩
    obtain ⟨b, e⟩ := (IsLocalization.map_eq_zero_iff (.powers s.val) _ _).1 z
    exact (X.generic.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left (Set.disjoint_left.1 dis b.2)
  obtain ⟨t, m, n, _, z, i, u⟩ := chart X.generic
  obtain ⟨η, h⟩ := S.exists_point _ u m (mt (z _) n)
  refine ⟨η, S.toHyper_surjective.forall.2 fun G hG => mem_torsion_iff_forms.2 fun y => ?_⟩
  obtain ⟨j, d⟩ := exists_dvd_of_away _ (h G hG)
  obtain ⟨s, -, n', _, z, i, u⟩ := chart (S.hyperMap.pt y)
  have p := prime_linear (w := fun i => algebraMap _ (Localization.Away s.val) (S.val i)) u
  replace d := map_dvd (MvPolynomial.map (algebraMap _ (Localization.Away s.val))) d
  rw [map_mul, map_pow, map_linear, p.dvd_mul] at d
  obtain ⟨j, d⟩ := exists_dvd_of_away s.val (F := linear S.val) (G := G) <| (map_linear ..).dvd.trans <| d.resolve_left fun d =>
    n (z _ (by simpa using map_dvd MvPolynomial.constantCoeff (p.dvd_of_dvd_pow d)))
  rw [← toHyper_eq_zero, map_mul, map_pow, toHyper_C] at d
  exact ⟨S.hyperMap.form s ^ j, fun h => n' ((S.hyperMap.mem_pt s.mem).2 (y.isPrime.mem_of_pow_mem j h)), d⟩

end System
end RamanujanBound.Variety
