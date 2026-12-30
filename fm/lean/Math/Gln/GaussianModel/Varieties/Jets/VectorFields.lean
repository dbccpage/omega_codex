import Gln.GaussianModel.Varieties.Jets.Reduced
import Gln.GaussianModel.Varieties.Jets.ThickDiagonalLayers
import Gln.GaussianModel.Varieties.Transfer.IdealPowers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety MvPolynomial Finset TensorProduct

section
variable {F : Factor} (P : F.ideal.minimalPrimes)

instance instIsPrimeValIdealMemSetMinimalPrimes {A : Type} [CommRing A] {I : Ideal A} (P : I.minimalPrimes) : P.1.IsPrime := P.2.isPrime

theorem X_notMem (j) : X j ∉ P.1 := fun h => have ⟨_, n, m⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes P.2 h; n (F.X_mul_mem m)

attribute [local instance] gradedAlgebra in
theorem component_mem {f} (h : f ∈ P.1) (n) : homogeneousComponent n f ∈ P.1 := by
  let 𝒜 := homogeneousSubmodule F.Var Qbar
  have := P.2.2 ⟨P.2.isPrime.homogeneousCore (𝒜 := 𝒜), Ideal.span_le.2 <| Set.forall_mem_image.2 fun g m =>
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ((F.homogeneous m).imp fun _ h => h.map _) (P.2.le (Ideal.subset_span ⟨g, m, rfl⟩))⟩ (P.1.toIdeal_homogeneousCore_le 𝒜) h
  exact P.1.toIdeal_homogeneousCore_le 𝒜 (homogeneousComponent_mem_of_mem (P.1.homogeneousCore 𝒜).2 this n)

theorem exists_component {f} (h : f ∉ P.1) : ∃ n, homogeneousComponent n f ∉ P.1 := by
  contrapose! h; exact f.sum_homogeneousComponent ▸ sum_mem fun n _ => h n

theorem exists_glue {J : Type} (V : F.ideal.minimalPrimes → J → MvPolynomial F.Var Qbar) {n : _ → ℕ} (h : ∀ P j, (V P j).IsHomogeneous (n P)) :
    ∃ (m : ℕ) (W : J → _), (∀ j, IsHomogeneous (W j) (m + 1)) ∧ ∀ P, ∃ c ∉ P.1, ∀ j, Ideal.Quotient.mk P.1 (W j) = Ideal.Quotient.mk _ (c * V P j) := by
  classical
  have := F.ideal.finite_minimalPrimes_of_isNoetherianRing.fintype
  have ex (P Q : F.ideal.minimalPrimes) : ∃ n, ∃ g ∉ P.1, IsHomogeneous g n ∧ (P ≠ Q → g ∈ Q.1) := by
    obtain rfl | n := eq_or_ne P Q
    · exact ⟨_, _, X_notMem P 0, isHomogeneous_X .., by simp⟩
    obtain ⟨f, a, b⟩ := SetLike.not_le_iff_exists.1 fun l : Q.1 ≤ P.1 => n (Subtype.ext ((P.2.2 Q.2.1 l).antisymm l))
    exact (exists_component P b).imp fun n h => ⟨_, h, homogeneousComponent_isHomogeneous n f, fun _ => component_mem Q a n⟩
  choose d g out deg mem using ex
  obtain ⟨m, le⟩ := Finite.exists_le fun P => ∑ Q, d P Q + n P
  let c (P) := X 0 ^ (m + 1 - (∑ Q, d P Q + n P)) * ∏ Q, g P Q
  refine ⟨m, fun j => ∑ P, c P * V P j, fun j => .sum _ _ _ fun P _ => ?_, fun P => ⟨c P, P.1.primeCompl.mul_mem (pow_mem (X_notMem P 0) _) (prod_mem fun Q _ => out P Q),
    fun j => (map_sum ..).trans (Fintype.sum_eq_single P fun Q n => Ideal.Quotient.eq_zero_iff_mem.2 ?_)⟩⟩
  · convert ((isHomogeneous_X_pow 0 _).mul (.prod univ _ _ fun Q _ => deg P Q)).mul (h P j) using 1
    have := le P; omega
  · exact P.1.mul_mem_right _ (P.1.mul_mem_left _ (P.1.prod_mem (mem_univ P) (mem Q P n)))

theorem exists_local_fields : ∃ (χ : Chart F) (n : ℕ) (T : Fin F.d × F.Var → MvPolynomial F.Var Qbar), (∀ j, (T j).IsHomogeneous n) ∧
    (∀ r, ∀ g ∈ F.eqs, ∑ j, T (r, j) * pderiv j (g.map (Int.castRingHom Qbar)) ∈ P.1) ∧ (∀ r, T (r, χ.axis) = 0) ∧ ∀ r s, T (r, χ.free s) ∈ P.1 ↔ r ≠ s := by
  let K := P.1.ResidueField
  let ι := MvPolynomial.map (σ := F.Var) (Int.castRingHom Qbar)
  let := Ring.toIntAlgebra K
  have ev (f) : aeval (fun j => algebraMap (MvPolynomial F.Var Qbar) K (X j)) f = 0 ↔ ι f ∈ P.1 := by
    rw [← Ideal.algebraMap_residueField_eq_zero]
    exact Eq.congr_left (by induction f using MvPolynomial.induction_on <;> simp_all [ι, K])
  have eqs (g) (m : g ∈ F.eqs) : ι g ∈ P.1 := P.2.le (Ideal.subset_span ⟨g, m, rfl⟩)
  have nz : (fun j => algebraMap (MvPolynomial F.Var Qbar) K (X j)) ≠ 0 := fun h => X_notMem P 0 (Ideal.algebraMap_residueField_eq_zero.1 (congrFun h 0))
  obtain ⟨D, d, jac⟩ := exists_jacobian F
  obtain ⟨f, a, b, c⟩ := jac Qbar (by simpa) K _ nz fun g m => (ev g).2 (eqs g m)
  obtain ⟨χ, out⟩ := exists_chart nz (fun g m => (ev g).2 (eqs g m)) a b c
  obtain ⟨n, hn⟩ := exists_component P (mt (ev _).2 out)
  obtain ⟨N, inv⟩ := χ.exists_inverse
  let T (r : Fin F.d) (j) := (χ.var.symm j).elim (fun o => if o = some r then χ.f else 0) fun q => -∑ p, N q p * pderiv (χ.free r) (χ.eq p)
  refine ⟨χ, n, fun j => homogeneousComponent n (ι (T j.1 j.2)), fun _ => homogeneousComponent_isHomogeneous _ _, fun r g m => ?_, by simp [T],
    fun r s => by by_cases h : r = s <;> simp [T, h, hn, eq_comm (a := s)]⟩
  let D := ∑ j, (T r j : MvPolynomial F.Var ℤ) • pderiv (R := ℤ) j
  have hD (g) : D g = ∑ j, T r j * pderiv j g := 
    map_sum (AddMonoidHom.mk' (fun D : Derivation ℤ (MvPolynomial F.Var ℤ) (MvPolynomial F.Var ℤ) => D g) fun _ _ => rfl) ..
  have zero (p) : D (χ.eq p) = 0 := by
    simp only [hD, ← χ.var.sum_comp, Fintype.sum_sum_type, T, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib, sum_mul]
    rw [sum_comm]
    simp only [← mul_rotate _ (N _ _), ← sum_mul, (inv _ _).2]
    simp
  obtain ⟨c, q⟩ := Ideal.mem_span_range_iff_exists_fun.1 (χ.span g m)
  replace q := congrArg (fun f => Ideal.Quotient.mk P.1 (ι (D f))) q
  have : ι (D g) ∈ P.1 := by
    simpa [zero, Ideal.Quotient.eq_zero_iff_mem.2 (eqs _ (χ.mem _)), Ideal.Quotient.eq_zero_iff_mem.2 (eqs g m), Ideal.Quotient.eq_zero_iff_mem, mt (ev _).2 out] using q.symm
  obtain ⟨d, hg⟩ := F.homogeneous m
  convert component_mem P this (d - 1 + n) using 1
  simp only [hD, map_sum, map_mul, ι, ← pderiv_map, mul_comm _ (pderiv _ (g.map _)), Transfer.component_mul (hg.map (Int.castRingHom Qbar)).pderiv]

variable (F) in
theorem exists_global_fields : ∃ (n m : ℕ) (T : Fin F.d × F.Var → MvPolynomial F.Var Qbar) (w : Fin F.d × F.Var × F.Var → _), (∀ j, (T j).IsHomogeneous (n + 1)) ∧
    (∀ j, IsHomogeneous (w j) m) ∧ ∀ P : F.ideal.minimalPrimes, (∀ r, ∀ g ∈ F.eqs, ∑ j, T (r, j) * pderiv j (g.map (Int.castRingHom Qbar)) ∈ P.1) ∧
      ∀ r s, ∑ j, w (s, j) * (T (r, j.1) * X j.2 - T (r, j.2) * X j.1) ∈ P.1 ↔ r ≠ s := by
  choose χ n T deg tangent axis free using exists_local_fields (F := F)
  obtain ⟨n, T', deg, hT⟩ := exists_glue T deg
  obtain ⟨m, w, deg', hw⟩ := exists_glue (n := 0) (fun P (j : Fin F.d × _) => if j.2 = ((χ P).free j.1, (χ P).axis) then 1 else 0) fun _ _ => by
    split; exacts [isHomogeneous_one .., isHomogeneous_zero ..]
  refine ⟨n, _, T', w, deg, deg', fun P => ?_⟩
  obtain ⟨a, x, hT⟩ := hT P
  obtain ⟨b, y, hw⟩ := hw P
  refine ⟨fun r g m => ?_, fun r s => ?_⟩ <;> rw [← Ideal.Quotient.eq_zero_iff_mem]
  · simpa only [map_sum, map_mul, hT, mul_sum, mul_assoc] using Ideal.Quotient.eq_zero_iff_mem.2 (P.1.mul_mem_left a (tangent P r g m))
  · simp [hT, hw, axis, apply_ite (Ideal.Quotient.mk P.1), Ideal.Quotient.eq_zero_iff_mem, x, y, free, X_notMem]

end

variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S]

theorem aeval_eq_zero {i f} (h : ∀ P : (S.factor i).ideal.minimalPrimes, f ∈ P.1) : aeval (e.system i).val f = 0 :=
  have := reduced X
  IsNilpotent.eq_zero ((Ideal.sInf_minimalPrimes.le (Ideal.mem_sInf.2 fun P m => h ⟨P, m⟩)).imp fun _ m => (map_pow ..).symm.trans (aeval_ideal m))

theorem aeval_regular {i f} (h : ∀ P : (S.factor i).ideal.minimalPrimes, f ∉ P.1) : aeval (e.system i).val f ∈ nonZeroDivisors X.A := by
  refine mem_nonZeroDivisors_iff_left.2 (e.surjective.forall.2 fun a z => eq_zero_of_eval fun q => ?_)
  let θ := aeval (R := Qbar) fun v : S.Var => Function.update (β := fun l => (S.factor l).Var → MvPolynomial (S.factor i).Var Qbar) (fun l j => C ((q l).1 j)) i .X v.1 v.2
  have ev (p : (S.factor i).Coords) (a) : (ofCoords X (Function.update q i p)).eval (e.reduce a) = eval p.1 (θ a) := by
    rw [ofCoords_reduce]
    induction a using MvPolynomial.induction_on with
    | mul_X a v ih => obtain ⟨l, j⟩ := v; obtain rfl | n := eq_or_ne l i <;> simp only [map_mul, ih] <;> simp [θ, *]
    | add _ _ a b => simp only [map_add, a, b]
    | C => simp
  have same : θ (rename (Sigma.mk i) f) = f := by simp [θ, aeval_rename, Function.comp_def, -aeval_eq_bind₁]; exact aeval_X_left_apply f
  have : f * θ a ∈ (S.factor i).ideal.radical := by
    suffices .X 0 * (f * θ a) ∈ (S.factor i).ideal.radical by
      simp only [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf] at this ⊢
      exact fun P m => (m.isPrime.mem_or_mem (this m)).resolve_left (X_notMem ⟨P, m⟩ 0)
    refine (vanishingIdeal_zeroLocus_eq_radical (K := Qbar) _).le fun x k => ?_
    obtain rfl | n := eq_or_ne x 0; simp
    have := ev ⟨x, n, ideal_le_ker.1 (by simpa using k)⟩ (rename (Sigma.mk i) f * a)
    rw [map_mul e.reduce, reduce_rename, z, map_zero, map_mul θ, same] at this
    rw [map_mul, aeval_eq_eval, ← this, mul_zero]
  have zero := aeval_eq_zero (X := X) fun P => (P.2.isPrime.mem_or_mem (P.2.isPrime.radical_le_iff.2 P.2.le this)).resolve_left (h P)
  rw [← Function.update_eq_self i q, ev, ← aeval_eq_eval, ← ofCoords_system (X := X), Function.comp_def, ← comp_aeval_apply, zero, map_zero]

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

variable (X) in
structure IsField (i : S.ι) (n : ℕ) (D : (X.prod X).A →+ (X.prod X).A) : Prop where
  mul (a b) : D (a * b) = a * D b + b * D a
  snd (a) : D (𝔶 a) = 0
  other : ∀ l ≠ i, ∀ j, D (𝔵 ((e.system l).val j)) = 0
  deg (g) : ∀ f ∈ (X.prod X).deg g, D f ∈ (X.prod X).deg (g.1 + n • (e.system i).deg, g.2)

theorem exists_isField {i n} (T : (S.factor i).Var → MvPolynomial (S.factor i).Var Qbar) (deg : ∀ j, (T j).IsHomogeneous (n + 1))
    (tangent : ∀ g ∈ (S.factor i).eqs, aeval (e.system i).val (∑ j, T j * pderiv j (g.map (Int.castRingHom Qbar))) = 0) :
    ∃ D, IsField X i n D ∧ ∀ j, D (𝔵 ((e.system i).val j)) = 𝔵 (aeval (e.system i).val (T j)) := by
  let t := Pi.single (M := fun l => (S.factor l).Var → X.A) i fun j => aeval (e.system i).val (T j)
  let d : S.Poly Qbar →ₗ[Qbar] X.A := ∑ v : S.Var, t v.1 v.2 • e.reduce.toLinearMap ∘ₗ (pderiv v).toLinearMap
  have mul (a b) : d (a * b) = e.reduce a * d b + e.reduce b * d a := by simp [d, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
  have val (v) : d (.X v) = t v.1 v.2 := by simp [d, Pi.single_apply (M := S.Poly Qbar)]
  have const (c) : d (C c) = 0 := by simp [d]
  clear_value d
  have block (l f) : d (rename (Sigma.mk l) f) = ∑ j, t l j * aeval (e.system l).val (pderiv j f) := by
    induction f using MvPolynomial.induction_on with
    | C => simp [const]
    | add _ _ a b => simp [a, b, mul_add, sum_add_distrib]
    | mul_X f j h =>
      have this (p) : t l p * aeval (e.system l).val (pderiv p (f * .X j)) =
          (if j = p then aeval (e.system l).val f * t l p else 0) + (e.system l).val j * (t l p * aeval (e.system l).val (pderiv p f)) := by
        by_cases k : j = p <;> simp [k] <;> ring
      rw [map_mul, mul, h, rename_X, val, reduce_rename]
      simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, mul_sum]; rfl
  have ker (f) (m : f ∈ S.ideal Qbar) : d f = 0 := by
    simp only [Blocks.ideal_eq_iSup, Ideal.map_span, ← Ideal.span_iUnion] at m
    refine (Submodule.span_induction (p := fun f _ => e.reduce f = 0 ∧ d f = 0) ?_ (by simp) (by simp +contextual) (by simp +contextual [mul]) m).2
    rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨g, m, rfl⟩, rfl⟩
    refine ⟨(reduce_rename ..).trans (aeval_ideal (Ideal.subset_span ⟨g, m, rfl⟩)), (block ..).trans ?_⟩
    obtain rfl | n := eq_or_ne l i
    exacts [by simpa only [t, Pi.single_eq_same, map_sum, map_mul] using tangent g m, by simp [t, n]]
  obtain ⟨s, inv⟩ := e.reduce.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 e.surjective)
  obtain ⟨δ, hδ⟩ : ∃ δ : X.A →ₗ[Qbar] X.A, ∀ f, δ (e.reduce f) = d f := ⟨d ∘ₗ s, fun f => sub_eq_zero.1 <| (d.map_sub ..).symm.trans <|
    ker _ (e.reduce_eq_zero.1 ((map_sub ..).trans (sub_eq_zero.2 (LinearMap.congr_fun inv _))))⟩
  have δmul : ∀ a b, δ (a * b) = a * δ b + b * δ a := e.surjective.forall₂.2 fun a b => by rw [← map_mul, hδ, hδ, hδ, mul]
  have δx (l j) : δ ((e.system l).val j) = t l j := (hδ _).trans (val _)
  have δc (c) : δ (algebraMap Qbar _ c) = 0 := by rw [← algHom_C e.reduce, hδ, const]
  obtain ⟨D, hD⟩ : ∃ D : (X.prod X).A →+ (X.prod X).A, ∀ a b, D (𝔶 b * 𝔵 a) = 𝔶 b * 𝔵 (δ a) := ⟨(δ.rTensor X.A).toAddMonoidHom, fun a b =>
    show δ.rTensor X.A (1 ⊗ₜ b * a ⊗ₜ 1 : X.A ⊗[Qbar] X.A) = (1 ⊗ₜ b * δ a ⊗ₜ 1 : X.A ⊗[Qbar] X.A) by simp⟩
  have Dx (a) : D (𝔵 a) = 𝔵 (δ a) := by simpa only [map_one, one_mul] using hD a 1
  refine ⟨D, ⟨fun r s => ?_, fun b => ?_, fun l n j => ?_, fun g f m => ?_⟩, fun j => by simp only [Dx, δx, t, Pi.single_eq_same]⟩
  · refine box_induction (fun a b => box_induction (fun _ _ => ?_) (fun _ _ a b => by simp only [mul_add, map_add, a, b]; ring) s)
      (fun _ _ a b => by simp only [add_mul, map_add, a, b]; ring) r
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, hD, hD, hD, δmul]
    simp only [map_add, map_mul]; ring
  · simpa only [map_one, mul_one, map_zero, mul_zero] using (hD (algebraMap Qbar _ 1) b).trans (congrArg (𝔶 b * 𝔵 ·) (δc 1))
  · simp only [Dx, δx, t, Pi.single_eq_of_ne n, Pi.zero_apply, map_zero]
  refine box_deg_induction m (fun a x b y => hD a b ▸ box_mem ?_ y) fun _ _ a b => by rw [map_add]; exact add_mem a b
  refine e.form_induction (C := fun g a => δ a ∈ X.deg (g + n • (e.system i).deg)) (by simp [δc]) (by simp) (fun _ _ _ a b => by simpa using add_mem a b) (fun g l j a m h => ?_) x
  rw [δmul, δx]
  refine add_mem ?_ (X.mul_mem ((e.system l).mem j) h)
  obtain rfl | k := eq_or_ne l i
  · simp only [t, Pi.single_eq_same]; exact X.mul_mem m (aeval_mem_deg (deg j)) (by module)
  · simp [t, k]

variable (X) in
theorem exists_fields (i) : ∃ (n m : ℕ) (D : Fin (S.factor i).d → _) (ζ : Fin (S.factor i).d → _), (∀ r, IsField X i n (D r)) ∧ (∀ r, ζ r ∈ e.diag i) ∧
    (∀ r, ζ r ∈ (X.prod X).deg ((e.system i).deg, m • (e.system i).deg)) ∧ (∀ r, (diagonal X).ring (D r (ζ r)) ∈ nonZeroDivisors X.A) ∧
      ∀ r s, r ≠ s → (diagonal X).ring (D r (ζ s)) = 0 := by
  obtain ⟨n, m, T, w, hT, hw, h⟩ := exists_global_fields (S.factor i)
  choose D field val using fun r => exists_isField (X := X) (fun j => T (r, j)) (fun _ => hT _) fun g k => aeval_eq_zero fun P => (h P).1 r g k
  let ζ (s) := ∑ j, 𝔶 (aeval (e.system i).val (w (s, j))) * e.minor i j.1 j.2
  have pair (r s) : (diagonal X).ring (D r (ζ s)) = aeval (e.system i).val (∑ j, w (s, j) * (T (r, j.1) * .X j.2 - T (r, j.2) * .X j.1)) := by
    simp only [ζ, Embedded.minor, map_sum, (field r).mul, map_sub, (field r).snd, val, mul_zero, add_zero, zero_add, map_mul, pair_fst, pair_snd, aeval_X,
      Map.id_ring, RingHom.id_apply, mul_comm ((e.system i).val _)]
  exact ⟨n, m + 1, D, ζ, field, fun r => sum_mem fun j _ => Ideal.mul_mem_left _ _ (minor_mem_diag e i _ _), fun r => sum_mem fun j _ =>
    (X.prod X).mul_mem ((X.snd X).map_mem (aeval_mem_deg (hw _))) (e.minor_mem i _ _) (Prod.ext (zero_add _) (succ_nsmul ..).symm),
    fun r => pair r r ▸ aeval_regular fun P k => ((h P).2 r r).1 k rfl, fun r s n => (pair r s).trans (aeval_eq_zero fun P => ((h P).2 r s).2 n)⟩

end GaussianVarieties.Jets
