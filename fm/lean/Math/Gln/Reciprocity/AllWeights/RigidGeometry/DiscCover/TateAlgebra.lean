import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.Defs

noncomputable section

open DeRhamLocal Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
structure TateAlgebra where
  R : Type
  [ring : NormedCommRing R]
  [mul : NormMulClass R]
  [one : NormOneClass R]
  [complete : CompleteSpace R]
  [ultra : IsUltrametricDist R]
  [algebra : NormedAlgebra ℂ_[p] R]
  T : R
  norm_le_iff : ∀ (P : ℂ_[p][X]) (c : ℝ), 0 ≤ c → (‖aeval T P‖ ≤ c ↔ ∀ i, ‖P.coeff i‖ ≤ c)
  dense : DenseRange fun P : ℂ_[p][X] => aeval T P

namespace TateAux

open UniformSpace

theorem na : IsNonarchimedean (NormedField.toAbsoluteValue ℂ_[p]) := IsUltrametricDist.isNonarchimedean_norm

variable (p) in
def gauss : AbsoluteValue ℂ_[p][X] ℝ :=
  @IsAbsoluteValue.toAbsoluteValue _ _ _ _ _ _ (gaussNorm_isAbsoluteValue (na (p := p)) one_pos)

theorem gauss_apply (P : ℂ_[p][X]) : gauss p P = P.gaussNorm (NormedField.toAbsoluteValue ℂ_[p]) 1 := rfl

theorem gauss_le_iff (P : ℂ_[p][X]) (c : ℝ) : gauss p P ≤ c ↔ ∀ i, ‖P.coeff i‖ ≤ c := by
  rw [gauss_apply]
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · have e := P.le_gaussNorm (NormedField.toAbsoluteValue ℂ_[p]) zero_le_one i
    rw [one_pow, mul_one] at e
    exact e.trans h
  · obtain ⟨i, e⟩ := P.exists_eq_gaussNorm (NormedField.toAbsoluteValue ℂ_[p]) 1
    rw [e, one_pow, mul_one]
    exact h i

instance : NormedCommRing (WithAbs (gauss p)) where
  __ : NormedRing (WithAbs (gauss p)) := inferInstance
  mul_comm := mul_comm

instance : NormedAlgebra ℂ_[p] (WithAbs (gauss p)) where
  norm_smul_le c P := by
    change gauss p (c • P.ofAbs) ≤ ‖c‖ * gauss p P.ofAbs
    rw [smul_eq_C_mul, map_mul, gauss_apply (C c), gaussNorm_C]
    exact le_rfl

theorem aeval_coe (P : ℂ_[p][X]) :
    aeval ((WithAbs.toAbs (gauss p) X : WithAbs (gauss p)) : Completion (WithAbs (gauss p))) P =
      (WithAbs.toAbs (gauss p) P : WithAbs (gauss p)) := by
  let j : ℂ_[p][X] →ₐ[ℂ_[p]] Completion (WithAbs (gauss p)) :=
    { (Completion.coeRingHom).comp (WithAbs.equiv (gauss p)).symm.toRingHom with commutes' := fun _ => rfl }
  have e := aeval_algHom_apply j X P
  rw [aeval_X_left_apply] at e
  exact e

end TateAux

open UniformSpace TateAux in
variable (p) in
theorem nonempty_tateAlgebra : Nonempty (TateAlgebra p) := by
  have mul : NormMulClass (Completion (WithAbs (gauss p))) := ⟨fun x y => by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
      exact map_mul (gauss p) a.ofAbs b.ofAbs⟩
  have one : NormOneClass (Completion (WithAbs (gauss p))) := ⟨by
    rw [← Completion.coe_one, Completion.norm_coe]
    exact map_one (gauss p)⟩
  have ultra : IsUltrametricDist (Completion (WithAbs (gauss p))) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
      induction x, y using Completion.induction_on₂ with
      | hp => exact isClosed_le (by fun_prop) (by fun_prop)
      | ih a b =>
        rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
        exact isNonarchimedean_gaussNorm _ na zero_le_one a.ofAbs b.ofAbs
  refine ⟨{
    R := Completion (WithAbs (gauss p))
    T := (WithAbs.toAbs (gauss p) X : WithAbs (gauss p))
    norm_le_iff := fun P c _ => ?_
    dense := ?_ }⟩
  · rw [aeval_coe, Completion.norm_coe]
    exact gauss_le_iff P c
  · simp only [aeval_coe]
    exact Completion.denseRange_coe.comp (WithAbs.toAbs_surjective _).denseRange (Completion.continuous_coe _)

variable (p) in
def Tate : Type := (nonempty_tateAlgebra p).some.R
instance : NormedCommRing (Tate p) := (nonempty_tateAlgebra p).some.ring
instance : NormMulClass (Tate p) := (nonempty_tateAlgebra p).some.mul
instance : NormOneClass (Tate p) := (nonempty_tateAlgebra p).some.one
instance : CompleteSpace (Tate p) := (nonempty_tateAlgebra p).some.complete
instance : IsUltrametricDist (Tate p) := (nonempty_tateAlgebra p).some.ultra
instance : NormedAlgebra ℂ_[p] (Tate p) := (nonempty_tateAlgebra p).some.algebra
instance : IsDomain (Tate p) :=
  have : Nontrivial (Tate p) := NormOneClass.nontrivial
  NoZeroDivisors.to_isDomain _
instance : CharZero (Tate p) := charZero_of_injective_algebraMap (algebraMap ℂ_[p] (Tate p)).injective

namespace Tate

variable (p) in
def T : Tate p := (nonempty_tateAlgebra p).some.T
theorem norm_le_iff (P : ℂ_[p][X]) {c : ℝ} (h : 0 ≤ c) : ‖aeval (T p) P‖ ≤ c ↔ ∀ i, ‖P.coeff i‖ ≤ c :=
  (nonempty_tateAlgebra p).some.norm_le_iff P c h
theorem dense : DenseRange fun P : ℂ_[p][X] => aeval (T p) P := (nonempty_tateAlgebra p).some.dense
theorem norm_T_sub {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : ‖T p - algebraMap ℂ_[p] _ c‖ = 1 := by
  have e : T p - algebraMap ℂ_[p] _ c = aeval (T p) (X - C c) := by simp
  rw [e]
  refine le_antisymm ((norm_le_iff _ zero_le_one).2 fun i => ?_) ?_
  · rcases i with _ | _ | i
    · simpa using h
    · simp
    · simp [coeff_X, coeff_C]
  · have e1 : (X - C c).coeff 1 = 1 := by simp [coeff_C]
    have e2 := (norm_le_iff (X - C c) (norm_nonneg _)).1 le_rfl 1
    rwa [e1, norm_one] at e2

end Tate

namespace TateAux

open Tate

theorem norm_T : ‖T p‖ = 1 := by simpa using norm_T_sub (p := p) (c := 0) (by simp)

theorem coeff_le (P : ℂ_[p][X]) (i : ℕ) : ‖P.coeff i‖ ≤ ‖aeval (T p) P‖ := (norm_le_iff P (norm_nonneg _)).1 le_rfl i

theorem norm_aeval (P : ℂ_[p][X]) : ‖aeval (T p) P‖ = gauss p P :=
  le_antisymm ((norm_le_iff P ((gauss p).nonneg P)).2 ((gauss_le_iff P _).1 le_rfl)) ((gauss_le_iff P _).2 (coeff_le P))

theorem continuous_of_le {A B : Type} [NormedRing A] [NormedRing B] (F : A →+* B) (le : ∀ f, ‖F f‖ ≤ ‖f‖) : Continuous F :=
  AddMonoidHomClass.continuous_of_bound F 1 fun f => by rw [one_mul]; exact le f

theorem coeff_sum_expand (Q : Fin p → ℂ_[p][X]) (n : ℕ) (i : Fin p) :
    (∑ j, expand ℂ_[p] p (Q j) * X ^ (j : ℕ)).coeff (n * p + i) = (Q i).coeff n := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [finsetSum_coeff, Finset.sum_eq_single i, coeff_mul_X_pow, coeff_expand_mul hp]
  · intro j _ ne
    rw [coeff_mul_X_pow']
    split_ifs with le
    · rw [coeff_expand hp, if_neg]
      intro d
      have e : (j : ℕ) % p = (n * p + i) % p := (Nat.modEq_iff_dvd' le).2 d
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt i.2] at e
      exact ne (Fin.ext e)
    · rfl
  · simp

end TateAux

namespace Tate

open TateAux

theorem exists_lift {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B] (φ : ℂ_[p] →+* B) (le : ∀ c, ‖φ c‖ ≤ ‖c‖)
    {b : B} (hb : ‖b‖ ≤ 1) : ∃ F : Tate p →+* B, (∀ f, ‖F f‖ ≤ ‖f‖) ∧ (∀ c, F (algebraMap ℂ_[p] _ c) = φ c) ∧ F (T p) = b := by
  let i : WithAbs (gauss p) →+* Tate p := (aeval (T p)).toRingHom.comp (WithAbs.equiv (gauss p)).toRingHom
  let f : WithAbs (gauss p) →+* B := (eval₂RingHom φ b).comp (WithAbs.equiv (gauss p)).toRingHom
  have hi : ∀ P, ‖i P‖ = ‖P‖ := fun P => norm_aeval P.ofAbs
  have hpow : ∀ n : ℕ, ‖b ^ n‖ ≤ 1 := fun n => by
    induction n with
    | zero => simpa using le 1
    | succ n ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) hb)
  have hf : ∀ P, ‖f P‖ ≤ ‖P‖ := fun P => by
    change ‖eval₂ φ b P.ofAbs‖ ≤ gauss p P.ofAbs
    rw [eval₂_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((gauss p).nonneg _) fun n _ => ?_
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hpow n)).trans ?_)
    exact (le _).trans ((gauss_le_iff _ _).1 le_rfl n)
  have ue : IsUniformInducing i := (AddMonoidHomClass.isometry_of_norm i hi).isUniformInducing
  have dr : DenseRange i := dense.mono (by
    rintro _ ⟨P, rfl⟩
    exact ⟨WithAbs.toAbs _ P, rfl⟩)
  have uc : UniformContinuous f :=
    AddMonoidHomClass.uniformContinuous_of_bound f 1 fun P => by rw [one_mul]; exact hf P
  have cont : Continuous (IsDenseInducing.extendRingHom ue dr uc) :=
    (uniformContinuous_uniformly_extend ue dr uc).continuous
  have ext : ∀ P, IsDenseInducing.extendRingHom ue dr uc (i P) = f P := fun P =>
    IsDenseInducing.extend_eq (ue.isDenseInducing dr) uc.continuous P
  refine ⟨IsDenseInducing.extendRingHom ue dr uc, fun x => ?_, fun c => ?_, ?_⟩
  · refine dr.induction_on x (isClosed_le cont.norm continuous_norm) fun P => ?_
    rw [ext, hi]
    exact hf P
  · have e : IsDenseInducing.extendRingHom ue dr uc (aeval (T p) (C c)) = eval₂ φ b (C c) :=
      ext (WithAbs.toAbs _ (C c))
    rwa [aeval_C, eval₂_C] at e
  · have e : IsDenseInducing.extendRingHom ue dr uc (aeval (T p) (X : ℂ_[p][X])) = eval₂ φ b X :=
      ext (WithAbs.toAbs _ X)
    rwa [aeval_X, eval₂_X] at e
theorem ext {B : Type} [NormedCommRing B] {F F' : Tate p →+* B} (hF : Continuous F) (hF' : Continuous F')
    (const : ∀ c, F (algebraMap ℂ_[p] _ c) = F' (algebraMap ℂ_[p] _ c)) (h : F (T p) = F' (T p)) (f : Tate p) : F f = F' f := by
  refine dense.induction_on (p := fun f => F f = F' f) f (isClosed_eq hF hF') fun P => ?_
  have e : F.comp (algebraMap ℂ_[p] _) = F'.comp (algebraMap ℂ_[p] _) := RingHom.ext const
  rw [aeval_def, hom_eval₂, hom_eval₂, e, h]

theorem exists_act (g : PadicAbsoluteGaloisGroup₃ p) : ∃ F : Tate p →+* Tate p, (∀ f, ‖F f‖ ≤ ‖f‖) ∧
    (∀ c, F (algebraMap ℂ_[p] _ c) = algebraMap ℂ_[p] _ (galoisPadicComplex g c)) ∧ F (T p) = T p :=
  exists_lift ((algebraMap ℂ_[p] (Tate p)).comp (galoisPadicComplex g))
    (fun c => by rw [RingHom.comp_apply, norm_algebraMap', norm_galoisPadicComplex]) norm_T.le
instance : MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) (Tate p) where
  smul g := (exists_act g).choose
  one_smul f :=
    ext (F := (exists_act 1).choose) (F' := RingHom.id _) (continuous_of_le _ (exists_act 1).choose_spec.1) continuous_id
      (fun c => by rw [(exists_act 1).choose_spec.2.1, padicComplexGalois_one, RingHom.id_apply]) (exists_act 1).choose_spec.2.2 f
  mul_smul g h f :=
    ext (F := (exists_act (g * h)).choose) (F' := (exists_act g).choose.comp (exists_act h).choose)
      (continuous_of_le _ (exists_act _).choose_spec.1)
      ((continuous_of_le _ (exists_act g).choose_spec.1).comp (continuous_of_le _ (exists_act h).choose_spec.1))
      (fun c => by
        rw [RingHom.comp_apply, (exists_act (g * h)).choose_spec.2.1, (exists_act h).choose_spec.2.1,
          (exists_act g).choose_spec.2.1, padicComplexGalois_mul])
      (by rw [RingHom.comp_apply, (exists_act (g * h)).choose_spec.2.2, (exists_act h).choose_spec.2.2,
          (exists_act g).choose_spec.2.2]) f
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _
theorem norm_act (g : PadicAbsoluteGaloisGroup₃ p) (f : Tate p) : ‖g • f‖ = ‖f‖ := by
  have le : ∀ (g : PadicAbsoluteGaloisGroup₃ p) (f : Tate p), ‖g • f‖ ≤ ‖f‖ := fun g => (exists_act g).choose_spec.1
  refine le_antisymm (le g f) ?_
  simpa using le g⁻¹ (g • f)
theorem act_const (g : PadicAbsoluteGaloisGroup₃ p) (c : ℂ_[p]) : g • algebraMap ℂ_[p] (Tate p) c = algebraMap ℂ_[p] _ (galoisPadicComplex g c) := (exists_act g).choose_spec.2.1 c
theorem act_T (g : PadicAbsoluteGaloisGroup₃ p) : g • T p = T p := (exists_act g).choose_spec.2.2

theorem exists_point {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : ∃ x : Tate p →ₐ[ℂ_[p]] ℂ_[p], x (T p) = c := by
  obtain ⟨F, -, const, hT⟩ := exists_lift (RingHom.id ℂ_[p]) (fun _ => le_rfl) h
  exact ⟨{ F with commutes' := const }, hT⟩
theorem norm_point (x : Tate p →ₐ[ℂ_[p]] ℂ_[p]) (f : Tate p) : ‖x f‖ ≤ ‖f‖ := AlgHom.norm_apply_le_self x f
theorem point_eq_zero (x : Tate p →ₐ[ℂ_[p]] ℂ_[p]) {f : Tate p} : x f = 0 ↔ T p - algebraMap ℂ_[p] _ (x (T p)) ∣ f := by
  refine ⟨fun h => ?_, ?_⟩
  · have one := norm_T_sub ((norm_point x (T p)).trans norm_T.le)
    have iso : Isometry (AddMonoidHom.mulLeft (T p - algebraMap ℂ_[p] _ (x (T p)))) :=
      AddMonoidHomClass.isometry_of_norm _ fun g => by rw [AddMonoidHom.coe_mulLeft, norm_mul, one, one_mul]
    have cx : Continuous x := continuous_of_le x.toRingHom (norm_point x)
    have cont : Continuous fun f : Tate p => f - algebraMap ℂ_[p] (Tate p) (x f) :=
      continuous_id.sub ((continuous_algebraMap _ _).comp cx)
    have key : f - algebraMap ℂ_[p] (Tate p) (x f) ∈
        Set.range (AddMonoidHom.mulLeft (T p - algebraMap ℂ_[p] _ (x (T p)))) := by
      refine dense.induction_on (p := fun f => f - algebraMap ℂ_[p] (Tate p) (x f) ∈
        Set.range (AddMonoidHom.mulLeft (T p - algebraMap ℂ_[p] _ (x (T p))))) f
        (iso.isClosedEmbedding.isClosed_range.preimage cont) fun P => ?_
      obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := x (T p))
      refine ⟨aeval (T p) Q, ?_⟩
      have e := congrArg (aeval (T p)) hQ
      rw [map_sub, map_mul, map_sub, aeval_X, aeval_C, aeval_C, ← coe_aeval_eq_eval, aeval_algHom_apply] at e
      exact e.symm
    obtain ⟨g, hg⟩ := key
    refine ⟨g, ?_⟩
    have e : (T p - algebraMap ℂ_[p] _ (x (T p))) * g = f - algebraMap ℂ_[p] (Tate p) (x f) := hg
    rw [e, h, map_zero, sub_zero]
  · rintro ⟨g, rfl⟩
    simp
theorem point_act {x x' : Tate p →ₐ[ℂ_[p]] ℂ_[p]} {g : PadicAbsoluteGaloisGroup₃ p} (h : x' (T p) = galoisPadicComplex g (x (T p))) (f : Tate p) : x' (g • f) = galoisPadicComplex g (x f) := by
  refine ext (F := x'.toRingHom.comp (MulSemiringAction.toRingHom _ _ g)) (F' := (galoisPadicComplex g).comp x.toRingHom)
    (continuous_of_le _ fun f => (norm_point x' _).trans (norm_act g f).le)
    (continuous_of_le _ fun f => (norm_galoisPadicComplex g _).le.trans (norm_point x f)) (fun c => ?_) ?_ f
  · change x' (g • algebraMap ℂ_[p] (Tate p) c) = galoisPadicComplex g (x (algebraMap ℂ_[p] (Tate p) c))
    rw [act_const, AlgHom.commutes, AlgHom.commutes]
    rfl
  · change x' (g • T p) = galoisPadicComplex g (x (T p))
    rw [act_T, h]

theorem exists_expand : ∃ ψ : Tate p →ₐ[ℂ_[p]] Tate p, (∀ f, ‖ψ f‖ = ‖f‖) ∧ ψ (T p) = T p ^ p ∧
    ∀ f, ∃ r : Fin p → Tate p, (∀ i, ‖r i‖ ≤ ‖f‖) ∧ f = ∑ i, ψ (r i) * T p ^ (i : ℕ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, le, const, hT⟩ := exists_lift (algebraMap ℂ_[p] (Tate p)) (fun c => (norm_algebraMap' _ c).le)
    (b := T p ^ p) (by rw [norm_pow, norm_T, one_pow])
  let ψ : Tate p →ₐ[ℂ_[p]] Tate p := { F with commutes' := const }
  have hψ : ψ (T p) = T p ^ p := hT
  have cψ : Continuous ψ := continuous_of_le F le
  have poly : ∀ P : ℂ_[p][X], ψ (aeval (T p) P) = aeval (T p) (expand ℂ_[p] p P) := fun P => by
    rw [expand_aeval, ← aeval_algHom_apply, hψ]
  let Φ : (Fin p → Tate p) →+ Tate p :=
    { toFun := fun r => ∑ i, ψ (r i) * T p ^ (i : ℕ)
      map_zero' := by simp
      map_add' := fun r s => by simp [add_mul, Finset.sum_add_distrib] }
  have hΦ : ∀ r, Φ r = ∑ i, ψ (r i) * T p ^ (i : ℕ) := fun _ => rfl
  have cΦ : Continuous Φ := by
    change Continuous fun r : Fin p → Tate p => ∑ i, ψ (r i) * T p ^ (i : ℕ)
    fun_prop
  have ge : ∀ r, ‖r‖ ≤ ‖Φ r‖ := fun r => by
    refine (DenseRange.piMap fun _ : Fin p => dense (p := p)).induction_on (p := fun r => ‖r‖ ≤ ‖Φ r‖) r
      (isClosed_le continuous_norm cΦ.norm) fun Q => ?_
    have e : Φ (Pi.map (fun (_ : Fin p) (P : ℂ_[p][X]) => aeval (T p) P) Q) =
        aeval (T p) (∑ j, expand ℂ_[p] p (Q j) * X ^ (j : ℕ)) := by
      rw [hΦ, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.map_apply, poly, map_mul, map_pow, aeval_X]
    rw [e]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_le_iff _ (norm_nonneg _)).2 fun n => ?_
    rw [← coeff_sum_expand]
    exact coeff_le _ _
  have closed : IsClosed (Set.range Φ) :=
    (AddMonoidHomClass.antilipschitz_of_bound Φ (K := 1) fun r => by simpa using ge r).isClosed_range
      (uniformContinuous_addMonoidHom_of_continuous cΦ)
  have single : ∀ (i : Fin p) (g : Tate p), Φ (Pi.single i g) = ψ g * T p ^ (i : ℕ) := fun i g => by
    rw [hΦ, Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ ne
      rw [Pi.single_eq_of_ne ne, map_zero, zero_mul]
    · simp
  refine ⟨ψ, fun f => le_antisymm (le f) ?_, hψ, fun f => ?_⟩
  · have e := (norm_le_pi_norm (Pi.single ⟨0, hp⟩ f : Fin p → Tate p) ⟨0, hp⟩).trans (ge _)
    rwa [single, Pi.single_eq_same, pow_zero, mul_one] at e
  · obtain ⟨r, rfl⟩ : f ∈ Set.range Φ := by
      refine dense.induction_on (p := fun f => f ∈ Set.range Φ) f closed fun P => ?_
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ =>
        obtain ⟨r, hr⟩ := hP
        obtain ⟨s, hs⟩ := hQ
        exact ⟨r + s, by rw [map_add, hr, hs, map_add]⟩
      | monomial n a =>
        refine ⟨Pi.single ⟨n % p, Nat.mod_lt n hp⟩ (algebraMap ℂ_[p] _ a * T p ^ (n / p)), ?_⟩
        rw [single, map_mul, map_pow, hψ, AlgHom.commutes, aeval_monomial, ← pow_mul, mul_assoc, ← pow_add,
          Nat.div_add_mod]
    exact ⟨r, fun i => (norm_le_pi_norm r i).trans (ge r), rfl⟩

end Tate

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
