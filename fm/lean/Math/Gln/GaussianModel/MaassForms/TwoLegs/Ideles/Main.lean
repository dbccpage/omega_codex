import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.TransferCyclotomicCharacter
import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.SplittingFields
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.Main
import Gln.GaussianModel.MaassForms.Defs.Model
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Integers Line Adelic Filter Topology Transfer
open Frobenius (conj_mem_group real_mem_group isClopen_group)
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] {Q : Quadratic ℓ E} {F : Type} [Field F] [NumberField F] {L : Lin} [World L]
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {z : Z} {t : Q.ideles}

theorem _root_.Maass.IsFrobenius.exists_coverPoint [ConstantOrbits] [Integers.Large L] {p : ℕ} (h : IsFrobenius N p z) (P : p.Prime) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (x : CoverPoint N Ω), Z.HasLength x.periods (Real.log p) ∧ z ∈ x.periods := by
  obtain ⟨e, Ω, _, ξ, ⟨s, t, ne⟩, const, m⟩ := h
  let x : CoverPoint N Ω := ⟨fun X => ξ X, N.act.constants_le, by simp, fun _ _ => ξ.le_comap, fun g _ _ => ξ.map_perm g _,
    fun f _ => PSpec.map_map_of_sups (P := Neutral) ⟨fun X => ξ X, by simp, fun _ _ => ξ.le_comap⟩ le_rfl (fun _ _ X Y a b =>
      (ξ.rk_eq _).ge.trans (congrArg rk (ξ.toSpec.map_inf_iff.1 (const _ X Y a b))).le) f⟩
  refine ⟨Ω, _, x, x.hasLength P m e fun h => ?_, m⟩
  obtain ⟨u, k, e⟩ := h (s - t)
  exact ne (by simpa only [N.act_theta, e, add_sub_cancel] using k _ _ (N.le (Θ.mem t)))

variable [Sheaves L] [Places L] (D : AutomorphicFormDictionary Q F) (A : Artin F N ℓ)

namespace AutomorphicFormDictionary

def rel : Subgroup (Z × Q.ideles) := A.rel.comap ((MonoidHom.id Z).prodMap (invMonoidHom.comp ((QuotientGroup.mk' _).comp D.idele)))

theorem mem_rel : (z, t) ∈ D.rel A ↔ (z, (D.idele t : Cl F)⁻¹) ∈ A.rel := .rfl
theorem mem_rel_iff : (z, t) ∈ D.rel A ↔ z ∈ A.group ∧ art A z = D.inverseIdeleClass t := Transfer.mem_rel A

theorem exists_rel : (∃ t, (z, t) ∈ D.rel A) ↔ z ∈ A.group := by
  simpa only [mem_rel_iff, exists_and_left, and_iff_left_iff_imp, eq_comm] using fun _ => D.surjective_inverseIdeleClass (art A z)

theorem map_rel : (D.rel A).map (.fst _ _) = A.group :=
  Subgroup.ext fun _ => .trans ⟨fun ⟨x, m, e⟩ => ⟨x.2, e ▸ m⟩, fun ⟨_, m⟩ => ⟨_, m, rfl⟩⟩ (D.exists_rel A)

theorem rel_modulus (h : (z, t) ∈ D.rel A) : modulus t.1 = Z.exp z := by
  rw [Flow.exp, A.pos_eq ((D.mem_rel A).1 h), Ideles.pos_inv, pos_idele, neg_neg, Real.exp_log (modulus_pos _)]

theorem rel_ker : (1, t) ∈ D.rel A ↔ ∃ γ ∈ RationalGLUnitDet ℓ, t.1 = rationalAdelicGL γ := by rw [mem_rel, A.ker, ← toClasses_eq_one]; exact D.inverseIdeleClass_eq_one

theorem rel_near (V) (h : V ∈ 𝓝 1) : ∀ᶠ z in 𝓝 1, ∃ t ∈ V, (z, t) ∈ D.rel A := by
  have e := ((D.mem_rel_iff A (z := 1) (t := 1)).1 (one_mem _)).2
  filter_upwards [(isClopen_group A).isOpen.mem_nhds (one_mem _), continuousAt_artinMap A (one_mem _) (e ▸ D.isOpenMap_inverseIdeleClass.image_mem_nhds h)]
    with z m ⟨t, v, e⟩ using ⟨t, v, (D.mem_rel_iff A).2 ⟨m, e.symm⟩⟩

end AutomorphicFormDictionary

variable [Integers.Large L]
open AutomorphicFormDictionary

theorem Transfer.settings : Settings Θ := fun _ => Frobenius.exists_setting

def Transfer.cyclotomic (χ : Z →ₜ* unitGroup ℓ) : Cyclotomic ℓ Z where
  χ := ⟨(Subgroup.subtype _).comp χ.toMonoidHom, continuous_subtype_val.comp χ.continuous⟩
  norm_eq z := (χ z).2
  real s := Units.ext <| Af.ext fun p =>
    (TotallyDisconnectedSpace.eq_of_continuous (fun s => ev p (χ (Z.real s)).1.1) (by fun_prop) s 0).trans (by simp)

variable [ConstantOrbits]

variable {D A} in
theorem Transfer.Gives.isAction {χ} (h : Gives A D χ) : IsAction Q (cyclotomic χ) (IsFrobenius N) (D.rel A) where
  det {z t} r := by
    obtain ⟨m, e⟩ := (D.mem_rel_iff A).1 r
    have := (transfer_eq_norm A D settings m e).symm.trans (h z)
    rw [← div_eq_one, ← map_div, ofScalar_eq_one] at this
    obtain ⟨q, u, e⟩ := this
    have e : t.1.1.det = (Z.exp z, (χ z).1.1) * algebraMap ℚ _ q := by
      rw [← e, show (Z.exp z, (χ z).1.1) = (ofPos ℓ Z z * ofUnit ℓ (χ z)).1 by simp [ofPos_apply, Flow.exp], ← Units.val_mul, mul_div_cancel]; rfl
    refine ⟨q, ?_, u, e⟩
    have k : (t.1.1.map (RingHom.fst ℝ (Af ℓ))).det = Z.exp z * q := ((RingHom.fst ℝ (Af ℓ)).map_det t.1.1).symm.trans (congrArg Prod.fst e)
    rw [← eq_times Q t.2, map_times] at k
    refine Rat.cast_pos.1 (pos_of_mul_pos_right (k ▸ det_pos D.imaginary fun n => ?_) (Z.exp_pos z).le)
    obtain rfl : q = 0 := by rw [n] at k; simpa [(Z.exp_pos z).ne'] using k
    simp at u
  modulus := D.rel_modulus A
  real s := by
    obtain ⟨g, n⟩ := Frobenius.exists_flip A
    have m := real_mem_group A (s / 2)
    have := h (Z.real (s / 2))
    rw [transfer_eq_artin_mul_conj_of_mem A m n, ← Z.real_comm, mul_inv_cancel_right, ← artinMap_mul_of_mem_group A m m, ← Z.real_add, add_halves,
      show χ (Z.real (s / 2)) = 1 from Subtype.ext ((cyclotomic χ).real _), map_one, mul_one, ofPos_apply, Z.pos_real] at this
    refine ⟨AutomorphicFormDictionary.scalar Q _, (D.mem_rel_iff A).2 ⟨real_mem_group A s, this⟩, ?_⟩
    rw [coe_scalar]; ext i j : 1; by_cases e : i = j <;> simp [e, Prod.mk_zero_zero]
  surjective t := A.surjective (D.idele t : Cl F)⁻¹
  ker := D.rel_ker A
  near := D.rel_near A
  index := D.map_rel A ▸ A.index
  conj {z t g} r n := by
    obtain ⟨m, e⟩ := (D.mem_rel_iff A).1 r
    have := transfer_eq_norm A D settings m e
    rw [transfer_eq_artin_mul_conj_of_mem A m (mt (D.exists_rel A).2 (not_exists.2 n)), e] at this
    refine ⟨t⁻¹ * AutomorphicFormDictionary.scalar Q t.1.det, (D.mem_rel_iff A).2 ⟨(conj_mem_group A).2 m, ?_⟩, ?_⟩
    · rw [map_mul, map_inv]; exact eq_inv_mul_of_mul_eq this
    · exact t.1.inv_mul_eq_iff_eq_mul.2 ((coe_scalar _).trans (Matrix.mul_adjugate _).symm)
  frob {p z} sp g fr := by
    obtain ⟨Ω, _, x, l, m⟩ := fr.exists_coverPoint p.2.1
    obtain ⟨𝔭, n, u, mu, r⟩ := SplitFrobenius.out A x D.finrank p.2.1 (D.splits p.2.1 sp) l m fr.1
    obtain ⟨t, m, a, b, c⟩ := D.exists_isPrimeIdele g n mu
    exact ⟨t⁻¹, m, by rwa [D.mem_rel, map_inv, QuotientGroup.mk_inv, inv_inv, a], congrArg (·⁻¹) b, c⟩

variable (ℓ E N) in
theorem exists_cyclotomic : ∃ C : Cyclotomic ℓ Z, ∀ (Q : Quadratic ℓ E) (F : Type) [Field F] [NumberField F] (D : AutomorphicFormDictionary Q F) (A : Artin F N ℓ),
    IsAction Q C (IsFrobenius N) (D.rel A) := by
  by_cases h : ∃ (χ : _) (Q : Quadratic ℓ E) (F : Type) (_ : Field F) (_ : NumberField F) (D : AutomorphicFormDictionary Q F) (A : Artin F N ℓ), Gives A D χ
  · obtain ⟨χ, _, _, _, _, _, _, h⟩ := h
    exact ⟨Transfer.cyclotomic χ, fun Q F _ _ D A => let ⟨_, k⟩ := exists_gives A D settings; k.eq settings h ▸ k.isAction⟩
  · exact ⟨Transfer.cyclotomic 1, fun Q F _ _ D A => let ⟨_, k⟩ := exists_gives A D settings; (h ⟨_, _, _, _, _, _, _, k⟩).elim⟩

theorem iSup_group {ι : Type*} {Q : ι → Quadratic ℓ E} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] (D : ∀ i, AutomorphicFormDictionary (Q i) (F i))
    (A : ∀ i, Artin (F i) N ℓ) (h : ∀ p : Away ℓ, ∃ i, SplitsAt (Q i) p) : ⨆ i, ((D i).rel (A i)).map (.fst _ _) = ⊤ := by
  simp only [AutomorphicFormDictionary.map_rel, Subgroup.eq_top_iff']
  intro w
  obtain ⟨i, -⟩ := h (Classical.arbitrary _)
  have le := le_iSup fun i => (A i).group
  obtain ⟨t, p, z, n, fr, m⟩ := (dense_frob N settings (w := w) (((isClopen_group (A i)).isOpen.preimage (continuous_const_mul w⁻¹)).mem_nhds (by simp))
    (eventually_ne_atTop ℓ)).exists
  obtain ⟨j, sp⟩ := h ⟨p, fr.prime, n⟩
  obtain ⟨v, fin, u, k, c⟩ := fr.period
  obtain ⟨g, rfl⟩ := isConj_iff.1 c
  have e : Z.pos u = Real.log p := by simpa using fr.pos
  obtain ⟨_, -, _, -, r⟩ := SplitFrobenius.out (A j) (.place N v) (D j).finrank fr.prime ((D j).splits fr.prime sp)
    ((CoverPoint.place N v).hasLength fr.prime k e fin) k e
  exact inv_mem_iff.1 ((Subgroup.mul_mem_cancel_right _ (mul_mem (le j ((conj_mem_group _).2 ((A j).mem_group.2 ⟨_, r⟩))) (le j (real_mem_group ..)))).1 (le i m))

end Maass.Legs
