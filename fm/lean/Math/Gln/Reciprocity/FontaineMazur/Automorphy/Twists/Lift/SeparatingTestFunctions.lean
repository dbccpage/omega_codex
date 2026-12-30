import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.WhittakerPieces
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.FamilyDefs

noncomputable section

open NumberField MeasureTheory Filter Topology
open UnitaryLift (LocalOddUnitary OddUnitaryBorelRadical SemilocalCompletion OddUnitaryWhittakerIntegral IsIsomorphicViaPlace IsUnitaryWhittakerModel)
open SymplecticTransfer (qv FSmooth rt)

namespace FontaineMazurTheory.Automorphy.Twists.Lift

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {v : UnitaryLift.V E} {χ : UnitaryLift.Psi v} {m₀ f f' W : LocalOddUnitary r v → ℂ}

theorem smooth_comp₂ (h : FSmooth f) (h' : FSmooth f') (F : ℂ → ℂ → ℂ) : FSmooth fun g => F (f g) (f' g) := by
  refine isOpen_iff_forall_mem_open.2 fun k hk => ⟨(k⁻¹ * ·) ⁻¹' _, fun x hx => funext fun g => ?_,
    (IsOpen.inter h h').preimage (continuous_const.mul continuous_id), by constructor <;> ext <;> simp [rt]⟩
  refine Eq.trans ?_ ((congrArg₂ F (congrFun hx.1 (g * k)) (congrFun hx.2 (g * k))).trans (congrFun hk g))
  simp [rt]

namespace IsTestFor

theorem isCuspidalTest (h : IsTestFor χ m₀ f) (hm : IsCuspidalKernel m₀) : IsCuspidalTest χ f :=
  ⟨h.1, h.2, h.3, m₀, hm.1, hm.2, h.4, hm.3⟩

theorem smul (h : IsTestFor χ m₀ f) (c : ℂ) : IsTestFor χ m₀ (c • f) :=
  ⟨smooth_comp₂ h.1 h.1 fun x _ => c * x, fun x hx g => by simp only [Pi.smul_apply, h.2 x hx, smul_eq_mul, mul_left_comm],
    h.3.imp fun _ k => ⟨k.1, fun g hg => k.2 g (right_ne_zero_of_mul hg)⟩,
    fun g => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul, h.4]⟩

theorem add (h : IsTestFor χ m₀ f) (h' : IsTestFor χ m₀ f') (hm : IsCuspidalKernel m₀) : IsTestFor χ m₀ (f + f') := by
  obtain ⟨C, hC, s⟩ := h.3
  obtain ⟨C', hC', s'⟩ := h'.3
  refine ⟨smooth_comp₂ h.1 h'.1 (· + ·), fun x hx g => by simp only [Pi.add_apply, h.2 x hx, h'.2 x hx, mul_add],
    ⟨_, hC.union hC', fun g hg => ?_⟩, fun g => ?_⟩
  · by_cases z : f g = 0
    · exact (s' g (by simpa [z] using hg)).imp fun _ k => ⟨k.1, .inr k.2⟩
    · exact (s g z).imp fun _ k => ⟨k.1, .inl k.2⟩
  have int {f : LocalOddUnitary r v → ℂ} (h : FSmooth f) : Integrable (fun x => m₀ x * f (g * x)) (SymplecticTransfer.haarAny (LocalOddUnitary r v)) :=
    (hm.1.continuous.mul (h.isLocallyConstant.continuous.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      hm.2.mul_right
  simp only [Pi.add_apply, mul_add, integral_add (int h.1) (int h'.1), h.4, h'.4]

theorem integrable (h : IsTestFor χ m₀ f) (hs : FSmooth W) (hW : UnitaryLift.IsUnitaryWhittakerFunction χ W) :
    Integrable (fun g => W g * f g) (UnitaryLift.mQ (OddUnitaryBorelRadical r (SemilocalCompletion v)) (UnitaryLift.OddUnitaryIntegralPoints r v)) := by
  have sm := smooth_comp₂ hs h.1 (· * ·)
  refine UnitaryLift.integrable_quotientMeasure_of_norm_lt_top sm.isLocallyConstant.continuous.measurable (UnitaryConverseTheorem.LocalSectionFamily.quotientNorm_lt_top_of_compact_support (ψ := fun _ => 1) sm (fun x hx g => ?_)
    (h.3.imp fun _ k => ⟨k.1, fun g hg => k.2 g (right_ne_zero_of_mul hg)⟩))
  rw [hW x hx, h.2 x hx, mul_mul_mul_comm, inv_mul_cancel₀ (a := UnitaryLift.semilocalAddChar₂ χ _) (Finset.prod_ne_zero_iff.2 fun _ _ => Circle.coe_ne_zero _)]
  simp [UnitaryLift.semilocalAddChar₂]

theorem pairing_eq (h : IsTestFor χ m₀ f) (hs : FSmooth W) (hW : UnitaryLift.IsUnitaryWhittakerFunction χ W) :
    OddUnitaryWhittakerIntegral W f = ∫ g, W g * f g ∂UnitaryLift.mQ (OddUnitaryBorelRadical r (SemilocalCompletion v)) (UnitaryLift.OddUnitaryIntegralPoints r v) :=
  UnitaryLift.quotientIntegral_eq_integral (UnitaryLift.isClosed_unitaryUnipotentRadical _) UnitaryLift.isOpen_oddIntegralSubgroup UnitaryLift.isCompact_oddIntegralSubgroup (h.integrable hs hW)

end IsTestFor

variable (w : UnitaryLift.Ov v) {ρ : AutomorphicComparison.Rp (GL (Fin (2 * r + 1)) (AdelicSymplecticBasics.Fv E w.1))}

theorem exists_torsion (hw : UnitaryLift.cP w.1 ≠ w.1) (hρ : AutomorphicRepresentationsGL.SC ρ) :
    ∃ t > 0, ∀ y : ℂ, AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.tw y) ρ ↔ ((qv w.1 : ℂ) ^ (-y)) ^ (t : ℕ) = 1 := by
  let H : Subgroup ℂˣ :=
    { carrier := {x | ∃ e : ρ.Y ≃ₗ[ℂ] ρ.Y, ∀ g y, e (x.val ^ UnitaryLift.S0.detValuation g • ρ.π g y) = ρ.π g (e y)}
      one_mem' := ⟨.refl .., by simp⟩
      mul_mem' := fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e'.trans e, fun g y => by
        simp only [LinearEquiv.trans_apply, ← h, ← h', map_smul, Units.val_mul, mul_zpow, mul_smul]⟩
      inv_mem' := fun {x} ⟨e, h⟩ => ⟨e.symm, fun g y => by
        obtain ⟨y, rfl⟩ := e.surjective y
        rw [← h, map_smul, e.symm_apply_apply, e.symm_apply_apply, smul_smul, ← mul_zpow, Units.inv_mul, one_zpow, one_smul]⟩ }
  have iff (y : ℂ) : AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.tw y) ρ ↔ Units.mk0 _ (UnitaryLift.S0.cpow_ne (w := w) y) ∈ H :=
    exists_congr fun e => forall₂_congr fun g x => by rw [Units.val_mk0, ← UnitaryLift.S0.norm_det_cpow]; rfl
  have le : H ≤ rootsOfUnity (2 * r + 1) ℂ := fun x ⟨e, h⟩ => by
    obtain ⟨z, -, dz, c, c0, hz⟩ := UnitaryLift.S0.centre hw hρ.2.1.1 hρ.2.1.2
    have := hρ.2.1.2.1
    obtain ⟨y, y0⟩ := exists_ne (0 : ρ.Y)
    have := h (UnitaryLift.toGL w z) y
    rw [show ρ.π (UnitaryLift.toGL w z) = _ from hz, show UnitaryLift.S0.detValuation (UnitaryLift.toGL w z) = _ from dz, zpow_natCast] at this
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_smul] at this
    exact (mem_rootsOfUnity' _ _).2 ((mul_eq_right₀ c0).1 (smul_left_injective ℂ (e.map_ne_zero_iff.2 y0) this))
  have : Finite H := .of_injective _ (Subgroup.inclusion_injective le)
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  have eq : H = rootsOfUnity (Nat.card H) ℂ := Subgroup.eq_of_le_of_card_ge
    (fun x hx => congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : H)))) (by simpa using card_rootsOfUnity ℂ (Nat.card H))
  exact ⟨Nat.card H, Nat.card_pos, fun y => (iff y).trans ((SetLike.ext_iff.1 eq _).trans (mem_rootsOfUnity' _ _))⟩

variable (χ ρ) in
structure Isolates (X : Set ℂ) (f : LocalOddUnitary r v → ℂ) : Prop where
  test : IsCuspidalTest χ f
  twist : ∀ 𝒲, IsUnitaryWhittakerModel χ 𝒲 → (∃ W ∈ 𝒲, OddUnitaryWhittakerIntegral W f ≠ 0) → ∃ y, IsIsomorphicViaPlace w 𝒲 (ρ.tw y)
  unique : ∃ y₀, ∀ 𝒲, IsUnitaryWhittakerModel χ 𝒲 → (∃ W ∈ 𝒲, OddUnitaryWhittakerIntegral W f ≠ 0) → ∀ y, IsIsomorphicViaPlace w 𝒲 (ρ.tw y) → (qv w.1 : ℂ) ^ (-y) ∈ X →
    IsIsomorphicViaPlace w 𝒲 (ρ.tw y₀)

theorem exists_isolating (ok : UnitaryLift.IsUnramifiedAdditiveDatum χ) (hw : UnitaryLift.cP w.1 ≠ w.1) (hρ : AutomorphicRepresentationsGL.SC ρ) :
    ∃ f₀ ≠ 0, IsCuspidalTest χ f₀ ∧ ∀ X : Set ℂ, X.Finite →
      ∃ (I : Finset ℂ) (f : ℂ → LocalOddUnitary r v → ℂ), ∑ x ∈ I, f x = f₀ ∧ ∀ x, Isolates χ w ρ X (f x) := by
  obtain ⟨F, m₀, ne, hm, test, pair⟩ := exists_pieces ok w ρ hw hρ
  obtain ⟨t, pos, tor⟩ := exists_torsion w hw hρ
  let Φ : Polynomial ℂ →ₗ[ℂ] LocalOddUnitary r v → ℂ := Polynomial.lsum fun k => LinearMap.toSpanSingleton ℂ _ (F (t * k : ℕ))
  have mono (k c) : Φ (.monomial k c) = c • F (t * k : ℕ) := by simp [Φ]
  have tests (P) : IsTestFor χ m₀ (Φ P) := by
    induction P using Polynomial.induction_on' with
    | add P Q a b => rw [map_add]; exact a.add b hm
    | monomial k c => rw [mono]; exact (test _).smul c
  have eval {𝒲} (wm : IsUnitaryWhittakerModel χ 𝒲) {W} (hW : W ∈ 𝒲) {x a : ℂ} (h : ∀ k : ℕ, OddUnitaryWhittakerIntegral W (F (t * k : ℕ)) = x ^ k * a) (P) :
      OddUnitaryWhittakerIntegral W (Φ P) = P.eval x * a := by
    have s := wm.1.2.2.1 W hW
    have wh := wm.2.1 W hW
    rw [(tests P).pairing_eq s wh]
    induction P using Polynomial.induction_on' with
    | add P Q a b =>
      simp only [map_add, Pi.add_apply, mul_add, integral_add ((tests P).integrable s wh) ((tests Q).integrable s wh), a, b,
        Polynomial.eval_add, add_mul]
    | monomial k c =>
      simp only [mono, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul, ← (test _).pairing_eq s wh, h,
        Polynomial.eval_monomial, mul_assoc]
  have pow (k : ℕ) (y : ℂ) : (qv w.1 : ℂ) ^ (-(((t * k : ℕ) : ℤ) * y)) = (((qv w.1 : ℂ) ^ (-y)) ^ t) ^ k := by
    rw [← mul_neg, Complex.cpow_int_mul, zpow_natCast, pow_mul]
  refine ⟨F 0, ne, (test 0).isCuspidalTest hm, fun X fin => ?_⟩
  let I := insert 0 (fin.toFinset.image (· ^ t))
  refine ⟨I, fun x => Φ (Lagrange.basis I id x), ?_, fun x => ⟨(tests _).isCuspidalTest hm, ?_, ?_⟩⟩
  · rw [← map_sum, Lagrange.sum_basis (Set.injOn_id _) (Finset.insert_nonempty ..)]
    simpa using mono 0 1
  · rintro 𝒲 wm ⟨W, hW, h⟩
    by_contra! no
    exact h (by rw [eval wm hW (x := 0) (a := 0) fun k => by rw [(pair _ 𝒲 wm W hW).2 no, mul_zero], mul_zero])
  · refine ⟨Classical.epsilon fun y : ℂ => ((qv w.1 : ℂ) ^ (-y)) ^ t = x, ?_⟩
    rintro 𝒲 wm ⟨W, hW, h⟩ y iso mem
    rw [eval wm hW fun k => by
      rw [(pair _ 𝒲 wm W hW).1 (fun y e => by rw [pow, (tor y).1 e, one_pow]) y iso, pow]] at h
    have eq : ((qv w.1 : ℂ) ^ (-y)) ^ t = x := by_contra fun k => left_ne_zero_of_mul h
      (Lagrange.eval_basis_of_ne (v := id) (Ne.symm k)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (· ^ t) (fin.mem_toFinset.2 mem))))
    have eq₀ := Classical.epsilon_spec (p := fun y : ℂ => ((qv w.1 : ℂ) ^ (-y)) ^ t = x) ⟨y, eq⟩
    generalize Classical.epsilon (α := ℂ) _ = y₀ at eq₀ ⊢
    rw [← add_sub_cancel y y₀]
    refine UnitaryConverseTheorem.FunctionalEquationConstant.iso_step w iso ((tor _).2 ?_)
    rw [neg_sub', Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 (one_pos.trans (SymplecticTransfer.one_lt_residueCard₇ _)).ne'), div_pow, eq₀, ← eq,
      div_self (pow_ne_zero _ (UnitaryLift.S0.cpow_ne y))]

end FontaineMazurTheory.Automorphy.Twists.Lift
