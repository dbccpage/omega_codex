import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Places
import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.ZetaIntegralTheorems

noncomputable section

open NumberField Matrix
open UnitaryLift (LocalOddUnitary GG mat IsIsomorphicViaPlace chosenPlaceAbove₂ pV cP)
open AdelicSymplecticBasics (Fv toV)
open SymplecticTransfer (qv rt)

namespace FontaineMazurTheory.Automorphy.Twists.Lift

variable {E : Type} [Field E] [NumberField E] {r M q₁ : ℕ}

theorem exists_generator {w : Place E} (hq : ¬Divides w q₁) :
    ∃ γ : 𝓞 E, 1 + q₁ * γ ≠ 0 ∧ ∀ u : Place E, 1 + q₁ * γ ∈ u.asIdeal ↔ u = w := by
  let P : nonZeroDivisors (Ideal (𝓞 E)) := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  obtain ⟨β, hβ⟩ : ∃ β, w.asIdeal ^ Nat.card (ClassGroup (𝓞 E)) = Ideal.span {β} :=
    ((ClassGroup.mk0_eq_one_iff (P ^ _).2).1 ((map_pow _ P _).trans pow_card_eq_one')).1
  let I := Ideal.span {(q₁ : 𝓞 E)}
  have : Finite (𝓞 E ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I fun h =>
    hq ((Ideal.span_singleton_le_iff_mem _).1 (h.trans_le bot_le))
  obtain ⟨a, b, e⟩ : IsCoprime β q₁ := by
    rw [← Ideal.isCoprime_span_singleton_iff, ← hβ]
    obtain ⟨y, i, hi, e⟩ := w.isMaximal.exists_inv hq
    exact .pow_left (Ideal.isCoprime_iff_exists.2 ⟨i, hi, _, Ideal.mem_span_singleton'.2 ⟨y, rfl⟩, (add_comm ..).trans e⟩)
  obtain ⟨x, hx⟩ : IsUnit (Ideal.Quotient.mk I β) := isUnit_iff_exists_inv'.2 ⟨Ideal.Quotient.mk I a,
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨-b, by linear_combination e⟩)⟩
  obtain ⟨γ, hγ⟩ : (q₁ : 𝓞 E) ∣ β ^ Nat.card (𝓞 E ⧸ I)ˣ - 1 := Ideal.mem_span_singleton.1 <| Ideal.Quotient.eq.1 <| by
    rw [map_pow, ← hx, ← Units.val_pow_eq_pow_val, pow_card_eq_one']; rfl
  refine ⟨γ, ?_⟩
  rw [← hγ, add_sub_cancel]
  refine ⟨pow_ne_zero _ fun h => pow_ne_zero _ w.ne_bot (hβ.trans (by simp [h])), fun u => ?_⟩
  rw [u.isPrime.pow_mem_iff_mem _ Nat.card_pos, ← Ideal.span_singleton_le_iff_mem, ← hβ, u.isPrime.pow_le_iff Nat.card_pos.ne']
  exact ⟨fun k => IsDedekindDomain.HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top k).symm, fun k => k ▸ le_rfl⟩

variable [IsCMField E] {v : UnitaryLift.V E} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {m : UnitaryLift.BorelRadicalQuotientMeasure E r} {κ : ℝ}

theorem exists_unitary {w : Place E} (hw : cP w ≠ w) (hq : ¬Divides w q₁) : ∃ ε : unitary E, ‖toV w ε.1‖ ≠ 1 ∧
    ∀ u : Place E, UnitaryLift.orb u ≠ UnitaryLift.orb w → ‖toV u ε.1‖ = 1 ∧ ‖toV u ε.1 - 1‖ ≤ ‖(q₁ : Fv E u)‖ := by
  obtain ⟨γ, ne, mem⟩ := exists_generator hq
  obtain ⟨β, hβ⟩ : ∃ β : E, β = (1 + q₁ * γ : 𝓞 E) := ⟨_, rfl⟩
  have β0 : β ≠ 0 := hβ ▸ RingOfIntegers.coe_ne_zero_iff.2 ne
  have β1 : star β ≠ 0 := star_ne_zero.2 β0
  have one (u : Place E) : ‖toV u β‖ = 1 ↔ u ≠ w := by rw [hβ, norm_int_eq_one, mem]
  refine ⟨⟨β / star β, Unitary.mem_iff_star_mul_self.2 (by rw [star_div₀, star_star]; field_simp)⟩, ?_, fun u hu => ?_⟩
  · rw [map_div₀, norm_div, norm_completion_star, (one _).2 hw, div_one]
    exact fun h => (one w).1 h rfl
  have h1 := (one u).2 (ne_of_apply_ne _ hu)
  have h2 := (norm_completion_star u β).trans ((one (cP u)).2 (ne_of_apply_ne UnitaryLift.orb (by rwa [UnitaryLift.orbit_conjPlace₂])))
  refine ⟨by rw [map_div₀, norm_div, h1, h2, div_one], ?_⟩
  have eq : β - star β = q₁ * (γ + -star (γ : E)) := by
    rw [hβ]; simp only [map_add, map_mul, map_one, map_natCast, star_add, star_mul', star_one, star_natCast]; ring
  rw [← (toV u).map_one, ← map_sub, div_sub_one β1, map_div₀, norm_div, h2, div_one, eq, map_mul, norm_mul, map_natCast, map_add]
  exact mul_le_of_le_one_right (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (norm_int_le u γ) (by rw [map_neg, norm_neg, norm_completion_star]; exact norm_int_le _ γ)))

section

variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] {z : GG r A} {a : A}

theorem comm_of_scalar (h : mat z = a • 1) (g : GG r A) : z * g = g * z :=
  Subtype.ext (Units.ext (show mat z * mat g = mat g * mat z by simp [h]))

theorem map_scalar (h : mat z = a • 1) (f : A →+* B) (hf) : mat (UnitaryLift.oddUnitaryMap f hf z) = f a • 1 := by
  ext i j
  change f (mat z i j) = _
  simp [h, one_apply, apply_ite f]

end

theorem toGL_scalar {z : LocalOddUnitary r v} {a : UnitaryLift.SemilocalCompletion v} (h : mat z = a • 1) (w : UnitaryLift.Ov v) : (UnitaryLift.toGL w z).val = UnitaryLift.evO w a • 1 := by
  ext i j : 2
  simp [UnitaryLift.toGL_apply, h, one_apply, apply_ite (UnitaryLift.evO w)]

theorem norm_det_scalar {z : LocalOddUnitary r v} {a : UnitaryLift.SemilocalCompletion v} (h : mat z = a • 1) (w : UnitaryLift.Ov v) :
    ‖(UnitaryLift.toGL w z).val.det‖ = ‖UnitaryLift.evO w a‖ ^ (2 * r + 1) := by
  rw [toGL_scalar h, det_smul, det_one, mul_one, norm_pow, Fintype.card_fin]

theorem inLevelAt_scalar {z : LocalOddUnitary r v} {a : UnitaryLift.SemilocalCompletion v} (h : mat z = a • 1)
    (ha : ∀ w, ‖UnitaryLift.evO w a‖ = 1 ∧ ‖UnitaryLift.evO w a - 1‖ ≤ ‖(q₁ : Fv E w.1)‖) (q : ℕ) : InLevelAt q₁ q z := by
  refine ⟨(UnitaryLift.toGL_mem_integralGLSubgroup (chosenPlaceAbove₂ v)).1 (SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, by rw [norm_det_scalar h, (ha _).1, one_pow]⟩),
    fun w j => by simp [h], fun w j => by simp [h], fun w => by simpa [h] using (ha w).2⟩
  rw [toGL_scalar h, Matrix.smul_apply, smul_eq_mul, norm_mul, (ha _).1, one_apply]
  split_ifs <;> simp

def ActsBy (𝒲 : Submodule ℂ (LocalOddUnitary r v → ℂ)) (z : LocalOddUnitary r v) (c : ℂ) : Prop := ∀ W ∈ 𝒲, rt z W = c • W

theorem ActsBy.twist {𝒲 : Submodule ℂ (LocalOddUnitary r v → ℂ)} {z c} (h : ActsBy 𝒲 z c) {w ρ y} (iso : IsIsomorphicViaPlace w 𝒲 (AutomorphicComparison.Rp.tw ρ y)) (x : ρ.Y) :
    (‖(UnitaryLift.toGL w z).val.det‖ : ℂ) ^ y • ρ.π (UnitaryLift.toGL w z) x = c • x := by
  obtain ⟨T, inj, rfl, eq⟩ := iso
  exact inj ((eq z x).trans ((h _ ⟨x, rfl⟩).trans (T.map_smul c x).symm))

theorem exists_pure {σ 𝒲} (h : UnitaryLift.IsComp ψ m σ 𝒲) : ∃ W, UnitaryLift.IsPureTensorOddUnitary 𝒲 W ∧ ∀ v, W v 1 = 1 := by
  have each (v : UnitaryLift.V E) : ∃ W ∈ 𝒲 v, W 1 = 1 ∧ ((∃ W ∈ 𝒲 v, UnitaryLift.IsNormalizedSphericalOddUnitary W) → UnitaryLift.IsNormalizedSphericalOddUnitary W) := by
    by_cases s : ∃ W ∈ 𝒲 v, UnitaryLift.IsNormalizedSphericalOddUnitary W
    · exact s.imp fun _ k => ⟨k.1, k.2.1, fun _ => k.2⟩
    obtain ⟨W, hW, ne⟩ := (Submodule.ne_bot_iff _).1 (h.1 v).1.2.1
    obtain ⟨g, hg⟩ := Function.ne_iff.1 ne
    exact ⟨(W g)⁻¹ • rt g W, Submodule.smul_mem _ _ ((h.1 v).1.1 g W hW), by simpa [rt] using inv_mul_cancel₀ hg, (absurd · s)⟩
  choose W mem one sph using each
  exact ⟨W, ⟨mem, h.2.1.mono sph⟩, one⟩

theorem exists_actsBy (glob : UnitaryWhittaker.Glob ψ m) {σ₀ : UnitaryLift.Sigma0 ψ r κ} {q σ 𝒲 WR} (h : HasType m σ₀ M q₁ q σ 𝒲) (occ : UnitaryWhittaker.ArchimedeanWhittakerOccurs ψ m σ WR)
    {z : UnitaryLift.AdelicOddUnitary E r} (rational : z ∈ UnitaryLift.ΓG E r) {a : Adele E} (scalar : mat z = a • 1) {S : Finset (UnitaryLift.V E)}
    (level : ∀ v ∉ S, ¬IsOver M v ∧ InLevelAt q₁ q (pV v z)) :
    ∃ c : UnitaryLift.V E → ℂ, (∀ v, ActsBy (𝒲 v) (pV v z) (c v)) ∧ WR (UnitaryWhittaker.Pl.iP z) * ∏ v ∈ S, c v = WR 1 := by
  have each (v : UnitaryLift.V E) : ∃ c, ActsBy (𝒲 v) (pV v z) c :=
    (UnitaryLift.S0.exists_rep_eq_smul_one_of_central (h.components.1 v).1 (comm_of_scalar (map_scalar scalar _ (UnitaryLift.adeleProjection_star v)))).imp fun c e W hW =>
      congrArg Subtype.val (LinearMap.congr_fun e ⟨W, hW⟩)
  choose c hc using each
  obtain ⟨W, pure, one⟩ := exists_pure h.components
  obtain ⟨φ, hφ, eq⟩ := ((glob.2.2.2.2.1 σ h.cusp h.generic).2 𝒲 h.components).1 WR W occ pure
  have e1 := eq 1 (one_mem _) 1 (one_mem _)
  have e2 := eq (UnitaryWhittaker.Pl.iP z) (UnitaryWhittaker.Pl.complexPlacesEmbedding_mem _) _ (UnitaryWhittaker.Pl.fP_mem z)
  have val (v) : W v (pV v ((UnitaryWhittaker.Pl.iP z)⁻¹ * z)) = c v := by
    rw [map_mul, map_inv, UnitaryWhittaker.Pl.iP, UnitaryWhittaker.Pl.localProjection_infiniteEmbedding, inv_one]
    exact (congrFun (hc v _ (pure.1 v)) 1).trans (by simp [one])
  simp only [map_one, one, finprod_one, mul_one] at e1
  rw [finprod_congr val, mul_inv_cancel_left, finprod_eq_prod_of_mulSupport_subset (s := S)] at e2
  · refine ⟨c, hc, ?_⟩
    rw [← e1, ← e2]
    simp only [UnitaryLift.Wφ, ← comm_of_scalar scalar, (h.cusp.1.1 hφ.1).2.1 z rational, mul_one]
  · refine Function.mulSupport_subset_iff'.2 fun v hv => ?_
    obtain ⟨W, hW, ne, fix⟩ := h.level v (level v hv).1
    exact smul_left_injective ℂ ne ((hc v W hW).symm.trans ((fix _ (level v hv).2).trans (one_smul ..).symm))

variable (m M q₁) in
def twistValues (σ₀ : UnitaryLift.Sigma0 ψ r κ) (ρ : ∀ w : Place E, AutomorphicComparison.Rp (GL (Fin (2 * r + 1)) (Fv E w))) (v : UnitaryLift.V E) : Set ℂ :=
  {x | ∃ (q : ℕ) (σ : _) (𝒲 : _) (y : UnitaryLift.V E → ℂ), HasType m σ₀ M q₁ q σ 𝒲 ∧
    (∀ u, IsOver M u → IsIsomorphicViaPlace (chosenPlaceAbove₂ u) (𝒲 u) ((ρ (chosenPlaceAbove₂ u).1).tw (y u))) ∧ (qv (chosenPlaceAbove₂ v).1 : ℂ) ^ (-y v) = x}

theorem finite_twistValues (glob : UnitaryWhittaker.Glob ψ m) (σ₀ : UnitaryLift.Sigma0 ψ r κ) {ρ : ∀ w : Place E, AutomorphicComparison.Rp (GL (Fin (2 * r + 1)) (Fv E w))}
    (hρ : ∀ w, AutomorphicRepresentationsGL.SC (ρ w)) (hM : 0 < M) (hv : IsOver M v) (split : cP (chosenPlaceAbove₂ v).1 ≠ (chosenPlaceAbove₂ v).1) (hq : ¬IsOver q₁ v) :
    (twistValues M q₁ m σ₀ ρ v).Finite := by
  classical
  obtain e | ⟨_, q', σ', 𝒲', y', h', iso', rfl⟩ := (twistValues M q₁ m σ₀ ρ v).eq_empty_or_nonempty
  · simp [e]
  obtain ⟨ε, here, away⟩ := exists_unitary split hq
  let z := UnitaryLift.rationalPointsToAdelic₂ (central r ε)
  have scalar : mat z = LocalHarmonicAnalysis.FlathNumberField.φK E ε • 1 := map_scalar (z := central r ε) rfl _ _
  have loc (u) : mat (pV u z) = UnitaryLift.prA u (LocalHarmonicAnalysis.FlathNumberField.φK E ε) • 1 := map_scalar scalar _ _
  have away {u} (hu : u ≠ v) (w : UnitaryLift.Ov u) := away w.1 (by rwa [UnitaryLift.orb_val, UnitaryLift.orb_val])
  have fin := finite_isOver (E := E) hM
  have level (q u) (hu : u ∉ fin.toFinset) : ¬IsOver M u ∧ InLevelAt q₁ q (pV u z) :=
    have hu := mt fin.mem_toFinset.2 hu
    ⟨hu, inLevelAt_scalar (loc u) (away fun e => hu (e ▸ hv)) q⟩
  obtain ⟨WR, occ', ne⟩ := (glob.2.2.2.1 σ' h'.cusp).2.2.2 h'.generic
  obtain ⟨c', acts', prod'⟩ := exists_actsBy glob h' occ' ⟨_, rfl⟩ scalar (level q')
  let d := UnitaryLift.S0.detValuation (UnitaryLift.toGL (chosenPlaceAbove₂ v) (pV v z))
  have d0 : d ≠ 0 := fun e => here <| by
    have := UnitaryLift.S0.norm_det_cpow (UnitaryLift.toGL (chosenPlaceAbove₂ v) (pV v z)) 1
    rw [show UnitaryLift.S0.detValuation _ = 0 from e, zpow_zero, Complex.cpow_one, Complex.ofReal_eq_one, norm_det_scalar (loc v)] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  refine (Polynomial.nthRootsFinset d.natAbs (((qv (chosenPlaceAbove₂ v).1 : ℂ) ^ (-y' v)) ^ d.natAbs)).finite_toSet.subset ?_
  rintro _ ⟨q, σ, 𝒲, y, h, iso, rfl⟩
  obtain ⟨c, acts, prod⟩ := exists_actsBy glob h
    (glob.2.2.2.2.2.1 σ₀.re σ σ' h.cusp h'.cusp h.generic h'.generic h.contains h'.contains WR occ') ⟨_, rfl⟩ scalar (level q)
  have ratio (u) (hu : IsOver M u) :
      (‖(UnitaryLift.toGL (chosenPlaceAbove₂ u) (pV u z)).val.det‖ : ℂ) ^ y' u * c u = (‖(UnitaryLift.toGL (chosenPlaceAbove₂ u) (pV u z)).val.det‖ : ℂ) ^ y u * c' u := by
    have := (hρ (chosenPlaceAbove₂ u).1).2.1.2.1
    obtain ⟨x, hx⟩ := exists_ne (0 : (ρ (chosenPlaceAbove₂ u).1).Y)
    refine smul_left_injective ℂ hx ?_
    dsimp only
    rw [mul_smul, mul_smul, ← (acts u).twist (iso u hu), ← (acts' u).twist (iso' u hu), smul_comm]
  rw [← Finset.mul_prod_erase _ _ (fin.mem_toFinset.2 hv), mul_left_comm] at prod prod'
  rw [Finset.prod_congr rfl (g := c') fun u hu => by
    have := ratio u (fin.mem_toFinset.1 (Finset.mem_of_mem_erase hu))
    rw [norm_det_scalar (loc u), show ‖UnitaryLift.evO (chosenPlaceAbove₂ u) (UnitaryLift.prA u (LocalHarmonicAnalysis.FlathNumberField.φK E ε))‖ = 1 from
      (away (Finset.ne_of_mem_erase hu) _).1] at this
    simpa using this] at prod
  rw [← prod'] at prod ne
  have eq := ratio v hv
  rw [mul_right_cancel₀ (right_ne_zero_of_mul ne) prod, mul_left_inj' (left_ne_zero_of_mul ne), UnitaryLift.S0.norm_det_cpow,
    UnitaryLift.S0.norm_det_cpow] at eq
  rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (Int.natAbs_pos.2 d0), ← zpow_natCast, ← zpow_natCast, ← Int.mul_sign_self,
    _root_.zpow_mul, _root_.zpow_mul]
  exact congrArg (· ^ d.sign) eq.symm

end FontaineMazurTheory.Automorphy.Twists.Lift
