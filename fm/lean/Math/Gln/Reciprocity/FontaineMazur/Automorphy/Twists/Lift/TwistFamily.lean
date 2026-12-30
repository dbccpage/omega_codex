import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.InertMatching
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Conductor
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Places
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Hypothesis

open NumberField
open UnitaryLift (LocalOddUnitary mat IsIsomorphicViaPlace chosenPlaceAbove₂ evO ixE)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (qv rt)

namespace FontaineMazurTheory.Automorphy.Twists.Lift

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r q₁ q c : ℕ} {v : UnitaryLift.V E} {k : LocalOddUnitary r v}

theorem toGL_sub_one (w : UnitaryLift.Ov v) (k : LocalOddUnitary r v) (i j) :
    ((UnitaryLift.toGL w k).val - 1) (ixE r i) (ixE r j) = evO w ((mat k - 1) i j) := by
  simp [UnitaryLift.toGL_apply_indexEquiv, Matrix.one_apply, apply_ite (evO w)]

theorem inLevelAt_of_le (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints r v) {δ : ℝ} (hδ : ∀ w : UnitaryLift.Ov v, δ ≤ ‖(q : Fv E w.1)‖ ∧ δ ≤ ‖(q₁ : Fv E w.1)‖)
    (h : ∀ w i, ‖evO w ((mat k - 1) (.inr ()) i)‖ ≤ δ ∧ ‖evO w ((mat k - 1) i (.inr ()))‖ ≤ δ) : InLevelAt q₁ q k :=
  ⟨hk, fun w j => by simpa using (h w (.inl j)).1.trans (hδ w).1, fun w j => by simpa using (h w (.inl j)).2.trans (hδ w).1,
    fun w => by simpa using (h w (.inr ())).1.trans (hδ w).2⟩

theorem inLevelAt_of_toGL (w : UnitaryLift.Ov v) (hq : (qv w.1)⁻¹ ^ c ≤ ‖(q : Fv E w.1)‖ ∧ (qv w.1)⁻¹ ^ c ≤ ‖(q₁ : Fv E w.1)‖)
    (row : UnitaryLift.toGL w k ∈ Local.rowLevel w.1 (ixE r (.inr ())) c)
    (col : ∀ a, ‖((UnitaryLift.toGL w k).val - 1) a (ixE r (.inr ()))‖ ≤ (qv w.1)⁻¹ ^ c) : InLevelAt q₁ q k := by
  refine inLevelAt_of_le ((UnitaryLift.toGL_mem_integralGLSubgroup w).1 row.1) (δ := (qv w.1)⁻¹ ^ c) (fun u => ?_) fun u i => ?_ <;>
    rcases UnitaryLift.placeOver_eq_or_eq_conj w u with rfl | rfl
  · exact hq
  · have (N : ℕ) : ‖(N : Fv E w.1)‖ = ‖(N : Fv E (UnitaryLift.cO w).1)‖ := by
      have := UnitaryLift.norm_semilocalEval_star w N
      rwa [star_natCast, map_natCast (evO w), map_natCast (evO (UnitaryLift.cO w))] at this
    rwa [← this, ← this]
  · simp only [← toGL_sub_one]
    exact ⟨row.2 _, col _⟩
  have eq (i j) : ‖evO (UnitaryLift.cO w) ((mat k - 1) i j)‖ = ‖(((UnitaryLift.toGL w k)⁻¹).val - 1) (ixE r (UnitaryLift.sw j)) (ixE r (UnitaryLift.sw i))‖ := by
    have h1 := UnitaryLift.mat_inv_apply k⁻¹ i j
    have h2 : (1 : Matrix _ _ (UnitaryLift.SemilocalCompletion v)) i j = star ((1 : Matrix _ _ (UnitaryLift.SemilocalCompletion v)) (UnitaryLift.sw j) (UnitaryLift.sw i)) :=
      UnitaryLift.mat_inv_apply (1 : LocalOddUnitary r v) i j
    rw [inv_inv] at h1
    rw [← UnitaryLift.norm_semilocalEval_star, ← map_inv, toGL_sub_one, Matrix.sub_apply, h1, h2, ← star_sub, star_star, Matrix.sub_apply]
  rw [eq, eq]
  refine ⟨?_, (inv_mem row).2 _⟩
  generalize UnitaryLift.toGL w k = g at row col
  have := Local.norm_mul_apply_le (x := (g.val - 1).transpose) (g := (g⁻¹).val.transpose) col
    (fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 row.1).2 b a) (ixE r (UnitaryLift.sw i))
  rwa [← Matrix.transpose_mul, mul_sub, Units.inv_mul, mul_one, Matrix.transpose_apply, ← neg_sub, Matrix.neg_apply, norm_neg] at this

theorem exists_fixed_of_whittakerIso {w : UnitaryLift.Ov v} {𝒲 : Submodule ℂ (LocalOddUnitary r v → ℂ)} {ρ} (iso : IsIsomorphicViaPlace w 𝒲 ρ) {W} (hW : W ∈ 𝒲) (ne : W ≠ 0) :
    ∃ y ≠ 0, ∀ k, rt k W = W → ρ.π (UnitaryLift.toGL w k) y = y := by
  obtain ⟨T, inj, rfl, eq⟩ := iso
  obtain ⟨y, rfl⟩ := hW
  exact ⟨y, fun h => ne (by rw [h, map_zero]), fun k hk => inj ((eq k y).trans hk)⟩

end

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {r M p c₁ c k : ℕ} {v : UnitaryLift.V E} {ψ : UnitaryLift.UnramifiedTraceCharacter E} {m : UnitaryLift.BorelRadicalQuotientMeasure E r} {κ : ℝ}
  {σ₀ : UnitaryLift.Sigma0 ψ r κ} {σ : UnitaryLift.Rep E r} {𝒲 𝒲₀ : UnitaryLift.WMs E r} {τ τ₀ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * r + 1))}

theorem split_of_isOver (bad : AreBadPrimes E M p) (h : IsOver M v ∨ IsOver p v) : UnitaryLift.Split v := fun w =>
  bad.split _ ((isOver_iff w).1 (divides_mul_iff.2 h))

omit [IsCMField E] in
theorem good_loc (τ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * r + 1))) (w : Place E) : (τ.loc w).Good ∧ AutomorphicRepresentationsGL.Generic (τ.loc w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) :=
  RankinSelbergTheory.Main.sha E _ τ w _ (by omega) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w)

variable (bad : AreBadPrimes E M p) (hψ : ψ.χ = psi E) (hr : 1 ≤ r) (h : HasType m σ₀ M (p ^ c₁) (p ^ c) σ 𝒲)
  (lift : IsExactLift 𝒲 0 (fun _ => k) τ)
include bad hr h

include hψ in
theorem exists_spherical (hv : ¬IsOver (M * p) v) : ∃ W ∈ 𝒲 v, UnitaryLift.IsNormalizedSphericalOddUnitary W := by
  obtain ⟨hM, hp⟩ := not_or.1 (mt divides_mul_iff.2 hv)
  obtain ⟨W, hW, ne, fix⟩ := h.level v hM
  have fix (k) (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints r v) : rt k W = W := by
    have mem := (UnitaryLift.toGL_mem_integralGLSubgroup (chosenPlaceAbove₂ v)).2 hk
    have int := Local.isIntegralMatrix_sub_one.2 (SymplecticTransfer.mem_integralGLSubgroup.1 mem).1
    exact fix k (inLevelAt_of_toGL (c := 0) (chosenPlaceAbove₂ v) (by simp [norm_nat_eq_one.2 hp])
      ⟨mem, fun _ => (int _ _).trans (pow_zero _).ge⟩ fun _ => (int _ _).trans (pow_zero _).ge)
  have one := (UnitaryLift.sphOne E r v _ hr (UnitaryLift.tOK E ψ bad.unramified v) (odd_of_not_isOver hψ bad.two_dvd bad.discr_dvd hM)).1
    (𝒲 v) ⟨(h.components.1 v).1, (h.components.1 v).2.1⟩ W hW ne fix
  exact ⟨(W 1)⁻¹ • W, Submodule.smul_mem _ _ hW, inv_mul_cancel₀ one, fun k hk => congrArg ((W 1)⁻¹ • ·) (fix k hk)⟩

include lift

include hψ in
theorem exists_parameters_at (hv : ¬IsOver (M * p) v) : ∃ t : UnitaryLift.Ov v → Fin (2 * r + 1) → ℂ,
    (∃ W ∈ 𝒲 v, UnitaryLift.IsNormalizedSphericalOddUnitary W ∧ UnitaryLift.UnitaryCasselmanShalikaFormula t W) ∧ ∀ w, ∃ e : Equiv.Perm (Fin (2 * r + 1)), AutomorphicRepresentationsGL.HeckeM (τ.loc w.1) (t w ∘ e) := by
  obtain ⟨W, hW, sph⟩ := exists_spherical bad hψ hr h hv
  have cs := UnitaryLift.cs E r v _ hr (UnitaryLift.tOK E ψ bad.unramified v)
    (odd_of_not_isOver hψ bad.two_dvd bad.discr_dvd fun k => hv (divides_mul_iff.2 (.inl k))) (𝒲 v) (h.components.1 v) W hW sph
  by_cases sp : UnitaryLift.Split v
  · have s (w : UnitaryLift.Ov v) : (τ.loc w.1).Sph := by
      obtain ⟨y, ne, fix⟩ := exists_fixed_of_whittakerIso (lift.split v sp w) hW fun e => by simpa [e] using sph.1
      exact ⟨y, ne, (UnitaryLift.toGL_surj sp w).forall.2 fun k hk => fix k (sph.2 k ((UnitaryLift.toGL_mem_integralGLSubgroup w).1 hk))⟩
    obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (good_loc τ _).1 (s (chosenPlaceAbove₂ v))
    refine ⟨_, ⟨W, hW, sph, cs.2 sp _ α (lift.split v sp _) hα⟩, fun w => ?_⟩
    rcases UnitaryLift.placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
    · exact ⟨1, by convert hα using 1; ext; simp⟩
    · refine ⟨Fin.revPerm, ?_⟩
      convert UnitaryLift.SphericalUnramifiedFactors.heckeParameter_conjugatePlace sp (chosenPlaceAbove₂ v) (lift.split v sp _) (lift.split v sp _) (s _) hα using 1
      ext; simp [(UnitaryLift.split_iff' (chosenPlaceAbove₂ v)).1 sp]
  · obtain ⟨z, hz, c⟩ := cs.1 sp
    refine ⟨_, ⟨W, hW, sph, c⟩, fun w => ⟨1, ?_⟩⟩
    obtain rfl := UnitaryLift.placeOver_eq_of_not_split sp (chosenPlaceAbove₂ v) w
    exact lift.inert v ⟨W, hW, sph⟩ sp z hz

include hψ in
theorem exists_parameters : ∃ (t : Place E → Fin (2 * r + 1) → ℂ) (e : Place E → Equiv.Perm (Fin (2 * r + 1))),
    HasParameters (M * p) 𝒲 t ∧ ∀ w, ¬Divides w (M * p) → AutomorphicRepresentationsGL.HeckeM (τ.loc w) (t w ∘ e w) := by
  choose! t cs e hecke using fun v => exists_parameters_at (v := v) bad hψ hr h lift
  have hecke (w) (hw : ¬Divides w (M * p)) := hecke _ (mt (isOver_iff (UnitaryLift.atO w)).1 hw) (UnitaryLift.atO w)
  refine ⟨fun w => t _ (UnitaryLift.atO w), fun w => e _ (UnitaryLift.atO w), ⟨fun v hv => ?_, fun w hw => ?_⟩, hecke⟩
  · rw [show (fun w : UnitaryLift.Ov v => t _ (UnitaryLift.atO w.1)) = t v from funext fun ⟨w, hw⟩ => by
      obtain rfl := UnitaryWhittaker.Pl.orb_eq hw; rfl]
    exact cs v hv
  · have fin := finite_places (E := E) (Nat.mul_pos bad.pos bad.prime.pos)
    exact (e _ (UnitaryLift.atO w)).surjective.forall.2 ((RankinSelbergTheory.Main.js E _ τ fin.toFinset _ (by omega) lift.unitary
      fun w hw => hecke w (mt fin.mem_toFinset.2 hw)).1 w (mt fin.mem_toFinset.1 hw))

theorem conductorLE (le : c₁ ≤ c) (w : UnitaryLift.Ov v) (hw : Divides w.1 p) : ConductorLE (τ.loc w.1) (4 * c + 4 ^ (2 * r + 1)) := by
  have hM := not_divides_of_coprime hw (bad.prime.coprime_iff_not_dvd.2 bad.not_dvd)
  have disc := mt (divides_of_dvd · bad.discr_dvd) hM
  have sp := split_of_isOver bad (.inr ((isOver_iff w).2 hw))
  obtain ⟨W, hW, ne, fix⟩ := h.level v (mt (isOver_iff w).1 hM)
  obtain ⟨y, y0, fixed⟩ := exists_fixed_of_whittakerIso (lift.split v sp w) hW ne
  have pow (c : ℕ) : (qv w.1)⁻¹ ^ c ≤ ‖((p ^ c : ℕ) : Fv E w.1)‖ := by
    rw [Nat.cast_pow, norm_pow]
    exact pow_le_pow_left₀ (inv_pos.2 (Local.q_pos _)).le (inv_le_norm_prime disc bad.prime) c
  intro χ P Pd ε good triv L
  rw [UnitaryLift.PsiM.std_eq] at L
  exact Local.exists_exponent_le (by omega) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont _) (unram_psi disc) (good_loc τ _).1 (good_loc τ _).2
    (ixE r (.inr ())) y0 ((UnitaryLift.toGL_surj sp w).forall.2 fun k row col =>
      fixed k (fix k (inLevelAt_of_toGL w ⟨pow c, (Local.inv_q_pow_anti _ le).trans (pow c₁)⟩ row col))) good triv L

theorem isTwist (le : c₁ ≤ c) (hk : 2 ≤ k) (lift₀ : IsExactLift 𝒲₀ 0 (fun _ => k) τ₀)
    (same : ∀ v, IsOver M v → ∃ ρ y, AutomorphicRepresentationsGL.SC ρ ∧ IsIsomorphicViaPlace (chosenPlaceAbove₂ v) (𝒲 v) (ρ.tw y) ∧ IsIsomorphicViaPlace (chosenPlaceAbove₂ v) (𝒲₀ v) (ρ.tw y))
    {t} (ht : ∀ w, ¬Divides w (M * p) → AutomorphicRepresentationsGL.HeckeM (τ.loc w) (t w)) : IsTwist M p (4 * c + 4 ^ (2 * r + 1)) τ₀ τ t where
  unitary := lift.unitary
  selfDual := lift.selfDual
  regular w := ⟨0, k, hk, lift.infinite w⟩
  inf_eq φ := by
    let w : AutomorphicRepresentationsGL.CP E := ⟨.mk φ, IsTotallyComplex.isComplex _⟩
    rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (.mk φ)) with e | e <;> rw [← e]
    · exact (lift.infinite w).1.trans (lift₀.infinite w).1.symm
    · exact (lift.infinite w).2.trans (lift₀.infinite w).2.symm
  supercuspidal := by
    obtain ⟨v, hv⟩ := exists_isOver (E := E) bad.two_dvd
    obtain ⟨ρ, y, sc, iso, -⟩ := same v hv
    have sp := split_of_isOver bad (.inl hv)
    exact ⟨_, hv, AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (x := WeilDeligneTheory.ptV E (chosenPlaceAbove₂ v).1) (AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw (x := WeilDeligneTheory.ptV E (chosenPlaceAbove₂ v).1) sc y)
      (UnitaryConverseTheorem.V.repIso_of_iso_same_model sp _ iso (lift.split v sp _))⟩
  iso w hw := by
    have hv := (isOver_iff (UnitaryLift.atO w)).2 hw
    obtain ⟨ρ, y, -, iso, iso₀⟩ := same _ hv
    have sp := split_of_isOver bad (.inl hv)
    have := UnitaryLift.La.rIso_tw_of_isoW sp _ ρ y y iso iso₀ (UnitaryLift.atO w) (lift.split _ sp _) (lift₀.split _ sp _)
    rwa [sub_self, neg_zero, ite_self, AutomorphicComparison.tw_zero] at this
  satake := ht
  conductor w := conductorLE bad hr h lift le (UnitaryLift.atO w)

end FontaineMazurTheory.Automorphy.Twists.Lift
