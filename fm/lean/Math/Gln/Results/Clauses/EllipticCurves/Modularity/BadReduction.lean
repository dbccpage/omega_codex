import Gln.Results.Clauses.EllipticCurves.Modularity.Steps
import Gln.Results.Clauses.LFunctions.SerreFactors.EulerFactorsAwayFromEll
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.TateModuleLine
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.PotentiallyGood
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SolubleExtension
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Elliptic

namespace BadReduction₂

section Linear

variable {E : Type} [Field E]

theorem eq_one_of_pow [CharZero E] {A : Matrix (Fin 2) (Fin 2) E} (sq : (A - 1) * (A - 1) = 0) {m : ℕ} (pos : 0 < m) (h : A ^ m = 1) : A = 1 := by
  have pow (n : ℕ) : A ^ n = 1 + (n : E) • (A - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : (A - 1) * A = A - 1 := by rw [mul_sub, mul_one, sub_eq_zero] at sq; exact sq
      rw [pow_succ, ih, add_mul, one_mul, smul_mul_assoc, this, Nat.cast_succ, add_smul, one_smul]
      abel
  rw [pow, add_eq_left, smul_eq_zero] at h
  exact sub_eq_zero.1 (h.resolve_left (Nat.cast_ne_zero.2 pos.ne'))

theorem sq_of_det {A : Matrix (Fin 2) (Fin 2) E} (one : A.det = 1) (zero : (A - 1).det = 0) : (A - 1) * (A - 1) = 0 := by
  rw [det_fin_two] at one zero
  simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (zero_ne_one' (Fin 2)), one_apply_ne (one_ne_zero' (Fin 2))] at zero
  have tr : A 0 0 + A 1 1 = 2 := by linear_combination one - zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  · linear_combination (A 0 0 - 1) * tr - zero
  · linear_combination A 0 1 * tr
  · linear_combination A 1 0 * tr
  · linear_combination (A 1 1 - 1) * tr - zero

theorem det_conj_sub_one (X A : GL (Fin 2) E) : ((X * A * X⁻¹).val - 1).det = (A.val - 1).det := by
  rw [← det_units_conj X (A.val - 1), mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]

theorem det_triangular {X A : GL (Fin 2) E} {d : E} (h10 : (X * A * X⁻¹).val 1 0 = 0) (h00 : (X * A * X⁻¹).val 0 0 = d)
    (h11 : (X * A * X⁻¹).val 1 1 = d) : A.val.det = d * d ∧ (A.val - 1).det = (d - 1) * (d - 1) := by
  constructor
  · rw [← det_units_conj X A.val, ← Units.val_mul, ← Units.val_mul, det_fin_two, h10, h00, h11, mul_zero, sub_zero]
  · rw [← det_conj_sub_one X, det_fin_two]
    simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (one_ne_zero' (Fin 2)), h10, h00, h11, sub_zero, mul_zero]

theorem vecMul_eq_smul {X A B : GL (Fin 2) E} {d : E} (a10 : (X * A * X⁻¹).val 1 0 = 0) (a00 : (X * A * X⁻¹).val 0 0 = 1)
    (a11 : (X * A * X⁻¹).val 1 1 = 1) (ne : A ≠ 1) (b10 : (X * B * X⁻¹).val 1 0 = 0) (b11 : (X * B * X⁻¹).val 1 1 = d)
    {v : Fin 2 → E} (fix : v ᵥ* A.val = v) : v ᵥ* B.val = d • v := by
  have move (C : GL (Fin 2) E) : (v ᵥ* X⁻¹.val) ᵥ* (X * C * X⁻¹).val = (v ᵥ* C.val) ᵥ* X⁻¹.val := by
    rw [vecMul_vecMul, vecMul_vecMul, ← Units.val_mul, ← Units.val_mul, mul_assoc X, inv_mul_cancel_left]
  have back (u : Fin 2 → E) : (u ᵥ* X⁻¹.val) ᵥ* X.val = u := by rw [vecMul_vecMul, Units.inv_mul, vecMul_one]
  have a01 : (X * A * X⁻¹).val 0 1 ≠ 0 := fun zero => ne (conj_eq_one_iff.1 (Units.ext (by
    rw [eta_fin_two (X * A * X⁻¹).val, a00, zero, a10, a11, Units.val_one, one_fin_two])))
  have hA := move A
  have hB := move B
  rw [fix] at hA
  rw [← back (v ᵥ* B.val), ← hB, ← back (d • v), smul_vecMul]
  generalize v ᵥ* X⁻¹.val = w at hA ⊢
  generalize (X * A * X⁻¹).val = T at *
  generalize (X * B * X⁻¹).val = S at *
  have w0 : w 0 = 0 := by
    have := congrFun hA 1
    simp only [vecMul, dotProduct, Fin.sum_univ_two, a11, mul_one, add_eq_right, mul_eq_zero] at this
    exact this.resolve_right a01
  congr 1
  funext i
  fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, w0, b10, b11, mul_comm]

theorem detOn_scalar {M : Matrix (Fin 2) (Fin 2) E} {U : Submodule E (Fin 2 → E)} {c : E} (h : ∀ v ∈ U, M *ᵥ v = c • v) :
    WeilDeligneTheory.detOn M U = c ^ Module.finrank E U := by
  have keeps : ∀ v ∈ U, M.mulVecLin v ∈ U := fun v hv => by
    rw [mulVecLin_apply, h v hv]
    exact U.smul_mem c hv
  have eq : M.mulVecLin.restrict keeps = c • LinearMap.id := LinearMap.ext fun u => Subtype.ext (h u u.2)
  rw [WeilDeligneTheory.detOn, dif_pos keeps, eq, LinearMap.det_smul, LinearMap.det_id, mul_one]

variable {x : WeilDeligneTheory.Pt} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E 2)

theorem commute {τ : x.W} (mem : τ.val ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) : Commute (V.ρ τ) V.N := by
  have := V.rel τ
  rwa [(WeilDeligneTheory.weil.ker x _ τ.2).1.2 mem, zpow_zero, one_smul] at this

theorem inv_eq_bot (h : V.invN = ⊥) : V.inv = ⊥ := by
  rw [Submodule.eq_bot_iff] at h ⊢
  intro v hv
  have fix (τ : x.W) (mem : τ.val ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) : V.ρ τ *ᵥ v = v := by
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hv τ) mem
    rwa [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine h v (Factor.mem_invN.2 ⟨fix, h _ (Factor.mem_invN.2 ⟨fun τ mem => ?_, ?_⟩)⟩)
  · rw [mulVec_mulVec, (commute V mem).eq, ← mulVec_mulVec, fix τ mem]
  · rw [mulVec_mulVec, TotallyRealModularity.TateModuleCompatibility.sq0 V.nil, zero_mulVec]

theorem finrank_invN_eq_one (ne : V.N ≠ 0) (one : ∀ τ : x.W, τ.val ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → V.ρ τ = 1) : Module.finrank E V.invN = 1 := by
  have zero (h : ∀ v, V.N *ᵥ v = 0) : False := ne (ext_iff_mulVec.2 fun v => (h v).trans (zero_mulVec v).symm)
  have top : V.invN ≠ ⊤ := fun h => zero fun v => (Factor.mem_invN.1 (h ▸ Submodule.mem_top : v ∈ V.invN)).2
  have bot : V.invN ≠ ⊥ := fun h => zero fun v => (Submodule.eq_bot_iff _).1 h _ (Factor.mem_invN.2
    ⟨fun τ mem => by rw [one τ mem, one_mulVec], by rw [mulVec_mulVec, TotallyRealModularity.TateModuleCompatibility.sq0 V.nil, zero_mulVec]⟩)
  have lt := Submodule.finrank_lt top
  have := Submodule.finrank_eq_zero.not.2 bot
  rw [Module.finrank_fin_fun] at lt
  omega

end Linear

section Local

variable {ℓ : ℕ} [Fact ℓ.Prime] {x : WeilDeligneTheory.Pt} {R : CharactersWithLocalConditions.G → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) 2}
  (σ : PadicAlgCl ℓ ≃+* ℂ) (hV : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P R V)

include hV

theorem not_unramified {τ : CharactersWithLocalConditions.G} (mem : τ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) (ne : R τ ≠ 1) : ¬ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne V := fun u =>
  ne (ext_iff_mulVec.2 fun v => ((Factor.mem_invN_iff_inertia_fixed hV).1 (Factor.mem_invN.2
    ⟨fun τ mem => by rw [u.2 τ mem, one_mulVec], by rw [u.1, zero_mulVec]⟩) τ mem).trans (one_mulVec v).symm)

theorem additive {τ : CharactersWithLocalConditions.G} (mem : τ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) (ne : (R τ - 1).det ≠ 0) :
    (∀ s, (V.map σ.toRingHom).InverseLFactor₂ s = 1) ∧ (V.map σ.toRingHom).inv = ⊥ := by
  have bot : (V.map σ.toRingHom).invN = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => by
    have := (Factor.mem_invN_iff_inertia_fixed hV).1 ((Factor.mem_invN_map σ V v).1 hv) τ mem
    have zero : σ.symm ∘ v = 0 := eq_zero_of_mulVec_eq_zero ne (by rw [sub_mulVec, one_mulVec, this, sub_self])
    exact funext fun i => σ.symm.map_eq_zero_iff.1 (congrFun zero i)
  refine ⟨fun s => ?_, inv_eq_bot _ bot⟩
  rw [WeilDeligneTheory.WeilDeligneRep₂.InverseLFactor₂, bot, detOn_scalar (c := 1) fun v hv => by rw [(Submodule.mem_bot _).1 hv, mulVec_zero, smul_zero], one_pow]

theorem unipotent (τ : x.W) (mem : τ.val ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) (sq : (R τ - 1) * (R τ - 1) = 0) : V.ρ τ = 1 := by
  obtain ⟨Φ, t, -, -, h⟩ := hV
  have eq := h 0 τ mem τ (by simp)
  have nil := V.nil.smul (t τ)
  obtain ⟨Y, -, ex⟩ := WeilDeligneTheory.exp_expand nil
  rw [TotallyRealModularity.TateModuleCompatibility.sq0 nil, zero_mul, add_zero] at ex
  have c : Commute (V.ρ τ) (t τ • V.N) := (commute V mem).smul_right _
  replace eq : R τ = V.ρ τ + V.ρ τ * (t τ • V.N) := eq.trans (by rw [ex, mul_add, mul_one])
  have c' : Commute (R τ - 1) (V.ρ τ * (t τ • V.N)) := by
    rw [eq]
    exact ((((Commute.refl _).mul_right c).add_left (Commute.refl _)).sub_left (Commute.one_left _))
  have nil' := c'.isNilpotent_sub ⟨2, (pow_two _).trans sq⟩ (c.isNilpotent_mul_left nil)
  rw [eq, show ∀ a b : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ), a + b - 1 - b = a - 1 from fun a b => by abel] at nil'
  obtain ⟨N, fd, one⟩ := V.smooth
  obtain ⟨m, pos, hm⟩ := WeilDeligneTheory.exists_pow_Gal N τ.val
  exact eq_one_of_pow (TotallyRealModularity.TateModuleCompatibility.sq0 nil') pos ((map_pow V.ρ τ m).symm.trans (one _ (pow_mem mem m) hm))

theorem multiplicative (ne : V.N ≠ 0) (one : ∀ τ : x.W, τ.val ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → V.ρ τ = 1) {d : ℤ}
    (act : ∀ v, (∀ τ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P, R τ *ᵥ v = v) → R (WeilDeligneTheory.Phi x.k x.P) *ᵥ v = (d : PadicAlgCl ℓ) • v) (s : ℂ) :
    (V.map σ.toRingHom).InverseLFactor₂ s = 1 - d * (x.q : ℂ) ^ (-s) := by
  have rank : Module.finrank ℂ (V.map σ.toRingHom).invN = 1 := finrank_invN_eq_one _
    (fun h => ne (Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun (congrFun h i) j)))
    fun τ mem => (congrArg σ.toRingHom.mapMatrix (one τ mem)).trans (map_one _)
  rw [WeilDeligneTheory.WeilDeligneRep₂.InverseLFactor₂, detOn_scalar (c := 1 - d * (x.q : ℂ) ^ (-s)), rank, pow_one]
  intro v hv
  have mem := (Factor.mem_invN_map σ V v).1 hv
  have eq : (V.map σ.toRingHom).Fr *ᵥ v = (d : ℂ) • v := by
    refine σ.symm.injective.comp_left ?_
    show σ.symm ∘ _ = σ.symm ∘ _
    rw [Factor.fr_map, Factor.symm_comp_mulVec, Factor.fr_mulVec hV (Factor.mem_invN.1 mem).2, act _ ((Factor.mem_invN_iff_inertia_fixed hV).1 mem)]
    funext i
    simp
  rw [sub_mulVec, one_mulVec, smul_mulVec, eq, sub_smul, one_smul, smul_smul, mul_comm]

end Local

theorem sign_eq_one (x : WeilDeligneTheory.Pt) {δ : CharactersWithLocalConditions.G → ℤˣ} (mul : ∀ g ∈ x.D, ∀ h ∈ x.D, δ (g * h) = δ g * δ h)
    (opn : ∃ N : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ x.D ⊓ CharactersWithLocalConditions.Gal N, δ g = 1) (unr : ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P, δ g = 1)
    (frob : δ (WeilDeligneTheory.Phi x.k x.P)⁻¹ = 1) : ∀ g ∈ x.D, δ g = 1 := by
  obtain ⟨le, le'⟩ := WeilDeligneTheory.weil.le x
  obtain ⟨mem, deg, -⟩ := WeilDeligneTheory.weil.phi x
  have weil (w) (hw : w ∈ x.W) : δ w = 1 := by
    induction hw using Subgroup.closure_induction with
    | mem φ h =>
      have mem' : φ ∈ x.W := Subgroup.subset_closure h
      have inert : WeilDeligneTheory.Phi x.k x.P * φ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P := (WeilDeligneTheory.weil.ker x _ (mul_mem mem mem')).1.1 (by
        rw [WeilDeligneTheory.weil.mul x _ mem _ mem', deg, (WeilDeligneTheory.weil.ker x _ mem').2.2 h, neg_add_cancel])
      rw [← inv_mul_cancel_left (WeilDeligneTheory.Phi x.k x.P) φ, mul _ (le' (inv_mem mem)) _ (le' (le inert)), frob, unr _ inert, one_mul]
    | one => exact unr _ (one_mem _)
    | mul a b ha hb iha ihb => rw [mul _ (le' ha) _ (le' hb), iha, ihb, one_mul]
    | inv a ha ih =>
      have := mul _ (le' ha) _ (le' (inv_mem ha))
      rw [mul_inv_cancel, unr _ (one_mem _), ih, one_mul] at this
      exact this.symm
  intro g hg
  obtain ⟨N, fd, one⟩ := opn
  obtain ⟨w, hw, h⟩ := WeilDeligneTheory.weil.dense x N fd g hg
  have hD := mul_mem (inv_mem (le' hw)) hg
  rw [← mul_inv_cancel_left w g, mul _ (le' hw) _ hD, weil w hw, one _ ⟨hD, h⟩, one_mul]

end BadReduction₂

open BadReduction₂ in
theorem st_bad : St_bad := by
  intro k _ W _ ℓ _ σ H v V ⟨e, ρ, tate, dual⟩ away bad hV
  have max := (WeilDeligneTheory.ptV k v).max
  have ov : (WeilDeligneTheory.ptV k v).P.under (𝓞 k) = v.asIdeal := (WeilDeligneTheory.ptV k v).ov
  have hl : (ℓ : CharactersWithLocalConditions.Zb) ∉ (WeilDeligneTheory.ptV k v).P := fun h => away (by
    rw [← ov]
    exact Ideal.mem_comap.2 (by rwa [map_natCast]))
  obtain ⟨ovr, -, -, good⟩ := TotallyRealModularity.ConstantTraceCosets.goodAt_compare_good EllipticTateModule.br W W.isUnit_Δ.ne_zero max v ov
  have hom := (((EllipticTateModule.L.existenceProperty k _ ovr).2.2.2.2 ℓ).2 e ρ tate).1
  let φ := algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
  have inj : Function.Injective φ := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp Subtype.val_injective
  let m : GL (Fin 2) ℤ_[ℓ] →* GL (Fin 2) (PadicAlgCl ℓ) := GeneralLinearGroup.map φ
  have ne1 {A} (h : A ≠ 1) : m A ≠ 1 := fun h' => h (Units.ext (Matrix.map_injective inj
    ((congrArg Units.val h').trans (Matrix.map_one φ (map_zero φ) (map_one φ)).symm)))
  have hR (g) (hg : g ∈ CharactersWithLocalConditions.Gal k) : matrixOf H g⁻¹ = (m (ρ g)).valᵀ := by
    obtain ⟨g', h⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := k) (inv_mem hg)
    rw [← h, ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict, dual, h, TotallyRealModularity.ConstantTraceCosets.hom_inv hom hg, inv_inv]
    rfl
  have hR1 (g) (hg : g ∈ CharactersWithLocalConditions.Gal k) : matrixOf H g⁻¹ - 1 = ((m (ρ g)).val - 1)ᵀ := by rw [hR g hg, transpose_sub, transpose_one]
  have ram {g} (hg : g ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P) (ne : ρ g ≠ 1) : ¬ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne V :=
    not_unramified (x := WeilDeligneTheory.ptV k v) hV (inv_mem hg) fun h => ne1 ne (Units.ext (by
      rw [hR g hg.2] at h
      exact transpose_eq_one.1 h))
  have add (nm : ¬(TotallyRealModularity.minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k)) {g} (hg : g ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P)
      (ne : ((m (ρ g)).val - 1).det ≠ 0) : (∀ s, (V.map σ.toRingHom).InverseLFactor₂ s = 1 - TotallyRealModularity.badReductionCoefficient W v * (TotallyRealModularity.q v : ℂ) ^ (-s)) ∧
      ((TotallyRealModularity.minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) → V.N ≠ 0 ∧ ∀ g : (WeilDeligneTheory.ptV k v).W, g.val ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P → V.ρ g = 1) ∧
      ((TotallyRealModularity.minEq W v).HasAdditiveReduction (v.adicCompletionIntegers k) → (V.map σ.toRingHom).inv = ⊥) := by
    obtain ⟨h1, h2⟩ := additive (x := WeilDeligneTheory.ptV k v) σ hV (inv_mem hg) (by rwa [hR1 g hg.2, det_transpose])
    refine ⟨fun s => ?_, fun h => (nm h).elim, fun _ => h2⟩
    rw [h1, TotallyRealModularity.badReductionCoefficient, if_neg fun h => nm h.toHasMultiplicativeReduction, if_neg nm, Int.cast_zero, zero_mul, sub_zero]
  by_cases hj : TotallyRealModularity.IsJIntegralAt₂ W v
  · have hj' := TotallyRealModularity.ConstantTraceCosets.jIntegralAtPrime_of_jIntegral W v hj ov
    have nu : ¬AutomorphyLiftingStatement.Unram k (WeilDeligneTheory.ptV k v).P ρ := fun u => (TotallyRealModularity.neronOggShafarevichPotentiallyGood_holds ℓ k _ e ρ _ ovr tate max hl hj' u).elim fun a h => bad (good a h)
    obtain ⟨g, h⟩ := not_forall.1 nu
    obtain ⟨hg, ne⟩ := Classical.not_imp.1 h
    refine ⟨ram hg ne, add (TotallyRealModularity.UnramifiedQuadraticLocalFactors.not_mult W v hj) hg fun zero => ne1 ne (Units.ext ?_)⟩
    obtain ⟨N, fd, gal, hN⟩ := TotallyRealModularity.potentiallyGoodReduction_holds k _ _ ovr max hj'
    obtain ⟨a, ha⟩ := hN N gal.1 fd inf_le_right
    have unr := (EllipticTateModule.L.tateModuleGoodReduction₂ ℓ N _ e ρ _ a ⟨fd, gal.1 ovr.a₁, gal.1 ovr.a₂, gal.1 ovr.a₃, gal.1 ovr.a₄, gal.1 ovr.a₆, ovr.ne⟩
      ⟨tate.1, fun g hg => tate.2 g (IntermediateField.fixingSubgroup_le gal.1 hg)⟩ max ha hl).1
    obtain ⟨n, pos, hn⟩ := WeilDeligneTheory.exists_pow_Gal N g
    have pow := unr _ ⟨pow_mem hg.1 n, hn⟩
    rw [TotallyRealModularity.ConstantTraceCosets.hom_pow hom hg.2] at pow
    have det : (ρ g).val.det = 1 := (EllipticTateModule.L.tateDeterminantCyclotomic_holds ℓ k _ e ρ ovr tate g hg.2).trans (congrArg Units.val (TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one max hl hg.1))
    refine eq_one_of_pow (sq_of_det ((φ.map_det (ρ g).val).symm.trans ?_) zero) pos ?_
    · rw [det, map_one]
    · rw [← Units.val_pow_eq_pow_val, ← map_pow, pow, map_one, Units.val_one]
  have pl : TotallyRealModularity.pl k (WeilDeligneTheory.ptV k v).P max = v := HeightOneSpectrum.ext ov
  have move (w : HeightOneSpectrum (𝓞 k)) (e : w = v) : ¬TotallyRealModularity.IsJIntegralAt₂ W w ∧
      ((TotallyRealModularity.minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers k) ↔ (TotallyRealModularity.minEq W w).HasSplitMultiplicativeReduction (w.adicCompletionIntegers k)) ∧
      ((TotallyRealModularity.minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k) ↔ (TotallyRealModularity.minEq W w).HasMultiplicativeReduction (w.adicCompletionIntegers k)) := by
    subst w
    exact ⟨hj, Iff.rfl, Iff.rfl⟩
  obtain ⟨δ, mul, opn, split, mult, h⟩ := TotallyRealModularity.mulZ k W _ max (move _ pl).1
  replace split := (move _ pl).2.1.trans split
  replace mult := (move _ pl).2.2.trans mult
  obtain ⟨⟨X, hX⟩, inf⟩ := h ℓ e ρ hl tate
  obtain ⟨g, hg, ne⟩ := inf k le_rfl inferInstance
  obtain ⟨le, le'⟩ := WeilDeligneTheory.weil.le (WeilDeligneTheory.ptV k v)
  have ent (A i j) : (m X * m A * (m X)⁻¹).val i j = φ ((X * A * X⁻¹).val i j) := by
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  have h10 (g) (hg : g ∈ AutomorphyLiftingStatement.loc k (WeilDeligneTheory.ptV k v).P) : (m X * m (ρ g) * (m X)⁻¹).val 1 0 = 0 := by rw [ent, (hX g hg).1, map_zero]
  have h11 (g) (hg : g ∈ AutomorphyLiftingStatement.loc k (WeilDeligneTheory.ptV k v).P) : (m X * m (ρ g) * (m X)⁻¹).val 1 1 = ((δ g : ℤ) : PadicAlgCl ℓ) := by
    rw [ent, (hX g hg).2.2, map_intCast]
  have h00 (g) (hg : g ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P) : (m X * m (ρ g) * (m X)⁻¹).val 0 0 = ((δ g : ℤ) : PadicAlgCl ℓ) := by
    rw [ent, (hX g (le' (le hg))).2.1, TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one max hl hg.1, Units.val_one, mul_one, map_intCast]
  have det (g) (hg : g ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P) := det_triangular (h10 g (le' (le hg))) (h00 g hg) (h11 g (le' (le hg)))
  refine ⟨ram hg ne, ?_⟩
  by_cases hm : (TotallyRealModularity.minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers k)
  swap
  · obtain ⟨τ, h⟩ := not_forall.1 (mult.not.1 hm)
    obtain ⟨hτ, neg⟩ := Classical.not_imp.1 h
    refine add hm hτ ?_
    rw [(det τ hτ).2, (Int.units_eq_one_or _).resolve_left neg]
    norm_num
  have unr := mult.1 hm
  have one (τ : (WeilDeligneTheory.ptV k v).W) (mem : τ.val ∈ WeilDeligneTheory.LocalInertiaGroup k (WeilDeligneTheory.ptV k v).P) : V.ρ τ = 1 := by
    refine unipotent (x := WeilDeligneTheory.ptV k v) hV τ mem ?_
    obtain ⟨d1, d2⟩ := det _ (inv_mem mem)
    rw [unr _ (inv_mem mem), Units.val_one, Int.cast_one] at d1 d2
    rw [← inv_inv τ.val, hR1 _ (inv_mem mem).2, ← transpose_mul, sq_of_det (d1.trans (one_mul 1)) (d2.trans (by rw [sub_self, mul_zero])), transpose_zero]
  have nz : V.N ≠ 0 := fun h => ram hg ne ⟨h, one⟩
  refine ⟨fun s => ?_, fun _ => ⟨nz, one⟩, fun h => (h.additiveReduction.ne hm.multiplicativeReduction).elim⟩
  obtain ⟨mem, -, -, q⟩ := WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV k v)
  have memD := le' (inv_mem mem)
  have val : TotallyRealModularity.badReductionCoefficient W v = δ (WeilDeligneTheory.Phi (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P)⁻¹ := by
    rw [TotallyRealModularity.badReductionCoefficient]
    split_ifs with hs
    · rw [split.1 hs _ memD, Units.val_one]
    · rw [(Int.units_eq_one_or _).resolve_left fun h => hs (split.2 (sign_eq_one (WeilDeligneTheory.ptV k v) mul opn unr h))]
      rfl
  rw [val, show TotallyRealModularity.q v = (WeilDeligneTheory.ptV k v).q from q.symm]
  refine multiplicative (x := WeilDeligneTheory.ptV k v) σ hV nz one (fun u hu => ?_) s
  have fix := hu _ (inv_mem hg)
  rw [hR g hg.2, mulVec_transpose] at fix
  have one' : ((δ g : ℤ) : PadicAlgCl ℓ) = 1 := by rw [unr g hg, Units.val_one, Int.cast_one]
  have := hR _ memD.2
  rw [inv_inv] at this
  rw [this, mulVec_transpose]
  exact vecMul_eq_smul (h10 g (le' (le hg))) ((h00 g hg).trans one') ((h11 g (le' (le hg))).trans one') (ne1 ne) (h10 _ memD) (h11 _ memD) fix

end MainClauses.ArithmeticGeometry.Elliptic
