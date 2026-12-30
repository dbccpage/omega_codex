import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricExtensions
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace EpsilonAgreesDeligne
variable {x : LF}

theorem exists_premodel_refl (h7 : PremodelExistence) (pt : WeilDeligneTheory.Pt) : ∃ ι, Pre (lf pt.v) pt (RingEquiv.refl _) ι :=
  h7.1 (lf pt.v) pt (RingEquiv.refl _) ⟨fun _ => rfl, rfl⟩
def mo (H : WeilGroupIso) (h7 : PremodelExistence) (pt : WeilDeligneTheory.Pt) : LocalFieldModel (lf pt.v) := (exists_premodel_refl h7 pt).choose_spec.toModel₂ H
def rt (pt : WeilDeligneTheory.Pt) (ψ : AddChar pt.K Circle) (dx : Measure pt.K) : ℝ :=
  dx.real pt.O / ((Ideal.absNorm pt.v.asIdeal : ℕ) : ℝ) ^ (-(WeilDeligneTheory.nPsi pt ψ : ℝ) / 2)
def E (H : WeilGroupIso) (h7 : PremodelExistence) (ε : EpsilonFactorFunction) : WeilDeligneTheory.EpsFun := fun pt ψ dx t =>
  ((rt pt ψ dx : ℝ) : ℂ) ^ ⌊(t 1).re⌋₊ * ε (lf pt.v) ψ (fun w => t ((mo H h7 pt).θ w))

theorem model_character_apply_weilIso (M : LocalFieldModel x) (t : x.W → ℂ) (w : x.W) : M.ch t (M.θ w) = t w := by
  simp [LocalFieldModel.ch]

theorem exists_conj_models (h2 : EmbeddingsConjugate) (M M' : LocalFieldModel x) : ∃ u : G, (∀ z, M.ι z = M'.ι (u z)) ∧
    ∀ w, (M'.θ w : G) = u * (M.θ w : G) * u⁻¹ := by
  obtain ⟨u, hu⟩ := h2 x M.ι M'.ι
  refine ⟨u, hu, fun w => ?_⟩
  ext z
  apply M'.ι.injective
  rw [M'.eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hu, M.eq, hu]
  simp

theorem galB {pt : WeilDeligneTheory.Pt} {P' hP' ho'} {ι ι' : Qb →+* (lf pt.v).Kb}
    (h : Pre (lf pt.v) pt (RingEquiv.refl _) ι)
    (h' : Pre (lf pt.v) ⟨pt.k, pt.fd, pt.v, P', hP', ho'⟩ (RingEquiv.refl _) ι') (u : G)
    (hu : ∀ z, ι z = ι' (u z)) : u ∈ Gal pt.k ∧ P' = u • pt.P := by
  refine ⟨mem_Gal.2 fun a ha => ?_, ?_⟩
  · apply ι'.injective; rw [← hu]; exact (h.alg ⟨a, ha⟩).trans (h'.alg ⟨a, ha⟩).symm
  · ext z
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, h'.ind, h.ind, hu]
    have e : u ((u⁻¹ • z : Zb) : Qb) = z := by
      show u (u⁻¹ (z : Qb)) = z; simp
    rw [e]

theorem chB (h2 : EmbeddingsConjugate) (H : WeilGroupIso) {pt : WeilDeligneTheory.Pt} {P' hP' ho'} {ι ι' : Qb →+* (lf pt.v).Kb}
    (h : Pre (lf pt.v) pt (RingEquiv.refl _) ι)
    (h' : Pre (lf pt.v) ⟨pt.k, pt.fd, pt.v, P', hP', ho'⟩ (RingEquiv.refl _) ι') {s : G} (hs : s ∈ Gal pt.k)
    (hP : P' = s • pt.P) {n : ℕ} {θ : G → ℂ} (hθ : WeilDeligneTheory.IsCh pt.k pt.P n θ) (w : (lf pt.v).W) :
    WeilDeligneTheory.restrictConjCharacter (WeilDeligneTheory.WW pt.k P') s θ ((h'.toModel₂ H).θ w) = θ ((h.toModel₂ H).θ w) := by
  obtain ⟨u, hu, hc⟩ := exists_conj_models h2 (h.toModel₂ H) (h'.toModel₂ H)
  obtain ⟨hg, hu'⟩ := galB h h' u hu
  rw [WeilDeligneTheory.restrictConjCharacter_of_mem (H := WeilDeligneTheory.WW pt.k P') ((h'.toModel₂ H).θ w).2, hc]
  have hd : s⁻¹ * u ∈ pt.D := by
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (inv_mem hs) hg⟩
    rw [CharactersWithLocalConditions.mem_Dec, mul_smul, ← hu', hP, inv_smul_smul]
  have := WeilDeligneTheory.character_decomposition.cls pt n θ hθ _ hd ((h.toModel₂ H).θ w)
  rw [← this, _root_.mul_inv_rev, inv_inv]
  simp only [mul_assoc]

theorem character_eq_of_premodels (h2 : EmbeddingsConjugate) (H : WeilGroupIso) {pt : WeilDeligneTheory.Pt} {ι ι' : Qb →+* (lf pt.v).Kb}
    (h : Pre (lf pt.v) pt (RingEquiv.refl _) ι) (h' : Pre (lf pt.v) pt (RingEquiv.refl _) ι')
    {n : ℕ} {θ : G → ℂ} (hθ : WeilDeligneTheory.IsCh pt.k pt.P n θ) (w : (lf pt.v).W) :
    θ ((h'.toModel₂ H).θ w) = θ ((h.toModel₂ H).θ w) := by
  have := chB (P' := pt.P) (hP' := pt.max) (ho' := pt.ov) h2 H h h' (one_mem _) (one_smul _ _).symm hθ w
  rw [WeilDeligneTheory.restrictConjCharacter_of_mem (H := WeilDeligneTheory.WW pt.k pt.P) ((h'.toModel₂ H).θ w).2] at this
  simpa using this

def cO (pt : WeilDeligneTheory.Pt) : TopologicalSpace.PositiveCompacts pt.K :=
  ⟨⟨pt.O, WeilDeligneTheory.F.compact_O pt.v⟩, ⟨0, mem_interior_iff_mem_nhds.2 ((WeilDeligneTheory.F.open_le pt.v 0).mem_nhds (by simp))⟩⟩

theorem O_ne (pt : WeilDeligneTheory.Pt) (dx : Measure pt.K) [dx.IsAddHaarMeasure] : dx pt.O ≠ 0 :=
  (Measure.measure_pos_of_nonempty_interior _ (cO pt).interior_nonempty).ne'

theorem O_top (pt : WeilDeligneTheory.Pt) (dx : Measure pt.K) [dx.IsAddHaarMeasure] : dx pt.O ≠ ⊤ :=
  (cO pt).isCompact.measure_lt_top.ne

theorem O_pos (pt : WeilDeligneTheory.Pt) (dx : Measure pt.K) [dx.IsAddHaarMeasure] : 0 < dx.real pt.O :=
  ENNReal.toReal_pos (O_ne pt dx) (O_top pt dx)

theorem q_pos (pt : WeilDeligneTheory.Pt) (ψ : AddChar pt.K Circle) :
    0 < ((Ideal.absNorm pt.v.asIdeal : ℕ) : ℝ) ^ (-(WeilDeligneTheory.nPsi pt ψ : ℝ) / 2) := by
  have := (WeilDeligneTheory.weil.phi pt).2.2
  apply Real.rpow_pos_of_pos
  rw [← this.2]
  exact_mod_cast zero_lt_one.trans this.1

theorem measureRatio_pos (pt : WeilDeligneTheory.Pt) (ψ : AddChar pt.K Circle) (dx : Measure pt.K) [dx.IsAddHaarMeasure] :
    0 < rt pt ψ dx := div_pos (O_pos pt dx) (q_pos pt ψ)

theorem rt_sd_eq_one (pt : WeilDeligneTheory.Pt) (ψ : AddChar pt.K Circle) (g : WeilDeligneTheory.GoodPsi pt ψ) : rt pt ψ (WeilDeligneTheory.sd pt ψ) = 1 := by
  rw [rt, (WeilDeligneTheory.psi'.sd pt ψ g).2, ← (WeilDeligneTheory.weil.phi pt).2.2.2]
  exact div_self (by rw [(WeilDeligneTheory.weil.phi pt).2.2.2]; exact (q_pos pt ψ).ne')

theorem measureRatio_smul (pt : WeilDeligneTheory.Pt) (ψ : AddChar pt.K Circle) (dx : Measure pt.K) (a : NNReal) :
    rt pt ψ (a • dx) = a * rt pt ψ dx := by
  rw [rt, rt, mul_div_assoc']
  congr 1
  simp [measureReal_def]

theorem haar_eq (pt : WeilDeligneTheory.Pt) (dx dy : Measure pt.K) [dx.IsAddHaarMeasure] [dy.IsAddHaarMeasure] :
    dx = (dx.real pt.O / dy.real pt.O).toNNReal • dy := by
  have e1 := Measure.addHaarMeasure_unique dx (cO pt)
  have e2 := Measure.addHaarMeasure_unique dy (cO pt)
  calc dx = dx (cO pt) • Measure.addHaarMeasure (cO pt) := e1
    _ = (dx.real pt.O / dy.real pt.O).toNNReal •
        (dy (cO pt) • Measure.addHaarMeasure (cO pt)) := by
      rw [← smul_assoc]
      congr 1
      show dx pt.O = (dx.real pt.O / dy.real pt.O).toNNReal • dy pt.O
      rw [ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _
        (div_nonneg measureReal_nonneg measureReal_nonneg), measureReal_def, measureReal_def,
        ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos (O_ne pt dy) (O_top pt dy)),
        ENNReal.ofReal_toReal (O_top pt dx), ENNReal.ofReal_toReal (O_top pt dy),
        ENNReal.div_mul_cancel (O_ne pt dy) (O_top pt dy)]
    _ = _ := by rw [← e2]

theorem fl {pt : WeilDeligneTheory.Pt} {n : ℕ} {θ : G → ℂ} (hθ : WeilDeligneTheory.IsCh pt.k pt.P n θ) : ⌊(θ 1).re⌋₊ = n := by
  rw [(WeilDeligneTheory.isWeilCharacter_iff.1 hθ).one]; simp

theorem e_ne (K : EpsilonFactorProperties) (h6 : MsE) (h7 : PremodelExistence) {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hε : IsEps a ε) (H : WeilGroupIso) (pt : WeilDeligneTheory.Pt)
    (ψ : AddChar pt.K Circle) (dx : Measure pt.K) (n : ℕ) (θ : G → ℂ) (g : WeilDeligneTheory.GoodPsi pt ψ)
    (hd : dx.IsAddHaarMeasure) (hθ : WeilDeligneTheory.IsCh pt.k pt.P n θ) : E H h7 ε pt ψ dx θ ≠ 0 := by
  obtain ⟨V, -, hV⟩ := K.existsRepOfCharacter (lf pt.v) (mo H h7 pt) n θ hθ
  obtain ⟨D, hD⟩ := (h6 (lf pt.v)).2 ψ g.1 g.2
  have := hε.ne (lf pt.v) D n V
  rw [hD, hV] at this
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (measureRatio_pos pt ψ dx).ne')) this

theorem e_iso (h2 : EmbeddingsConjugate) (h7 : PremodelExistence) (ε : EpsilonFactorFunction) (H : WeilGroupIso) (x : WeilDeligneTheory.Pt) (P' : Ideal Zb) (hP' : P'.IsMaximal)
    (ho' : P'.under (𝓞 x.k) = x.v.asIdeal) (ψ : AddChar x.K Circle) (dx : Measure x.K) (n : ℕ) (θ : G → ℂ)
    (s : G) (hs : s ∈ Gal x.k) (hP : P' = s • x.P) (hθ : WeilDeligneTheory.IsCh x.k x.P n θ) :
    E H h7 ε ⟨x.k, x.fd, x.v, P', hP', ho'⟩ ψ dx (WeilDeligneTheory.restrictConjCharacter (WeilDeligneTheory.WW x.k P') s θ) = E H h7 ε x ψ dx θ := by
  have e1 : WeilDeligneTheory.restrictConjCharacter (WeilDeligneTheory.WW x.k P') s θ 1 = θ 1 := by
    rw [WeilDeligneTheory.restrictConjCharacter_of_mem (H := WeilDeligneTheory.WW x.k P') (one_mem _)]; simp
  have e2 : (fun w => WeilDeligneTheory.restrictConjCharacter (WeilDeligneTheory.WW x.k P') s θ ((mo H h7 ⟨x.k, x.fd, x.v, P', hP', ho'⟩).θ w)) =
      fun w => θ ((mo H h7 x).θ w) :=
    funext fun w => chB (P' := P') (hP' := hP') (ho' := ho') h2 H (exists_premodel_refl h7 x).choose_spec
      (exists_premodel_refl h7 ⟨x.k, x.fd, x.v, P', hP', ho'⟩).choose_spec hs hP hθ w
  simp only [E]
  rw [e1, e2]
  rfl

theorem e_add (K : EpsilonFactorProperties) (h6 : MsE) (h7 : PremodelExistence) {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hε : IsEps a ε) (H : WeilGroupIso) (x : WeilDeligneTheory.Pt)
    (ψ : AddChar x.K Circle) (dx : Measure x.K) (n n' : ℕ) (θ θ' : G → ℂ) (g : WeilDeligneTheory.GoodPsi x ψ)
    (hθ : WeilDeligneTheory.IsCh x.k x.P n θ) (hθ' : WeilDeligneTheory.IsCh x.k x.P n' θ') :
    E H h7 ε x ψ dx (θ + θ') = E H h7 ε x ψ dx θ * E H h7 ε x ψ dx θ' := by
  have h3 := ((WeilDeligneTheory.isWeilCharacter_iff.1 hθ).add (WeilDeligneTheory.isWeilCharacter_iff.1 hθ')).isWeilCharacter₂
  obtain ⟨V, -, hV⟩ := K.existsRepOfCharacter _ (mo H h7 x) n θ hθ
  obtain ⟨V', -, hV'⟩ := K.existsRepOfCharacter _ (mo H h7 x) n' θ' hθ'
  obtain ⟨U, -, hU⟩ := K.existsRepOfCharacter _ (mo H h7 x) _ _ h3
  obtain ⟨D, hD⟩ := (h6 (lf x.v)).2 ψ g.1 g.2
  have e := hε.add (lf x.v) D n n' _ V V' U (by rw [hU, hV, hV']; rfl)
  rw [hD, hU, hV, hV'] at e
  simp only [E]
  rw [fl hθ, fl hθ', fl h3, e, pow_add]
  ring

theorem e_meas (h7 : PremodelExistence) (ε : EpsilonFactorFunction) (H : WeilGroupIso) (x : WeilDeligneTheory.Pt) (ψ : AddChar x.K Circle) (dx : Measure x.K) (n : ℕ)
    (θ : G → ℂ) (c : NNReal) (hθ : WeilDeligneTheory.IsCh x.k x.P n θ) :
    E H h7 ε x ψ (c • dx) θ = (c : ℝ) ^ n * E H h7 ε x ψ dx θ := by
  simp only [E]
  rw [fl hθ, measureRatio_smul]
  push_cast
  ring

theorem pψ_refl {pt : WeilDeligneTheory.Pt} (ψ : AddChar pt.K Circle) : AutomorphicRepresentationsGL.Ld.pψ (RingEquiv.refl pt.K) ψ = ψ :=
  AddChar.ext _ _ fun _ => rfl

theorem measureRatio_eq_div (pt : WeilDeligneTheory.Pt) (ψ : AddChar pt.K Circle) (g : WeilDeligneTheory.GoodPsi pt ψ) (dx : Measure pt.K) :
    rt pt ψ dx = dx.real pt.O / (WeilDeligneTheory.sd pt ψ).real pt.O := by
  rw [rt, (WeilDeligneTheory.psi'.sd pt ψ g).2, ← (WeilDeligneTheory.weil.phi pt).2.2.2]

theorem e_ind (K : EpsilonFactorProperties) (h2 : EmbeddingsConjugate) (h3 : PointAboveIsExtension) (h4 : EXc) (h5 : CHi) (h6 : MsE) (h7 : PremodelExistence) {a : ArtinMapFamily} {ε : EpsilonFactorFunction}
    (hε : IsEps a ε) (H : WeilGroupIso) (x y : WeilDeligneTheory.Pt) (ψ : AddChar x.K Circle) (ψ' : AddChar y.K Circle)
    (dx : Measure x.K) (dy : Measure y.K) (n : ℕ) (θ θ' : G → ℂ) (hxy : x.IsLocalExtension y) (g : WeilDeligneTheory.GoodPsi x ψ)
    (htr : ∀ b, ψ' b = ψ (x.tr y b)) (hθ : WeilDeligneTheory.IsCh y.k y.P n θ) (hθ' : WeilDeligneTheory.IsCh y.k y.P n θ') :
    E H h7 ε x ψ dx (WeilDeligneTheory.induceCharacter x.W y.W θ) * E H h7 ε y ψ' dy θ' =
      E H h7 ε x ψ dx (WeilDeligneTheory.induceCharacter x.W y.W θ') * E H h7 ε y ψ' dy θ := by
  have hx := (exists_premodel_refl h7 x).choose_spec
  obtain ⟨e, he⟩ := h3 (lf x.v) x (RingEquiv.refl _) _ y hx hxy
  obtain ⟨-, -, htr', -⟩ := h4 (lf x.v) (lf y.v) e (mo H h7 x) (he.toModel₂ H) hxy (fun z => rfl)
  obtain ⟨V, hV1, hV⟩ := K.existsRepOfCharacter _ (he.toModel₂ H) n θ hθ
  obtain ⟨V', hV1', hV'⟩ := K.existsRepOfCharacter _ (he.toModel₂ H) n θ' hθ'
  obtain ⟨⟨U, hU⟩, hc⟩ := h5 (lf x.v) (lf y.v) e (mo H h7 x) (he.toModel₂ H) hxy (fun z => rfl) n V
  obtain ⟨⟨U', hU'⟩, hc'⟩ := h5 (lf x.v) (lf y.v) e (mo H h7 x) (he.toModel₂ H) hxy (fun z => rfl) n V'
  have c1 : (mo H h7 x).ch U.tr = WeilDeligneTheory.induceCharacter x.W y.W θ := by rw [hc _ U hU, hV1]; rfl
  have c2 : (mo H h7 x).ch U'.tr = WeilDeligneTheory.induceCharacter x.W y.W θ' := by rw [hc' _ U' hU', hV1']; rfl
  obtain ⟨D, hD⟩ := (h6 (lf x.v)).2 ψ g.1 g.2
  have g' := ClassFieldsTheory.X.good_tr hxy g htr
  obtain ⟨D', hD'⟩ := (h6 (lf y.v)).2 ψ' g'.1 g'.2
  have key := hε.ind (lf x.v) (lf y.v) e D D' n _ V V' U U' (fun b => by
    rw [hD', hD, htr]; exact congrArg ψ (htr' b).symm) hU hU'
  rw [hD, hD'] at key
  have t3 : (fun w => θ ((mo H h7 y).θ w)) = V.tr := by
    rw [hV]; funext w; exact character_eq_of_premodels h2 H he (exists_premodel_refl h7 y).choose_spec hθ w
  have t3' : (fun w => θ' ((mo H h7 y).θ w)) = V'.tr := by
    rw [hV']; funext w; exact character_eq_of_premodels h2 H he (exists_premodel_refl h7 y).choose_spec hθ' w
  simp only [E]
  rw [← c1, ← c2, fl (K.isCh _ (mo H h7 x) _ U), fl (K.isCh _ (mo H h7 x) _ U'), fl hθ, fl hθ', t3, t3']
  simp only [model_character_apply_weilIso]
  linear_combination (((rt x ψ dx : ℝ) : ℂ) ^ (e.deg * n) * ((rt y ψ' dy : ℝ) : ℂ) ^ n) * key

theorem e_one (K : EpsilonFactorProperties) (h1 : EpsilonRankOneCompat) (h6 : MsE) (h7 : PremodelExistence) (RR' : RR) {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hε : IsEps a ε)
    (hA : ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M) (H : WeilGroupIso) (x : WeilDeligneTheory.Pt) (ψ : AddChar x.K Circle) (dx : Measure x.K)
    (χ : x.Kˣ →* ℂˣ) (g : WeilDeligneTheory.GoodPsi x ψ) (hd : dx.IsAddHaarMeasure) (hχ : Continuous χ) :
    E H h7 ε x ψ dx (WeilDeligneTheory.chQ x χ) = WeilDeligneTheory.tate x χ ψ dx := by
  have hc : WeilDeligneTheory.IsCh x.k x.P 1 (WeilDeligneTheory.chQ x χ) := ((WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).ch1 x _).2 ⟨χ, hχ, rfl⟩
  obtain ⟨V, hV1, hV⟩ := K.existsRepOfCharacter _ (mo H h7 x) 1 _ hc
  obtain ⟨D, hD⟩ := (h6 (lf x.v)).2 ψ g.1 g.2
  have e : ε (lf x.v) ψ (fun w => WeilDeligneTheory.chQ x χ ((mo H h7 x).θ w)) = WeilDeligneTheory.deligneEpsilon x ψ (WeilDeligneTheory.sd x ψ) (WeilDeligneTheory.chQ x χ) := by
    rw [← hV, ← hD, h1 RR' a ε hε (lf x.v) (mo H h7 x) (hA _ _) D V]
    show WeilDeligneTheory.deligneEpsilon x (AutomorphicRepresentationsGL.Ld.pψ (RingEquiv.refl _) D.ψ) (WeilDeligneTheory.sd x (AutomorphicRepresentationsGL.Ld.pψ (RingEquiv.refl _) D.ψ))
      ((mo H h7 x).ch V.tr) = _
    rw [pψ_refl, hV1, hD]
  have hE0 : WeilDeligneTheory.IsEps WeilDeligneTheory.deligneEpsilon := Classical.epsilon_spec ClassFieldsTheory.deligne41.1
  have sdH := (WeilDeligneTheory.psi'.sd x ψ g).1
  have hc0 : (dx.real x.O / (WeilDeligneTheory.sd x ψ).real x.O).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (by rw [← measureRatio_eq_div x ψ g]; exact measureRatio_pos x ψ dx)).ne'
  simp only [E]
  rw [fl hc, e, pow_one, ← hE0.one x ψ dx χ g hd hχ]
  conv_rhs => rw [haar_eq x dx (WeilDeligneTheory.sd x ψ)]
  rw [hE0.meas x ψ (WeilDeligneTheory.sd x ψ) 1 (WeilDeligneTheory.chQ x χ) _ g sdH hc hc0, Real.coe_toNNReal _
    (div_nonneg measureReal_nonneg measureReal_nonneg), measureRatio_eq_div x ψ g]
  push_cast
  ring

theorem isEpsE (K : EpsilonFactorProperties) (h1 : EpsilonRankOneCompat) (h2 : EmbeddingsConjugate) (h3 : PointAboveIsExtension) (h4 : EXc) (h5 : CHi) (h6 : MsE) (h7 : PremodelExistence)
    (RR' : RR) {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hε : IsEps a ε) (hA : ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M) (H : WeilGroupIso) :
    WeilDeligneTheory.IsEps (E H h7 ε) where
  ne x ψ dx n θ g hd hθ := e_ne K h6 h7 hε H x ψ dx n θ g hd hθ
  iso x P' hP' ho' ψ dx n θ s hs hP _ _ hθ := e_iso h2 h7 ε H x P' hP' ho' ψ dx n θ s hs hP hθ
  add x ψ dx n n' θ θ' g _ hθ hθ' := e_add K h6 h7 hε H x ψ dx n n' θ θ' g hθ hθ'
  meas x ψ dx n θ c _ _ hθ _ := e_meas h7 ε H x ψ dx n θ c hθ
  ind x y ψ ψ' dx dy n θ θ' hxy g htr _ _ hθ hθ' :=
    e_ind K h2 h3 h4 h5 h6 h7 hε H x y ψ ψ' dx dy n θ θ' hxy g htr hθ hθ'
  one x ψ dx χ g hd hχ := e_one K h1 h6 h7 RR' hε hA H x ψ dx χ g hd hχ

end EpsilonAgreesDeligne

theorem epsilonAgreementAtRefl_of_inputs (K : EpsilonFactorProperties) (h1 : EpsilonRankOneCompat) (h2 : EmbeddingsConjugate) (h3 : PointAboveIsExtension) (h4 : EXc) (h5 : CHi) (h6 : MsE) (h7 : PremodelExistence) : EpsilonAgreementAtRefl := by
  intro RR' a ε hε hA H pt ι h D n V
  have hE := EpsilonAgreesDeligne.isEpsE K h1 h2 h3 h4 h5 h6 h7 RR' hε hA H
  have hE0 : WeilDeligneTheory.IsEps WeilDeligneTheory.deligneEpsilon := Classical.epsilon_spec ClassFieldsTheory.deligne41.1
  have g : WeilDeligneTheory.GoodPsi pt D.ψ := ⟨D.cont, D.ne⟩
  have hc := K.isCh _ (h.toModel₂ H) n V
  have key := ClassFieldsTheory.deligne41.2 _ _ hE hE0 pt D.ψ (WeilDeligneTheory.sd pt D.ψ) n _ g (WeilDeligneTheory.psi'.sd pt D.ψ g).1 hc
  show ε (lf pt.v) D.ψ V.tr = WeilDeligneTheory.deligneEpsilon pt (AutomorphicRepresentationsGL.Ld.pψ (RingEquiv.refl _) D.ψ)
    (WeilDeligneTheory.sd pt (AutomorphicRepresentationsGL.Ld.pψ (RingEquiv.refl _) D.ψ)) ((h.toModel₂ H).ch V.tr)
  rw [EpsilonAgreesDeligne.pψ_refl, ← key]
  simp only [EpsilonAgreesDeligne.E]
  rw [EpsilonAgreesDeligne.rt_sd_eq_one pt _ g, Complex.ofReal_one, one_pow, one_mul]
  congr 1
  funext w
  exact ((EpsilonAgreesDeligne.character_eq_of_premodels h2 H h (EpsilonAgreesDeligne.exists_premodel_refl h7 pt).choose_spec hc w).trans (EpsilonAgreesDeligne.model_character_apply_weilIso _ _ _)).symm

end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace SupercuspidalReciprocityUniqueness
open AutomorphicRepresentationsGL AutomorphicComparison WeilDeligneTheory AutomorphicRepresentationsGL.Ld AutomorphicRepresentationsGL.Lc
variable {x : Pt} {n m : ℕ}
section one
variable {r : ∀ n, Rp (GLv (Fin n) x.v) → Par x} (R : IsWeakReciprocity x r)
include R
theorem sc_rec {σ : Rp (GLv (Fin m) x.v)} (h : SC σ) : ∃ a t, r _ σ = {((a, 0), t)} :=
  (R.sc _ σ h.1 h.2.1).1 h.2.2
variable (H : (locOf x).Laws)
include H
theorem sc_of {σ : Rp (GLv (Fin m) x.v)} (g : σ.Good) {a t} (e : r _ σ = {((a, 0), t)}) : SC σ := by
  have : 0 < m := by simpa [← R.dim _ σ g, e, parameterDim] using H.dim_pos _
  exact ⟨this, g, (R.sc _ σ this g).2 ⟨a, t, e⟩⟩
theorem seg_ex {Δ : Rp (GLv (Fin n) x.v)} (g : Δ.Good) {a k t} (e : r _ Δ = {((a, k), t)}) :
    ∃ (m : ℕ) (σ : Rp (GLv (Fin m) x.v)), IsSeg σ k Δ ∧ r _ σ = {((a, 0), t)} := by
  obtain ⟨β, u, e1, c, -⟩ := AutomorphicComparison.exists_blocks (n := n) (Multiset.replicate (k + 1) ()) (fun _ => (locOf x).dim (a, 0))
    (fun _ => 0) (fun _ _ => H.dim_pos _) (by
      rw [← R.dim _ Δ g, e]; simp [parameterDim, locOf]; ring)
  have hr : β.r = k + 1 := by simpa using (congrArg Multiset.card e1).symm
  obtain ⟨σ, gσ, hσ⟩ := R.surj ((locOf x).dim (a, 0)) {((a, 0), t)} (by simp [parameterDim])
  let f := fun i => Fintype.equivFinOfCardEq (c i)
  obtain ⟨ρ, gρ, q⟩ := ex_quo (π := fun i => reidx (f i) σ) (z := fun i => -rhoB β.r i) fun i => good_reidx _ gσ
  have k1 : ∀ ρ, Rp.Good ρ → AutomorphicComparison.Quo _ ρ → IsSeg σ k ρ := fun ρ g q => ⟨sc_of R H gσ hσ, g, β, _, hr, fun i => ⟨f i, rfl⟩, q⟩
  exact ⟨_, σ, k1 _ g (quo_iso q (R.inj _ _ _ gρ g ((R.seg _ _ _ _ _ _ _ (k1 _ gρ q) hσ).trans e.symm))), hσ⟩
theorem std {ρ : Rp (GLv (Fin n) x.v)} (h : ρ.Good) : ∃ (β : SymplecticTransfer.Blocks n) (d : Fin β.r → ℕ)
    (π : ∀ i, Rp (GLv (Fin (d i)) x.v)) (f : ∀ i, β.B i ≃ Fin (d i)) (a : Fin β.r → IrrF x × ℝ),
      r _ ρ = ∑ i, {a i} ∧ (∀ i, (π i).Good ∧ r _ (π i) = {a i}) ∧
      (Antitone fun i => (a i).2) ∧ AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β (fun i => reidx (f i) (π i)) 0) ρ := by
  obtain ⟨β, a, e, c, m⟩ := AutomorphicComparison.exists_blocks (r _ ρ) (fun a => (locOf x).dim a.1) Prod.snd (fun _ _ => H.dim_pos _)
    (R.dim _ ρ h)
  choose π g using fun i => R.surj ((locOf x).dim (a i).1) {a i} (by simp [parameterDim])
  let f := fun i => Fintype.equivFinOfCardEq (c i)
  obtain ⟨ρ', g', q⟩ := ex_quo (π := fun i => reidx (f i) (π i)) (z := 0) fun i => good_reidx _ (g i).1
  exact ⟨β, _, π, f, a, e, g, m, quo_iso q (R.inj _ _ _ g' h (by rw [R.lang _ β _ π f a ρ' g m g' q, e]))⟩
end one
section two
variable {r r' : ∀ n, Rp (GLv (Fin n) x.v) → Par x} (R : IsWeakReciprocity x r) (R' : IsWeakReciprocity x r') (He : HenniartLocalConverseTheorem) (H : (locOf x).Laws)
include R R' He H
theorem tr_sc (n : ℕ) : ∀ ρ : Rp (GLv (Fin n) x.v), SC ρ → r _ ρ = r' _ ρ := by
  induction n using Nat.strong_induction_on with | h n ih =>
  intro ρ h
  rcases (Nat.succ_le_of_lt h.1).eq_or_lt with rfl | hn
  · obtain ⟨χ, a, e⟩ := exists_iso_character_twist_of_gl_one h.2.1
    rw [R.iso _ _ _ h.2.1 (RIso.symm e), R'.iso _ _ _ h.2.1 (RIso.symm e), R.gl1 χ a, R'.gl1 χ a]
  obtain ⟨a, u, e⟩ := sc_rec R h
  obtain ⟨ρ', g', e'⟩ := R'.surj n (r _ ρ) (R.dim _ ρ h.2.1)
  have s' : SC ρ' := sc_of R' H g' (e'.trans e)
  have gp := (psi'.std x).2
  rw [← e']
  refine (R'.iso _ _ _ h.2.1 (He x n ρ ρ' _ hn h s' gp fun m τ l k P Pd ε P' Pd' ε' a b => funext fun z => ?_)).symm
  rw [R'.pairE _ _ _ _ _ _ _ _ l s' k gp b, e', ← ih m l τ k]
  exact R.pairE _ _ _ _ _ _ _ _ l h k gp a z
theorem tr_seg (ρ : Rp (GLv (Fin n) x.v)) (g : ρ.Good) {a} (e : r' _ ρ = {a}) : r _ ρ = {a} := by
  obtain ⟨⟨a, k⟩, u⟩ := a
  obtain ⟨m, τ, h, e1⟩ := seg_ex R' H g e
  exact R.seg _ _ _ _ _ _ _ h ((tr_sc R R' He H _ τ h.1).trans e1)
theorem tr_all (ρ : Rp (GLv (Fin n) x.v)) (g : ρ.Good) : r _ ρ = r' _ ρ := by
  obtain ⟨β, d, π, f, a, e, h, m, q⟩ := std R' H g
  rw [e]
  exact R.lang _ β d π f a ρ (fun i => ⟨(h i).1, tr_seg R R' He H _ (h i).1 (h i).2⟩) m g q
end two
section three
variable {R : RecFun x} (I : IsRec x R)
include I
theorem reciprocity_reindex {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    {ρ : Rp (GLv ι x.v)} (h : ρ.Good) : R ι' (reidx e ρ) = R ι ρ :=
  (I.iso ι ι' e ρ _ h RIso.refl).symm
theorem weak : IsWeakReciprocity x fun n => R (Fin n) where
  iso _ ρ ρ' h e := I.iso _ _ (.refl _) ρ ρ' h (let ⟨e, he⟩ := e; ⟨e, fun g y => by
    have : rx (.refl _) g = g := Units.ext rfl
    rw [reidx_pi, this]; exact he g y⟩)
  inj n ρ ρ' g g' e := I.inj _ ρ ρ' g g' e
  dim n ρ g := by simpa using I.dim (Fin n) ρ g
  surj n φ h := I.surj (Fin n) φ (by simpa using h)
  gl1 := I.gl1
  sc n ρ h g := I.sc (Fin n) ρ ⟨⟨0, h⟩⟩ g
  pairE n m ρ ρ' ψ P Pd ε _ s s' gp L z := (I.pair n m ρ ρ' ψ P Pd ε s.1 s'.1 s.2.1 s'.2.1 gp
    (LocalHarmonicAnalysis.Ja.sc_gen gp.1 gp.2 s) (LocalHarmonicAnalysis.Ja.sc_gen gp.1 gp.2 s') L z).2.2
  seg m n σ k Δ a t h e := by
    obtain ⟨s, g, β, π, d, f, q⟩ := h
    obtain ⟨b, -⟩ := β.surj ⟨0, by omega⟩
    rw [I.seg n β π a t Δ b.pos (fun i => by
      obtain ⟨f, hf⟩ := f i; rw [hf]; exact ⟨good_reidx _ s.2.1, (reciprocity_reindex I _ s.2.1).trans e⟩) g q, d]; rfl
  lang n β d π f a ρ h m g q := I.lang n β (fun i => reidx (f i) (π i)) a ρ
    (fun i => ⟨good_reidx _ (h i).1, (reciprocity_reindex I _ (h i).1).trans (h i).2⟩) (noPrec m) g q
end three
end SupercuspidalReciprocityUniqueness
theorem henniart_first_aux_statement : UNa := fun pt =>
  ⟨fun _ _ R R' _ ρ g => SupercuspidalReciprocityUniqueness.tr_all R R' (LocalHarmonicAnalysis.henniartLocalConverseTheorem_of_gamma_multiplicativity LocalHarmonicAnalysis.j31)
    (WeilDeligneTheory.laws_fin WeilDeligneTheory.weil pt (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1) ρ g, fun _ I => SupercuspidalReciprocityUniqueness.weak I⟩
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
theorem llcParameterUniqueness_of_inputs (I : GenericInducedData) (h1 : WeilDeligneParameterBijection) : LLCParameterWellDefined := fun a ε r L x M n σ ρ e => by
  have h : ∃ σ : Irr x n, AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ρ := ⟨σ, e⟩
  rw [LocalFieldModel.rb, dif_pos h]
  obtain ⟨f, hf⟩ := h.choose_spec
  obtain ⟨g, hg⟩ := e
  exact ((h1 x M n).1 _ _).1 ((L.inj x n _ _).1 ((I.isoM x M n _ _).2
    ⟨f.trans g.symm, fun u y => g.injective (by
      have e2 := hg u (g.symm (f y))
      rw [LinearEquiv.apply_symm_apply] at e2
      exact (g.apply_symm_apply _).trans ((hf u y).trans e2.symm))⟩))
namespace LanglandsQuotientUniqueness
variable {x : LF} {n m : ℕ}
theorem pull_pull {ι : Type} [Fintype ι] [DecidableEq ι] (M : LocalFieldModel x) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι x.v)) :
    AutomorphicRepresentationsGL.Ld.pull M.c.symm (AutomorphicRepresentationsGL.Ld.pull M.c ρ) = ρ := by
  obtain ⟨Y, π⟩ := ρ
  have : (π.comp (AutomorphicRepresentationsGL.Ld.gm M.c)).comp (AutomorphicRepresentationsGL.Ld.gm M.c.symm) = π := MonoidHom.ext fun g => congrArg π (AutomorphicRepresentationsGL.Ld.gm_gm g)
  exact congrArg (fun p => (⟨Y, p⟩ : AutomorphicComparison.Rp _)) this
theorem pull_symm_reindex_pull {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (M : LocalFieldModel x) (e : ι' ≃ ι)
    (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι x.v)) :
    AutomorphicRepresentationsGL.Ld.pull M.c.symm (AutomorphicRepresentationsGL.reidx e (AutomorphicRepresentationsGL.Ld.pull M.c ρ)) = AutomorphicRepresentationsGL.reidx e ρ := by
  obtain ⟨Y, π⟩ := ρ
  refine congrArg (fun p => (⟨Y, p⟩ : AutomorphicComparison.Rp _)) (MonoidHom.ext fun g => congrArg π (Units.ext (Matrix.ext fun a b => ?_)))
  simp
theorem pullAddChar_symm_pullAddChar (M : LocalFieldModel x) (ψ : AddChar x.K Circle) : AutomorphicRepresentationsGL.Ld.pψ M.c.symm (AutomorphicRepresentationsGL.Ld.pψ M.c ψ) = ψ := by
  ext b
  simp [AutomorphicRepresentationsGL.Ld.pψ]
theorem quo_congr {β : SymplecticTransfer.Blocks n} {π π' : ∀ i, AutomorphicComparison.Rp (AutomorphicComparison.GLv (β.B i) x.v)} {z ρ} (h : π = π') :
    AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π z) ρ → AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π' z) ρ := by
  subst h; exact id
variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}
theorem model_reciprocity_gl_one_eq_character_param (I : GenericInducedData) (h0 : LLCParameterWellDefined) (L : IsLocalLanglandsCorrespondence a ε r) (M : LocalFieldModel x) (hA : ArtinMapAgrees a M) (χ : M.pt.Kˣ →* ℂˣ)
    (hχ : Continuous χ) :
    M.rb r 1 (AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.triv _) (χ.comp GeneralLinearGroup.det)) = WeilDeligneTheory.parameterOfQuasicharacter M.pt χ := by
  let u : x.Kˣ →* M.pt.Kˣ := Units.map M.c.symm.toRingHom.toMonoidHom
  have hc : Continuous (χ.comp u) := hχ.comp (Continuous.units_map _ M.tp.symm.cont)
  obtain ⟨σ, hσ⟩ := I.one x _ hc
  have hcc := (I.cc x 1 σ _).1 hσ
  obtain ⟨_, _, ee, -⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one (M.tp.good (I.good x 1 σ))
  have hg : ∀ g : AutomorphicComparison.GLv (Fin 1) M.pt.v, σ.π (AutomorphicRepresentationsGL.Ld.gm M.c g) = (χ (GeneralLinearGroup.det g) : ℂ) • 1 := fun g => by
    have e1 : AutomorphicRepresentationsGL.Ld.gm M.c g = GeneralLinearGroup.scalar (Fin 1) (Units.map M.c.toRingHom.toMonoidHom (GeneralLinearGroup.det g)) :=
      Units.ext (Matrix.ext fun i j => by
        simp [GeneralLinearGroup.scalar, Subsingleton.elim i 0, Subsingleton.elim j 0])
    have e2 : u (Units.map M.c.toRingHom.toMonoidHom (GeneralLinearGroup.det g)) = GeneralLinearGroup.det g :=
      Units.ext (by simp [u])
    rw [e1]
    have := hcc (Units.map M.c.toRingHom.toMonoidHom (GeneralLinearGroup.det g))
    rw [MonoidHom.comp_apply, e2] at this
    exact this
  have iso : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) (AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.triv _) (χ.comp GeneralLinearGroup.det)) :=
    ⟨ee.symm, fun g y => by
      show ee.symm (σ.π (AutomorphicRepresentationsGL.Ld.gm M.c g) y) = (χ (GeneralLinearGroup.det g) : ℂ) • ee.symm y
      rw [hg]; simp⟩
  rw [h0 a ε r L x M 1 σ _ iso]
  have hN : (r x 1 σ).N = 0 := by
    obtain ⟨k, hk⟩ := (r x 1 σ).nil
    have h := congrArg Matrix.det hk
    rw [Matrix.det_pow, Matrix.det_zero] at h
    have h2 : (r x 1 σ).N.det = 0 := IsNilpotent.eq_zero ⟨k, h⟩
    rw [Matrix.det_fin_one] at h2
    exact Matrix.ext fun i j => by simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using h2
  rw [LocalFieldModel.par, WeilDeligneTheory.par_N0 WeilDeligneTheory.weil (M.fl (r x 1 σ)) hN, WeilDeligneTheory.parameterOfQuasicharacter]
  refine congrArg _ (congrArg WeilDeligneTheory.subgroupExtendByZero₃ (funext fun w => ?_))
  have hu : u (a x (M.θ.symm w)) = WeilDeligneTheory.weilReciprocityMap M.pt w := Units.ext (by
    have := hA (M.θ.symm w)
    rw [MulEquiv.apply_symm_apply] at this
    simp [u, this])
  show ((r x 1 σ).ρ (M.θ.symm w)).trace = _
  refine ((Matrix.trace_fin_one _).trans (Matrix.det_fin_one _).symm).trans ?_
  rw [L.cc x 1 σ _ hσ, MonoidHom.comp_apply, hu]
theorem pair_aux (I : GenericInducedData) (K : EpsilonFactorProperties) (h5 : ParameterTensorCompat) (h7 : ParameterLFactorCompat) (h8 : JPt) (h9 : JPa) (h10 : FEu) (L : IsLocalLanglandsCorrespondence a ε r)
    (M : LocalFieldModel x) (hE : AgE ε M) (hm : m < n) {σ : Irr x n} {τ : Irr x m} {ψ P Pd e}
    (s1 : AutomorphicRepresentationsGL.SC (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)) (s2 : AutomorphicRepresentationsGL.SC (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp)) (gp : WeilDeligneTheory.GoodPsi M.pt ψ)
    (le : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp) ψ P Pd e) (s : ℂ) :
    e s = WeilDeligneTheory.epsPsi M.pt ψ (tenP (M.par (r x n σ)) (M.par (r x m τ))) s := by
  obtain ⟨D, rfl⟩ := K.goodx x M ψ gp
  have le' := M.tp.symm.le le
  rw [pull_pull, pull_pull, pullAddChar_symm_pullAddChar] at le'
  have c1 : AutomorphicRepresentationsGL.SC σ.rp := by simpa only [pull_pull] using M.tp.symm.sc s1
  have c2 : AutomorphicRepresentationsGL.SC τ.rp := by simpa only [pull_pull] using M.tp.symm.sc s2
  have g1 := LocalHarmonicAnalysis.Ja.sc_gen D.cont D.ne c1
  have g2 := LocalHarmonicAnalysis.Ja.sc_gen D.cont D.ne c2
  have G1 : σ.Generic := (I.gen x n σ D.ψ D.cont D.ne).2 g1
  have G2 : τ.Generic := (I.gen x m τ D.ψ D.cont D.ne).2 g2
  have lo := h9 x D.ψ n m σ τ P Pd e D.cont D.ne c2.1 G1 G2 le'
  obtain ⟨Φ, hΦ⟩ := K.phi x
  obtain ⟨U, hU⟩ := K.ten x n m (r x n σ) (r x m τ)
  obtain ⟨U', hU'⟩ := K.dual x _ U
  have l2 := (h8 x D n m σ τ _ _ _).1 (L.pair x D n m σ τ U U' Φ c2.1 G1 G2 hU hU' hΦ)
  obtain ⟨Q, q0, q1⟩ := K.linM x M (M.par U)
  obtain ⟨Qd, d0, d1⟩ := K.linM x M (M.par U')
  have e1 : U.WeilDeligneLFactorInv Φ = AutomorphicRepresentationsGL.evq x.v Q := funext fun s => by rw [q1, h7 x M _ U Φ s hΦ]
  have e2 : U'.WeilDeligneLFactorInv Φ = AutomorphicRepresentationsGL.evq x.v Qd := funext fun s => by rw [d1, h7 x M _ U' Φ s hΦ]
  rw [e1, e2] at l2
  have ne' : ∀ s, U.eps ε Φ D.ψ s ≠ 0 := fun s => by
    rw [K.eps x M ε D _ U Φ s hE hΦ]; exact K.epsne _ _ _ _ gp
  have ne : ∀ s, e s ≠ 0 := fun s => by
    obtain ⟨c, f, c0, k⟩ := LocalHarmonicAnalysis.Ja.mono_LE c1.2.1 c2.2.1 D.cont D.ne g1 g2 le'
    rw [k]
    refine mul_ne_zero c0 ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ x.v))]
    exact Complex.exp_ne_zero _
  have P0 : P.eval 0 = 1 ∧ Pd.eval 0 = 1 := by
    rcases le' with ⟨_, l⟩ | ⟨l, _⟩ | ⟨l, _⟩
    · exact ⟨l.1.1, l.2.1.1⟩
    · omega
    · omega
  have := (h10 x D.ψ n m σ τ P Pd Q Qd e _ c2.1 hm.le lo l2 P0.1 P0.2 q0 d0 ne ne').2.2
  rw [this, K.eps x M ε D _ U Φ s hE hΦ, (h5 x M n m _ _ _ U).1 hU]
theorem seg_aux (I : GenericInducedData) (h3 : PSp) (h11 : BlocksToQuotient) (L : IsLocalLanglandsCorrespondence a ε r) (M : LocalFieldModel x) {σ : Irr x m} {Δ : Irr x n} {k} {A : WeilDeligneTheory.BoundedIrreducibleWeilCharacter M.pt.k M.pt.P} {t : ℝ}
    (h : AutomorphicRepresentationsGL.IsSeg (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) k (AutomorphicRepresentationsGL.Ld.pull M.c Δ.rp)) (e : M.par (r x m σ) = {((A, 0), t)}) :
    M.par (r x n Δ) = {((A, k), t)} := by
  have h' := M.tp.symm.seg h
  rw [pull_pull, pull_pull] at h'
  obtain ⟨s, g, ⟨r', b, hm', hs⟩, π, d, f, q⟩ := h'
  change r' = k + 1 at d
  subst d
  choose f hf using f
  obtain rfl : π = fun i => AutomorphicRepresentationsGL.reidx (f i) σ.rp := funext hf
  have q' := h11 x n ⟨k + 1, b, hm', hs⟩ (fun _ => m) (fun _ => σ) f _ Δ q
  have hz : (fun i : Fin (k + 1) => -AutomorphicRepresentationsGL.rhoB (k + 1) i) = fun i : Fin (k + 1) => (i - k / 2 : ℂ) := funext fun i => by
    simp [AutomorphicRepresentationsGL.rhoB]
  rw [hz] at q'
  have := L.seg x m n k σ Δ s.1 ((I.sc x m σ).2 s.2.2) q'
  exact ((h3 x M).2.1 m n k _ _ _ _ e).1 this
theorem lang_aux (h3 : PSp) (h4 : PSum) (h11 : BlocksToQuotient) (L : IsLocalLanglandsCorrespondence a ε r) (M : LocalFieldModel x) {β : SymplecticTransfer.Blocks n}
    {d : Fin β.r → ℕ} (σ : ∀ i, Irr x (d i)) (f : ∀ i, β.B i ≃ Fin (d i)) (τ : Irr x n)
    (A : Fin β.r → WeilDeligneTheory.IrrF M.pt × ℝ) (e : ∀ i, M.par (r x _ (σ i)) = {A i}) (anti : Antitone fun i => (A i).2)
    (q : AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (AutomorphicRepresentationsGL.Ld.pull M.c (σ i).rp)) 0) (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp)) :
    M.par (r x n τ) = ∑ i, {A i} := by
  have q' := M.tp.symm.quo q
  rw [pull_pull] at q'
  have Q := h11 x n β d σ f 0 τ (quo_congr (funext fun i => pull_symm_reindex_pull M _ _) q')
  have S := L.lang x n β.r d σ (fun i => (A i).2) τ anti (fun i => ((h3 x M).2.2 _ _ _).2 ⟨(A i).1, e i⟩) Q
  have T := (h4 x M (Fin β.r) d (fun i => r x _ (σ i)) (fun _ => 0) n _).1 (by
    have e0 : (fun i : Fin β.r => (((fun _ => (0 : ℝ)) i : ℝ) : ℂ)) = 0 := funext fun _ => by simp
    rw [e0]; exact S)
  rw [T]
  exact Finset.sum_congr rfl fun i _ => by rw [e i]; simp [SymmetricPowerDeduction.Loc.shift]
end LanglandsQuotientUniqueness
open LanglandsQuotientUniqueness in
theorem henniart_second_aux_statement_of_compat (I : GenericInducedData) (K : EpsilonFactorProperties) (h0 : LLCParameterWellDefined) (h1 : WeilDeligneParameterBijection) (h2 : Flat) (h3 : PSp) (h4 : PSum) (h5 : ParameterTensorCompat) (h6 : WeilDeligneParameterDual)
    (h7 : ParameterLFactorCompat) (h8 : JPt) (h9 : JPa) (h10 : FEu) (h11 : BlocksToQuotient) : UNb := fun a ε r L x M hA hE => by
  have rb : ∀ {n} (σ : Irr x n), M.rb r n (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) = M.par (r x n σ) := fun σ =>
    h0 a ε r L x M _ σ _ ⟨.refl _ _, fun _ _ => rfl⟩
  have ex : ∀ {n} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) M.pt.v)}, ρ.Good → ∃ σ : Irr x n, AutomorphicRepresentationsGL.Ld.pull M.c σ.rp = ρ :=
    fun g => I.exM x M _ _ g
  refine ⟨?_, ?_, ?_, ?_, model_reciprocity_gl_one_eq_character_param I h0 L M hA, ?_, ?_, ?_, ?_⟩
  · intro n ρ ρ' g e
    obtain ⟨σ, rfl⟩ := ex g
    rw [rb, h0 a ε r L x M n σ _ e]
  · intro n ρ ρ' g g' e
    obtain ⟨σ, rfl⟩ := ex g
    obtain ⟨τ, rfl⟩ := ex g'
    rw [rb, rb] at e
    exact (I.isoM x M n σ τ).1 ((L.inj x n σ τ).2 (((h1 x M n).1 _ _).2 e))
  · intro n ρ g
    obtain ⟨σ, rfl⟩ := ex g
    rw [rb]
    exact ((h2 x M).2 n).1 _ |>.2.1
  · intro n φ e
    obtain ⟨V, rfl⟩ := (h1 x M n).2 φ e
    obtain ⟨σ, hσ⟩ := L.surj x n V
    exact ⟨_, M.tp.good (I.good x n σ), by rw [rb]; exact ((h1 x M n).1 _ _).1 hσ⟩
  · intro n ρ hn g
    obtain ⟨σ, rfl⟩ := ex g
    rw [rb, ← I.scM x M n σ, L.sc x n σ hn]
    exact (h3 x M).1 n _
  · intro n m ρ ρ' ψ P Pd e hm s s' gp le z
    obtain ⟨σ, rfl⟩ := ex s.2.1
    obtain ⟨τ, rfl⟩ := ex s'.2.1
    rw [rb, rb]
    exact pair_aux I K h5 h7 h8 h9 h10 L M hE hm s s' gp le z
  · intro m n ρ k Δ A t h e
    obtain ⟨σ, rfl⟩ := ex h.1.2.1
    obtain ⟨τ, rfl⟩ := ex h.2.1
    rw [rb] at e ⊢
    exact seg_aux I h3 h11 L M h e
  · intro n β d π f A ρ hπ anti g q
    choose σ hσ using fun i => ex (hπ i).1
    obtain rfl : π = fun i => AutomorphicRepresentationsGL.Ld.pull M.c (σ i).rp := funext fun i => (hσ i).symm
    obtain ⟨τ, rfl⟩ := ex g
    rw [rb]
    exact lang_aux h3 h4 h11 L M σ f τ A (fun i => by rw [← rb]; exact (hπ i).2) anti q
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace LocalCorrespondence
variable {x y : LF} {l m n : ℕ}
namespace ReciprocityIsoAssembly
theorem rec_iso (R : RR) {pt : WeilDeligneTheory.Pt} {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) pt.v)} (h : ρ.Good) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    AutomorphicRepresentationsGL.rec' pt _ ρ = AutomorphicRepresentationsGL.rec' pt _ ρ' :=
  (R pt).iso _ _ (.refl _) ρ ρ' h (let ⟨f, hf⟩ := e; ⟨f, fun g b => by
    have k : AutomorphicRepresentationsGL.Lc.rx (.refl (Fin n)) g = g := Units.ext rfl
    rw [AutomorphicRepresentationsGL.Lc.reidx_pi, k]; exact hf g b⟩)
end ReciprocityIsoAssembly
theorem modOf (R : RR) (h1 : ARu) (h2 : EPu) (h3 : UNa) (h4 : LLCParameterWellDefined) (h5 : UNb) (I : GenericInducedData) : MOD := by
  refine mod_iff.2 fun a ε r h x M => ?_
  obtain ⟨hA, hE, hL⟩ := h
  have A : ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M := h1 a hA
  have E := h2 R a ε hE A
  refine ⟨A x M, E x M, fun n σ => ?_⟩
  have g : (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).Good := M.tp.good (I.good x n σ)
  have w1 := h5 a ε r hL x M (A x M) (E x M)
  have w2 := (h3 M.pt).2 _ (R M.pt)
  have e := (h3 M.pt).1 _ _ w1 w2 n _ g
  exact (h4 a ε r hL x M n σ _ ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩).symm.trans e
theorem exL (R : RR) (h0 : ModelNonempty) (h1 : ARe) (h2 : ARu) (h3 : EpsilonModelIndependence) (h4 : EPe) (h5 : LLa) (h6 : LLb) (h7 : WeilDeligneParameterBijection)
    (I : GenericInducedData) : ∃ a ε r, IsLocalLanglandsData a ε r := by
  have M : ∀ x, LocalFieldModel x := fun x => (h0 x).some
  let a : ArtinMapFamily := fun x => (Units.map (M x).c.toRingHom.toMonoidHom).comp
    ((WeilDeligneTheory.weilReciprocityMap (M x).pt).comp (M x).θ.toMonoidHom)
  let ε : EpsilonFactorFunction := fun x ψ t => (M x).e0 ψ t
  have dm : ∀ x n (σ : Irr x n), parameterDim ((M x).rc σ) = n := fun x n σ =>
    ((R (M x).pt).dim (Fin n) _ ((M x).tp.good (I.good x n σ))).trans (Fintype.card_fin n)
  choose r hr using fun x n (σ : Irr x n) => (h7 x (M x) n).2 _ (dm x n σ)
  have hA : IsArt a := h1 a fun x => ⟨M x, fun _ => rfl⟩
  have A : ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M := h2 a hA
  have E : ∀ x (M' : LocalFieldModel x), AgE ε M' := fun x M' D n V => h3 x (M x) M' D.ψ n V D.cont D.ne
  have G : ∀ x, AgR r (M x) := fun x n σ => hr x n σ
  refine ⟨a, ε, r, hA, h4 R a ε A E, ?_⟩
  have P := fun x => h5 R a r x (M x) (A x _) (G x)
  have Q := fun x => h6 R ε r x (M x) (E x _) (G x)
  exact ⟨fun x => (P x).1, fun x => (P x).2.1, fun x => (P x).2.2.1, fun x => (P x).2.2.2.1,
    fun x => (P x).2.2.2.2.1, fun x => (Q x).1, fun x => (P x).2.2.2.2.2, fun x => (Q x).2.1, fun x => (Q x).2.2⟩
theorem isRes_reciprocity_of_equivariant (hM : MOD) (R : RR) (h0 : ModelNonempty) (h2 : ParameterRestrictionCompat) (h3 : PremodelUnderIsomorphism) (h4 : WeilGroupIso) (h5 : Indep) (I : GenericInducedData) {a ε r}
    (h : IsLocalLanglandsData a ε r) (x y : LF) (e : Ext x y) (hd : e.deg = 1) (n : ℕ) (σ : Irr x n) (τ : Irr y n) (j : σ.V ≃ₗ[ℂ] τ.V)
    (hj : ∀ g b, j (σ.π g b) = τ.π (GeneralLinearGroup.map e.f g) (j b)) : WD.IsRes e (r x n σ) (r y n τ) := by
  obtain ⟨M'⟩ := h0 y
  obtain ⟨c, hc, hp⟩ := h3 x y e M'.pt M'.c M'.ι hd M'.pre
  let M : LocalFieldModel x := hp.toModel₂ h4
  have ov : ModelLiesOver e M M' 1 := ⟨le_rfl, one_mem _, fun z => e.b.apply_symm_apply _⟩
  have ir : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) (AutomorphicRepresentationsGL.Ld.pull M'.c τ.rp) := ⟨j, fun g b => by
    have k : GeneralLinearGroup.map e.f (AutomorphicRepresentationsGL.Ld.gm M.c g) = AutomorphicRepresentationsGL.Ld.gm M'.c g :=
      Units.ext (Matrix.ext fun p q => hc _)
    exact (hj _ _).trans (by rw [k]; rfl)⟩
  have er : M.rc σ = M'.rc τ := ReciprocityIsoAssembly.rec_iso R (M.tp.good (I.good x n σ)) ir
  refine (h2 x y e M M' 1 ov n _ _).2 ?_
  rw [(hM a ε r h y M').2.2 n τ, (hM a ε r h x M).2.2 n σ]
  exact er.symm.trans (h5.2.2 M'.pt _).symm
theorem llc_of_henniartUniqueness (hA : All) (hS : LocalDataNonempty) (hE : ∃ a ε r, IsLocalLanglandsData a ε r) (hM : MOD) (R : RR) (h0 : ModelNonempty) (h1 : WeilDeligneParameterBijection)
    (h2 : ARu) (h3 : EPu) (hH : ∀ a ε r, IsLocalLanglandsData a ε r → HenniartUniqueness a ε r) (hN : ∀ a ε r, IsLocalLanglandsData a ε r → Natural a ε r) : LLC := by
  refine ⟨hA, hS, hE, fun a a' h h' => ?_, fun a ε ε' h e e' x D n V => ?_, fun a ε r a' ε' r' h h' x n σ => ?_,
    fun a ε r h => ⟨hH a ε r h, hN a ε r h⟩⟩
  · funext x
    obtain ⟨M⟩ := h0 x
    exact MonoidHom.ext fun w => Units.ext ((h2 a h x M w).trans (h2 a' h' x M w).symm)
  · obtain ⟨M⟩ := h0 x
    exact (h3 R a ε e (h2 a h) x M D n V).trans (h3 R a ε' e' (h2 a h) x M D n V).symm
  · obtain ⟨M⟩ := h0 x
    exact ((h1 x M n).1 _ _).2 (((hM a ε r h x M).2.2 n σ).trans ((hM a' ε' r' h' x M).2.2 n σ).symm)
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace HenniartCharacterization
open LanglandsQuotientUniqueness
variable {x : LF} {n m : ℕ} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}
theorem nil_one {A : Mat 1} (h : IsNilpotent A) : A = 0 := by
  obtain ⟨k, hk⟩ := h
  have h1 := congrArg Matrix.det hk
  rw [Matrix.det_pow, Matrix.det_zero] at h1
  have h2 : A.det = 0 := IsNilpotent.eq_zero ⟨k, h1⟩
  rw [Matrix.det_fin_one] at h2
  exact Matrix.ext fun i j => by simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using h2
theorem iso_one {V U : WD x 1} (h : ∀ w, (V.ρ w).det = (U.ρ w).det) : V.Iso U := by
  refine ⟨1, ?_, fun w => ?_⟩
  · rw [nil_one V.nil, nil_one U.nil]; simp
  · have : U.ρ w = V.ρ w := Matrix.ext fun i j => by
      have := h w
      rw [Matrix.det_fin_one, Matrix.det_fin_one] at this
      simp [Subsingleton.elim i 0, Subsingleton.elim j 0, this]
    simp [this]
theorem pair_r (I : GenericInducedData) (K : EpsilonFactorProperties) (h5 : ParameterTensorCompat) (h7 : ParameterLFactorCompat) (h8 : JPt) (h9 : JPa) (h10 : FEu)
    {r' : ∀ n, Irr x n → WD x n}
    (hp : ∀ (D : Ms x) n m (σ : Irr x n) (τ : Irr x m) (U U' : WD x (n * m)) Φ, 0 < m → m < n → σ.SC → τ.SC →
      (r' n σ).IsTensorProductWD (r' m τ) U → U.IsDual U' → deg Φ = -1 → HasLocalLAndEpsilonFactors D σ τ (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ))
    (M : LocalFieldModel x) (hE : AgE ε M) (hm : m < n) {σ : Irr x n} {τ : Irr x m} {ψ P Pd e}
    (s1 : AutomorphicRepresentationsGL.SC (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)) (s2 : AutomorphicRepresentationsGL.SC (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp)) (gp : WeilDeligneTheory.GoodPsi M.pt ψ)
    (le : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp) ψ P Pd e) (s : ℂ) :
    e s = WeilDeligneTheory.epsPsi M.pt ψ (tenP (M.par (r' n σ)) (M.par (r' m τ))) s := by
  obtain ⟨D, rfl⟩ := K.goodx x M ψ gp
  have le' := M.tp.symm.le le
  rw [pull_pull, pull_pull, pullAddChar_symm_pullAddChar] at le'
  have c1 : AutomorphicRepresentationsGL.SC σ.rp := by simpa only [pull_pull] using M.tp.symm.sc s1
  have c2 : AutomorphicRepresentationsGL.SC τ.rp := by simpa only [pull_pull] using M.tp.symm.sc s2
  have g1 := LocalHarmonicAnalysis.Ja.sc_gen D.cont D.ne c1
  have g2 := LocalHarmonicAnalysis.Ja.sc_gen D.cont D.ne c2
  have G1 : σ.Generic := (I.gen x n σ D.ψ D.cont D.ne).2 g1
  have G2 : τ.Generic := (I.gen x m τ D.ψ D.cont D.ne).2 g2
  have lo := h9 x D.ψ n m σ τ P Pd e D.cont D.ne c2.1 G1 G2 le'
  obtain ⟨Φ, hΦ⟩ := K.phi x
  obtain ⟨U, hU⟩ := K.ten x n m (r' n σ) (r' m τ)
  obtain ⟨U', hU'⟩ := K.dual x _ U
  have l2 := (h8 x D n m σ τ _ _ _).1 (hp D n m σ τ U U' Φ c2.1 hm ((I.sc x n σ).2 c1.2.2) ((I.sc x m τ).2 c2.2.2)
    hU hU' hΦ)
  obtain ⟨Q, q0, q1⟩ := K.linM x M (M.par U)
  obtain ⟨Qd, d0, d1⟩ := K.linM x M (M.par U')
  have e1 : U.WeilDeligneLFactorInv Φ = AutomorphicRepresentationsGL.evq x.v Q := funext fun s => by rw [q1, h7 x M _ U Φ s hΦ]
  have e2 : U'.WeilDeligneLFactorInv Φ = AutomorphicRepresentationsGL.evq x.v Qd := funext fun s => by rw [d1, h7 x M _ U' Φ s hΦ]
  rw [e1, e2] at l2
  have ne' : ∀ s, U.eps ε Φ D.ψ s ≠ 0 := fun s => by
    rw [K.eps x M ε D _ U Φ s hE hΦ]; exact K.epsne _ _ _ _ gp
  have ne : ∀ s, e s ≠ 0 := fun s => by
    obtain ⟨c, f, c0, k⟩ := LocalHarmonicAnalysis.Ja.mono_LE c1.2.1 c2.2.1 D.cont D.ne g1 g2 le'
    rw [k]
    refine mul_ne_zero c0 ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ x.v))]
    exact Complex.exp_ne_zero _
  have P0 : P.eval 0 = 1 ∧ Pd.eval 0 = 1 := by
    rcases le' with ⟨_, l⟩ | ⟨l, _⟩ | ⟨l, _⟩
    · exact ⟨l.1.1, l.2.1.1⟩
    · omega
    · omega
  have := (h10 x D.ψ n m σ τ P Pd Q Qd e _ c2.1 hm.le lo l2 P0.1 P0.2 q0 d0 ne ne').2.2
  rw [this, K.eps x M ε D _ U Φ s hE hΦ, (h5 x M n m _ _ _ U).1 hU]
end HenniartCharacterization
open HenniartCharacterization LanglandsQuotientUniqueness in
theorem henniart (I : GenericInducedData) (K : EpsilonFactorProperties) (hM : MOD) (h0 : ModelNonempty) (h1 : WeilDeligneParameterBijection) (h2 : Flat) (h3 : PSp) (h5 : ParameterTensorCompat) (h7 : ParameterLFactorCompat)
    (h8 : JPt) (h9 : JPa) (h10 : FEu) (h11 : LLCParameterWellDefined) (h12 : UNb) : ∀ a ε r, IsLocalLanglandsData a ε r → HenniartUniqueness a ε r := by
  intro a ε r L x r' hirr hcc hp n
  obtain ⟨M⟩ := h0 x
  obtain ⟨hA, hE, -⟩ := hM a ε r L x M
  have R := L.2.2
  induction n using Nat.strong_induction_on with | h n ih =>
  intro σ hn hs
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hn2
  · obtain ⟨ω, -, hω⟩ := I.auxiliary_fact₂ x 1 σ
    exact iso_one fun w => by rw [hcc σ ω hω w, R.cc x 1 σ ω hω w]
  obtain ⟨σ', hσ'⟩ := R.surj x n (r' n σ)
  have ep : M.par (r x n σ') = M.par (r' n σ) := ((h1 x M n).1 _ _).1 hσ'
  have hs' : σ'.SC := by
    refine (R.sc x n σ' hn).2 (((h3 x M).1 n _).2 ?_)
    rw [ep]
    exact ((h3 x M).1 n _).1 (hirr n σ hn hs)
  have S : ∀ {k} (τ : Irr x k), 0 < k → τ.SC → AutomorphicRepresentationsGL.SC (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp) := fun τ h0 h =>
    ⟨h0, M.tp.good (I.good x _ τ), (I.scM x M _ τ).1 h⟩
  have gp := (WeilDeligneTheory.psi'.std M.pt).2
  have key := LocalHarmonicAnalysis.henniartLocalConverseTheorem_of_gamma_multiplicativity LocalHarmonicAnalysis.j31 M.pt n _ _ _ hn2 (S σ hn hs) (S σ' hn hs') gp
    fun m τ' l k P Pd e P' Pd' e' A B => funext fun z => by
      obtain ⟨τ, rfl⟩ := I.exM x M m τ' k.2.1
      have hτ : τ.SC := (I.scM x M m τ).2 k.2.2
      rw [pair_r I K h5 h7 h8 h9 h10 hp M hE l (S σ hn hs) k gp A z,
        pair_aux I K h5 h7 h8 h9 h10 R M hE l (S σ' hn hs') k gp B z, ep,
        ((h1 x M m).1 _ _).1 (ih m l τ k.1 hτ)]
  have e2 := ((h1 x M n).1 _ _).1 ((R.inj x n σ σ').1 ((I.isoM x M n σ σ').2 key))
  exact ((h1 x M n).1 _ _).2 (ep.symm.trans e2.symm)
end LocalCorrespondence
end
end
