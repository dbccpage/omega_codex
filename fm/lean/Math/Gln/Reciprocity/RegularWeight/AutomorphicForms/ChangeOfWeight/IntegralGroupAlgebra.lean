import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Reciprocity.RegularWeight.AutomorphicForms.ChangeOfWeight.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.CoefficientSystems
section

open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W.IntegralGroupAlgebraAction
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ]

def groupAlgebraTranslationAction {ι : Type} (b : Γ →₀ Ol l) (f : Γ → ι → Ql l) : Γ → ι → Ql l :=
  fun x => b.sum fun g t => ((t : Ol l) : Ql l) • f (x * g)

def conv (b c : Γ →₀ Ol l) : Γ →₀ Ol l :=
  b.sum fun g t => c.sum fun h s => Finsupp.single (g * h) (t * s)

theorem groupAlgebraTranslationAction_zero {ι : Type} (f : Γ → ι → Ql l) : groupAlgebraTranslationAction (0 : Γ →₀ Ol l) f = 0 := by
  funext x; simp [groupAlgebraTranslationAction]

theorem groupAlgebraTranslationAction_add {ι : Type} (b c : Γ →₀ Ol l) (f : Γ → ι → Ql l) :
    groupAlgebraTranslationAction (b + c) f = groupAlgebraTranslationAction b f + groupAlgebraTranslationAction c f := by
  funext x
  simp only [groupAlgebraTranslationAction, Pi.add_apply]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]

theorem groupAlgebraTranslationAction_single {ι : Type} (g : Γ) (t : Ol l) (f : Γ → ι → Ql l) :
    groupAlgebraTranslationAction (Finsupp.single g t) f = fun x => ((t : Ol l) : Ql l) • f (x * g) := by
  funext x; simp [groupAlgebraTranslationAction, Finsupp.sum_single_index]

theorem actO_finset_sum {ι κ : Type} (s : Finset κ) (F : κ → Γ →₀ Ol l) (f : Γ → ι → Ql l) :
    groupAlgebraTranslationAction (∑ i ∈ s, F i) f = ∑ i ∈ s, groupAlgebraTranslationAction (F i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [groupAlgebraTranslationAction_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, groupAlgebraTranslationAction_add, ih]

theorem actO_add_right {ι : Type} (b : Γ →₀ Ol l) (f f' : Γ → ι → Ql l) :
    groupAlgebraTranslationAction b (f + f') = groupAlgebraTranslationAction b f + groupAlgebraTranslationAction b f' := by
  funext x; simp [groupAlgebraTranslationAction, smul_add, Finsupp.sum_add]

theorem groupAlgebraTranslationAction_smul_fun {ι : Type} (b : Γ →₀ Ol l) (c : Ql l) (f : Γ → ι → Ql l) :
    groupAlgebraTranslationAction b (c • f) = c • groupAlgebraTranslationAction b f := by
  funext x; simp [groupAlgebraTranslationAction, Finsupp.smul_sum, smul_comm c]

theorem groupAlgebraTranslationAction_zero_fun {ι : Type} (b : Γ →₀ Ol l) : groupAlgebraTranslationAction b (0 : Γ → ι → Ql l) = 0 := by
  funext x; simp [groupAlgebraTranslationAction]

theorem groupAlgebraTranslationAction_conv {ι : Type} (b c : Γ →₀ Ol l) (f : Γ → ι → Ql l) :
    groupAlgebraTranslationAction (conv b c) f = groupAlgebraTranslationAction b (groupAlgebraTranslationAction c f) := by
  funext x
  simp only [conv, Finsupp.sum, actO_finset_sum, groupAlgebraTranslationAction_single, Finset.sum_apply]
  simp only [groupAlgebraTranslationAction, Finsupp.sum, Finset.smul_sum, smul_smul, mul_assoc]
  push_cast
  rfl

theorem groupAlgebraTranslationAction_one {ι : Type} (f : Γ → ι → Ql l) : groupAlgebraTranslationAction (Finsupp.single (1 : Γ) (1 : Ol l)) f = f := by
  rw [groupAlgebraTranslationAction_single]; funext x; simp


theorem lift {V : Type} (av : V → Γ →₀ Ol l) (Q : MvPolynomial V (Ol l)) :
    ∃ b : Γ →₀ Ol l, ∀ (lam : V → Ol l) (ι : Type) (f : Γ → ι → Ql l),
      (∀ v, groupAlgebraTranslationAction (av v) f = ((lam v : Ol l) : Ql l) • f) →
        groupAlgebraTranslationAction b f = ((MvPolynomial.eval lam Q : Ol l) : Ql l) • f := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    exact ⟨Finsupp.single 1 c, fun lam ι f _ => by rw [groupAlgebraTranslationAction_single]; funext x; simp⟩
  | add p q hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨c, hc⟩ := hq
    refine ⟨b + c, fun lam ι f h => ?_⟩
    rw [groupAlgebraTranslationAction_add, hb lam ι f h, hc lam ι f h, map_add, ← add_smul]
    push_cast; rfl
  | mul_X p v hp =>
    obtain ⟨b, hb⟩ := hp
    refine ⟨conv b (av v), fun lam ι f h => ?_⟩
    rw [groupAlgebraTranslationAction_conv, h v, groupAlgebraTranslationAction_smul_fun, hb lam ι f h, smul_smul, map_mul, MvPolynomial.eval_X]
    congr 1
    push_cast; ring

theorem norm_le_one_of {z : Ql l} {e : ℝ} (he : e ≤ 1) (h : ‖z - 1‖ ≤ e) : ‖z‖ ≤ 1 := by
  have : z = (z - 1) + 1 := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.trans he) (by simp))

theorem prod_near {κ : Type} (s : Finset κ) (y : κ → Ql l) {e : ℝ} (he : e ≤ 1) (he0 : 0 ≤ e)
    (h : ∀ i ∈ s, ‖y i - 1‖ ≤ e) : ‖∏ i ∈ s, y i - 1‖ ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have e : y i * ∏ j ∈ s, y j - 1 = y i * (∏ j ∈ s, y j - 1) + (y i - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h1)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of he h1)).trans h2

theorem pow_dvd_of_norm {k : ℕ} (y : Ol l) (h : ‖(y : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ k) : (l : Ol l) ^ k ∣ y := by
  have hl : (l : Ql l) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  refine ⟨⟨(y : Ql l) / (l : Ql l) ^ k, mem_padicClosureIntegers_iff_norm_le_one₂.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    field_simp
    norm_cast

end DeRhamReciprocity.W.IntegralGroupAlgebraAction
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.W.HeckeAveragingElements
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]

def hkE (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (w : TameTaylorWilesSystems.Pl K) (ϖ : (Fv w)ˣ) (j : ℕ) : 𝒢.Γ →₀ Ol l :=
  ∑ c : Kx w a ⧸ cap (Kx w a) (Kx w a) (diagonalPowerOnSet ϖ (firstS a j)),
    Finsupp.single (𝒢.D.i w ((c.out : Kx w a) * diagonalPowerOnSet ϖ (firstS a j)))
      ((-1) ^ j * (Ideal.absNorm w.asIdeal : Ol l) ^ (j * (j - 1) / 2))

def avE (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (w : TameTaylorWilesSystems.Pl K) (ϖ : (Fv w)ˣ) (i : ℕ) : 𝒢.Γ →₀ Ol l :=
  if i ≤ a then hkE 𝒢 w ϖ (a - i) else 0

theorem action_hkE_eq_smul_heckeOperator (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (w : TameTaylorWilesSystems.Pl K) (ϖ : (Fv w)ˣ) (j : ℕ) {ι : Type} (f : 𝒢.Γ → ι → Ql l) :
    IntegralGroupAlgebraAction.groupAlgebraTranslationAction (hkE 𝒢 w ϖ j) f = ((-1) ^ j * (Ideal.absNorm w.asIdeal : Ql l) ^ (j * (j - 1) / 2)) •
      Th 𝒢.D w (Ql l) ι (diagonalPowerOnSet ϖ (firstS a j)) f := by
  rw [hkE, IntegralGroupAlgebraAction.actO_finset_sum]
  funext x
  rw [Finset.sum_apply, Pi.smul_apply, Th_pt, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [IntegralGroupAlgebraAction.groupAlgebraTranslationAction_single]
  push_cast
  rfl

theorem gen_coeff (r : Rep a (Ol l)) (g : G) (i : ℕ) :
    (gen r g).val.charpoly.coeff i = (((r g).val.charpoly.coeff i : Ol l) : Ql l) := by
  have : (gen r g).val = (r g).val.map (algebraMap (Ol l) (Ql l)) := rfl
  rw [this, Matrix.charpoly_map, Polynomial.coeff_map]
  rfl

theorem action_avE_eq_charpoly_coeff_smul (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} (𝒟 : UnitaryDatumOne 𝒢 ι wt)
    {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)} {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l}
    (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : TameTaylorWilesSystems.Pl K} (hw : Good 𝒢 Q w) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ)
    {P : Ideal Zb} (hP : Ov w P) {φ : G} (hφ : IsFrob K P φ) (x : 𝒟.X) {f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l}
    (hf : f ∈ 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η) (i : ℕ) :
    IntegralGroupAlgebraAction.groupAlgebraTranslationAction (avE 𝒢 w ϖ i) f = ((((𝒟.r x φ⁻¹).val.charpoly.coeff i : Ol l)) : Ql l) • f := by
  by_cases hi : i ≤ a
  · rw [avE, if_pos hi, action_hkE_eq_smul_heckeOperator]
    have hI : f ∈ 𝒟.V x ⊓ _root_.TameTaylorWilesSystems.Iso (𝒢.D.tr w (Ql l) _) (Kx w a) 1 :=
      ⟨hf.1, (IwahoriCharacters.mem_Iso _).2 fun h hh => by
        rw [AutomorphyLifting.E.AutomorphicCongruenceAllRanks.tr_eq_self_of_mem_SJ_everyRank 𝒢 𝒟.toUD0 hA hw hf.2 h hh]; simp⟩
    have hl : (l : Zb) ∉ P := fun h => hw.nl ((ReducedTraces.natCast_mem_iff_of_over hP l).1 h)
    have := 𝒟.sphA x w P hw.gd hP hl ϖ φ hϖ hφ (a - i) (Nat.sub_le _ _) f hI
    rw [Nat.sub_sub_self hi, gen_coeff] at this
    exact this
  · rw [avE, if_neg hi, IntegralGroupAlgebraAction.groupAlgebraTranslationAction_zero, Polynomial.coeff_eq_zero_of_natDegree_lt, ZeroMemClass.coe_zero,
      zero_smul]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega

end DeRhamReciprocity.W.HeckeAveragingElements
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.W.DenseActionSupremum
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]

def InverseFrobeniiAtGoodPlaces (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (Q : Finset (TameTaylorWilesSystems.Pl K)) : Set G :=
  {g | ∃ (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb) (φ : G), Good 𝒢 Q w ∧ Ov w P ∧ IsFrob K P φ ∧ g = φ⁻¹}

theorem dense (hSD : TaylorWilesLevels.SplitDense) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (Q : Finset (TameTaylorWilesSystems.Pl K)) (hFd : PolarisedDeformation.Fd K) :
    InverseFrobeniiAtGoodPlaces 𝒢 Q ⊆ Gal K ∧ (Gal K : Set G) ⊆ closure (InverseFrobeniiAtGoodPlaces 𝒢 Q) := by
  refine ⟨?_, ?_⟩
  · rintro g ⟨w, P, φ, -, -, hφ, rfl⟩
    exact inv_mem hφ.1
  · choose pw hpw hpm using fun w' : TameTaylorWilesSystems.Pl K => ReducedTraces.exists_prime_mem w'
    refine hSD (PolarisedDeformation.kp K) K ∅ (insert l (Q.image pw)) _ hFd.1 isClosed_closure
      fun w P φ hw hP hB hφ => subset_closure ?_
    have hap : ∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w' := fun w' hw' => ReducedTraces.apart_of (hpm w') fun hmem =>
      hB (pw w') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw')) (hpw w') ((ReducedTraces.natCast_mem_iff_of_over hP _).2 hmem)
    exact ⟨w, P, φ, ⟨hw, fun hq => hap w hq P P hP hP (Same.refl _ _), hap,
      fun h => hB l (Finset.mem_insert_self _ _) Fact.out ((ReducedTraces.natCast_mem_iff_of_over hP l).2 h)⟩, hP, hφ, rfl⟩

def translationActionKernel {Γ : Type} [Group Γ] (ι : Type) (b : Γ →₀ Ol l) : Submodule (Ql l) (Γ → ι → Ql l) where
  carrier := {F | IntegralGroupAlgebraAction.groupAlgebraTranslationAction b F = 0}
  add_mem' := fun {F F'} h h' => by
    simp only [Set.mem_ofPred_eq] at *; rw [IntegralGroupAlgebraAction.actO_add_right, h, h', add_zero]
  zero_mem' := IntegralGroupAlgebraAction.groupAlgebraTranslationAction_zero_fun b
  smul_mem' := fun c F h => by
    simp only [Set.mem_ofPred_eq] at *; rw [IntegralGroupAlgebraAction.groupAlgebraTranslationAction_smul_fun, h, smul_zero]

theorem act_sup_zero {Γ : Type} [Group Γ] {ι X : Type} (b : Γ →₀ Ol l)
    (p : X → Submodule (Ql l) (Γ → ι → Ql l)) (s : Finset X)
    (h : ∀ x ∈ s, ∀ F ∈ p x, IntegralGroupAlgebraAction.groupAlgebraTranslationAction b F = 0) : ∀ F ∈ ⨆ x ∈ s, p x, IntegralGroupAlgebraAction.groupAlgebraTranslationAction b F = 0 := by
  have : ⨆ x ∈ s, p x ≤ translationActionKernel ι b := iSup₂_le fun x hx F hF => h x hx F hF
  exact fun F hF => this hF

theorem fin_sup (hFm : T.FormsFiniteFreeBaseChange) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
    (𝒟 : UnitaryDatumOne 𝒢 ι wt) {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)}
    {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η)
    (hS : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J)) :
    ∃ X : Finset 𝒟.X, 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≤ ⨆ x ∈ X, 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η := by
  have hrep : RepOn (𝒢.D.levelAtPlaces Q J) (levelCoefficientSystem 𝒢 𝒟.ξ Q η) :=
    ⟨AutomorphyLifting.E.AutomorphicCongruenceAllRanks.levelAction_one_everyRank 𝒢 𝒟.toUD0 hA, fun x hx y hy => AutomorphyLifting.E.AutomorphicCongruenceAllRanks.levelAction_mul_everyRank 𝒢 𝒟.toUD0 hA hx hy⟩
  have hS' : Small (Ql l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) :=
    ⟨hS.1, fun x => ⟨by simpa using (hS.2 x).1.map (algebraMap (Ol l) (Ql l)), (hS.2 x).2⟩⟩
  obtain ⟨d, b, hb⟩ := hFm 𝒢.Γ (Ql l) _ 𝒢.Δ _ _ hrep hS'
  have hsp := (hb (Ql l) (RingHom.id _)).2
  have eF : AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (fun g => (levelCoefficientSystem 𝒢 𝒟.ξ Q η g).map (RingHom.id (Ql l))) =
      𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η := by
    rw [SJ_eq_Fm_levJ]; congr 1
  have hbi : ∀ i, b i ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η := fun i => by
    rw [← eF, ← hsp]; exact Submodule.subset_span ⟨i, rfl⟩
  choose s hs using fun i => Submodule.mem_iSup_iff_exists_finset.1 (𝒟.span Q J η hA (hbi i))
  refine ⟨Finset.univ.biUnion s, ?_⟩
  have e2 : 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η =
      Submodule.span (Ql l) (Set.range fun i => pf (RingHom.id (Ql l)) (b i)) := by rw [← eF, ← hsp]
  refine le_trans e2.le (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact (biSup_mono (p := fun x => x ∈ s i) (q := fun x => x ∈ Finset.univ.biUnion s)
    (f := fun x => 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η)
    (fun x hx => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)) (hs i)

end DeRhamReciprocity.W.DenseActionSupremum
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.W.ProductExtension
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]

def extendChoiceToAllPlaces (Q : Finset (TameTaylorWilesSystems.Pl K)) {S : TameTaylorWilesSystems.Pl K → Type} [∀ w, Nonempty (S w)] (s : ∀ w : Q, S w.1) :
    ∀ w, S w :=
  fun w => if h : w ∈ Q then s ⟨w, h⟩ else Classical.arbitrary _

theorem prod_extendChoiceToAllPlaces (Q : Finset (TameTaylorWilesSystems.Pl K)) {S : TameTaylorWilesSystems.Pl K → Type} [∀ w, Nonempty (S w)]
    (F : ∀ w, S w → Ql l) (s : ∀ w : Q, S w.1) :
    ∏ w ∈ Q, F w (extendChoiceToAllPlaces Q s w) = ∏ w : Q, F w.1 (s w) := by
  rw [← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp [extendChoiceToAllPlaces, w.2]

theorem prod_sum_near {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → Type) [∀ w, Fintype (S w)]
    (m y : ∀ w, S w → Ql l) {k : ℕ} (h : ∀ w, ‖∑ t, m w t * y w t - 1‖ ≤ ‖(l : Ql l)‖ ^ k) :
    ‖∑ s : (∀ w, S w), (∏ w, m w (s w)) * ∏ w, y w (s w) - 1‖ ≤ ‖(l : Ql l)‖ ^ k := by
  have e : ∑ s : (∀ w, S w), (∏ w, m w (s w)) * ∏ w, y w (s w) = ∏ w, ∑ t, m w t * y w t := by
    rw [Fintype.prod_sum]; simp only [Finset.prod_mul_distrib]
  rw [e]
  have hl1 : ‖(l : Ql l)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) norm_l.le
  exact IntegralGroupAlgebraAction.prod_near _ _ hl1 (by positivity) fun w _ => h w

theorem eta_one (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)}
    {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) :
    ∏ w ∈ Q, η w (𝒢.D.p w (1 : 𝒢.Γ)⁻¹) = 1 :=
  Finset.prod_eq_one fun w hw => by rw [inv_one, map_one]; exact (hA.1 w hw).2.2.1

theorem eta_mul (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)}
    {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {x y : 𝒢.Γ}
    (hx : x ∈ 𝒢.D.levelAtPlaces Q J) (hy : y ∈ 𝒢.D.levelAtPlaces Q J) :
    ∏ w ∈ Q, η w (𝒢.D.p w (x * y)⁻¹) = (∏ w ∈ Q, η w (𝒢.D.p w x⁻¹)) * ∏ w ∈ Q, η w (𝒢.D.p w y⁻¹) := by
  obtain ⟨-, hxJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J x).1 hx
  obtain ⟨-, hyJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J y).1 hy
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [_root_.mul_inv_rev, map_mul, (hA.1 w hw).2.2.2.1 _ (by rw [map_inv]; exact inv_mem (hyJ w hw)) _
    (by rw [map_inv]; exact inv_mem (hxJ w hw)), mul_comm]

theorem repOn_tau (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {d : ℕ} (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l))
    (V : Subgroup 𝒢.Γ) (hV : V ≤ 𝒢.U) : RepOn V (𝒢.τ ξ) :=
  ⟨by rw [DefiniteUnitaryGroupDatum.τ, 𝒢.rep.1, map_one]; exact Matrix.one_kronecker_one,
   fun x hx y hy => by rw [DefiniteUnitaryGroupDatum.τ, DefiniteUnitaryGroupDatum.τ, DefiniteUnitaryGroupDatum.τ, 𝒢.rep.2 _ (hV hx) _ (hV hy), map_mul, ← Matrix.mul_kronecker_mul]⟩

theorem tau_sub (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (hρ : ∀ g, 𝒢.ρ g = 1) {d : ℕ} (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l))
    (u : 𝒢.Γ) (i j : Fin 𝒢.n × Fin d) : ‖(𝒢.τ ξ u - 1) i j‖ ≤ ‖(ξ u - 1) i.2 j.2‖ := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  simp only [DefiniteUnitaryGroupDatum.τ, hρ, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

theorem SJ_one_eq_Fm_levJ (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {d : ℕ} (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l)) (Q : Finset (TameTaylorWilesSystems.Pl K))
    (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w a)) :
    𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J (fun _ _ => 1) = AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (𝒢.τ ξ) := by
  simp [Fac.CharacterIsotypicForms]

end DeRhamReciprocity.W.ProductExtension
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.W
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂

theorem congruenceModPowerImplication_holds : CongruenceModPowerImplication := by
  intro hAN hSD hFm l a k _ K _ ι 𝒢 wt wt' 𝒟 𝒟' Q J S _ _ η m ha hFd hn hρ hA1 hAs hS hm hξ x hx
  let S' := ∀ w : Q, S w.1
  let es : S' → ∀ w, S w := ProductExtension.extendChoiceToAllPlaces Q
  let ηs : S' → 𝒢.Γ → Ql l := fun s g => ∏ w ∈ Q, η w (es s w) (𝒢.D.p w g⁻¹)
  let ms : S' → Ql l := fun s => ∏ w : Q, m w.1 (s w)
  obtain ⟨hDG, hDc⟩ := DenseActionSupremum.dense hSD 𝒢 Q hFd
  have hch : ∀ d : DenseActionSupremum.InverseFrobeniiAtGoodPlaces 𝒢 Q, ∃ (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb) (φ : G),
      Good 𝒢 Q w ∧ Ov w P ∧ IsFrob K P φ ∧ d.1 = φ⁻¹ := fun d => d.2
  choose wd Pd φd hgd hov hfr heq using hch
  choose ϖ hϖ using fun w : TameTaylorWilesSystems.Pl K => IntegralEigenvalues₂.exists_unif w
  let av : DenseActionSupremum.InverseFrobeniiAtGoodPlaces 𝒢 Q × ℕ → 𝒢.Γ →₀ Ol l := fun v => HeckeAveragingElements.avE 𝒢 (wd v.1) (ϖ (wd v.1)) v.2
  have heig : ∀ {wt₀ : (K →+* ℂ) → Fin a → ℤ} (𝒟₀ : UnitaryDatumOne 𝒢 ι wt₀) {η₀ : ∀ w : TameTaylorWilesSystems.Pl K, Gv w a → Ql l},
      IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η₀ → ∀ x₀ f, f ∈ 𝒟₀.V x₀ ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟₀.ξ) Q J η₀ → ∀ v,
      IntegralGroupAlgebraAction.groupAlgebraTranslationAction (av v) f = ((((𝒟₀.r x₀ v.1.1).val.charpoly.coeff v.2 : Ol l)) : Ql l) • f := by
    intro wt₀ 𝒟₀ η₀ hA₀ x₀ f hf v
    rw [heq v.1]
    exact HeckeAveragingElements.action_avE_eq_charpoly_coeff_smul 𝒢 𝒟₀ hA₀ (hgd v.1) (hϖ _) (hov v.1) (hfr v.1) x₀ hf v.2
  have hX : ∀ s : S', ∃ X : Finset 𝒟'.X, 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) ≤
      ⨆ x' ∈ X, 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) :=
    fun s => DenseActionSupremum.fin_sup hFm 𝒢 𝒟' (hAs (es s)) hS
  choose Xs hXs using hX
  let X₀ : Finset 𝒟'.X := Finset.univ.biUnion fun s => (Xs s).filter fun x' =>
    𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) ≠ ⊥
  refine ⟨X₀, DenseActionSupremum.InverseFrobeniiAtGoodPlaces 𝒢 Q, hDG, hDc, fun x' hx' => ?_, ?_⟩
  · obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 hx'
    exact ⟨es s, (Finset.mem_filter.1 hs).2⟩
  intro Qp hQ
  obtain ⟨b, hb⟩ := IntegralGroupAlgebraAction.lift av Qp
  obtain ⟨f₀, hf₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  have hf₀F : f₀ ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (𝒢.τ 𝒟.ξ) := ProductExtension.SJ_one_eq_Fm_levJ 𝒢 𝒟.ξ Q J ▸ hf₀.2
  have hact := hb _ _ f₀ (heig 𝒟 hA1 x f₀ hf₀)
  apply IntegralGroupAlgebraAction.pow_dvd_of_norm
  have : Nonempty (Fin 𝒢.n × Fin 𝒟'.d) := ⟨(⟨0, by omega⟩, ⟨0, 𝒟'.pos⟩)⟩
  have hlev : 𝒢.D.levelAtPlaces Q J ≤ 𝒢.U := inf_le_left
  refine hAN l k 𝒢.Γ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟'.d) (𝒢.τ 𝒟.ξ) (𝒢.τ 𝒟'.ξ)
    S' ηs ms (ProductExtension.repOn_tau 𝒢 𝒟.ξ _ hlev) (ProductExtension.repOn_tau 𝒢 𝒟'.ξ _ hlev) hS
    (fun u hu => ⟨fun i j => (ProductExtension.tau_sub 𝒢 hρ 𝒟.ξ u i j).trans ((hξ u hu).1 _ _),
      fun i j => (ProductExtension.tau_sub 𝒢 hρ 𝒟'.ξ u i j).trans ((hξ u hu).2 _ _)⟩)
    (fun s => ⟨ProductExtension.eta_one 𝒢 (hAs (es s)), fun y hy z hz => ProductExtension.eta_mul 𝒢 (hAs (es s)) hy hz⟩)
    ?_ f₀ hf₀F h0 (Finsupp.mapRange (fun t : Ol l => (t : Ql l)) (by simp) b) _ ?_ ?_ ?_
  · intro u hu
    have e : ∀ s : S', ms s * ηs s u =
        (∏ w : Q, m w.1 (s w)) * ∏ w : Q, η w.1 (s w) (𝒢.D.p w.1 u⁻¹) := fun s => by
      have := ProductExtension.prod_extendChoiceToAllPlaces Q (fun w t => η w t (𝒢.D.p w u⁻¹)) s
      simp only [ms, ηs, es]
      rw [this]
    simp only [e]
    exact ProductExtension.prod_sum_near (fun w : Q => S w.1) (fun w => m w.1) (fun w t => η w.1 t (𝒢.D.p w.1 u⁻¹))
      fun w => hm w.1 w.2 _ (((mem_levelSubgroup₂ 𝒢 Q J _).1 (inv_mem hu)).2 w.1 w.2)
  · intro g
    rw [Finsupp.mapRange_apply]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (b g).2
  · intro z
    rw [Finsupp.sum_mapRange_index (by intro g; simp)]
    exact congrFun hact z
  · intro s F hF z
    rw [Finsupp.sum_mapRange_index (by intro g; simp)]
    have hF' : F ∈ ⨆ x' ∈ Xs s, 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) := hXs s hF
    have := DenseActionSupremum.act_sup_zero b _ (Xs s) (fun x' hx' F' hF' => ?_) F hF'
    · exact congrFun this z
    by_cases hbot : 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J (fun w => η w (es s w)) = ⊥
    · rw [hbot, Submodule.mem_bot] at hF'
      rw [hF']
      exact IntegralGroupAlgebraAction.groupAlgebraTranslationAction_zero_fun b
    · have hx₀ : x' ∈ X₀ := Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, Finset.mem_filter.2 ⟨hx', hbot⟩⟩
      have hz : MvPolynomial.eval (fun v : DenseActionSupremum.InverseFrobeniiAtGoodPlaces 𝒢 Q × ℕ => (𝒟'.r x' v.1).val.charpoly.coeff v.2) Qp = 0 :=
        hQ ⟨x', hx₀⟩
      rw [hb _ _ F' (heig 𝒟' (hAs (es s)) x' F' hF'), hz, ZeroMemClass.coe_zero, zero_smul]

end DeRhamReciprocity.W
end

end
