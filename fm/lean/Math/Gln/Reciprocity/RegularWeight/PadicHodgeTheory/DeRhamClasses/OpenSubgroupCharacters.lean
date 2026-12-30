import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenFinitenessStatements
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.IntegerRing
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.UnramifiedPlaces
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace PhiModuleTheory.X.FixedPlaceConductor
variable {p : ℕ} [Fact p.Prime]

structure EmbeddingWithPlace (p : ℕ) [Fact p.Prime] where
  j : Qb →+* Ql p
  P : Ideal Zb
  max : P.IsMaximal
  mem : (p : Zb) ∈ P
  ind : Ind j P

theorem nonempty_JP (p : ℕ) [Fact p.Prime] : Nonempty (EmbeddingWithPlace p) := by
  let j : Qb →+* Ql p := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql p)).toRingHom
  obtain ⟨P, hm, hp, hi⟩ := (trans p).ind j
  exact ⟨⟨j, P, hm, hp, hi⟩⟩

def jp (p : ℕ) [Fact p.Prime] : EmbeddingWithPlace p := Classical.choice (nonempty_JP p)

theorem localSubgroup_bot_eq_top₂ : localGaloisComap (jp p).j ⊥ (jp p).P = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  show res (jp p).j g ∈ loc ⊥ (jp p).P
  refine ⟨?_, ?_⟩
  · rw [← (trans p).range (jp p).P (jp p).j (jp p).ind]; exact ⟨g, rfl⟩
  · show _ ∈ (⊥ : Fld).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]; trivial

theorem ex_k (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    ∃ k : Fld, FiniteDimensional ℚ k ∧ localGaloisComap (jp p).j k (jp p).P = H := by
  obtain ⟨k, -, hk, e⟩ := (trans p).exact (jp p).P (jp p).j ⊥ (jp p).ind inferInstance H
    (localSubgroup_bot_eq_top₂ (p := p) ▸ le_top) hH
  exact ⟨k, hk, e⟩

theorem ex_k' (H : Subgroup (Γ p)) : ∃ k : Fld, FiniteDimensional ℚ k ∧
    (IsOpen (H : Set (Γ p)) → localGaloisComap (jp p).j k (jp p).P = H) := by
  by_cases h : IsOpen (H : Set (Γ p))
  · obtain ⟨k, a, b⟩ := ex_k H h; exact ⟨k, a, fun _ => b⟩
  · exact ⟨⊥, inferInstance, fun h' => (h h').elim⟩

def kOf (H : Subgroup (Γ p)) : Fld := (ex_k' H).choose

theorem kOf_fd (H : Subgroup (Γ p)) : FiniteDimensional ℚ (kOf H) := (ex_k' H).choose_spec.1

theorem kOf_spec {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) : localGaloisComap (jp p).j (kOf H) (jp p).P = H :=
  (ex_k' H).choose_spec.2 hH

def pt (H : Subgroup (Γ p)) : WeilDeligneTheory.Pt := WeilDeligneTheory.ptP (kOf H) (kOf_fd H) (jp p).P (jp p).max

theorem pt_k (H : Subgroup (Γ p)) : (pt H).k = kOf H := rfl
theorem pt_P (H : Subgroup (Γ p)) : (pt H).P = (jp p).P := rfl

def pre (g : CharactersWithLocalConditions.G) : Γ p := if h : ∃ γ, res (jp p).j γ = g then h.choose else 1

theorem res_pre {g : CharactersWithLocalConditions.G} (h : g ∈ Dec (jp p).P) : res (jp p).j (pre (p := p) g) = g := by
  rw [← (trans p).range (jp p).P (jp p).j (jp p).ind] at h
  have h' : ∃ γ, res (jp p).j γ = g := h
  unfold pre; rw [dif_pos h']; exact h'.choose_spec

theorem pre_res (γ : Γ p) : pre (p := p) (res (jp p).j γ) = γ :=
  ((trans p).inj (jp p).j).1 (res_pre (by
    rw [← (trans p).range (jp p).P (jp p).j (jp p).ind]; exact ⟨γ, rfl⟩))

theorem pre_mul {a b : CharactersWithLocalConditions.G} (ha : a ∈ Dec (jp p).P) (hb : b ∈ Dec (jp p).P) :
    pre (p := p) (a * b) = pre a * pre b := by
  conv_lhs => rw [← res_pre (p := p) ha, ← res_pre (p := p) hb, ← map_mul, pre_res]

theorem mem_of_D {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {g : CharactersWithLocalConditions.G} (hg : g ∈ (pt H).D) :
    pre (p := p) g ∈ H := by
  rw [← kOf_spec hH]
  show res _ (pre g) ∈ loc (kOf H) (jp p).P
  rw [res_pre hg.1]; exact hg

theorem W_le_D (x : WeilDeligneTheory.Pt) : x.W ≤ x.D := (WeilDeligneTheory.weil.le x).2

theorem D_le_Dec (x : WeilDeligneTheory.Pt) : x.D ≤ Dec x.P := fun _ h => h.1

theorem pre_one : pre (p := p) 1 = 1 := by
  have := pre_res (p := p) 1; rwa [map_one] at this

variable {H : Subgroup (Γ p)}

def weilGroupCharacter (hH : IsOpen (H : Set (Γ p))) (ψ : H →* ℂˣ) : (pt H).W →* ℂˣ where
  toFun w := ψ ⟨pre w, mem_of_D hH (W_le_D (pt H) w.2)⟩
  map_one' := by
    refine (congrArg ψ (Subtype.ext ?_)).trans (map_one ψ)
    exact pre_one (p := p)
  map_mul' a b := by
    refine (congrArg ψ (Subtype.ext ?_)).trans (map_mul ψ _ _)
    exact pre_mul (p := p) (D_le_Dec (pt H) (W_le_D (pt H) a.2)) (D_le_Dec (pt H) (W_le_D (pt H) b.2))

theorem weilGroupCharacter_apply (hH : IsOpen (H : Set (Γ p))) (ψ : H →* ℂˣ) (w : (pt H).W) :
    weilGroupCharacter hH ψ w = ψ ⟨pre w, mem_of_D hH (W_le_D (pt H) w.2)⟩ := rfl

def weilGroupCharacterRep (hH : IsOpen (H : Set (Γ p))) (ψ : H →* ℂˣ) : (pt H).W →* WeilDeligneTheory.Mat 1 ℂ :=
  (Matrix.scalar (Fin 1) : ℂ →+* WeilDeligneTheory.Mat 1 ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp (weilGroupCharacter hH ψ))

theorem smooth (hH : IsOpen (H : Set (Γ p))) (ψ : H →* ℂˣ) (hψ : OpK ψ) : WeilDeligneTheory.Smooth (weilGroupCharacterRep hH ψ) := by
  obtain ⟨U, hU, hUH, h1⟩ := hψ
  obtain ⟨k', hk, fd', hle⟩ := ((trans p).op (jp p).P (jp p).j (kOf H) (jp p).ind (kOf_fd H)).2.2 U hU
  refine ⟨k', fd', fun g _ hg => ?_⟩
  have hD := W_le_D (pt H) g.2
  have hm : pre (p := p) (g : CharactersWithLocalConditions.G) ∈ U := by
    apply hle
    show res _ (pre _) ∈ loc k' (jp p).P
    rw [res_pre hD.1]; exact ⟨hD.1, hg⟩
  have : weilGroupCharacter hH ψ g = 1 := h1 ⟨_, mem_of_D hH hD⟩ hm
  simp [weilGroupCharacterRep, this]

theorem ex_chi (hH : IsOpen (H : Set (Γ p))) (ψ : H →* ℂˣ) (hψ : OpK ψ) :
    ∃ χ : (pt H).Kˣ →* ℂˣ, Continuous χ ∧ ∀ w : (pt H).W, χ (WeilDeligneTheory.weilReciprocityMap (pt H) w) = weilGroupCharacter hH ψ w := by
  have hc : WeilDeligneTheory.IsCh (pt H).k (pt H).P 1 (WeilDeligneTheory.ch (weilGroupCharacterRep hH ψ)) := ⟨_, smooth hH ψ hψ, rfl⟩
  obtain ⟨χ, hχ, e⟩ := ((WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).ch1 (pt H) _).1 hc
  refine ⟨χ, hχ, fun w => Units.ext ?_⟩
  have := congrFun e (w : CharactersWithLocalConditions.G)
  simp only [WeilDeligneTheory.ch, WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos w.2] at this
  simpa [weilGroupCharacterRep, Matrix.trace_fin_one] using this.symm

def chi (ψ : H →* ℂˣ) : (pt H).Kˣ →* ℂˣ :=
  if h : IsOpen (H : Set (Γ p)) ∧ OpK ψ then (ex_chi h.1 ψ h.2).choose else 1

theorem chi_cont (ψ : H →* ℂˣ) : Continuous (chi ψ) := by
  unfold chi; split_ifs with h
  · exact (ex_chi h.1 ψ h.2).choose_spec.1
  · exact continuous_const

theorem chi_rec (hH : IsOpen (H : Set (Γ p))) {ψ : H →* ℂˣ} (hψ : OpK ψ) (w : (pt H).W) :
    chi ψ (WeilDeligneTheory.weilReciprocityMap (pt H) w) = weilGroupCharacter hH ψ w := by
  unfold chi; rw [dif_pos ⟨hH, hψ⟩]; exact (ex_chi hH ψ hψ).choose_spec.2 w

theorem unit_rec (x : WeilDeligneTheory.Pt) (u : x.Kˣ) (hu : Valued.v (u : x.K) = 1) :
    ∃ w : x.W, (w : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P ∧ WeilDeligneTheory.weilReciprocityMap x w = u := by
  obtain ⟨w, rfl⟩ := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).surj x u
  refine ⟨w, ?_, rfl⟩
  have h := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).val x w
  rw [hu, ← WithZero.exp_zero] at h
  exact ((WeilDeligneTheory.weil.ker x w w.2).1.1 (WithZero.exp_injective h).symm)

theorem rec_unit (x : WeilDeligneTheory.Pt) (w : x.W) (hw : (w : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) :
    Valued.v (WeilDeligneTheory.weilReciprocityMap x w : x.K) = 1 := by
  rw [(WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).val x w, (WeilDeligneTheory.weil.ker x w w.2).1.2 hw, WithZero.exp_zero]

theorem cond_congr {x : WeilDeligneTheory.Pt} {χ χ' : x.Kˣ →* ℂˣ} (h : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → χ u = χ' u) :
    WeilDeligneTheory.cond x χ = WeilDeligneTheory.cond x χ' := by
  unfold WeilDeligneTheory.cond; congr 1; ext m
  exact forall_congr' fun u => imp_congr_right fun hu => imp_congr_right fun _ => by rw [h u hu]

end PhiModuleTheory.X.FixedPlaceConductor
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace PhiModuleTheory.X.ArtinConductorMul
open PhiModuleTheory.X.FixedPlaceConductor
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)}

theorem hasOpenKernel_mul {ψ φ : H →* ℂˣ} (a : OpK ψ) (b : OpK φ) : OpK (ψ * φ) := by
  obtain ⟨U, hU, hUH, h1⟩ := a
  obtain ⟨V, hV, hVH, h2⟩ := b
  refine ⟨U ⊓ V, hU.inter hV, inf_le_left.trans hUH, fun g hg => ?_⟩
  rw [MonoidHom.mul_apply, h1 g hg.1, h2 g hg.2, one_mul]

theorem hasOpenKernel_inv {ψ : H →* ℂˣ} (a : OpK ψ) : OpK ψ⁻¹ := by
  obtain ⟨U, hU, hUH, h1⟩ := a
  exact ⟨U, hU, hUH, fun g hg => by rw [MonoidHom.inv_apply, h1 g hg, inv_one]⟩

theorem hasOpenKernel_pow {ψ : H →* ℂˣ} (a : OpK ψ) (n : ℕ) : OpK (ψ ^ n) := by
  obtain ⟨U, hU, hUH, h1⟩ := a
  exact ⟨U, hU, hUH, fun g hg => by rw [MonoidHom.pow_apply, h1 g hg, one_pow]⟩

theorem hasOpenKernel_one (hH : IsOpen (H : Set (Γ p))) : OpK (1 : H →* ℂˣ) := ⟨H, hH, le_rfl, fun _ _ => rfl⟩

theorem chi_unit (hH : IsOpen (H : Set (Γ p))) {ψ : H →* ℂˣ} (hψ : OpK ψ) {u : (pt H).Kˣ}
    (hu : Valued.v (u : (pt H).K) = 1) :
    ∃ w : (pt H).W, (w : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup (pt H).k (pt H).P ∧ WeilDeligneTheory.weilReciprocityMap (pt H) w = u ∧ chi ψ u = weilGroupCharacter hH ψ w := by
  obtain ⟨w, hw, rfl⟩ := unit_rec (pt H) u hu
  exact ⟨w, hw, rfl, chi_rec hH hψ w⟩

theorem chi_mul_u (hH : IsOpen (H : Set (Γ p))) {ψ φ : H →* ℂˣ} (a : OpK ψ) (b : OpK φ) (u : (pt H).Kˣ)
    (hu : Valued.v (u : (pt H).K) = 1) : chi (ψ * φ) u = (chi ψ * chi φ) u := by
  obtain ⟨w, -, rfl, -⟩ := chi_unit hH a hu
  rw [MonoidHom.mul_apply, chi_rec hH a, chi_rec hH b, chi_rec hH (hasOpenKernel_mul a b)]; rfl

theorem chi_inv_u (hH : IsOpen (H : Set (Γ p))) {ψ : H →* ℂˣ} (a : OpK ψ) (u : (pt H).Kˣ)
    (hu : Valued.v (u : (pt H).K) = 1) : chi ψ⁻¹ u = (chi ψ)⁻¹ u := by
  obtain ⟨w, -, rfl, -⟩ := chi_unit hH a hu
  rw [MonoidHom.inv_apply, chi_rec hH a, chi_rec hH (hasOpenKernel_inv a)]; rfl

theorem chi_pow_u (hH : IsOpen (H : Set (Γ p))) {ψ : H →* ℂˣ} (a : OpK ψ) (n : ℕ) (u : (pt H).Kˣ)
    (hu : Valued.v (u : (pt H).K) = 1) : chi (ψ ^ n) u = (chi ψ ^ n) u := by
  obtain ⟨w, -, rfl, -⟩ := chi_unit hH a hu
  rw [MonoidHom.pow_apply, chi_rec hH a, chi_rec hH (hasOpenKernel_pow a n)]; rfl

theorem chi_one_u (hH : IsOpen (H : Set (Γ p))) (u : (pt H).Kˣ)
    (hu : Valued.v (u : (pt H).K) = 1) : chi (1 : H →* ℂˣ) u = (1 : (pt H).Kˣ →* ℂˣ) u := by
  obtain ⟨w, -, rfl, -⟩ := chi_unit hH (hasOpenKernel_one hH) hu
  rw [chi_rec hH (hasOpenKernel_one hH)]; rfl

section
variable {x : WeilDeligneTheory.Pt}

theorem cond_one' : WeilDeligneTheory.cond x 1 = 0 := Nat.le_zero.1 (Nat.sInf_le fun _ _ _ => rfl)

theorem cond_mul_le {χ χ' : x.Kˣ →* ℂˣ} (h : Continuous χ) (h' : Continuous χ') :
    WeilDeligneTheory.cond x (χ * χ') ≤ max (WeilDeligneTheory.cond x χ) (WeilDeligneTheory.cond x χ') :=
  ClassFieldsTheory.D.cond_le fun u hu => by
    rw [MonoidHom.mul_apply, ClassFieldsTheory.D.cond_spec h u (ClassFieldsTheory.D.principalUnits_mono (by simp) hu),
      ClassFieldsTheory.D.cond_spec h' u (ClassFieldsTheory.D.principalUnits_mono (by simp) hu), one_mul]

theorem cond_inv' {χ : x.Kˣ →* ℂˣ} (h : Continuous χ) : WeilDeligneTheory.cond x χ⁻¹ = WeilDeligneTheory.cond x χ := by
  have h' : Continuous (χ⁻¹ : x.Kˣ →* ℂˣ) := by
    show Continuous fun u => (χ u)⁻¹
    exact h.inv
  refine le_antisymm (ClassFieldsTheory.D.cond_le fun u hu => ?_) (ClassFieldsTheory.D.cond_le fun u hu => ?_)
  · rw [MonoidHom.inv_apply, ClassFieldsTheory.D.cond_spec h u hu, inv_one]
  · have := ClassFieldsTheory.D.cond_spec h' u hu
    rwa [MonoidHom.inv_apply, inv_eq_one] at this
end

def aC (H : Subgroup (Γ p)) (ψ : H →* ℂˣ) : ℕ := WeilDeligneTheory.cond (pt H) (chi ψ)

theorem aC_one (hH : IsOpen (H : Set (Γ p))) : aC H 1 = 0 := by
  unfold aC; rw [cond_congr (chi_one_u hH), cond_one']

theorem aC_mul (hH : IsOpen (H : Set (Γ p))) {ψ φ : H →* ℂˣ} (a : OpK ψ) (b : OpK φ) :
    aC H (ψ * φ) ≤ max (aC H ψ) (aC H φ) := by
  unfold aC; rw [cond_congr (chi_mul_u hH a b)]; exact cond_mul_le (chi_cont _) (chi_cont _)

theorem aC_inv (hH : IsOpen (H : Set (Γ p))) {ψ : H →* ℂˣ} (a : OpK ψ) : aC H ψ⁻¹ = aC H ψ := by
  unfold aC; rw [cond_congr (chi_inv_u hH a)]; exact cond_inv' (chi_cont _)

end PhiModuleTheory.X.ArtinConductorMul
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge IsDedekindDomain WithZero

noncomputable section
namespace PhiModuleTheory.X.WildConductorPower
variable {p : ℕ} [Fact p.Prime]

theorem le_exp_neg_one {a : WithZero (Multiplicative ℤ)} (h : a < 1) : a ≤ exp (-1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  · rw [← exp_log h0] at h ⊢
    rw [← exp_zero, exp_lt_exp] at h
    exact exp_le_exp.2 (by omega)

theorem v_nat_le (x : WeilDeligneTheory.Pt) (n : ℕ) : Valued.v (n : x.K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

theorem v_lt_one_of_nonunit {x : WeilDeligneTheory.Pt} (r : ClassFieldsTheory.LT.O x) (h : ¬ IsUnit r) : Valued.v (ClassFieldsTheory.LT.inO x r) < 1 :=
  lt_of_le_of_ne (ClassFieldsTheory.LT.valued_integerInclusion_le_one r) fun e => h (ClassFieldsTheory.LT.unit_iff.2 e)

theorem unit_pow_q (x : WeilDeligneTheory.Pt) (u : x.K) (hu : Valued.v u = 1) :
    Valued.v (u ^ (x.q - 1) - 1) ≤ exp (-1) := by
  obtain ⟨r, rfl⟩ := ClassFieldsTheory.LT.exO (x := x) hu.le
  have hr : IsUnit r := ClassFieldsTheory.LT.unit_iff.2 hu
  have hq : Nat.card (IsLocalRing.ResidueField (ClassFieldsTheory.LT.O x)) = x.q := ClassFieldsTheory.LT.card_q x
  have : Finite (IsLocalRing.ResidueField (ClassFieldsTheory.LT.O x)) :=
    Nat.finite_of_card_ne_zero (by rw [hq]; have := ClassFieldsTheory.LT.two_le x; omega)
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (ClassFieldsTheory.LT.O x))
  have h0 : IsLocalRing.residue (ClassFieldsTheory.LT.O x) r ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff]; exact fun h => h hr
  have h1 := FiniteField.pow_card_sub_one_eq_one _ h0
  rw [← Nat.card_eq_fintype_card, hq, ← map_pow, ← sub_eq_zero, ← map_one (IsLocalRing.residue _),
    ← map_sub, IsLocalRing.residue_eq_zero_iff] at h1
  have := v_lt_one_of_nonunit _ h1
  rw [map_sub, map_pow, map_one] at this
  exact le_exp_neg_one this

theorem v_p_lt (x : WeilDeligneTheory.Pt) (hp : (p : Zb) ∈ x.P) : Valued.v (p : x.K) < 1 := by
  have hm : (p : 𝓞 x.k) ∈ x.v.asIdeal := by
    rw [← x.ov, Ideal.mem_comap]; simpa using hp
  have := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := x.k) x.v (p : 𝓞 x.k)).2 hm
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation] at this
  simpa using this

theorem p_dvd_q (x : WeilDeligneTheory.Pt) (hp : (p : Zb) ∈ x.P) : p ∣ x.q := by
  have hq : Nat.card (IsLocalRing.ResidueField (ClassFieldsTheory.LT.O x)) = x.q := ClassFieldsTheory.LT.card_q x
  have : Finite (IsLocalRing.ResidueField (ClassFieldsTheory.LT.O x)) :=
    Nat.finite_of_card_ne_zero (by rw [hq]; have := ClassFieldsTheory.LT.two_le x; omega)
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (ClassFieldsTheory.LT.O x))
  have hc : CharP (IsLocalRing.ResidueField (ClassFieldsTheory.LT.O x)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (IsLocalRing.residue _),
      IsLocalRing.residue_eq_zero_iff]
    intro h
    have := (ClassFieldsTheory.LT.unit_iff.1 h)
    rw [map_natCast] at this
    exact (v_p_lt x hp).ne this
  obtain ⟨n, -, e⟩ := FiniteField.card (IsLocalRing.ResidueField (ClassFieldsTheory.LT.O x)) p
  rw [← hq, Nat.card_eq_fintype_card, e]
  exact dvd_pow_self p n.ne_zero

theorem pow_le_self' {a : WithZero (Multiplicative ℤ)} (h : a ≤ 1) (n : ℕ) : a ^ (n + 1) ≤ a := by
  rw [pow_succ']
  exact mul_le_of_le_one_right' (pow_le_one' h n)

theorem binom (x : WeilDeligneTheory.Pt) {y : x.K} {m e : ℕ} (hy : Valued.v y ≤ exp (-(m : ℤ)))
    (he : Valued.v (p : x.K) ≤ exp (-(e : ℤ))) :
    Valued.v ((1 + y) ^ p - 1) ≤ exp (-((min (p * m) (m + e) : ℕ) : ℤ)) := by
  have hy1 : Valued.v y ≤ 1 := hy.trans (by rw [← exp_zero, exp_le_exp]; omega)
  rw [add_comm, add_pow, Finset.sum_range_succ', pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one,
    mul_one, mul_one, add_sub_cancel_right]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [one_pow, mul_one, map_mul, map_pow]
  rcases Nat.lt_or_ge (i + 1) p with h | h
  · obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega) h
    rw [hc, Nat.cast_mul, map_mul]
    calc Valued.v y ^ (i + 1) * (Valued.v (p : x.K) * Valued.v (c : x.K))
        ≤ exp (-(m : ℤ)) * (exp (-(e : ℤ)) * 1) :=
          mul_le_mul' ((pow_le_self' hy1 i).trans hy) (mul_le_mul' he (v_nat_le x c))
      _ ≤ _ := by rw [mul_one, ← exp_add, exp_le_exp]; push_cast; omega
  · have hi' : i + 1 = p := by omega
    rw [hi', Nat.choose_self, Nat.cast_one, map_one, mul_one]
    calc Valued.v y ^ p ≤ exp (-(m : ℤ)) ^ p := pow_le_pow_left' hy p
      _ ≤ _ := by
        rw [← exp_nsmul, exp_le_exp, smul_neg, nsmul_eq_mul]
        exact neg_le_neg (by exact_mod_cast Nat.min_le_left _ _)

section
variable {x : WeilDeligneTheory.Pt}

theorem cond_wild {χ : x.Kˣ →* ℂˣ} (hc : Continuous χ) (hp : (p : Zb) ∈ x.P) (k : ℕ)
    (hk : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → χ u ^ p ^ k = 1)
    (hn : ∃ u : x.Kˣ, Valued.v (u : x.K) = 1 ∧ χ u ≠ 1) : 2 ≤ WeilDeligneTheory.cond x χ := by
  by_contra hlt
  obtain ⟨u, hu, hχ⟩ := hn
  have hq2 := ClassFieldsTheory.LT.two_le x
  have hcop : Nat.Coprime (x.q - 1) (p ^ k) := by
    refine Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_))
    intro d
    have := Nat.dvd_sub (p_dvd_q x hp) d
    rw [show x.q - (x.q - 1) = 1 by omega] at this
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 this)
  have h1 : χ u ^ (x.q - 1) = 1 := by
    rw [← map_pow]
    refine ClassFieldsTheory.D.cond_spec hc _ (ClassFieldsTheory.D.principalUnits_mono (show -(1 : ℤ) ≤ -(WeilDeligneTheory.cond x χ : ℤ) by omega) ?_)
    refine ⟨by rw [Units.val_pow_eq_pow_val, map_pow, hu, one_pow], ?_⟩
    rw [Units.val_pow_eq_pow_val]; exact unit_pow_q x _ hu
  have := pow_gcd_eq_one.2 ⟨h1, hk u hu⟩
  rw [hcop, pow_one] at this
  exact hχ this

theorem cond_pow {χ : x.Kˣ →* ℂˣ} (hc : Continuous χ) {e v : ℕ} (he : Valued.v (p : x.K) ≤ exp (-(e : ℤ)))
    (h : WeilDeligneTheory.cond x (χ ^ p) = v + 1) : min (p * v) (v + e) + 1 ≤ WeilDeligneTheory.cond x χ := by
  by_contra hlt
  have : WeilDeligneTheory.cond x (χ ^ p) ≤ v := ClassFieldsTheory.D.cond_le fun u hu => by
    rw [MonoidHom.pow_apply, ← map_pow]
    refine ClassFieldsTheory.D.cond_spec hc _ (ClassFieldsTheory.D.principalUnits_mono (show -((min (p * v) (v + e) : ℕ) : ℤ) ≤ -(WeilDeligneTheory.cond x χ : ℤ) by omega) ?_)
    refine ⟨by rw [Units.val_pow_eq_pow_val, map_pow, hu.1, one_pow], ?_⟩
    have := binom (p := p) x (y := (u : x.K) - 1) hu.2 he
    rwa [add_sub_cancel, ← Units.val_pow_eq_pow_val] at this
  omega
end

end PhiModuleTheory.X.WildConductorPower
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge IsDedekindDomain WithZero

noncomputable section
namespace PhiModuleTheory.X.LocalInertiaSubgroup
open PhiModuleTheory.X.FixedPlaceConductor
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def LocalInertiaSubgroup₂ : Subgroup (Γ p) := (Ine (jp p).P).comap (res (jp p).j)

theorem mem_Iner_iff_deg {g : Γ p} : g ∈ LocalInertiaSubgroup₂ p ↔ Deg g 0 0 := (trans p).ine (jp p).P (jp p).j g (jp p).ind

def eR (H : Subgroup (Γ p)) : ℕ := H.relIndex (LocalInertiaSubgroup₂ p)

theorem ram_idx (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] :
    (P.under (𝓞 k)).ramificationIdx (𝓞 ℚ) = (Gal k).relIndex (Ine P) := by
  have : GaloisFixingSubgroupOfAlgebra ℚ = ⊤ := eq_top_iff.2 fun g _ x => g.commutes x
  rw [WeilDeligneTheory.ram_eq ℚ k P, this, inf_top_eq, galoisFixingSubgroupOfAlgebra_eq_gal]

theorem ramificationIndex_eq_relIndex_inertia {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    eR H = (Gal (kOf H)).relIndex (Ine (jp p).P) := by
  unfold eR LocalInertiaSubgroup₂
  conv_lhs => rw [← kOf_spec hH]
  rw [localGaloisComap, Subgroup.relIndex_comap, Subgroup.map_comap_eq, (trans p).range (jp p).P (jp p).j (jp p).ind,
    inf_eq_right.2 (Ine_le_Dec _)]
  unfold Subgroup.relIndex; congr 1; ext g
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  exact ⟨fun h => h.2, fun h => ⟨Ine_le_Dec _ g.2, h⟩⟩

theorem under_eq (P : Ideal Zb) [P.IsMaximal] (hp : (p : Zb) ∈ P) :
    P.under (𝓞 ℚ) = Ideal.span {(p : 𝓞 ℚ)} := by
  have hm : (Ideal.span {(p : 𝓞 ℚ)}).IsMaximal := by
    have e : Ideal.span {(p : 𝓞 ℚ)} = (Ideal.span {(p : ℤ)}).map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [e]
    have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).2
        (Nat.prime_iff_prime_int.1 Fact.out)).isMaximal (by simpa using (Fact.out : p.Prime).ne_zero)
    exact Ideal.map_isMaximal_of_equiv _
  refine (hm.eq_of_le (Ideal.IsMaximal.under _ P).ne_top ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff]
  simpa [Ideal.mem_comap] using hp

theorem v_p {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    Valued.v (p : (pt H).K) = exp (-(eR H : ℤ)) := by
  have := (jp p).max
  haveI : IsScalarTower ℚ (pt H).k Qb := inferInstance
  have hq : ((jp p).P.under (𝓞 ℚ)).IsMaximal := Ideal.IsMaximal.under _ _
  let v0 : HeightOneSpectrum (𝓞 ℚ) := ⟨(jp p).P.under (𝓞 ℚ), hq.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hq (NumberField.RingOfIntegers.not_isField _)⟩
  have hov : (pt H).v.asIdeal = (jp p).P.under (𝓞 (pt H).k) := (pt H).ov.symm
  haveI : (pt H).v.asIdeal.LiesOver v0.asIdeal := ⟨by rw [hov]; exact (Ideal.under_under _).symm⟩
  have h1 := HeightOneSpectrum.intValuation_liesOver (A := 𝓞 ℚ) (B := 𝓞 (pt H).k) v0 (pt H).v (p : 𝓞 ℚ)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v0.ne_bot, hov, ram_idx, show (Gal (pt H).k).relIndex (Ine (jp p).P) = eR H from (ramificationIndex_eq_relIndex_inertia hH).symm,
    HeightOneSpectrum.intValuation_singleton v0 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      (under_eq _ (jp p).mem), map_natCast, ← exp_nsmul] at h1
  have h2 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := (pt H).k) (pt H).v (p : 𝓞 (pt H).k)
  rw [HeightOneSpectrum.valuation_of_algebraMap, ← h1] at h2
  rw [← map_natCast (algebraMap (𝓞 (pt H).k) (pt H).K) p]
  refine h2.trans ?_
  congr 1; simp

end PhiModuleTheory.X.LocalInertiaSubgroup
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge IsDedekindDomain WithZero

noncomputable section
namespace PhiModuleTheory.X.WildArtinConductor
open PhiModuleTheory.X.FixedPlaceConductor PhiModuleTheory.X.ArtinConductorMul PhiModuleTheory.X.WildConductorPower PhiModuleTheory.X.LocalInertiaSubgroup
variable {p : ℕ} [Fact p.Prime]

theorem eR_pos_of_isOpen (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) : 0 < eR H := by
  rw [ramificationIndex_eq_relIndex_inertia hH]
  have := kOf_fd H
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional (kOf H)
  have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := Gal (kOf H)) (K := Ine (jp p).P)
  exact Nat.pos_of_ne_zero Subgroup.relIndex_ne_zero

theorem eR_eq_of_inertia_mem_iff (G G' : Subgroup (Γ p)) (h : ∀ g, Deg g 0 0 → (g ∈ G ↔ g ∈ G')) : eR G = eR G' := by
  unfold eR Subgroup.relIndex; congr 1; ext g
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  exact h _ (mem_Iner_iff_deg.1 g.2)

theorem eR_eq_relIndex_mul (G' G : Subgroup (Γ p)) (h : IsTotallyRamifiedOpenSubgroup G' G) : eR G' = G'.relIndex G * eR G := by
  have e1 := Subgroup.relIndex_inf_mul_relIndex G' G (LocalInertiaSubgroup₂ p)
  rw [inf_eq_left.2 h.2.1] at e1
  have e2 : G'.relIndex G = G'.relIndex (G ⊓ LocalInertiaSubgroup₂ p) := WeilDeligneTheory.relIndex_eq_of_mul inf_le_left fun g hg => by
    obtain ⟨i, hi, hd, hm⟩ := h.2.2 g hg
    exact ⟨i, ⟨hi, mem_Iner_iff_deg.2 hd⟩, hm⟩
  unfold eR; rw [e2, e1]

theorem isOpen_of_hasOpenKernel {H : Subgroup (Γ p)} {ψ : H →* ℂˣ} (h : OpK ψ) : IsOpen (H : Set (Γ p)) := by
  obtain ⟨U, hU, hUH, -⟩ := h
  exact Subgroup.isOpen_mono hUH hU

theorem aC_wild (G : Subgroup (Γ p)) (ψ : G →* ℂˣ) (k : ℕ) (hψ : OpK ψ) (h1 : ψ ^ p ^ k = 1)
    (h2 : ∃ g : G, Deg g.1 0 0 ∧ ψ g ≠ 1) : 2 ≤ aC G ψ := by
  have hG := isOpen_of_hasOpenKernel hψ
  refine cond_wild (chi_cont ψ) (jp p).mem k (fun u hu => ?_) ?_
  · have := chi_pow_u hG hψ (p ^ k) u hu
    rw [h1, chi_one_u hG u hu, MonoidHom.pow_apply] at this
    exact this.symm
  · obtain ⟨g, hd, hg⟩ := h2
    have hl : res (jp p).j g.1 ∈ loc (kOf G) (jp p).P := by
      have h' : (g : Γ p) ∈ ((localGaloisComap (jp p).j (kOf G) (jp p).P : Subgroup (Γ p)) : Set (Γ p)) := by
        rw [kOf_spec hG]; exact g.2
      exact h'
    have hI : res (jp p).j g.1 ∈ WeilDeligneTheory.LocalInertiaGroup (pt G).k (pt G).P :=
      ⟨((trans p).ine (jp p).P (jp p).j g.1 (jp p).ind).2 hd, hl.2⟩
    let w : (pt G).W := ⟨_, (WeilDeligneTheory.weil.le (pt G)).1 hI⟩
    refine ⟨WeilDeligneTheory.weilReciprocityMap (pt G) w, rec_unit (pt G) w hI, ?_⟩
    rw [chi_rec hG hψ, weilGroupCharacter_apply]
    convert hg
    exact pre_res _

theorem aC_pow (G : Subgroup (Γ p)) (ψ : G →* ℂˣ) (v : ℕ) (hψ : OpK ψ) (h : aC G (ψ ^ p) = v + 1) :
    min (p * v) (v + eR G) + 1 ≤ aC G ψ := by
  have hG := isOpen_of_hasOpenKernel hψ
  unfold aC at h ⊢
  rw [cond_congr (chi_pow_u hG hψ p)] at h
  exact cond_pow (chi_cont ψ) (le_of_eq (v_p hG)) h

end PhiModuleTheory.X.WildArtinConductor
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge IsDedekindDomain WithZero

noncomputable section
namespace PhiModuleTheory.X.RamificationData
open PhiModuleTheory.X.FixedPlaceConductor PhiModuleTheory.X.ArtinConductorMul PhiModuleTheory.X.LocalInertiaSubgroup PhiModuleTheory.X.WildArtinConductor

variable (p : ℕ) [Fact p.Prime]

def ConductorRestrictionFormula : Prop := ∀ (G' G : Subgroup (Γ p)) (h : IsTotallyRamifiedOpenSubgroup G' G) (X : Finset (G →* ℂˣ)) (ψ : G →* ℂˣ),
  IsDual G' G X → OpK ψ →
  aC G' (ψ.comp (Subgroup.inclusion h.2.1)) + ∑ χ ∈ X, aC G χ = ∑ χ ∈ X, aC G (ψ * χ)

def TrA : Prop := ∀ (G' G : Subgroup (Γ p)) (X : Finset (G →* ℂˣ)) (s : Finset (Γ p)) (z : Qp p) (j e : ℕ),
  Valued.v (p : (pt G).K) = exp (-(e : ℤ)) → IsTotallyRamifiedOpenSubgroup G' G → IsDual G' G X →
  (∀ g ∈ s, g ∈ G) → (∀ g ∈ G, ∃! x, x ∈ s ∧ x⁻¹ * g ∈ G') → (∀ g ∈ G', g z = z) → ‖z‖ ≤ 1 →
  j * G'.relIndex G ≤ ∑ χ ∈ X, aC G χ → ‖∑ g ∈ s, g z‖ ^ e ≤ ‖(p : Qp p)‖ ^ j

variable {p}

theorem isRam_of (hr : ConductorRestrictionFormula p) (ht : TrA p) : IsRam (p := p) eR aC where
  pos := eR_pos_of_isOpen
  ine := fun G G' _ _ h => eR_eq_of_inertia_mem_iff G G' h
  tot := eR_eq_relIndex_mul
  one := fun _ hG => aC_one hG
  wild := aC_wild
  mul := fun G _ _ a b => aC_mul (isOpen_of_hasOpenKernel a) a b
  inv := fun G _ a => aC_inv (isOpen_of_hasOpenKernel a) a
  pow := fun G ψ v hψ _ h => aC_pow G ψ v hψ h
  res := hr
  tr := fun G' G X s z j hT hD hs hu hz hz1 hj => by
    have hG : IsOpen (G : Set (Γ p)) := Subgroup.isOpen_mono hT.2.1 hT.1
    exact ht G' G X s z j (eR G) (v_p hG) hT hD hs hu hz hz1 hj

theorem ram_of (hr : ConductorRestrictionFormula p) (ht : TrA p) : RamificationDataExist p := ⟨eR, aC, isRam_of hr ht⟩

end PhiModuleTheory.X.RamificationData
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A PolarisedDeformation.GreenbergWilesCohomology.IsPerfectModEll
noncomputable section
namespace PhiModuleTheory.X.TransferReciprocity

section alg
variable {W Q A : Type} [Group W] [Group Q] [Fintype Q] [CommGroup A] (π : W →* Q) {K : Subgroup W}
  [K.FiniteIndex] (hK : ∀ g, g ∈ K ↔ π g = 1) (t : Q → W) (ht : ∀ q, π (t q) = q)
include hK ht

theorem tr_sec (χ : K →* A) (g : W) :
    χ.transfer g = ∏ q, ext1 χ (t q * g * (t (q * π g))⁻¹) := by
  obtain rfl : K = π.ker := Subgroup.ext hK
  let e := QuotientGroup.quotientKerEquivOfSurjective π fun q => ⟨_, ht q⟩
  have he : ∀ a : W, e (a : W ⧸ π.ker) = π a := fun _ => rfl
  have hs : ∀ (a : W) c, e (a • c) = π a * e c := fun a c => by
    induction c using QuotientGroup.induction_on with
    | H b =>
      show e ((a * b : W) : W ⧸ π.ker) = _
      rw [he, he, map_mul]
  rw [tr_formula χ (fun c => (t (e c)⁻¹)⁻¹) fun c => e.injective (by rw [he, map_inv, ht, inv_inv])]
  let _ := π.ker.fintypeQuotientOfFiniteIndex
  simp only []
  refine Fintype.prod_equiv (e.toEquiv.trans (Equiv.inv Q)) _ _ fun c => ?_
  rw [hs]
  simp [mul_assoc]

theorem tr_res (φ : W →* A) (g : W) : (φ.comp K.subtype).transfer g = φ g ^ Fintype.card Q := by
  rw [tr_sec π hK t ht]
  have : ∀ q, ext1 (φ.comp K.subtype) (t q * g * (t (q * π g))⁻¹) = φ g * (φ (t q) * (φ (t (q * π g)))⁻¹) :=
    fun q => by
      rw [ext1_of _ ((hK _).2 (by simp [ht])), MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul, map_mul, map_inv]
      ac_rfl
  simp only [this, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [show ∏ q, φ (t (q * π g)) = ∏ q, φ (t q) from Equiv.prod_comp (Equiv.mulRight (π g)) fun q => φ (t q)]
  simp
end alg

variable {x y : Pt}

theorem W_le (le : x.IsLocalExtension y) : y.W ≤ x.W := by rw [(weil.sub _ _ le).1]; exact inf_le_left

def recY (le : x.IsLocalExtension y) : y.W.subgroupOf x.W →* y.Kˣ :=
  (weilReciprocityMap y).comp (Subgroup.subgroupOfEquivOfLe (W_le le)).toMonoidHom

theorem subgroupReciprocity_eq_localReciprocity (le : x.IsLocalExtension y) (n : y.W.subgroupOf x.W) (w : y.W) (e : (w : G) = (n : x.W)) :
    recY le n = weilReciprocityMap y w := congrArg (weilReciprocityMap y) (Subtype.ext e.symm)

theorem subgroupReciprocity_surjective (le : x.IsLocalExtension y) : Function.Surjective (recY le) :=
  (rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity y).comp (Subgroup.subgroupOfEquivOfLe (W_le le)).surjective

theorem localReciprocity_eq_one_of_subgroupReciprocity_eq_one (le : x.IsLocalExtension y) (n : y.W.subgroupOf x.W) (h : recY le n = 1) : weilReciprocityMap x n = 1 := by
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.ext x y le).exists
  have hn := rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x y le n ⟨(n : x.W), n.2⟩ rfl
  rw [← subgroupReciprocity_eq_localReciprocity le n _ rfl, h, localNorm_eq₂ le.1 ((isExt_iff le.1).1 hf), Units.val_one] at hn
  exact Units.ext (hn.trans (by let _ := f.toAlgebra; exact map_one _))

theorem recY_tr (le : x.IsLocalExtension y) {f : x.K →+* y.K} (hf : x.IsExt y f) (g : x.W) :
    haveI := ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex le
    (recY le).transfer g = un f (weilReciprocityMap x g) := loc_tr x y le (W_le le) g hf

theorem pow_step (le : x.IsLocalExtension y) {B : Type} [CommGroup B] (φ : x.W →* B)
    (hφ : ∀ n, recY le n = 1 → φ n = 1) {m : ℕ} (hm : 0 < m) {g : x.W} (hg : weilReciprocityMap x g = 1) :
    ∃ w : x.W, φ w ^ m = φ g := by
  obtain ⟨N', fdN', hN'⟩ := rec_small ClassFieldsTheory.classFieldTheory_of_reciprocity (x := y) (pow_open y.v hm)
  have := fdN'
  have := y.fd
  let T : Subgroup B := φ.range.map (powMonoidHom m)
  obtain ⟨η, -, hη⟩ := fac_rec ClassFieldsTheory.classFieldTheory_of_reciprocity (x := x) ((QuotientGroup.mk' T).comp φ) (N' ⊔ y.k) fun h h1 h2 => by
    have hK : (h : G) ∈ Gal y.k := Gal_anti le_sup_right h2
    have hN : (h : G) ∈ Gal N' := Gal_anti le_sup_left h2
    have hY : (h : G) ∈ y.W := by rw [(weil.sub _ _ le).1]; exact ⟨h.2, hK⟩
    obtain ⟨c, hc⟩ := hN' ⟨h, hY⟩ ⟨le.2 ▸ h1.1, hK⟩ hN
    obtain ⟨w, rfl⟩ := subgroupReciprocity_surjective le c
    have h3 := hφ (⟨h, hY⟩ * (w ^ m)⁻¹) (by
      rw [map_mul, map_inv, map_pow, subgroupReciprocity_eq_localReciprocity le _ ⟨h, hY⟩ rfl, ← hc, powMonoidHom_apply, mul_inv_cancel])
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, map_mul, map_inv, map_pow,
      mul_inv_eq_one] at h3
    exact (QuotientGroup.eq_one_iff _).2 ⟨φ w, ⟨w, rfl⟩, h3.symm⟩
  have h1 := hη g
  rw [hg, map_one] at h1
  obtain ⟨_, ⟨w, rfl⟩, e⟩ := (QuotientGroup.eq_one_iff (N := T) (φ g)).1 h1.symm
  exact ⟨w, e⟩

theorem ker_rec (le : x.IsLocalExtension y) {Q : Type} [Group Q] [Fintype Q] (π : x.W →* Q)
    (hK : ∀ g, g ∈ y.W.subgroupOf x.W ↔ π g = 1) (t : Q → x.W) (ht : ∀ q, π (t q) = q)
    {B : Type} [CommGroup B] (φ : x.W →* B) (hφ : ∀ n, recY le n = 1 → φ n = 1) {g : x.W}
    (hg : weilReciprocityMap x g = 1) : φ g = 1 := by
  have := ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex le
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.ext x y le).exists
  let ψ : y.Kˣ →* B := (recY le).liftOfSurjective (subgroupReciprocity_surjective le) ⟨φ.comp (Subgroup.subtype _), fun n hn => hφ n hn⟩
  have hψ : ψ.comp (recY le) = φ.comp (Subgroup.subtype _) := MonoidHom.liftOfRightInverse_comp _ _ _ _
  have pw : ∀ u, weilReciprocityMap x u = 1 → φ u ^ Fintype.card Q = 1 := fun u hu => by
    rw [← tr_res π hK t ht, ← hψ, transfer_map, recY_tr le hf, hu, map_one, map_one]
  obtain ⟨μ, hμ, hμ'⟩ := mu_exp x.v
  have hm : 0 < μ * Fintype.card Q := Nat.mul_pos hμ Fintype.card_pos
  obtain ⟨w, e⟩ := pow_step le (φ.prod (weilReciprocityMap x))
    (fun n hn => Prod.ext (hφ n hn) (localReciprocity_eq_one_of_subgroupReciprocity_eq_one le n hn)) hm hg
  have e1 : φ w ^ (μ * Fintype.card Q) = φ g := congrArg Prod.fst e
  have e2 : weilReciprocityMap x w ^ (μ * Fintype.card Q) = 1 := (congrArg Prod.snd e).trans hg
  rw [← e1, pow_mul, ← map_pow]
  exact pw _ (by rw [map_pow]; exact hμ' _ _ hm e2)

theorem rec_conj (y : Pt) (s : G) (hP : s ∈ Dec y.P) (h1 : ∀ a ∈ y.k, s a ∈ y.k)
    (h2 : ∀ a ∈ y.k, s⁻¹ a ∈ y.k) : ∃ F : y.K →+* y.K, Continuous F ∧
    (∀ a b : y.k, (b : Qb) = s a → F (algebraMap y.k y.K a) = algebraMap y.k y.K b) ∧
    ∀ w w' : y.W, (w' : G) = s * w * s⁻¹ → (weilReciprocityMap y w' : y.K) = F (weilReciprocityMap y w) := by
  let σ : y.k ≃+* y.k :=
    { toFun := fun a => ⟨s a, h1 _ a.2⟩
      invFun := fun a => ⟨s⁻¹ a, h2 _ a.2⟩
      left_inv := fun a => Subtype.ext (s.symm_apply_apply a)
      right_inv := fun a => Subtype.ext (s.apply_symm_apply a)
      map_mul' := fun a b => Subtype.ext (map_mul s a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add s a.1 b.1) }
  obtain ⟨F, hF⟩ := exists_localTransport (x := y) (x' := y) (σ := σ) (s := s) (fun _ => rfl) hP.symm
  refine ⟨F.toRingHom, hF.ex.1, fun a b e => (hF.ex.2 a).trans (congrArg _ (Subtype.ext e.symm)),
    fun w w' e => ?_⟩
  obtain ⟨u, e1, e2⟩ := hF.rc ClassFieldsTheory.classFieldTheory_of_reciprocity w
  rw [show w' = u from Subtype.ext (e.trans e1.symm), e2]
  rfl
end PhiModuleTheory.X.TransferReciprocity
end
end
