import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.HeckeFunctionLevel
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.TowerCohomologyPackage
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
variable {E₀ : Fld} {l : ℕ} [Fact l.Prime] {W : Coh l}

def baseLevelCohomologyData (hW : WeilCoh W) (hC : W.Cris) (L₀ : SmallLevel₂ T) : UnitarySimilitudeShimura.Pack T E₀ l where
  V := fun i => ModuleCat.of ℚ_[l] (TowerCohomology₂ T W i)
  R := fun i => RR hW L₀
  ρ := fun i => rho hW
  hom := fun i => ⟨fun a ha b hb => rho_mul hW L₀ ha hb, rho_one hW L₀⟩
  comm := fun i g _ a => rho_comm hW L₀ g a
  fd := fun i K hK => ShimuraTowerCohomology.fd hW L₀ ⟨K, hK⟩
  top := fun i hi => ShimuraTowerCohomology.top hW L₀ hi
  cont := fun i K hK x hx u => ShimuraTowerCohomology.cont hW L₀ ⟨K, hK⟩ x hx u
  unr := fun K w ψ M v hK hl i g hg x hx => unr' (K := ⟨K, hK⟩) hW L₀ M v hl hg x hx
  towerLefschetz := fun K w ψ M v φ σ hK hl hφ hσ => lefschetz_alternating_trace_eventually (K := ⟨K, hK⟩) hW L₀ M v hφ hl hσ
  conc := fun K w ψ M v φ hK hl hA hφ h1 h2 i hi x hx => by
    rcases lt_or_gt_of_ne hi with h | h
    · exact heckeAction_eq_zero_of_lt_middleDegree (K := ⟨K, hK⟩) hW L₀ M v hl hA hφ h1 h x hx
    · by_cases h3 : i ≤ 2 * (N - 1)
      · exact heckeAction_eq_zero_of_middleDegree_lt (K := ⟨K, hK⟩) hW L₀ M v hl hA hφ h2 h h3 x hx
      · have := ShimuraTowerCohomology.top (N := N) hW (i := i) L₀ (not_le.1 h3)
        exact Subsingleton.elim _ _
  cris := fun K w ψ M v i n r hK hl hr hs => cris' (K := ⟨K, hK⟩) hW hC L₀ M v r hl hr hs
end EichlerShimuraIwahori.TowerCohomologyPackage
end
end
section
open scoped Classical
noncomputable section
namespace EichlerShimuraIwahori
namespace SubspaceSumTelescoping
open UnitarySimilitudeShimura.CC
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

def heckePolynomialSignPow (q j : ℕ) : ℤ := (-1 : ℤ) ^ j * (q : ℤ) ^ (j * (j - 1) / 2)

theorem tri_eq (j : ℕ) : (j + 1) * (j + 1 - 1) / 2 = j * (j - 1) / 2 + j := by
  have e : (j + 1) * (j + 1 - 1) = j * (j - 1) + j * 2 := by
    cases j with
    | zero => rfl
    | succ i => simp only [Nat.add_sub_cancel]; ring
  rw [e, Nat.add_mul_div_right _ _ (by norm_num)]

theorem eps_succ (q j : ℕ) : heckePolynomialSignPow q j * (q : ℤ) ^ j = - heckePolynomialSignPow q (j + 1) := by
  rw [heckePolynomialSignPow, heckePolynomialSignPow, tri_eq, pow_succ, pow_add]; ring

theorem subobjects_trivial_case {d : ℕ} (hd : m < d) : subs k m d = ∅ := by
  ext S
  simp only [mem_subspacesOfDim_iff, Finset.notMem_empty, iff_false]
  intro h
  have := Submodule.finrank_le S
  rw [Module.finrank_fin_fun] at this; omega

theorem subspacesOfDimPred_zero : subspacesOfDimPred k m 0 = ∅ := by
  ext S; simp [mem_subspacesOfDimPred]

theorem subspacesOfDimPred_succ (i : ℕ) : subspacesOfDimPred k m (i + 1) = subs k m i := by
  ext S; simp only [mem_subspacesOfDim_iff, mem_subspacesOfDimPred]; omega


variable (G : ℕ → Submodule k (Fin (m + 1) → k) → ℤ)

def SubspacePreimageSum (j : ℕ) : ℤ := ∑ S ∈ subs k m j, G (j + 1) (S.comap prk)

theorem step (hG : ∀ S : Submodule k (Fin (m + 1) → k), (e0 : Fin (m + 1) → k) ∉ S →
      G (Module.finrank k S) S = G (Module.finrank k S + 1) ((S.map prk).comap prk)) (j : ℕ) :
    ∑ S ∈ subs k (m + 1) j, G j S =
      (if j = 0 then 0 else SubspacePreimageSum G (j - 1)) + (Fintype.card k : ℤ) ^ j * SubspacePreimageSum G j := by
  let f : Submodule k (Fin m → k) → ℤ := fun S =>
    if Module.finrank k S + 1 = j then G j (S.comap prk) else G (j + 1) (S.comap prk)
  have h1 : ∑ S ∈ subs k (m + 1) j, G j S = ∑ S ∈ subs k (m + 1) j, f (S.map prk) := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hd := mem_subspacesOfDim_iff.1 hT
    by_cases h0 : (e0 : Fin (m + 1) → k) ∈ T
    · have e := eq_comap h0
      have hr : Module.finrank k (T.map prk) + 1 = j := by
        rw [← finrank_comap, ← e, hd]
      simp only [f, if_pos hr, ← e]
    · have hr := finrank_map_of_not h0
      have hn : ¬ Module.finrank k (T.map prk) + 1 = j := by omega
      simp only [f, if_neg hn]
      rw [← hd, hG T h0]
  rw [h1, sum_map_tailProjection, nsmul_eq_mul]
  push_cast
  congr 1
  · cases j with
    | zero => rw [subspacesOfDimPred_zero, Finset.sum_empty, if_pos rfl]
    | succ i =>
      rw [subspacesOfDimPred_succ, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, SubspacePreimageSum]
      refine Finset.sum_congr rfl fun S hS => ?_
      show (if _ then _ else _) = _
      rw [if_pos (by rw [mem_subspacesOfDim_iff.1 hS])]
  · congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hn : ¬ Module.finrank k S + 1 = j := by rw [mem_subspacesOfDim_iff.1 hS]; omega
    simp only [f, if_neg hn]

theorem subspace_sum_telescopes (hG : ∀ S : Submodule k (Fin (m + 1) → k), (e0 : Fin (m + 1) → k) ∉ S →
      G (Module.finrank k S) S = G (Module.finrank k S + 1) ((S.map prk).comap prk)) :
    ∑ j ∈ Finset.range (m + 2), heckePolynomialSignPow (Fintype.card k) j * ∑ S ∈ subs k (m + 1) j, G j S = 0 := by
  simp only [step G hG, mul_add, Finset.sum_add_distrib]
  have hA : SubspacePreimageSum G (m + 1) = 0 := by rw [SubspacePreimageSum, subobjects_trivial_case (by omega), Finset.sum_empty]
  rw [Finset.sum_range_succ', if_pos rfl, mul_zero, add_zero, Finset.sum_range_succ _ (m + 1), hA]
  simp only [mul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, ← mul_assoc, eps_succ]; ring

end SubspaceSumTelescoping
end EichlerShimuraIwahori
end
end
section
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Classical
noncomputable section
namespace EichlerShimuraIwahori
namespace FrobeniusPowerStep
open UnitarySimilitudeShimura

theorem specMap_comp_specMap₃ {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (σ : R →+* S) (τ : S →+* T) :
    spectrumMap₂ τ ≫ spectrumMap₂ σ = spectrumMap₂ (τ.comp σ) := by
  rw [spectrumMap₂, spectrumMap₂, spectrumMap₂, ← Spec.map_comp]; rfl

def ringHomPow {R : Type} [CommRing R] (σ : R →+* R) : ℕ → (R →+* R)
  | 0 => RingHom.id R
  | e + 1 => (ringHomPow σ e).comp σ

theorem ringHomPow_apply {R : Type} [CommRing R] (σ : R →+* R) (q : ℕ) (hσ : ∀ a, σ a = a ^ q ^ 1) :
    ∀ e a, ringHomPow σ e a = a ^ q ^ e
  | 0, a => by simp [ringHomPow]
  | e + 1, a => by
    rw [ringHomPow, RingHom.comp_apply, ringHomPow_apply σ q hσ e, hσ, ← pow_mul, pow_one, ← pow_succ']

variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)}

theorem fr_step {x y z : Pts f v.toRes} (e : ℕ) (h1 : v.Fr 1 x y) : v.Fr (e + 1) x z ↔ v.Fr e y z := by
  obtain ⟨σ, hσ, hy⟩ := h1
  constructor
  · rintro ⟨σ', hσ', hz⟩
    refine ⟨ringHomPow σ e, ringHomPow_apply σ _ hσ e, ?_⟩
    have hq : σ' = (ringHomPow σ e).comp σ := RingHom.ext fun a => by
      rw [hσ', RingHom.comp_apply, ringHomPow_apply σ _ hσ, hσ, ← pow_mul, pow_one, ← pow_succ']
    rw [hz, hy, ← Category.assoc, specMap_comp_specMap₃, hq]
  · rintro ⟨τ, hτ, hz⟩
    refine ⟨τ.comp σ, fun a => ?_, ?_⟩
    · rw [RingHom.comp_apply, hτ, hσ, ← pow_mul, pow_one, ← pow_succ']
    · rw [hz, hy, ← Category.assoc, specMap_comp_specMap₃]

end FrobeniusPowerStep
end EichlerShimuraIwahori
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori
namespace LatticeSubspaceTail
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem card_filter_fin_lt (N j : ℕ) (h : j ≤ N) : (Finset.univ.filter (fun i : Fin N => i.val < j)).card = j := by
  have e : Finset.univ.filter (fun i : Fin N => i.val < j) =
      (Finset.univ : Finset (Fin j)).map (Fin.castLEEmb h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hi; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨a, rfl⟩; exact a.2
  rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem lat_le_int {g h : GLw w n} (e : lat w n g ⊆ lat w n h) : IsIntegralLocalMatrix₂ (h⁻¹ * g).val := by
  intro i j
  have h1 : g.val *ᵥ Pi.single j 1 ∈ lat w n g := ⟨Pi.single j 1, fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_apply, hk], rfl⟩
  obtain ⟨y, hy, hy'⟩ := e h1
  have h2 : (h⁻¹ * g).val *ᵥ Pi.single j 1 = y := by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hy', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have h3 := congrFun h2 i
  rw [Matrix.mulVec_single_one] at h3
  have h4 : (h⁻¹ * g).val i j = y i := by rw [← h3]; rfl
  rw [h4]; exact hy i

theorem valuation_det_of_mem_tset {j : ℕ} (hj : j ≤ n) {g : GLw w n} (h : g ∈ HeckeDoubleCoset₂ w n j) :
    Valued.v g.val.det = WithZero.exp (-(j : ℤ)) := by
  obtain ⟨a, ha, b, hb, ϖ, hϖ, e⟩ := h
  rw [e, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, v_det_K (mem_integralGL_iff.2 ha), v_det_K (mem_integralGL_iff.2 hb),
    one_mul, mul_one, Matrix.det_diagonal, map_prod]
  have : ∀ i : Fin n, Valued.v (if i.val < j then ϖ else 1) =
      if i.val < j then WithZero.exp (-1 : ℤ) else 1 := fun i => by
    split_ifs <;> simp [hϖ]
  rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    card_filter_fin_lt n j hj, ← WithZero.exp_nsmul]
  congr 1; simp

theorem lat_hh_lam_and_valuation_det {S : Submodule (kw w) (Fin n → kw w)} (hS : Module.finrank (kw w) S ≤ n) :
    lat w n (hh w n (Lam S)) = Lam S ∧
      Valued.v (hh w n (Lam S)).val.det = WithZero.exp (-((n - Module.finrank (kw w) S : ℕ) : ℤ)) := by
  obtain ⟨δ, hδ, e⟩ := exists_mem_Tset_lat_eq_Lam (Nat.sub_le n (Module.finrank (kw w) S)) S (by omega)
  have h1 : lat w n (hh w n (Lam S)) = Lam S := by rw [← e, lattice_representative_lattice]
  refine ⟨h1, ?_⟩
  have hk := lat_inj (h1.trans e.symm)
  rw [← valuation_det_of_mem_tset (Nat.sub_le _ _) hδ]
  have : hh w n (Lam S) = δ * (δ⁻¹ * hh w n (Lam S)) := by group
  rw [this, Units.val_mul, Matrix.det_mul, map_mul, v_det_K hk, mul_one]

theorem sub_tail {m : ℕ} (S : Submodule (kw w) (Fin (m + 1) → kw w)) {x : Fin (m + 1) → Ew E w}
    (hx : x ∈ Lam ((S.map prk).comap prk)) :
    ∃ x₁ ∈ Lam S, ∃ a : Ew E w, x - x₁ = a • Pi.single 0 1 := by
  have ht : Fin.tail x ∈ Lam (S.map prk) := ⟨fun i => hx.1 i.succ, by rw [residueVector_tail]; exact hx.2⟩
  rw [← tail_Lam] at ht
  obtain ⟨x₁, hx₁, e⟩ := ht
  refine ⟨x₁, hx₁, (x - x₁) 0, funext fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · have := congrFun e j
    simp only [Fin.tail] at this
    simp [this]

end LatticeSubspaceTail
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori
namespace FrobeniusReductionTerm
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC UnitarySimilitudeShimura.B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)}

def FrobeniusReductionIndicator (J : Inc (C := C) ψ) (M : Model T E₀ K ψ) (v : Over k w) (P : T.Pt) (z : Pts M.f v.toRes) (c : UnitarySimilitudeGroupType B C)
    (j : ℕ) (S : Submodule (kw w) (Fin N → kw w)) : ℤ :=
  if v.Fr (N - j) (M.red v (T.act P (J.ι (hh w N (Lam S)) * c ^ j))) z then 1 else 0

theorem valuation_det_inv {g : GLw w N} {a : ℤ} (h : Valued.v g.val.det = WithZero.exp (-a)) :
    Valued.v (g⁻¹).val.det = WithZero.exp a := by
  have h1 : Valued.v (g⁻¹).val.det * Valued.v g.val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, map_one]
  rw [h] at h1
  rw [← mul_one (Valued.v (g⁻¹).val.det), ← WithZero.exp_zero, show (0 : ℤ) = -a + a by ring, WithZero.exp_add,
    ← mul_assoc, h1, one_mul]

theorem frobeniusReductionIndicator_step (J : Inc (C := C) ψ) (M : Model T E₀ K ψ) (v : Over k w) (P : T.Pt) (z : Pts M.f v.toRes)
    {c : UnitarySimilitudeGroupType B C} (hc : IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c) (hcc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C))
    (hP : (Pi.single 0 1 : Fin N → Ew k w) ∈ M.W v P) {S S' : Submodule (kw w) (Fin N → kw w)} (hle : S ≤ S')
    (hsub : ∀ x ∈ Lam S', ∃ x₁ ∈ Lam S, ∃ a : Ew k w, x - x₁ = a • Pi.single 0 1)
    (hS' : Module.finrank (kw w) S' = Module.finrank (kw w) S + 1) (hSN : Module.finrank (kw w) S' ≤ N) :
    FrobeniusReductionIndicator J M v P z c (Module.finrank (kw w) S) S = FrobeniusReductionIndicator J M v P z c (Module.finrank (kw w) S + 1) S' := by
  obtain ⟨j, hj⟩ : ∃ j, Module.finrank (kw w) S = j := ⟨_, rfl⟩
  rw [hj] at hS' ⊢
  obtain ⟨hg, hdg⟩ := LatticeSubspaceTail.lat_hh_lam_and_valuation_det (w := w) (S := S) (by omega)
  obtain ⟨hg', hdg'⟩ := LatticeSubspaceTail.lat_hh_lam_and_valuation_det (w := w) (S := S') hSN
  rw [hj] at hdg
  rw [hS'] at hdg'
  set g := hh w N (Lam S)
  set g' := hh w N (Lam S')
  have hcw : cwG ψ c = 1 := J.cwG_eq_one_iff.2 (localComponent_eq_one_of_isOppositeCentral hc)
  have hcent : ∀ x : UnitarySimilitudeGroupType B C, c ^ j * x = x * c ^ j := fun x =>
    (Subgroup.mem_center_iff.1 (Subgroup.pow_mem _ hcc j) x).symm
  have hcg : cw ψ (J.ι g * c ^ j) = g.val := by
    rw [← val_splitComponentGL, map_mul, map_pow, hcw, one_pow, mul_one, J.splitComponentGL_inclusion]
  have hfr := M.frob v (T.act P (J.ι g * c ^ j)) (J.ι (g⁻¹ * g')) c 1 (J.atW _) ?_ ?_ ?_ (by rwa [pow_one])
  rotate_left
  · rw [← map_inv, J.splitComponent_inclusion, mul_inv_rev, inv_inv]
    exact LatticeSubspaceTail.lat_le_int (by rw [hg, hg']; exact fun x hx => ⟨hx.1, hle hx.2⟩)
  · intro y hy
    have hx : g'.val *ᵥ y ∈ Lam S' := hg' ▸ ⟨y, hy, rfl⟩
    obtain ⟨x₁, hx₁, a, ha⟩ := hsub _ hx
    rw [← hg] at hx₁
    obtain ⟨y', hy', rfl⟩ := hx₁
    refine ⟨y', hy', ?_⟩
    rw [M.W_act, Submodule.mem_comap, Matrix.mulVecLin_apply, hcg, J.splitComponent_inclusion, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_left, ha]
    exact Submodule.smul_mem _ _ hP
  · rw [J.splitComponent_inclusion, Units.val_mul, Matrix.det_mul, map_mul, valuation_det_inv hdg, hdg', ← WithZero.exp_add]
    congr 1; omega
  rw [← T.act_mul] at hfr
  have e : J.ι g * c ^ j * (J.ι (g⁻¹ * g') * c) = J.ι g' * c ^ (j + 1) := by
    calc J.ι g * c ^ j * (J.ι (g⁻¹ * g') * c) = J.ι g * (c ^ j * J.ι (g⁻¹ * g')) * c := by
          simp only [mul_assoc]
      _ = J.ι g * J.ι (g⁻¹ * g') * (c ^ j * c) := by rw [hcent]; simp only [mul_assoc]
      _ = J.ι g' * c ^ (j + 1) := by rw [← map_mul, mul_inv_cancel_left, pow_succ]
  rw [e] at hfr
  have hN : N - j = (N - (j + 1)) + 1 := by omega
  simp only [FrobeniusReductionIndicator]
  rw [hN]
  exact if_congr (FrobeniusPowerStep.fr_step v _ hfr) rfl rfl

end FrobeniusReductionTerm
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori
namespace FrobeniusReductionTermSum
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC UnitarySimilitudeShimura.B1 FrobeniusReductionTerm
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {w : Pl k}
  {E₀ : Fld}

theorem sum_frobeniusReductionIndicator {N : ℕ} {ψ : Spl B N w} [NeZero N] {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
    (J : Inc (C := C) ψ) (M : Model T E₀ K ψ) (v : Over k w) (P : T.Pt) (z : Pts M.f v.toRes)
    {c : UnitarySimilitudeGroupType B C} (hc : IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c) (hcc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C))
    (hP : (Pi.single 0 1 : Fin N → Ew k w) ∈ M.W v P) :
    ∑ j ∈ Finset.range (N + 1), SubspaceSumTelescoping.heckePolynomialSignPow (qw w) j * ∑ S ∈ subs (kw w) N j, FrobeniusReductionIndicator J M v P z c j S = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  rw [← card_residueField_eq]
  refine SubspaceSumTelescoping.subspace_sum_telescopes (FrobeniusReductionIndicator J M v P z c) fun S hS => ?_
  refine frobeniusReductionIndicator_step J M v P z hc hcc hP (Submodule.le_comap_map _ _) (fun x hx => LatticeSubspaceTail.sub_tail S hx) ?_ ?_
  · rw [finrank_comap, finrank_map_of_not hS]
  · have := Submodule.finrank_le ((S.map prk).comap prk)
    rwa [Module.finrank_fin_fun] at this

end FrobeniusReductionTermSum
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori
namespace SubspaceColumnBasis
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC UnitarySimilitudeShimura.B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)}

theorem col_W (M : Model T E₀ K ψ) (v : Over k w) (p : T.Pt) :
    ∃ κ ∈ IntegralGLSet w N, κ.val *ᵥ (Pi.single 0 1 : Fin N → Ew k w) ∈ M.W v p := by
  obtain ⟨h, d, hW⟩ := adapt (M.W v p)
  have hd : 1 ≤ d := by
    by_contra hd0
    apply M.W_ne v p
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h0 : (h⁻¹ : GLw w N).val *ᵥ x = 0 := funext fun r => (hW x).1 hx r (by omega)
    rw [← mv_inv h x, h0, Matrix.mulVec_zero]
  have hE : h.val *ᵥ (Pi.single 0 1 : Fin N → Ew k w) ∈ M.W v p := by
    refine (hW _).2 fun r hr => ?_
    rw [← mv_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    have : r ≠ 0 := fun e => by rw [e] at hr; simp at hr; omega
    simp [Pi.single_apply, this]
  obtain ⟨b, κ₁, hκ₁, hb, e⟩ := iwasawa_decomposition₃ (h⁻¹ : GLw w N)
  refine ⟨κ₁⁻¹, ⟨hκ₁.2, by rw [inv_inv]; exact hκ₁.1⟩, ?_⟩
  have e1 : κ₁⁻¹ = h * b := by
    have : κ₁ = b⁻¹ * h⁻¹ := by rw [e]; group
    rw [this]; group
  have e2 : b.val *ᵥ (Pi.single 0 1 : Fin N → Ew k w) = b.val 0 0 • Pi.single 0 1 := by
    funext i
    rw [Matrix.mulVec_single_one]
    by_cases hi : i = 0
    · subst hi; simp
    · have : b.val i 0 = 0 := hb i 0 (Fin.pos_iff_ne_zero.2 hi)
      simp [Pi.single_apply, hi, this]
  rw [e1, mv_mul, e2, Matrix.mulVec_smul]
  exact Submodule.smul_mem _ _ hE

theorem base_ex (J : Inc (C := C) ψ) (M : Model T E₀ K ψ) (v : Over k w) (p : T.Pt) :
    ∃ κ ∈ IntegralGLSet w N, (Pi.single 0 1 : Fin N → Ew k w) ∈ M.W v (T.act p (J.ι ((zs w N)⁻¹ * κ))) := by
  obtain ⟨κ, hκ, hm⟩ := col_W M v p
  refine ⟨κ, hκ, ?_⟩
  rw [M.W_act, Submodule.mem_comap, Matrix.mulVecLin_apply, J.splitComponent_inclusion]
  set y := ((zs w N)⁻¹ * κ).val *ᵥ (Pi.single 0 1 : Fin N → Ew k w)
  have h1 : (zs w N).val *ᵥ y = κ.val *ᵥ Pi.single 0 1 := by
    rw [← mv_mul, mul_inv_cancel_left]
  rw [scalarUniformizer_val₂, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have hne : (pw w).val ≠ 0 := (pw w).ne_zero
  have : y = ((pw w).val)⁻¹ • (κ.val *ᵥ Pi.single 0 1) := by
    rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ hm

end SubspaceColumnBasis
end EichlerShimuraIwahori
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeFunctionInverse
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC UnitarySimilitudeShimura.B1

section grp
variable {Γ : Type} [Group Γ] (K : Subgroup Γ)

theorem heckeFunction_translate_central {φ : Γ → ℤ} (h : HFn K φ) (a : Γ) (ha : ∀ g, a * g = g * a) : HFn K (fun g => φ (g * a)) := by
  refine ⟨fun b hb g => ⟨?_, ?_⟩, ?_⟩
  · simp only [mul_assoc]; exact hl K h b hb _
  · show φ (g * b * a) = φ (g * a)
    rw [mul_assoc, ← ha b, ← mul_assoc]; exact hr K h _ b hb
  · refine (h.2.image (fun y => a⁻¹ • y)).subset fun x hx => ⟨((x.out * a : Γ) : Γ ⧸ K), ?_, ?_⟩
    · show φ _ ≠ 0
      rw [isRightInvariantUnder_out K (hr K h)]; exact hx
    · show a⁻¹ • ((x.out * a : Γ) : Γ ⧸ K) = x
      rw [MulAction.Quotient.smul_mk, ← ha, smul_eq_mul, inv_mul_cancel_left, QuotientGroup.out_eq']

theorem heckeFunction_const_mul {φ : Γ → ℤ} (h : HFn K φ) (r : ℤ) : HFn K (fun g => r * φ g) := by
  refine ⟨fun b hb g => ⟨?_, ?_⟩, h.2.subset fun x hx => ?_⟩
  · show r * φ (b * g) = r * φ g; rw [hl K h b hb]
  · show r * φ (g * b) = r * φ g; rw [hr K h g b hb]
  · intro h0; exact hx (by simp only [h0, mul_zero])
end grp

variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

theorem tj_inv_eq_tj_sub_mul_zs {j : ℕ} (hj : j ≤ N) : (fun g => HeckeIndicator₂ w N j g⁻¹) = fun g => HeckeIndicator₂ w N (N - j) (g * zs w N) := by
  funext g
  simp only [HeckeIndicator₂, Set.indicator_apply, Pi.one_apply, inv_T hj, zs_mul_comm]

theorem heckeFunction_inv {j : ℕ} (hj : j ≤ N) : HFn (KOs w N) (fun g => HeckeIndicator₂ w N j g⁻¹) := by
  rw [tj_inv_eq_tj_sub_mul_zs hj]; exact heckeFunction_translate_central _ (LocalHeckeLift.heckeFunction_heckeIndicator _) _ zs_mul_comm

end HeckeFunctionInverse
end EichlerShimuraIwahori
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace EichlerShimuraIwahori
namespace PullbackIsoTwist
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem pull_iso (hT : T.Trans p) (hL : T.HodgeTateDeRhamProperties p) {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb}
    (hj : Ind j P) (fd : FiniteDimensional ℚ k) {σ σ' : Rep n (Ol p)} (X : GL (Fin n) (Ql p))
    (hX : ∀ h ∈ loc k P, gen σ' h = X * gen σ h * X⁻¹) :
    (Crys (localGaloisComap j k P) (localPullbackRep j σ) → Crys (localGaloisComap j k P) (localPullbackRep j σ')) ∧
    (SSt (localGaloisComap j k P) (localPullbackRep j σ) → SSt (localGaloisComap j k P) (localPullbackRep j σ')) ∧
    (DeR (localGaloisComap j k P) (localPullbackRep j σ) → DeR (localGaloisComap j k P) (localPullbackRep j σ') ∧
      ∀ M, HasHT (localGaloisComap j k P) (localPullbackRep j σ) 1 M → HasHT (localGaloisComap j k P) (localPullbackRep j σ') 1 M) := by
  have h := hL.res n (localGaloisComap j k P) (localGaloisComap j k P) (localPullbackRep j σ) (localPullbackRep j σ') X 1 (hT.op P j k hj fd).1
    (fun g hg => by simpa using hg) (fun g hg => by simpa [localPullbackRep] using hX _ hg)
  refine ⟨h.1, h.2.1, fun hd => ⟨h.2.2.1 hd, fun M hM => ?_⟩⟩
  have e := (h.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ hd)).2 1 M
  rw [one_mul] at e
  exact e.1 hM

theorem pull_tw (hT : T.Trans p) (hL : T.HodgeTateDeRhamProperties p) {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb}
    {σ σ' : Rep n (Ol p)} (c : ℤ)
    (hc : ∀ g ∈ loc k P, (gen σ' g).val = eps p g ^ c • (gen σ g).val) :
    (Crys (localGaloisComap j k P) (localPullbackRep j σ) → Crys (localGaloisComap j k P) (localPullbackRep j σ')) ∧
    (SSt (localGaloisComap j k P) (localPullbackRep j σ) → SSt (localGaloisComap j k P) (localPullbackRep j σ')) ∧
    (DeR (localGaloisComap j k P) (localPullbackRep j σ) → DeR (localGaloisComap j k P) (localPullbackRep j σ')) ∧
    ∀ M, HasHT (localGaloisComap j k P) (localPullbackRep j σ) 1 M →
      HasHT (localGaloisComap j k P) (localPullbackRep j σ') 1 (M.map fun x => x - c) := by
  have h := hL.twist n (localGaloisComap j k P) (localPullbackRep j σ) (localPullbackRep j σ') c (fun g hg => by
    rw [show localPullbackRep j σ' g = gen σ' (res j g) from rfl, hc _ hg, hT.eps, Units.val_zpow_eq_zpow_val]
    rfl)
  refine ⟨h.1, h.2.1, h.2.2.1, fun M hM i => ?_⟩
  have e := Multiset.count_map_eq_count' (fun x : ℤ => x - c) M sub_left_injective (i + c)
  simp only [add_sub_cancel_right] at e
  rw [e, hM (i + c), h.2.2.2 1 i]

end PullbackIsoTwist
end EichlerShimuraIwahori
end
end
