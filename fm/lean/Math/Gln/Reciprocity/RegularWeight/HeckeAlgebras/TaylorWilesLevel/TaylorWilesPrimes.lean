import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace NormFunctor
namespace FrobeniusAtSplitPlace

theorem frob_up {k K : Fld} [FiniteDimensional ℚ K] (hk : k ≤ K) {P : Ideal Zb} [P.IsMaximal] {φ : G}
    (h : IsFrob k P φ) (m : φ ∈ Gal K) : GaloisComparison.qq K P = GaloisComparison.qq k P ∧ IsFrob K P φ := by
  have : FiniteDimensional ℚ k :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hk).toLinearMap (IntermediateField.inclusion hk).injective
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hk P
  have w : φ ∈ WeilDeligneTheory.WW K P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) hk ▸ Subgroup.mem_inf.2 ⟨WeilDeligneTheory.mem_weilGroup_of_isFrob h, m⟩
  have d := WeilDeligneTheory.deg_sub hk hf w
  rw [WeilDeligneTheory.deg_frob h] at d
  obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) d.symm
  exact ⟨by simpa using hf, (WeilDeligneTheory.deg_eq_one w).1 (by simpa using d.symm)⟩

theorem dvd_qq_sub_one_of_isFrob {N : ℕ} (hN : 1 < N) {M : Fld} [FiniteDimensional ℚ M] {P : Ideal Zb} [P.IsMaximal]
    (NP : (N : Zb) ∉ P) {φ : G} (hφ : IsFrob M P φ) (hc : φ ∈ Gal (cyc N)) : N ∣ GaloisComparison.qq M P - 1 := by
  obtain ⟨ζ, hζ⟩ := DworkFamily.F.RootOfUnityExponent.ex_prim hN
  have h1 : φ ζ = ζ := AutomorphyLiftingStatement.mem_Gal_cyc.1 hc ζ hζ.pow_eq_one
  have h2 := DworkFamily.FrobeniusMonomialShape.frob_root NP hφ hζ.pow_eq_one
  rw [h1] at h2
  have q1 : 1 ≤ GaloisComparison.qq M P := (WeilDeligneTheory.one_lt_residueCard₁₃ M P).le
  have z0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have e : ζ ^ (GaloisComparison.qq M P - 1) = 1 := by
    apply mul_right_cancel₀ z0
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel q1]
    exact h2.symm
  exact (hζ.pow_eq_one_iff_dvd _).1 e

end FrobeniusAtSplitPlace
end NormFunctor

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WithZero

noncomputable section
namespace NormFunctor
namespace TaylorWilesLocalData
variable {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb}

abbrev ptW (hO : TameTaylorWilesSystems.Ov w P) : WeilDeligneTheory.Pt := ⟨L, inferInstance, w, P, hO.1, hO.2⟩

def unitOf {K : Type} [Field K] (x : K) : Kˣ := if h : x = 0 then 1 else Units.mk0 x h

theorem coe_unitOf₃ {K : Type} [Field K] {x : K} (h : x ≠ 0) : (unitOf x : K) = x := by simp [unitOf, h]

theorem rc_eq (hO : TameTaylorWilesSystems.Ov w P) {g : G} (hg : g ∈ WeilDeligneTheory.WW L P) :
    TameTaylorWilesSystems.rc w P g = ((WeilDeligneTheory.weilReciprocityMap (ptW hO) ⟨g, hg⟩ : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) := by
  rw [TameTaylorWilesSystems.rc, dif_pos hO, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hg]

theorem val_rc (hO : TameTaylorWilesSystems.Ov w P) {g : G} (hg : g ∈ WeilDeligneTheory.WW L P) :
    Valued.v (TameTaylorWilesSystems.rc w P g) = exp (WeilDeligneTheory.deg L P g) := by
  rw [rc_eq hO hg]; exact WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity (ptW hO) ⟨g, hg⟩

theorem v_frob (hO : TameTaylorWilesSystems.Ov w P) {φ : G} (hφ : IsFrob L P φ) : Valued.v (TameTaylorWilesSystems.rc w P φ⁻¹) = exp (-1) := by
  haveI := hO.1
  rw [val_rc hO (inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)), WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ]

theorem valued_rc_eq_one_of_mem_inertia (hO : TameTaylorWilesSystems.Ov w P) {τ : G} (hτ : τ ∈ Ine P ⊓ Gal L) : Valued.v (TameTaylorWilesSystems.rc w P τ) = 1 := by
  haveI := hO.1
  rw [val_rc hO (WeilDeligneTheory.localInertiaGroup_le_weilGroup hτ), WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup hτ, exp_zero]

theorem rc_ne (hO : TameTaylorWilesSystems.Ov w P) {τ : G} (hτ : τ ∈ Ine P ⊓ Gal L) : TameTaylorWilesSystems.rc w P τ ≠ 0 := fun h => by
  have := valued_rc_eq_one_of_mem_inertia hO hτ; rw [h, map_zero] at this; exact zero_ne_one this

theorem rc_ne' (hO : TameTaylorWilesSystems.Ov w P) {φ : G} (hφ : IsFrob L P φ) : TameTaylorWilesSystems.rc w P φ⁻¹ ≠ 0 := fun h => by
  have := v_frob hO hφ; rw [h, map_zero] at this; exact (exp_ne_zero this.symm)

theorem eq_one_of_pow {a : ℤᵐ⁰} {M : ℕ} (hM : M ≠ 0) (h : a ^ M = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one' h1 hM).ne
  · exact h1
  · exact absurd h (one_lt_pow' h1 hM).ne'

theorem twLoc (hO : TameTaylorWilesSystems.Ov w P) {F : Fld} (hF : F ≤ L) (hd : Dec P ⊓ Gal F ≤ Gal L) {φ τ : G} (l n : ℕ) [Fact l.Prime]
    (hφ : IsFrob L P φ) (hτ : FramedDeformation.TameGen l F P τ) (hq : l ^ n ∣ Ideal.absNorm w.asIdeal - 1) :
    TaylorWilesLocalData₂ (l ^ n) (unitOf (TameTaylorWilesSystems.rc w P φ⁻¹)) (unitOf (TameTaylorWilesSystems.rc w P τ)) := by
  haveI := hO.1
  have hIL : ∀ g ∈ Ine P ⊓ Gal F, g ∈ Ine P ⊓ Gal L := fun g hg => ⟨hg.1, hd ⟨Ine_le_Dec P hg.1, hg.2⟩⟩
  have hτL := hIL τ hτ.1
  refine ⟨by rw [TameTaylorWilesSystems.Unif, coe_unitOf₃ (rc_ne' hO hφ)]; exact v_frob hO hφ, hq,
    by rw [coe_unitOf₃ (rc_ne hO hτL)]; exact valued_rc_eq_one_of_mem_inertia hO hτL, fun y hy => ?_⟩
  set x := ptW hO
  set M := l ^ n with hMdef
  have M0 : M ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  let H : Subgroup (TameTaylorWilesSystems.Fv w)ˣ := WeilDeligneTheory.F.PrincipalUnits₅ w (-1) ⊔ (powMonoidHom M).range
  let f : G → (TameTaylorWilesSystems.Fv w)ˣ ⧸ H := fun g => QuotientGroup.mk (unitOf (TameTaylorWilesSystems.rc w P g))
  have hW : ∀ g ∈ Ine P ⊓ Gal F, g ∈ WeilDeligneTheory.WW L P := fun g hg => WeilDeligneTheory.localInertiaGroup_le_weilGroup (hIL g hg)
  have hrec : ∀ g (hg : g ∈ Ine P ⊓ Gal F), unitOf (TameTaylorWilesSystems.rc w P g) = WeilDeligneTheory.weilReciprocityMap x ⟨g, hW g hg⟩ := fun g hg =>
    Units.ext (by rw [coe_unitOf₃ (rc_ne hO (hIL g hg)), rc_eq hO (hW g hg)])
  have hom : IsHom (Ine P ⊓ Gal F) f := fun a ha b hb => by
    simp only [f]
    rw [hrec _ ha, hrec _ hb, hrec _ (mul_mem ha hb), ← QuotientGroup.mk_mul, ← map_mul]; rfl
  have sm : LocalLiftingRing.Sm (Ine P ⊓ Gal F) f := by
    obtain ⟨N, hN, hs⟩ := WeilDeligneTheory.F.rec_small ClassFieldsTheory.classFieldTheory_of_reciprocity (x := x) (V := H)
      (Subgroup.isOpen_mono le_sup_left (WeilDeligneTheory.F.isOpen_principalUnits₃ w (-1)))
    exact ⟨N, hN, fun g hg hgN => by
      simp only [f]; rw [hrec g hg, QuotientGroup.eq_one_iff]; exact hs ⟨g, hW g hg⟩ (hIL g hg) hgN⟩
  have torM : ∀ g, f g ^ M = 1 := fun g => by
    simp only [f]; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_sup_right ⟨_, rfl⟩
  have tor : ∀ g ∈ Ine P ⊓ Gal F, ∃ a : ℕ, f g ^ l ^ a = 1 := fun g _ => ⟨n, torM g⟩
  have y0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
  obtain ⟨g, hg⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x (Units.mk0 y y0)
  have hv := WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity x g
  rw [hg, Units.val_mk0, hy] at hv
  have d0 : WeilDeligneTheory.deg L P g = 0 := by
    have := hv.symm; rwa [← exp_zero, exp_inj] at this
  have gI : (g : G) ∈ Ine P ⊓ Gal F := by
    have := (WeilDeligneTheory.deg_eq_zero g.2).1 d0
    exact ⟨this.1, Gal_anti hF this.2⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hτ.2 _ f hom sm tor g gI)
  set a := (k % (M : ℤ)).toNat
  have ha : f τ ^ a = f g := by
    have e1 : ((a : ℕ) : ℤ) = k % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast M0))
    have hM' : f τ ^ (M : ℤ) = 1 := by rw [zpow_natCast]; exact torM τ
    rw [← hk, ← zpow_natCast, e1, ← zpow_eq_zpow_emod k hM']
  have hz : (unitOf (TameTaylorWilesSystems.rc w P τ) ^ a)⁻¹ * Units.mk0 y y0 ∈ H := by
    have := ha; simp only [f] at this
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq, hrec g gI] at this
    convert this using 2
    exact hg.symm
  obtain ⟨p, hp, t, ⟨s, rfl⟩, e⟩ := Subgroup.mem_sup.1 hz
  have e' : Units.mk0 y y0 = unitOf (TameTaylorWilesSystems.rc w P τ) ^ a * (p * s ^ M) := inv_mul_eq_iff_eq_mul.1 e.symm
  have hy' : y = (unitOf (TameTaylorWilesSystems.rc w P τ) : TameTaylorWilesSystems.Fv w) ^ a * (s : TameTaylorWilesSystems.Fv w) ^ M * (p : TameTaylorWilesSystems.Fv w) := by
    have := congrArg Units.val e'
    simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val] at this
    rw [this]; ring
  have vu : Valued.v (unitOf (TameTaylorWilesSystems.rc w P τ) : TameTaylorWilesSystems.Fv w) = 1 := by rw [coe_unitOf₃ (rc_ne hO hτL)]; exact valued_rc_eq_one_of_mem_inertia hO hτL
  have vs : Valued.v (s : TameTaylorWilesSystems.Fv w) = 1 := by
    refine eq_one_of_pow M0 ?_
    have := hy; rw [hy', map_mul, map_mul, map_pow, map_pow, vu, hp.1, one_pow, one_mul, mul_one] at this
    exact this
  refine ⟨a, (s : TameTaylorWilesSystems.Fv w), vs, ?_⟩
  have e2 : y - (unitOf (TameTaylorWilesSystems.rc w P τ) : TameTaylorWilesSystems.Fv w) ^ a * (s : TameTaylorWilesSystems.Fv w) ^ M =
      (unitOf (TameTaylorWilesSystems.rc w P τ) : TameTaylorWilesSystems.Fv w) ^ a * (s : TameTaylorWilesSystems.Fv w) ^ M * ((p : TameTaylorWilesSystems.Fv w) - 1) := by rw [hy']; ring
  rw [e2, map_mul, map_mul, map_pow, map_pow, vu, vs, one_pow, one_pow, one_mul]
  rw [one_mul]
  exact lt_of_le_of_lt hp.2 ((exp_lt_exp.2 (by norm_num : (-1 : ℤ) < 0)).trans_eq exp_zero)

end TaylorWilesLocalData
end NormFunctor

end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor
namespace TaylorWilesPrimePlace
variable {L : Fld} [NumberField L]

def placeUnder (P : Ideal Zb) (hP : P.IsMaximal) : TameTaylorWilesSystems.Pl L :=
  haveI := hP
  ⟨P.under (𝓞 L), (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P).isPrime, CharactersWithLocalConditions.under_ne_bot L P⟩

theorem ov_placeUnder (P : Ideal Zb) (hP : P.IsMaximal) : TameTaylorWilesSystems.Ov (placeUnder (L := L) P hP) P := ⟨hP, rfl⟩

theorem absNorm_placeUnder (P : Ideal Zb) (hP : P.IsMaximal) : Ideal.absNorm (placeUnder (L := L) P hP).asIdeal = GaloisComparison.qq L P :=
  by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

theorem absNorm_cP₂ [IsCMField L] (w : TameTaylorWilesSystems.Pl L) : Ideal.absNorm (UnitaryLift.cP w).asIdeal = Ideal.absNorm w.asIdeal :=
  ArtinSatoTate.Tr.absNorm_comap (NumberField.IsCMField.ringOfIntegersComplexConj L).toRingEquiv.symm w.asIdeal

theorem totallyRealSubfield_le₂ : PolarisedDeformation.kp L ≤ L := inf_le_left

instance kp_fd : FiniteDimensional ℚ (PolarisedDeformation.kp L) :=
  FiniteDimensional.of_injective (IntermediateField.inclusion totallyRealSubfield_le₂).toLinearMap
    fun _ _ h => (IntermediateField.inclusion totallyRealSubfield_le₂).injective h

theorem nat_notMem {P : Ideal Zb} (hP : P.IsMaximal) {l : ℕ} (h : (l : 𝓞 L) ∉ (placeUnder (L := L) P hP).asIdeal) :
    (l : Zb) ∉ P := fun h' => h (by
  show (l : 𝓞 L) ∈ P.comap (algebraMap (𝓞 L) Zb)
  rw [Ideal.mem_comap, map_natCast]; exact h')

theorem twPrime {P : Ideal Zb} (hP : P.IsMaximal) {φ : G} {l n : ℕ} [Fact l.Prime]
    (hφ : IsFrob (PolarisedDeformation.kp L) P φ) (hs : loc (PolarisedDeformation.kp L) P ≤ Gal L ⊓ Gal (cyc (l ^ (n + 2))))
    (hl : (l : Zb) ∉ P) :
    IsFrob L P φ ∧ l ^ n ∣ Ideal.absNorm (placeUnder (L := L) P hP).asIdeal - 1 := by
  have := hP
  have hm := hs (WeilDeligneTheory.frob_loc hφ)
  obtain ⟨-, hφL⟩ := FrobeniusAtSplitPlace.frob_up totallyRealSubfield_le₂ hφ hm.1
  refine ⟨hφL, ?_⟩
  have lp := (Fact.out : l.Prime)
  have NP : ((l ^ (n + 2) : ℕ) : Zb) ∉ P := by
    rw [Nat.cast_pow]; exact fun h => hl (hP.isPrime.mem_of_pow_mem _ h)
  have h1 : 1 < l ^ (n + 2) := Nat.one_lt_pow (by omega) lp.one_lt
  have := FrobeniusAtSplitPlace.dvd_qq_sub_one_of_isFrob h1 NP hφL hm.2
  rw [absNorm_placeUnder]
  exact (pow_dvd_pow l (by omega)).trans this

end TaylorWilesPrimePlace
end NormFunctor

end
end
