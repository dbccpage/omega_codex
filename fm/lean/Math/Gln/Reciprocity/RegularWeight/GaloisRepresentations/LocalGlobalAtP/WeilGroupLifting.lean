import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.WeilRecurrence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.MonodromyTraces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElementForTuples
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.WeilGroupLifting
variable {p : ℕ} [Fact p.Prime]

theorem exists_q_eq_prime_pow₂ (x : WeilDeligneTheory.Pt) (j : Qb →+* Ql p) (hj : PadicHodge.Ind j x.P) : ∃ f, x.q = p ^ f := by
  have hl : (p : Zb) ∈ x.P := LarsenPink.Ind.mem hj
  have := x.max
  have := x.fd
  haveI : (x.P.under (𝓞 x.k)).IsMaximal := Ideal.IsMaximal.under (𝓞 x.k) x.P
  letI := Ideal.Quotient.field (x.P.under (𝓞 x.k))
  have := DworkFamily.G.BaseFieldRootsOfUnity.fin_res x.k x.P
  have := Fintype.ofFinite (𝓞 x.k ⧸ x.P.under (𝓞 x.k))
  have h0 : ((p : ℕ) : 𝓞 x.k ⧸ x.P.under (𝓞 x.k)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (x.P.under (𝓞 x.k))), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
      map_natCast]
    exact hl
  obtain ⟨n, hp, hc⟩ := FiniteField.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) (ringChar (𝓞 x.k ⧸ x.P.under (𝓞 x.k)))
  have hd : ringChar (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) ∣ p := (ringChar.spec _ p).1 h0
  have he : ringChar (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) = p :=
    ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : p.Prime)).1 hd)
  refine ⟨n, ?_⟩
  show GaloisComparison.qq x.k x.P = _
  unfold GaloisComparison.qq
  rw [Nat.card_eq_fintype_card, hc, he]

theorem lift (x : WeilDeligneTheory.Pt) (j : Qb →+* Ql p) (hj : PadicHodge.Ind j x.P) {f : ℕ} (hf : x.q = p ^ f) (w : x.W) :
    ∃ γ, γ ∈ PadicHodge.localGaloisComap j x.k x.P ∧ PadicHodge.res j γ = w ∧
      ∃ a b : ℕ, WeilDeligneTheory.deg x.k x.P w = (a : ℤ) - b ∧ PadicHodge.Deg γ (f * a) (f * b) := by
  have := x.max
  have := x.fd
  have hD : (w : G) ∈ x.D := (WeilDeligneTheory.weil.le x).2 w.2
  obtain ⟨γ, hγ⟩ : (w : G) ∈ (PadicHodge.res j).range := ((PadicHodge.trans p).range x.P j hj).symm ▸ hD.1
  refine ⟨γ, ?_, hγ, ?_⟩
  · show PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc x.k x.P
    rw [hγ]; exact hD
  · obtain ⟨-, a, b, hab, hz⟩ := WeilDeligneTheory.isDeg_deg w.2
    refine ⟨a, b, hab, RegularReciprocity.WeilDeligneComparison₂.frobeniusDegreeResidue_holds p x.P j γ (f * a) (f * b) (f * a) (f * b) x.max hj (fun z => ?_)
      (Nat.add_comm _ _)⟩
    have e := hz z
    have hq : GaloisComparison.qq x.k x.P = p ^ f := hf
    rw [hq, ← pow_mul, ← pow_mul] at e
    show (PadicHodge.res j γ • z) ^ p ^ (f * b) - z ^ p ^ (f * a) ∈ x.P
    rw [hγ]; exact e


theorem map_rel {n : ℕ} (ι : Ql p ≃+* ℂ) {A N : Matrix (Fin n) (Fin n) (Ql p)} {c d : ℕ}
    (e : (p : Ql p) ^ d • (A * N) = (p : Ql p) ^ c • (N * A)) :
    (p : ℂ) ^ d • (A.map ι * N.map ι) = (p : ℂ) ^ c • (N.map ι * A.map ι) := by
  calc (p : ℂ) ^ d • (A.map ι * N.map ι) = ((p : Ql p) ^ d • (A * N)).map ι := by
        ext i k; simp [Matrix.mul_apply, map_sum]
    _ = ((p : Ql p) ^ c • (N * A)).map ι := by rw [e]
    _ = _ := by ext i k; simp [Matrix.mul_apply, map_sum]

theorem rel_of {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ} {f a b : ℕ}
    (e : (p : ℂ) ^ (f * b) • X = (p : ℂ) ^ (f * a) • Y) :
    X = ((p ^ f : ℕ) : ℂ) ^ ((a : ℤ) - b) • Y := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e2 : ((p ^ f : ℕ) : ℂ) ^ ((a : ℤ) - b) = (p : ℂ) ^ (f * a) / (p : ℂ) ^ (f * b) := by
    rw [zpow_sub₀ (by push_cast; exact pow_ne_zero _ hp), zpow_natCast, zpow_natCast]
    push_cast; rw [← pow_mul, ← pow_mul]
  rw [e2, div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hp), one_smul]

theorem ex_holds : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) R N, PadicHodge.Ind j x.P →
    PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) R N → ∃ V, SemistableCompatibility.Z.IsTransportedWeilDeligneRep x j ι R N V := by
  intro n x j ι r R N hj hR
  have := x.max
  have := x.fd
  obtain ⟨f, hf⟩ := exists_q_eq_prime_pow₂ x j hj
  choose s hsL hsr hsD using lift x j hj hf
  have inj : Function.Injective (PadicHodge.res j) := ((PadicHodge.trans p).inj j).1
  have hsW : ∀ w, SemistableCompatibility.InWeilGroup (s w) := fun w => by
    obtain ⟨a, b, -, h⟩ := hsD w
    exact ⟨_, _, h⟩
  have smul : ∀ a b : x.W, s (a * b) = s a * s b := fun a b =>
    inj (by rw [map_mul, hsr, hsr, hsr]; rfl)
  have s1 : s 1 = 1 := inj (by rw [map_one, hsr]; rfl)
  obtain ⟨hnil, hunit, hmul, hrel, U, hU, hU1⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).str n _ _ R N hR
  have R1 : R 1 = 1 := by
    have e := hmul 1 (one_mem _) 1 (one_mem _) (s1 ▸ hsW 1) (s1 ▸ hsW 1)
    rw [mul_one] at e
    obtain ⟨u, hu⟩ := hunit 1 (one_mem _) (s1 ▸ hsW 1)
    have e2 : (u : Matrix (Fin n) (Fin n) (Ql p)) * R (s 1) = u * 1 := by rw [mul_one, hu, s1]; exact e.symm
    rw [← s1]; exact (Units.mul_right_inj u).1 e2
  let A : x.W →* WeilDeligneTheory.Mat n ℂ :=
    { toFun := fun w => (R (s w)).map ι
      map_one' := by simp only [s1, R1, Matrix.map_one _ (map_zero _) (map_one _)]
      map_mul' := fun a b => by
        simp only [smul a b, hmul _ (hsL a) _ (hsL b) (hsW a) (hsW b), Matrix.map_mul] }
  obtain ⟨k', -, hk', hle⟩ := ((PadicHodge.trans p).op x.P j x.k hj x.fd).2.2 U hU
  let V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n :=
    { ρ := A
      N := N.map ι
      smooth := ⟨k', hk', fun g hgI hgN => by
        have hγ : s g ∈ PadicHodge.localGaloisComap j k' x.P := by
          show PadicHodge.res j (s g) ∈ AutomorphyLiftingStatement.loc k' x.P
          rw [hsr]; exact ⟨(WeilDeligneTheory.weilGroup_le_loc g.2).1, hgN⟩
        have hDeg : PadicHodge.Deg (s g) 0 0 := ((PadicHodge.trans p).ine x.P j (s g) hj).1 (by rw [hsr]; exact hgI.1)
        show (R (s g)).map ι = 1
        rw [hU1 _ (hle hγ) (hsL g) hDeg]; simp⟩
      nil := hnil.map (RingHom.mapMatrix ι.toRingHom)
      rel := fun w => by
        obtain ⟨a, b, hab, hD⟩ := hsD w
        have e := map_rel ι (hrel (s w) (hsL w) (f * a) (f * b) hD)
        show (R (s w)).map ι * N.map ι = (GaloisComparison.qq x.k x.P : ℂ) ^ WeilDeligneTheory.deg x.k x.P w • (N.map ι * (R (s w)).map ι)
        have hq : GaloisComparison.qq x.k x.P = p ^ f := hf
        rw [hab, hq]
        exact rel_of e }
  refine ⟨V, rfl, fun γ hγ w hw => ?_⟩
  have : s w = γ := inj (by rw [hsr]; exact hw)
  show (R (s w)).map ι = _
  rw [this]

end SemistableCompatibility.WeilGroupLifting

end
end
section

open scoped NumberField Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.JordanTypeRanks₂
variable {p : ℕ} [Fact p.Prime]
open SemistableCompatibility.WeilGroupLifting

theorem lift' (x : WeilDeligneTheory.Pt) (j : Qb →+* Ql p) (hj : PadicHodge.Ind j x.P) (w : x.W) :
    ∃ γ, γ ∈ PadicHodge.localGaloisComap j x.k x.P ∧ PadicHodge.res j γ = w ∧ SemistableCompatibility.InWeilGroup γ := by
  obtain ⟨f, hf⟩ := exists_q_eq_prime_pow₂ x j hj
  obtain ⟨γ, h1, h2, a, b, -, h3⟩ := lift x j hj hf w
  exact ⟨γ, h1, h2, _, _, h3⟩

theorem chP_eq_zero_of_not_mem_weilGroup {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) {g : G} (hg : g ∉ x.W) : WeilDeligneTheory.chP x φ g = 0 := by
  induction φ using Multiset.induction_on with
  | empty => simp [WeilDeligneTheory.chP]
  | cons a φ ih =>
    have e : WeilDeligneTheory.chP x (a ::ₘ φ) g = a.1.1.1 g * WeilDeligneTheory.seg x a.1.2 a.2 g + WeilDeligneTheory.chP x φ g := by simp [WeilDeligneTheory.chP]
    rw [e, ih]
    obtain ⟨n, ρ, -, -, -, h⟩ := a.1.1.2
    rw [h]; simp [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, hg]

theorem par_eq_of_pw : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V V', PadicHodge.Ind j x.P →
    SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP x j ι r V → SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP x j ι r V' → V.par = V'.par := by
  intro n x j ι r V V' hj hV hV'
  obtain ⟨R, N, hR, hN, hρ⟩ := hV
  obtain ⟨R', N', hR', hN', hρ'⟩ := hV'
  obtain ⟨Y, eN, eR⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).uq n _ _ R N R' N' hR hR'
  have hI : V.Iso V' := by
    refine ⟨Units.map (RingHom.mapMatrix ι.toRingHom).toMonoidHom Y, ?_, fun w => ?_⟩
    · show Y.val.map ι * V.N = V'.N * Y.val.map ι
      rw [hN, hN']
      have := congrArg (fun M => M.map ι) eN
      simp only [Matrix.map_mul] at this
      exact this.symm
    · obtain ⟨γ, hγ, hr, hw⟩ := lift' x j hj w
      show Y.val.map ι * V.ρ w = V'.ρ w * Y.val.map ι
      rw [hρ γ hγ w hr.symm, hρ' γ hγ w hr.symm]
      have := congrArg (fun M => M.map ι) (eR γ hγ hw)
      simp only [Matrix.map_mul] at this
      exact this.symm
  exact WeilDeligneTheory.P.par_ext (WeilDeligneTheory.P.prim_iso hI)


theorem sup_holds : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) R N (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (φ : WeilDeligneTheory.Par x), PadicHodge.Ind j x.P →
    SemistableCompatibility.Z.IsTransportedWeilDeligneRep x j ι R N V →
    (∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, PadicHodge.res j γ ∈ x.W → ι (R γ).trace = WeilDeligneTheory.chP x φ (PadicHodge.res j γ)) →
    SymmetricPowerDeduction.Loc.sup (l := WeilDeligneTheory.locOf x) V.par = SymmetricPowerDeduction.Loc.sup φ := by
  intro n x j ι R N V φ hj hRd htr
  refine (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 (funext fun g => ?_)
  rw [WeilDeligneTheory.P.character_par V]
  by_cases hg : g ∈ x.W
  · obtain ⟨γ, hγ, hr, -⟩ := lift' x j hj ⟨g, hg⟩
    have e := htr γ hγ (by rw [hr]; exact hg)
    rw [hr] at e
    rw [← e]
    simp only [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hg]
    rw [hRd.2 γ hγ ⟨g, hg⟩ hr.symm]
    simp [Matrix.trace, map_sum]
  · rw [chP_eq_zero_of_not_mem_weilGroup φ hg]
    simp [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, hg]

theorem rank_conj {n : ℕ} {F : Type} [Field F] (Y : GL (Fin n) F) {N M : Matrix (Fin n) (Fin n) F}
    (e : M * Y.val = Y.val * N) (k : ℕ) : (N ^ k).rank = (M ^ k).rank := by
  have hN : N = (Y⁻¹).val * M * Y.val := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hY : IsUnit Y.val.det := (Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit
  have hY' : IsUnit (Y⁻¹).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (Y⁻¹).isUnit
  rw [hN, Units.conj_pow', Matrix.rank_mul_eq_left_of_isUnit_det _ _ hY,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hY']

theorem rk_holds : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V J, PadicHodge.Ind j x.P → SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP x j ι r V →
    TyL J (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) → ∀ k, PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf x) k V.par = rkJ J k := by
  intro n x j ι r V J hj hV hJ k
  obtain ⟨R, N, hR, hN, -⟩ := hV
  obtain ⟨R', hR'⟩ := hJ
  obtain ⟨Y, eN, -⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).uq n _ _ R N R' _ hR hR'
  have hnil := ((SemistableCompatibility.A.weilDeligneLaws_holds p).str n _ _ R N hR).1
  rw [PhiModuleTheory.N.WeilDeligneParameterRank.rk_par, hN]
  have e : (N.map ι) ^ k = (N ^ k).map ι := by
    show (RingHom.mapMatrix ι.toRingHom N) ^ k = RingHom.mapMatrix ι.toRingHom (N ^ k)
    rw [map_pow]
  rw [e, PhiModuleTheory.N.BaseChangeFinrank.finrank_map]
  show (N ^ k).rank = _
  rw [rank_conj Y eN k]
  exact (((SemistableCompatibility.A.weilDeligneLaws_holds p).jordanForm (Ql p) n N N hnil).2.2 J).2 k

theorem exists_tyL_of_pw₂ : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V, SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP x j ι r V →
    ∃ J, TyL J (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) := by
  intro n x j ι r V hV
  obtain ⟨R, N, hR, -, -⟩ := hV
  have hnil := ((SemistableCompatibility.A.weilDeligneLaws_holds p).str n _ _ R N hR).1
  obtain ⟨J, hJ⟩ := ((SemistableCompatibility.A.weilDeligneLaws_holds p).jordanForm (Ql p) n N N hnil).1
  let Jm : Matrix (Fin n) (Fin n) (Ql p) := J.map (Int.castRingHom _)
  obtain ⟨Y, eY⟩ := ((SemistableCompatibility.A.weilDeligneLaws_holds p).jordanForm (Ql p) n N Jm hnil).2.1 fun i => by
    rw [hJ i, (((SemistableCompatibility.A.weilDeligneLaws_holds p).jordanForm (Ql p) n N N hnil).2.2 J).2 i]
  have h := (SemistableCompatibility.A.weilDeligneLaws_holds p).conj n _ _ R N Y⁻¹ hR
  have e : (Y⁻¹)⁻¹.val * N * (Y⁻¹).val = Jm := by
    rw [inv_inv, ← eY, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e] at h
  exact ⟨J, _, h⟩

end SemistableCompatibility.JordanTypeRanks₂

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility.Z
variable (p : ℕ) [Fact p.Prime]

theorem exists_rd_of_isWD : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) R N, PadicHodge.Ind j x.P →
    PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) R N → ∃ V, IsTransportedWeilDeligneRep x j ι R N V :=
  SemistableCompatibility.WeilGroupLifting.ex_holds

theorem pw_par_unique : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V V', PadicHodge.Ind j x.P →
    IsWeilDeligneRepAtPlaceOverP x j ι r V → IsWeilDeligneRepAtPlaceOverP x j ι r V' → V.par = V'.par :=
  SemistableCompatibility.JordanTypeRanks₂.par_eq_of_pw

theorem support_eq_of_trace_eq_chP : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) R N (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (φ : WeilDeligneTheory.Par x), PadicHodge.Ind j x.P →
    IsTransportedWeilDeligneRep x j ι R N V → (∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, PadicHodge.res j γ ∈ x.W → ι (R γ).trace = WeilDeligneTheory.chP x φ (PadicHodge.res j γ)) →
    SymmetricPowerDeduction.Loc.sup (l := WeilDeligneTheory.locOf x) V.par = SymmetricPowerDeduction.Loc.sup φ :=
  SemistableCompatibility.JordanTypeRanks₂.sup_holds

theorem rkP_par_eq_rkJ : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V J, PadicHodge.Ind j x.P → IsWeilDeligneRepAtPlaceOverP x j ι r V →
    TyL J (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) → ∀ k, PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf x) k V.par = rkJ J k :=
  SemistableCompatibility.JordanTypeRanks₂.rk_holds

theorem exists_tyL_of_pw : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V, IsWeilDeligneRepAtPlaceOverP x j ι r V →
    ∃ J, TyL J (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) :=
  SemistableCompatibility.JordanTypeRanks₂.exists_tyL_of_pw₂

end SemistableCompatibility.Z
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SemistableCompatibility.WeilLiftDegree
variable {p : ℕ} [Fact p.Prime]

theorem qPow : RegularReciprocity.SemisimpleCompatibilityAtP.ResidueCardPrimePower :=
  RegularReciprocity.SemisimpleCompatibilityAtP.qPow_of (fun _ _ _ _ h => LarsenPink.Ind.mem h) (fun k _ P _ => DworkFamily.G.BaseFieldRootsOfUnity.fin_res k P)

theorem lift (y : Pt) (j : Qb →+* PadicHodge.Qp p) (hj : PadicHodge.Ind j y.P) {g : G} (hg : g ∈ y.W) :
    ∃ γ ∈ PadicHodge.localGaloisComap j y.k y.P, PadicHodge.res j γ = g ∧ SemistableCompatibility.InWeilGroup γ := by
  obtain ⟨f, hf⟩ := qPow p y.k y.P j y.max hj
  have hD : g ∈ y.D := (weil.le y).2 hg
  obtain ⟨γ, hγ⟩ : g ∈ (PadicHodge.res j).range := ((PadicHodge.trans p).range y.P j hj).symm ▸ hD.1
  have hγ' : PadicHodge.res j γ = g := hγ
  refine ⟨γ, ?_, hγ', ?_⟩
  · show PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc y.k y.P
    rw [hγ']; exact hD
  · obtain ⟨n, hn⟩ := (weil.mem _ _).1 hg
    obtain ⟨-, a, b, -, hz⟩ := hn
    refine ⟨f * a, f * b, RegularReciprocity.WeilDeligneComparison₂.frobeniusDegreeResidue_holds p y.P j γ (f * a) (f * b) (f * a) (f * b) y.max hj (fun z => ?_)
      (Nat.add_comm _ _)⟩
    have e := hz z
    change (PadicHodge.res j γ • z) ^ p ^ (f * b) - z ^ p ^ (f * a) ∈ y.P
    rw [hγ']
    have hq : GaloisComparison.qq y.k y.P = p ^ f := hf
    rw [hq, ← pow_mul, ← pow_mul] at e
    exact e

end SemistableCompatibility.WeilLiftDegree
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SemistableCompatibility.WeilDeligneBlockSplitting
variable {p n : ℕ} [Fact p.Prime]

theorem bd_eq {t : ℕ} {d : Fin t → ℕ} (f : Fin n ≃ Σ i, Fin (d i)) {α : Type} [Zero α]
    (F : ∀ i, Matrix (Fin (d i)) (Fin (d i)) α) : RegularReciprocity.SemisimpleCompatibilityAtP.ReindexedBlockDiagonal₂ f F = RegularReciprocity.BlockDiagonalGeometric.bd f F := by
  unfold RegularReciprocity.SemisimpleCompatibilityAtP.ReindexedBlockDiagonal₂ RegularReciprocity.BlockDiagonalGeometric.bd
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.blockDiagonal'_apply]
  split_ifs <;> rfl

theorem wd_blk {H : Subgroup (PadicHodge.Γ p)} {t : ℕ} {d : Fin t → ℕ} (f : Fin n ≃ Σ i, Fin (d i))
    (X : GL (Fin n) (PadicHodge.Qp p)) (ρ : PadicHodge.LRep p n) (σ : ∀ i, PadicHodge.LRep p (d i))
    (hX : ∀ γ ∈ H, (X * ρ γ * X⁻¹).val = RegularReciprocity.BlockDiagonalGeometric.bd f fun i => (σ i γ).val) (hρ : PadicHodge.IsRepL H ρ)
    (R : ∀ i, PadicHodge.Γ p → Matrix (Fin (d i)) (Fin (d i)) (PadicHodge.Qp p))
    (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (PadicHodge.Qp p)) (hR : ∀ i, PadicHodge.IsWeilDeligneRepOf H (σ i) (R i) (M i)) :
    PadicHodge.IsWeilDeligneRepOf H ρ (fun γ => RegularReciprocity.BlockDiagonalGeometric.bd f fun i => R i γ) (RegularReciprocity.BlockDiagonalGeometric.bd f M) := by
  let ρ' : PadicHodge.LRep p n := fun γ => RegularReciprocity.SemisimpleCompatibilityAtP.BDu f fun i => σ i γ
  have hconj : ∀ γ ∈ H, ρ' γ = X * ρ γ * X⁻¹ := fun γ hγ => Units.ext ((bd_eq f _).trans (hX γ hγ).symm)
  have hw := RegularReciprocity.SemisimpleCompatibilityAtP.block_diagonal_weil_deligne f σ ρ' (fun _ _ => rfl) (RegularReciprocity.SemisimpleCompatibilityAtP.isRepL_conj' X hconj hρ) R M hR
  simp only [bd_eq] at hw
  exact SemistableCompatibility.WeilDeligneConjugationInvariance.isWeilDeligne_conj₂ (ρ := ρ') X⁻¹ (fun γ hγ => by rw [hconj γ hγ, inv_inv]; group) hw

def splitY {t : ℕ} {d : Fin t → ℕ} (f : Fin n ≃ Σ i, Fin (d i)) (Y : GL (Fin n) (PadicHodge.Qp p)) :
    (Fin n → PadicHodge.Qp p) ≃ₗ[PadicHodge.Qp p] ∀ i, Fin (d i) → PadicHodge.Qp p :=
  ({ toFun := fun v => Y⁻¹.val *ᵥ v
     invFun := fun v => Y.val *ᵥ v
     map_add' := Matrix.mulVec_add _
     map_smul' := fun c v => Matrix.mulVec_smul _ c v
     left_inv := fun v => by simp [Matrix.mulVec_mulVec]
     right_inv := fun v => by simp [Matrix.mulVec_mulVec] } : (Fin n → PadicHodge.Qp p) ≃ₗ[PadicHodge.Qp p] (Fin n → PadicHodge.Qp p)).trans
    ((LinearEquiv.funCongrLeft (PadicHodge.Qp p) (PadicHodge.Qp p) f.symm).trans
      (LinearEquiv.piCurry (PadicHodge.Qp p) (fun i (_ : Fin (d i)) => PadicHodge.Qp p)))

theorem splitY_apply {t : ℕ} {d : Fin t → ℕ} (f : Fin n ≃ Σ i, Fin (d i)) (Y : GL (Fin n) (PadicHodge.Qp p))
    (v : Fin n → PadicHodge.Qp p) (i : Fin t) (a : Fin (d i)) : splitY f Y v i a = (Y⁻¹.val *ᵥ v) (f.symm ⟨i, a⟩) := rfl

theorem splitY_comm {t : ℕ} {d : Fin t → ℕ} (f : Fin n ≃ Σ i, Fin (d i)) (Y : GL (Fin n) (PadicHodge.Qp p))
    {A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (PadicHodge.Qp p)}
    (h : A * Y.val = Y.val * RegularReciprocity.BlockDiagonalGeometric.bd f B) (v : Fin n → PadicHodge.Qp p) (i : Fin t) :
    splitY f Y (A *ᵥ v) i = B i *ᵥ splitY f Y v i := by
  have h' : Y⁻¹.val * A = RegularReciprocity.BlockDiagonalGeometric.bd f B * Y⁻¹.val := by
    calc Y⁻¹.val * A = Y⁻¹.val * (A * Y.val) * Y⁻¹.val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = RegularReciprocity.BlockDiagonalGeometric.bd f B * Y⁻¹.val := by
          rw [h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  funext a
  rw [splitY_apply, Matrix.mulVec_mulVec, h', ← Matrix.mulVec_mulVec, RegularReciprocity.BlockDiagonalGeometric.bd_mulVec]
  rfl

end SemistableCompatibility.WeilDeligneBlockSplitting
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open SemistableCompatibility.WeilDeligneBlockSplitting

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SemistableCompatibility.PrimitivePartSum
variable {p n : ℕ} [Fact p.Prime]

theorem prim_sum (y : Pt) (j : Qb →+* PadicHodge.Qp p) (ι : PadicHodge.Qp p ≃+* ℂ) (hj : PadicHodge.Ind j y.P) (ρ : Rep n (Ol p))
    {t : ℕ} {d : Fin t → ℕ} (σ : ∀ i, Rep (d i) (Ol p)) (V : WeilDeligneRep₂ y.k y.P ℂ n) (Vi : ∀ i, WeilDeligneRep₂ y.k y.P ℂ (d i))
    (hs : RegularReciprocity.IsSum (Gal y.k) (gen ρ) (fun i => gen (σ i))) (hV : SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP y j ι ρ V)
    (hVi : ∀ i, SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP y j ι (σ i) (Vi i)) (k : ℕ) (g : G) :
    V.prim k g = ∑ i, (Vi i).prim k g := by
  obtain ⟨R, N, hR, hRd⟩ := hV
  choose R' N' hR' hRd' using hVi
  obtain ⟨f, X, hX⟩ := RegularReciprocity.BlockDiagonalGeometric.sum_equiv hs
  have hH : ∀ γ ∈ PadicHodge.localGaloisComap j y.k y.P, PadicHodge.res j γ ∈ Gal y.k := fun γ hγ => by
    have e := ((PadicHodge.trans p).op y.P j y.k hj y.fd).2.1
    rw [e] at hγ; exact hγ
  have hB := wd_blk (H := PadicHodge.localGaloisComap j y.k y.P) f X (PadicHodge.localPullbackRep j ρ) (fun i => PadicHodge.localPullbackRep j (σ i))
    (fun γ hγ => hX _ (hH γ hγ)) hR.1 R' N' hR'
  obtain ⟨Y, hYN, hYR⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).uq n _ _ _ _ R N hB hR
  by_cases hg : g ∈ y.W
  swap
  · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]
  obtain ⟨γ, hγH, hγg, hγW⟩ := SemistableCompatibility.WeilLiftDegree.lift y j hj hg
  have hA := splitY_comm (B := fun i => R' i γ) f Y (hYR γ hγH hγW)
  have hN := splitY_comm f Y hYN
  let φ : PadicHodge.Qp p →+* ℂ := ι.toRingHom
  let e := splitY f Y
  let Rm : ∀ i, Matrix (Fin (d i)) (Fin n) ℂ := fun i => (RegularReciprocity.PrimitiveSumExponent.projectionMatrix e i).map φ
  let Im : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ := fun i => (RegularReciprocity.PrimitiveSumExponent.inclusionMatrix₂ e i).map φ
  have hρV : V.ρ ⟨g, hg⟩ = (R γ).map φ := hRd.2 γ hγH ⟨g, hg⟩ hγg.symm
  have hNV : V.N = N.map φ := hRd.1
  have e0 : V.prim k g = WeilDeligneTheory.P.pr (WeilDeligneTheory.P.L ((R γ).map φ)) (WeilDeligneTheory.P.L (N.map φ)) k := by
    have := WeilDeligneTheory.P.prim_eq V k ⟨g, hg⟩
    rw [hρV, hNV] at this; exact this
  have ei : ∀ i, (Vi i).prim k g = WeilDeligneTheory.P.pr (WeilDeligneTheory.P.L ((R' i γ).map φ)) (WeilDeligneTheory.P.L ((N' i).map φ)) k := fun i => by
    have := WeilDeligneTheory.P.prim_eq (Vi i) k ⟨g, hg⟩
    have h1 : (Vi i).ρ ⟨g, hg⟩ = (R' i γ).map φ := (hRd' i).2 γ hγH ⟨g, hg⟩ hγg.symm
    have h2 : (Vi i).N = (N' i).map φ := (hRd' i).1
    rw [h1, h2] at this; exact this
  have hrel : WeilDeligneTheory.P.L ((R γ).map φ) * WeilDeligneTheory.P.L (N.map φ) =
      (GaloisComparison.qq y.k y.P : ℂ) ^ deg y.k y.P g • (WeilDeligneTheory.P.L (N.map φ) * WeilDeligneTheory.P.L ((R γ).map φ)) := by
    have := WeilDeligneTheory.P.rel V ⟨g, hg⟩
    rw [hρV, hNV] at this; exact this
  have h1 : ∀ i, Rm i * Im i = 1 := fun i => by
    simp only [Rm, Im]
    rw [← Matrix.map_mul, RegularReciprocity.PrimitiveSumExponent.rmat_mul_imat, Matrix.map_one _ φ.map_zero φ.map_one]
  have hsum : ∑ i, Im i * Rm i = 1 := by
    have : ∀ i, Im i * Rm i = φ.mapMatrix (RegularReciprocity.PrimitiveSumExponent.inclusionMatrix₂ e i * RegularReciprocity.PrimitiveSumExponent.projectionMatrix e i) := fun i => by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul]
    simp only [this]
    rw [← map_sum, RegularReciprocity.PrimitiveSumExponent.sum_imat_mul_rmat, map_one]
  have cA : ∀ i, Im i * Rm i * (R γ).map φ = (R γ).map φ * (Im i * Rm i) := fun i => by
    have := congrArg (fun M => M.map φ) (RegularReciprocity.PrimitiveSumExponent.blk_comm e hA i)
    simpa only [Matrix.map_mul] using this
  have cN : ∀ i, Im i * Rm i * N.map φ = N.map φ * (Im i * Rm i) := fun i => by
    have := congrArg (fun M => M.map φ) (RegularReciprocity.PrimitiveSumExponent.blk_comm e hN i)
    simpa only [Matrix.map_mul] using this
  have hpr := RegularReciprocity.PrimitiveSumExponent.pr_eq_sum_blocks _ _ Rm Im h1 hsum cA cN (WeilDeligneTheory.P.nu_ne ℂ y _) hrel k
  rw [e0, hpr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ei i]
  have a1 : Rm i * (R γ).map φ * Im i = (R' i γ).map φ := by
    simp only [Rm, Im]
    rw [← Matrix.map_mul, ← Matrix.map_mul, RegularReciprocity.PrimitiveSumExponent.blk_eq e hA i]
  have a2 : Rm i * N.map φ * Im i = (N' i).map φ := by
    simp only [Rm, Im]
    rw [← Matrix.map_mul, ← Matrix.map_mul, RegularReciprocity.PrimitiveSumExponent.blk_eq e hN i]
  rw [a1, a2]

end SemistableCompatibility.PrimitivePartSum
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace SemistableCompatibility.ParameterDirectSum
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {p n : ℕ} [Fact p.Prime]

theorem par_sum (y : Pt) (j : Qb →+* PadicHodge.Qp p) (ι : PadicHodge.Qp p ≃+* ℂ) (hj : PadicHodge.Ind j y.P) (ρ : Rep n (Ol p))
    {t : ℕ} {d : Fin t → ℕ} (σ : ∀ i, Rep (d i) (Ol p)) (V : WeilDeligneRep₂ y.k y.P ℂ n) (Vi : ∀ i, WeilDeligneRep₂ y.k y.P ℂ (d i))
    (hs : RegularReciprocity.IsSum (Gal y.k) (gen ρ) (fun i => gen (σ i))) (hV : SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP y j ι ρ V)
    (hVi : ∀ i, SemistableCompatibility.Z.IsWeilDeligneRepAtPlaceOverP y j ι (σ i) (Vi i)) : V.par = ∑ i, (Vi i).par := by
  have hp : ∀ k, V.prim k = ∑ i, (Vi i).prim k := fun k => funext fun g => by
    rw [Finset.sum_apply]; exact SemistableCompatibility.PrimitivePartSum.prim_sum y j ι hj ρ σ V Vi hs hV hVi k g
  have hM : ∀ i, d i ≤ n + ∑ i, d i := fun i =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  apply WeilDeligneTheory.Z_inj WeilDeligneTheory.weil y
  funext u g
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, WeilDeligneTheory.P.Z_par _ (Nat.le_add_right n (∑ i, d i))]
  simp only [fun i => WeilDeligneTheory.P.Z_par (Vi i) (hM i) u g, hp, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

end SemistableCompatibility.ParameterDirectSum

namespace SemistableCompatibility.Z
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity

theorem exists_pw_restrict (p : ℕ) [Fact p.Prime]
    (hex : ∀ n (x : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) R N, PadicHodge.Ind j x.P →
      PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j r) R N → ∃ V, IsTransportedWeilDeligneRep x j ι R N V) :
    ∀ n (x y : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) V, x.IsLocalExtension y → PadicHodge.Ind j x.P → IsWeilDeligneRepAtPlaceOverP x j ι r V →
      ∃ V', IsWeilDeligneRepAtPlaceOverP y j ι r V' ∧ ∀ a ∈ V.par, ∃ b ∈ V'.par, b.2 = a.2 := by
  intro n x y j ι r V hle hI hV
  obtain ⟨R, N, hwd, hrd⟩ := hV
  have hIy : PadicHodge.Ind j y.P := hle.2 ▸ hI
  have opx := (PadicHodge.trans p).op x.P j x.k hI x.fd
  have opy := (PadicHodge.trans p).op y.P j y.k hIy y.fd
  have hsub : PadicHodge.localGaloisComap j y.k y.P ≤ PadicHodge.localGaloisComap j x.k x.P := fun γ hγ => by
    rw [opy.2.1] at hγ; rw [opx.2.1]; exact Gal_anti hle.1 hγ
  have hwd' : PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j y.k y.P) (PadicHodge.localPullbackRep j r) R N := by
    obtain ⟨⟨-, a2, a3⟩, H₀, W, b, -, d, f, g⟩ := hwd
    refine ⟨⟨opy.1, fun u hu v hv => a2 u (hsub hu) v (hsub hv), a3.mono fun u hu => hsub hu⟩,
      H₀ ⊓ PadicHodge.localGaloisComap j y.k y.P, W, ?_, inf_le_right, fun u hu => d u hu.1, f, fun u hu => g u (hsub hu)⟩
    rw [Subgroup.coe_inf]; exact b.inter opy.1
  obtain ⟨V', hV'⟩ := hex n y j ι r R N hIy hwd'
  refine ⟨V', ⟨R, N, hwd', hV'⟩, ?_⟩
  have hWy : ∀ g ∈ y.W, g ∈ x.W := fun g hg => by
    rw [(WeilDeligneTheory.weil.sub x y hle).1] at hg; exact hg.1
  have hρ : ∀ (g : G) (a : g ∈ y.W) (b : g ∈ x.W), V'.ρ ⟨g, a⟩ = V.ρ ⟨g, b⟩ := fun g a b => by
    obtain ⟨γ, hγ, hγg, -⟩ := SemistableCompatibility.WeilLiftDegree.lift y j hIy a
    rw [hV'.2 γ hγ ⟨g, a⟩ hγg.symm, hrd.2 γ (hsub hγ) ⟨g, b⟩ hγg.symm]
  have e := SemistableCompatibility.ParameterRestriction.par_res hle V V' fun k g hg =>
    SemistableCompatibility.ParameterRestriction.prim_eq hWy V V' (hV'.1.trans hrd.1.symm) hρ k g hg
  intro a ha
  rw [e]
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero (TotallyRealAndCMFunctoriality.restrict_irreducible_ne_zero LocalCoefficients.wlf hle a.1)
  exact ⟨(c, a.2), Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨c, hc, rfl⟩⟩, rfl⟩

theorem par_mem_of_direct_sum (p : ℕ) [Fact p.Prime] :
    ∀ n (y : WeilDeligneTheory.Pt) j (ι : Ql p ≃+* ℂ) (ρ : Rep n (Ol p)) (t : ℕ) (d : Fin t → ℕ) (σ : ∀ i, Rep (d i) (Ol p)) V
      (Vi : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ (d i)), PadicHodge.Ind j y.P → IsRep (Gal y.k) ρ → (∀ i, IsRep (Gal y.k) (σ i)) →
      RegularReciprocity.IsSum (Gal y.k) (gen ρ) (fun i => gen (σ i)) → IsWeilDeligneRepAtPlaceOverP y j ι ρ V → (∀ i, IsWeilDeligneRepAtPlaceOverP y j ι (σ i) (Vi i)) →
      ∀ a ∈ V.par, ∃ i, ∃ b ∈ (Vi i).par, b.2 = a.2 := by
  intro n y j ι ρ t d σ V Vi hj hr hσ hs hV hVi a ha
  rw [SemistableCompatibility.ParameterDirectSum.par_sum y j ι hj ρ σ V Vi hs hV hVi] at ha
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
  exact ⟨i, a, hi, rfl⟩

end SemistableCompatibility.Z
end
end
