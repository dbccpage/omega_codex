import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.SplitFrobeniusDensity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Reciprocity.RegularWeight.Algebra.Patching.TruncatedPowerSeries
section

open scoped NumberField Pointwise Topology
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace FramedDeformation.ChebotarevSplitPlaces
noncomputable section

theorem nat_smul (s : G) (n : ℕ) : s • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb s) n

theorem prime_le_residueCard (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hpP : (p : Zb) ∈ P) : p ≤ GaloisComparison.qq k P := by
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  let := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  have : (P.under (𝓞 k)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  let : Field (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.Quotient.field _
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((p : ℕ) : 𝓞 k ⧸ P.under (𝓞 k)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (P.under (𝓞 k))), Ideal.Quotient.eq_zero_iff_mem]
    exact (nat_mem_under k P p).2 hpP
  have : CharP (𝓞 k ⧸ P.under (𝓞 k)) p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 k ⧸ P.under (𝓞 k)) p
  unfold GaloisComparison.qq
  rw [Nat.card_eq_fintype_card, hn]
  exact Nat.le_self_pow n.ne_zero p

theorem residueCard_eq_of_frobenius {k : Fld} [NumberField k] {P P' : Ideal Zb} [P.IsMaximal] [P'.IsMaximal] {φ : G}
    (h : IsFrob k P φ) (h' : IsFrob k P' φ) : GaloisComparison.qq k P = GaloisComparison.qq k P' := by
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨r, hr, hrP⟩ := exists_prime_under P'
  obtain ⟨m, hm, hmp⟩ := Nat.exists_infinite_primes (GaloisComparison.qq k P + GaloisComparison.qq k P' + p + r + 1)
  have m1 : (m : Zb) ∉ P := fun e => by
    have := prime_unique (Ideal.IsMaximal.ne_top inferInstance) hp hmp hpP e; omega
  have m2 : (m : Zb) ∉ P' := fun e => by
    have := prime_unique (Ideal.IsMaximal.ne_top inferInstance) hr hmp hrP e; omega
  have : NeZero ((m : ℕ) : Qb) := ⟨by exact_mod_cast hmp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
  have e1 := frob_root m1 hζ.pow_eq_one h
  have e2 := frob_root m2 hζ.pow_eq_one h'
  exact hζ.pow_inj (by omega) (by omega) (e1.symm.trans e2)

theorem cheb_pt {F L : Fld} [NumberField L] (hCM : PolarisedDeformation.CM F L) (T T₂ : Finset (Ideal Zb)) {l : ℕ} (hl : l.Prime) {g : G} (hg : g ∈ Gal L) (N : Fld)
    (hN : FiniteDimensional ℚ N) :
    ∃ φ : G, (∃ (w : TameTaylorWilesSystems.Pl L) (P : Ideal Zb), (TameTaylorWilesSystems.Gd F T w ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) ∧
      TameTaylorWilesSystems.Ov w P ∧ IsFrob L P φ) ∧
      (∀ (w' : TameTaylorWilesSystems.Pl L) (P' : Ideal Zb), TameTaylorWilesSystems.Ov w' P' → IsFrob L P' φ → ∀ P'' ∈ T₂, ¬ TameTaylorWilesSystems.Ov w' P'') ∧
      φ⁻¹ * g⁻¹ ∈ Gal N := by
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have fdL : FiniteDimensional ℚ L := hCM.fd
  have fdF : FiniteDimensional ℚ F := hCM.tr.1
  have nfF : NumberField F := nf F
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fdL hN)
  obtain ⟨B', hB'p, hB'⟩ := TameTaylorWilesSystems.CommonEigenvectors.ex_B' F T
  classical
  let K : ℕ := T₂.sup (GaloisComparison.qq L)
  let B₂ : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  obtain ⟨P, p1, p2, p3, φ, p4, p5⟩ := hc F M c1 (c3.over (hCM.le.trans (le_sup_left.trans c2))) g⁻¹
    (Gal_anti hCM.le (inv_mem hg)) (insert l (B' ∪ B₂)) (fun p hp => by
      rcases Finset.mem_insert.1 hp with h | h
      · exact h ▸ hl
      · rcases Finset.mem_union.1 h with h | h
        · exact hB'p p h
        · exact (Finset.mem_filter.1 h).2)
  have : P.IsMaximal := p1
  have hML : Gal M ≤ Gal L := Gal_anti (le_sup_left.trans c2)
  have hMN : Gal M ≤ Gal N := Gal_anti (le_sup_right.trans c2)
  have φL : φ ∈ Gal L := by
    have := mul_mem (hML p5) hg
    rw [mul_assoc, inv_mul_cancel, mul_one] at this
    simpa using inv_mem this
  have split : loc F P ≤ Gal L := fun h hh => by
    obtain ⟨w, hw, hw'⟩ := exists_mem_weilGroup_inv_mul_mem_gal M hh
    have d := frob_dec p4 hw
    have hwL : w ∈ Gal L := by
      have h1 : (φ ^ deg F P w)⁻¹ * w ∈ Gal L := hML (p3 d)
      have h2 : φ ^ deg F P w ∈ Gal L := zpow_mem φL _
      simpa using mul_mem h2 h1
    simpa using mul_mem hwL (hML hw')
  have hqq : GaloisComparison.qq L P = GaloisComparison.qq F P := by
    obtain ⟨f, -, hf⟩ := exists_residueCard_eq_pow₃ hCM.le P
    have h1 := TotallyRealAndCMFunctoriality.fdeg_eq_one_of_splitAt hCM.le p1 split
    rw [AutomorphicRepresentationsGL.relativeResidueDegree₂, hf, Nat.log_pow (one_lt_residueCard₁₃ F P)] at h1
    rw [hf, h1, pow_one]
  have frobL : IsFrob L P φ := ⟨φL, fun x => by
    have := p4.2 x
    rwa [← GaloisComparison.qq, ← hqq] at this⟩
  have hOut : PolarisedDeformation.GreenbergWilesCohomology.Out F T P :=
    hB' P p1 fun p hp => p2 p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))
  have hOv : TameTaylorWilesSystems.Ov (placeUnderMaximalIdeal₃ L P) P := ⟨p1, rfl⟩
  have hGd : TameTaylorWilesSystems.Gd F T (placeUnderMaximalIdeal₃ L P) := fun P' hP' => by
    have : P'.IsMaximal := hP'.1
    obtain ⟨s, hs, e⟩ := trans_primes L P P' (hP'.2.symm ▸ rfl)
    refine ⟨fun P'' hP'' ⟨t, ht, e'⟩ => hOut P'' hP'' ⟨s⁻¹ * t, (Gal F).mul_mem ((Gal F).inv_mem (Gal_anti hCM.le hs)) ht, ?_⟩,
      fun x hx => ?_⟩
    · rw [mul_smul, ← e', e, inv_smul_smul]
    · have hx1 : s⁻¹ * x * s ∈ loc F P := ⟨by
          show (s⁻¹ * x * s) • P = P
          have hx0 : x • P' = P' := hx.1
          rw [mul_smul, mul_smul, ← e, hx0, e, inv_smul_smul],
        (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (Gal_anti hCM.le hs)) hx.2) (Gal_anti hCM.le hs)⟩
      have := split hx1
      have := (Gal L).mul_mem ((Gal L).mul_mem hs this) ((Gal L).inv_mem hs)
      simpa [mul_assoc] using this
  have hl' : ∀ P', TameTaylorWilesSystems.Ov (placeUnderMaximalIdeal₃ L P) P' → (l : Zb) ∉ P' := fun P' hP' m => by
    have : P'.IsMaximal := hP'.1
    obtain ⟨s, -, e⟩ := trans_primes L P P' (hP'.2.symm ▸ rfl)
    rw [e, Ideal.mem_pointwise_smul_iff_inv_smul_mem, nat_smul] at m
    exact p2 l (Finset.mem_insert_self _ _) m
  have hT₂ : ∀ (w' : TameTaylorWilesSystems.Pl L) (P' : Ideal Zb), TameTaylorWilesSystems.Ov w' P' → IsFrob L P' φ → ∀ P'' ∈ T₂, ¬ TameTaylorWilesSystems.Ov w' P'' :=
    fun w' P' hov hfr P'' hP'' hov'' => by
      have : P'.IsMaximal := hov.1
      have : P''.IsMaximal := hov''.1
      obtain ⟨s, hs, e⟩ := trans_primes L P'' P' (hov''.2.trans hov.2.symm)
      have hq : GaloisComparison.qq L P' = GaloisComparison.qq L P'' := by
        unfold GaloisComparison.qq; rw [← Same.under (k := L) ⟨s, hs, e⟩]
      have hK : GaloisComparison.qq L P'' ≤ K := Finset.le_sup (f := GaloisComparison.qq L) hP''
      obtain ⟨p, hp, hpP⟩ := exists_prime_under P
      have hpK : K < p := by
        by_contra c
        exact p2 p (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩))) hpP
      have h1 := prime_le_residueCard L P hp hpP
      have h2 := residueCard_eq_of_frobenius frobL hfr
      omega
  exact ⟨φ, ⟨placeUnderMaximalIdeal₃ L P, P, ⟨hGd, hl'⟩, hOv, frobL⟩, hT₂, hMN p5⟩

end
end FramedDeformation.ChebotarevSplitPlaces
end
section

open scoped NumberField Pointwise Topology
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace FramedDeformation.ChebotarevSplitPlaces₄
noncomputable section

theorem char_pow (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hpP : (p : Zb) ∈ P) : ∃ n, 0 < n ∧ GaloisComparison.qq k P = p ^ n := by
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  let := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  have : (P.under (𝓞 k)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  let : Field (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.Quotient.field _
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((p : ℕ) : 𝓞 k ⧸ P.under (𝓞 k)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (P.under (𝓞 k))), Ideal.Quotient.eq_zero_iff_mem]
    exact (nat_mem_under k P p).2 hpP
  have : CharP (𝓞 k ⧸ P.under (𝓞 k)) p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 k ⧸ P.under (𝓞 k)) p
  unfold GaloisComparison.qq
  rw [Nat.card_eq_fintype_card, hn]
  exact ⟨n, n.pos, rfl⟩

theorem cheb_pt {F L : Fld} [NumberField L] (hCM : PolarisedDeformation.CM F L) (T T₂ : Finset (Ideal Zb)) {l : ℕ} (hl : l.Prime) {g : G} (hg : g ∈ Gal L) (N : Fld)
    (hN : FiniteDimensional ℚ N) :
    ∃ φ : G, (∃ (w : TameTaylorWilesSystems.Pl L) (P : Ideal Zb), (TameTaylorWilesSystems.Gd F T w ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) ∧
      TameTaylorWilesSystems.Ov w P ∧ IsFrob L P φ) ∧
      (∀ (w' : TameTaylorWilesSystems.Pl L) (P' : Ideal Zb), TameTaylorWilesSystems.Ov w' P' → IsFrob L P' φ → ∀ P₁, TameTaylorWilesSystems.Ov w' P₁ → ∀ P'' ∈ T₂, ¬ Same F P₁ P'') ∧
      φ⁻¹ * g⁻¹ ∈ Gal N := by
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have fdL : FiniteDimensional ℚ L := hCM.fd
  have fdF : FiniteDimensional ℚ F := hCM.tr.1
  have nfF : NumberField F := nf F
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fdL hN)
  obtain ⟨B', hB'p, hB'⟩ := TameTaylorWilesSystems.CommonEigenvectors.ex_B' F T
  classical
  let K : ℕ := T₂.sup (GaloisComparison.qq F)
  let B₂ : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  obtain ⟨P, p1, p2, p3, φ, p4, p5⟩ := hc F M c1 (c3.over (hCM.le.trans (le_sup_left.trans c2))) g⁻¹
    (Gal_anti hCM.le (inv_mem hg)) (insert l (B' ∪ B₂)) (fun p hp => by
      rcases Finset.mem_insert.1 hp with h | h
      · exact h ▸ hl
      · rcases Finset.mem_union.1 h with h | h
        · exact hB'p p h
        · exact (Finset.mem_filter.1 h).2)
  have : P.IsMaximal := p1
  have hML : Gal M ≤ Gal L := Gal_anti (le_sup_left.trans c2)
  have hMN : Gal M ≤ Gal N := Gal_anti (le_sup_right.trans c2)
  have φL : φ ∈ Gal L := by
    have := mul_mem (hML p5) hg
    rw [mul_assoc, inv_mul_cancel, mul_one] at this
    simpa using inv_mem this
  have split : loc F P ≤ Gal L := fun h hh => by
    obtain ⟨w, hw, hw'⟩ := exists_mem_weilGroup_inv_mul_mem_gal M hh
    have d := frob_dec p4 hw
    have hwL : w ∈ Gal L := by
      have h1 : (φ ^ deg F P w)⁻¹ * w ∈ Gal L := hML (p3 d)
      have h2 : φ ^ deg F P w ∈ Gal L := zpow_mem φL _
      simpa using mul_mem h2 h1
    simpa using mul_mem hwL (hML hw')
  have hqq : GaloisComparison.qq L P = GaloisComparison.qq F P := by
    obtain ⟨f, -, hf⟩ := exists_residueCard_eq_pow₃ hCM.le P
    have h1 := TotallyRealAndCMFunctoriality.fdeg_eq_one_of_splitAt hCM.le p1 split
    rw [AutomorphicRepresentationsGL.relativeResidueDegree₂, hf, Nat.log_pow (one_lt_residueCard₁₃ F P)] at h1
    rw [hf, h1, pow_one]
  have frobL : IsFrob L P φ := ⟨φL, fun x => by
    have := p4.2 x
    rwa [← GaloisComparison.qq, ← hqq] at this⟩
  have hOut : PolarisedDeformation.GreenbergWilesCohomology.Out F T P :=
    hB' P p1 fun p hp => p2 p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))
  have hOv : TameTaylorWilesSystems.Ov (placeUnderMaximalIdeal₃ L P) P := ⟨p1, rfl⟩
  have hGd : TameTaylorWilesSystems.Gd F T (placeUnderMaximalIdeal₃ L P) := fun P' hP' => by
    have : P'.IsMaximal := hP'.1
    obtain ⟨s, hs, e⟩ := trans_primes L P P' (hP'.2.symm ▸ rfl)
    refine ⟨fun P'' hP'' ⟨t, ht, e'⟩ => hOut P'' hP'' ⟨s⁻¹ * t, (Gal F).mul_mem ((Gal F).inv_mem (Gal_anti hCM.le hs)) ht, ?_⟩,
      fun x hx => ?_⟩
    · rw [mul_smul, ← e', e, inv_smul_smul]
    · have hx1 : s⁻¹ * x * s ∈ loc F P := ⟨by
          show (s⁻¹ * x * s) • P = P
          have hx0 : x • P' = P' := hx.1
          rw [mul_smul, mul_smul, ← e, hx0, e, inv_smul_smul],
        (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (Gal_anti hCM.le hs)) hx.2) (Gal_anti hCM.le hs)⟩
      have := split hx1
      have := (Gal L).mul_mem ((Gal L).mul_mem hs this) ((Gal L).inv_mem hs)
      simpa [mul_assoc] using this
  have hl' : ∀ P', TameTaylorWilesSystems.Ov (placeUnderMaximalIdeal₃ L P) P' → (l : Zb) ∉ P' := fun P' hP' m => by
    have : P'.IsMaximal := hP'.1
    obtain ⟨s, -, e⟩ := trans_primes L P P' (hP'.2.symm ▸ rfl)
    rw [e, Ideal.mem_pointwise_smul_iff_inv_smul_mem, FramedDeformation.ChebotarevSplitPlaces.nat_smul] at m
    exact p2 l (Finset.mem_insert_self _ _) m
  have hT₂ : ∀ (w' : TameTaylorWilesSystems.Pl L) (P' : Ideal Zb), TameTaylorWilesSystems.Ov w' P' → IsFrob L P' φ → ∀ P₁, TameTaylorWilesSystems.Ov w' P₁ →
      ∀ P'' ∈ T₂, ¬ Same F P₁ P'' :=
    fun w' P' hov hfr P₁ hov₁ P'' hP'' hS => by
      have : P'.IsMaximal := hov.1
      have : P₁.IsMaximal := hov₁.1
      obtain ⟨p, hp, hpP⟩ := exists_prime_under P
      obtain ⟨r, hr, hrP⟩ := exists_prime_under P'
      obtain ⟨b, -, hb⟩ := char_pow L P hp hpP
      obtain ⟨a, ha, ha'⟩ := char_pow L P' hr hrP
      have h2 := FramedDeformation.ChebotarevSplitPlaces.residueCard_eq_of_frobenius frobL hfr
      have hrp : r = p := by
        have : r ∣ p ^ b := by
          rw [← hb, h2, ha']; exact dvd_pow_self r (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow this)
      subst hrp
      have hp1 : (r : Zb) ∈ P₁ :=
        (nat_mem_under L P₁ r).1 (by rw [hov₁.2, ← hov.2]; exact (nat_mem_under L P' r).2 hrP)
      have hK : GaloisComparison.qq F P'' ≤ K := Finset.le_sup (f := GaloisComparison.qq F) hP''
      have hq : GaloisComparison.qq F P₁ = GaloisComparison.qq F P'' := by
        unfold GaloisComparison.qq; rw [Same.under (k := F) hS]
      have hpK : K < r := by
        by_contra c
        exact p2 r (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hr⟩))) hpP
      have h1 := FramedDeformation.ChebotarevSplitPlaces.prime_le_residueCard F P₁ hr hp1
      omega
  exact ⟨φ, ⟨placeUnderMaximalIdeal₃ L P, P, ⟨hGd, hl'⟩, hOv, frobL⟩, hT₂, hMN p5⟩

end
end FramedDeformation.ChebotarevSplitPlaces₄
end
section

open CharactersWithLocalConditions Filter

theorem FramedDeformation.TameSemisimpleStatements.denseQ_holds : FramedDeformation.TameSemisimpleStatements.T.DenseQ := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy g hg N hN
  have hCM : PolarisedDeformation.CM D.F D.L := hy.1.cm
  have spec : ∀ x : FramedDeformation.DefiniteUnitaryForms.I₀ D, ∃ P, FramedDeformation.DefiniteUnitaryForms.Good D (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace x) ∧ TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace x) P ∧
      IsFrob D.L P (FramedDeformation.DefiniteUnitaryForms.frb x) := fun x => Classical.choose_spec x.2
  obtain ⟨φ, ⟨w, P, hgd, hov, hfr⟩, hT, hN'⟩ :=
    FramedDeformation.ChebotarevSplitPlaces₄.cheb_pt hCM D.T (Finset.univ.image Q.P) (l := l) Fact.out hg N hN
  refine ⟨⟨⟨φ, w, P, hgd, hov, hfr⟩, fun i P₁ hov₁ => ?_⟩, hN'⟩
  obtain ⟨P', -, h1, h2⟩ := spec ⟨φ, w, P, hgd, hov, hfr⟩
  exact hT _ P' h1 h2 P₁ hov₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

end
section

noncomputable section
namespace FramedDeformation.PeriodicComplexDifferential
variable {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (ρ₀ : Representation T PUnit.{1} M)

def ev (j : ℕ) : (NormFunctor.inhomogeneousCochainComplex ρ₀).X j ≃ₗ[T] M := LinearEquiv.funUnique (Fin j → PUnit.{1}) T M

theorem dApply0 (j : ℕ) (f : (Fin j → PUnit.{1}) → Rep.of ρ₀) (g : Fin (j + 1) → PUnit.{1}) :
    (inhomogeneousCochains.d (Rep.of ρ₀) j).hom f g =
      f default + (Finset.univ.sum fun i : Fin (j + 1) => (-1 : T) ^ ((i : ℕ) + 1)) • f default := by
  have e : ∀ x, f x = f default := fun x => congrArg f (Subsingleton.elim _ _)
  have h1 : (Rep.of ρ₀).ρ (g 0) = 1 := by
    rw [Subsingleton.elim (g 0) 1, map_one]
  rw [inhomogeneousCochains.d_hom_apply, Finset.sum_smul, h1, Module.End.one_apply, e (fun i => g i.succ)]
  exact congrArg (f default + ·) (Finset.sum_congr rfl fun i _ => by rw [e])

theorem dApply (j : ℕ) (f : (NormFunctor.inhomogeneousCochainComplex ρ₀).X j) (g : Fin (j + 1) → PUnit.{1}) :
    ((NormFunctor.inhomogeneousCochainComplex ρ₀).d j f : (Fin (j + 1) → PUnit.{1}) → M) g =
      ev ρ₀ j f + (Finset.univ.sum fun i : Fin (j + 1) => (-1 : T) ^ ((i : ℕ) + 1)) • ev ρ₀ j f := by
  have h := dApply0 ρ₀ j f g
  rw [← groupCohomology.inhomogeneousCochains.d_def] at h
  exact h

theorem sumOdd (k : ℕ) : (Finset.range (2 * k + 1)).sum (fun i => (-1 : T) ^ (i + 1)) = -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Even.neg_one_pow ⟨k + 1, by ring⟩, Odd.neg_one_pow ⟨k + 1, by ring⟩]
    ring

theorem coefEven (j : ℕ) (hj : Even j) :
    (1 : T) + (Finset.univ.sum fun i : Fin (j + 1) => (-1 : T) ^ ((i : ℕ) + 1)) = 0 := by
  obtain ⟨k, rfl⟩ := hj
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : T) ^ (i + 1)), show k + k + 1 = 2 * k + 1 by ring, sumOdd]
  ring

theorem coefOdd (j : ℕ) (hj : Odd j) :
    (1 : T) + (Finset.univ.sum fun i : Fin (j + 1) => (-1 : T) ^ ((i : ℕ) + 1)) = 1 := by
  obtain ⟨k, rfl⟩ := hj
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : T) ^ (i + 1)), Finset.sum_range_succ, sumOdd,
    show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
  norm_num

theorem dEven (j : ℕ) (hj : Even j) : (NormFunctor.inhomogeneousCochainComplex ρ₀).d j = 0 := by
  refine LinearMap.ext fun f => ?_
  show ((NormFunctor.inhomogeneousCochainComplex ρ₀).d j f : (Fin (j + 1) → PUnit.{1}) → M) = 0
  funext g
  show ((NormFunctor.inhomogeneousCochainComplex ρ₀).d j f : (Fin (j + 1) → PUnit.{1}) → M) g = (0 : M)
  rw [dApply]
  calc _ = ((1 : T) + Finset.univ.sum fun i : Fin (j + 1) => (-1 : T) ^ ((i : ℕ) + 1)) • ev ρ₀ j f := by
        rw [add_smul, one_smul]
    _ = 0 := by rw [coefEven j hj, zero_smul]

theorem dOdd (j : ℕ) (hj : Odd j) (f : (NormFunctor.inhomogeneousCochainComplex ρ₀).X j) : ev ρ₀ (j + 1) ((NormFunctor.inhomogeneousCochainComplex ρ₀).d j f) = ev ρ₀ j f := by
  show ((NormFunctor.inhomogeneousCochainComplex ρ₀).d j f : (Fin (j + 1) → PUnit.{1}) → M) default = _
  rw [dApply]
  calc _ = ((1 : T) + Finset.univ.sum fun i : Fin (j + 1) => (-1 : T) ^ ((i : ℕ) + 1)) • ev ρ₀ j f := by
        rw [add_smul, one_smul]
    _ = _ := by rw [coefOdd j hj, one_smul]

end FramedDeformation.PeriodicComplexDifferential
end
end
section

noncomputable section
namespace FramedDeformation.PeriodicComplexZerothCohomology
open FramedDeformation.PeriodicComplexDifferential

theorem comapSmulTop {T X Y : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (e : X ≃ₗ[T] Y) (𝔟 : Ideal T) : (𝔟 • ⊤ : Submodule T Y).comap (e : X →ₗ[T] Y) = 𝔟 • ⊤ := by
  rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

theorem memIff {T X Y : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (e : X ≃ₗ[T] Y) (𝔟 : Ideal T) (x : X) : e x ∈ (𝔟 • ⊤ : Submodule T Y) ↔ x ∈ (𝔟 • ⊤ : Submodule T X) := by
  show x ∈ (𝔟 • ⊤ : Submodule T Y).comap (e : X →ₗ[T] Y) ↔ _
  rw [comapSmulTop]

theorem zeroOfLe {T : Type} [CommRing T] (C : DerivedPatching.Cx T) (𝔟 : Ideal T) (j : ℕ) (h : C.Z 𝔟 j ≤ C.B j ⊔ 𝔟 • ⊤) :
    Subsingleton (C.H 𝔟 j) ∧ C.QuotientCohomologyAnnihilator 𝔟 j = Set.univ := by
  refine ⟨?_, ?_⟩
  · have ht : (C.B j ⊔ 𝔟 • ⊤).submoduleOf (C.Z 𝔟 j) = ⊤ := Submodule.submoduleOf_eq_top.mpr h
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq, ht]
    exact Submodule.mem_top
  · ext f
    simp only [Set.mem_univ, iff_true]
    intro v hv
    exact h (Submodule.smul_mem _ f hv)

variable {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (ρ₀ : Representation T PUnit.{1} M)

theorem zOdd (𝔟 : Ideal T) (j : ℕ) (hj : Odd j) : (NormFunctor.inhomogeneousCochainComplex ρ₀).Z 𝔟 j ≤ (NormFunctor.inhomogeneousCochainComplex ρ₀).B j ⊔ 𝔟 • ⊤ := by
  intro v hv
  refine Submodule.mem_sup_right ?_
  have h1 : (NormFunctor.inhomogeneousCochainComplex ρ₀).d j v ∈ (𝔟 • ⊤ : Submodule T _) := hv
  rw [← memIff (ev ρ₀ (j + 1)), dOdd ρ₀ j hj, memIff] at h1
  exact h1

theorem bTop (i : ℕ) (hi : Odd i) : (NormFunctor.inhomogeneousCochainComplex ρ₀).B (i + 1) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  refine ⟨(ev ρ₀ i).symm (ev ρ₀ (i + 1) v), (ev ρ₀ (i + 1)).injective ?_⟩
  rw [dOdd ρ₀ i hi, LinearEquiv.apply_symm_apply]

theorem posCase (𝔟 : Ideal T) (j : ℕ) (hj : 0 < j) :
    Subsingleton ((NormFunctor.inhomogeneousCochainComplex ρ₀).H 𝔟 j) ∧ (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator 𝔟 j = Set.univ := by
  refine zeroOfLe _ 𝔟 j ?_
  rcases Nat.even_or_odd j with he | ho
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
    have hi : Odd i := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he)
    rw [bTop ρ₀ i hi, top_sup_eq]
    exact le_top
  · exact zOdd ρ₀ 𝔟 j ho

theorem zTop (𝔟 : Ideal T) : (NormFunctor.inhomogeneousCochainComplex ρ₀).Z 𝔟 0 = ⊤ := by
  show (𝔟 • ⊤ : Submodule T _).comap ((NormFunctor.inhomogeneousCochainComplex ρ₀).d 0) = ⊤
  rw [dEven ρ₀ 0 ⟨0, rfl⟩, Submodule.comap_zero]

theorem mapEq (𝔟 : Ideal T) :
    (((NormFunctor.inhomogeneousCochainComplex ρ₀).B 0 ⊔ 𝔟 • ⊤).submoduleOf ((NormFunctor.inhomogeneousCochainComplex ρ₀).Z 𝔟 0)).map
      (((LinearEquiv.ofTop _ (zTop ρ₀ 𝔟)).trans (ev ρ₀ 0) : _ ≃ₗ[T] M) : _ →ₗ[T] M) = 𝔟 • ⊤ := by
  ext m
  rw [Submodule.mem_map_equiv]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.ofTop_symm_apply]
  rw [show (NormFunctor.inhomogeneousCochainComplex ρ₀).B 0 = ⊥ from rfl, bot_sup_eq, ← memIff (ev ρ₀ 0), LinearEquiv.apply_symm_apply]

def hZero (𝔟 : Ideal T) : (NormFunctor.inhomogeneousCochainComplex ρ₀).H 𝔟 0 ≃ₗ[T] M ⧸ (𝔟 • ⊤ : Submodule T M) :=
  Submodule.Quotient.equiv _ _ ((LinearEquiv.ofTop _ (zTop ρ₀ 𝔟)).trans (ev ρ₀ 0)) (mapEq ρ₀ 𝔟)

theorem cohomologyAnnihilator_zero (𝔟 : Ideal T) (f : T) :
    f ∈ (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator 𝔟 0 ↔ ∀ v : M, f • v ∈ (𝔟 • ⊤ : Submodule T M) := by
  show (∀ v ∈ (NormFunctor.inhomogeneousCochainComplex ρ₀).Z 𝔟 0, f • v ∈ (NormFunctor.inhomogeneousCochainComplex ρ₀).B 0 ⊔ 𝔟 • ⊤) ↔ _
  rw [zTop ρ₀ 𝔟, show (NormFunctor.inhomogeneousCochainComplex ρ₀).B 0 = ⊥ from rfl, bot_sup_eq]
  constructor
  · intro h v
    have h1 := h ((ev ρ₀ 0).symm v) Submodule.mem_top
    rwa [← memIff (ev ρ₀ 0), map_smul, LinearEquiv.apply_symm_apply] at h1
  · intro h v _
    rw [← memIff (ev ρ₀ 0), map_smul]
    exact h _

end FramedDeformation.PeriodicComplexZerothCohomology
end
end
section

theorem FramedDeformation.LevelCoinductionStatements.trivCoh_holds : FramedDeformation.LevelCoinductionStatements.T.TrivCoh := by
  intro T M _ _ _ ρ₀ 𝔟
  exact ⟨⟨FramedDeformation.PeriodicComplexZerothCohomology.hZero ρ₀ 𝔟⟩, fun j hj => (FramedDeformation.PeriodicComplexZerothCohomology.posCase ρ₀ 𝔟 j hj).1, FramedDeformation.PeriodicComplexZerothCohomology.cohomologyAnnihilator_zero ρ₀ 𝔟,
    fun j hj => (FramedDeformation.PeriodicComplexZerothCohomology.posCase ρ₀ 𝔟 j hj).2⟩

end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.LevelReduction
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements
namespace T
def Red : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q)
  [IsLocalRing (PS E (q * 1))] (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (bA : BaseAct 𝒜 Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) (n : ℕ)
  (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val)) (ϖ : OE E) (e b k : ℕ),
  D.Ok → 1 < m → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) → IsTaylorWilesLevelModule 𝒜 Q n H →
  (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) → 0 < e →
  Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} → 0 < k → k ≤ b → b ≤ n →
  ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
    RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k → ∀ nd : HeckeTranslationModule 𝒜 Q A (σA.comp MvPowerSeries.C),
  ∃ Φ : H.M →+ nd.N,
    (∀ v, Φ v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n))) ∧
    (∀ (o : OE E) v, Φ (o • v) = (MvPolynomial.C (σA (MvPowerSeries.C o)) : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • Φ v) ∧
    (∀ x ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)), ∃ (s : Finset H.M) (c : H.M → A),
      x = ∑ v ∈ s, (MvPolynomial.C (c v) : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • Φ v) ∧
    (∀ i v, Φ (H.act (MvPolynomial.X (Sum.inl i)) v) = (MvPolynomial.X i : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • Φ v) ∧
    (∀ z v, Φ (H.act (DefiniteSystemTruncation.dI z) v) = nd.rho (NormFunctor.diamondElementPi (uQ (D := D) Q) z) (Φ v)) ∧
    (∀ z v, Φ (H.act (DefiniteSystemTruncation.uI z) v) = NormFunctor.hkG nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)) (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n))
      (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (Φ v))
end T
end FramedDeformation.LevelReduction
end
end
section

noncomputable section
namespace FramedDeformation.LevelCompatAnnihilation
open MvPolynomial

section gen
variable {O R S N M HM κ : Type} [CommRing O] [CommRing R] [CommRing S] [AddCommGroup N] [Module S N]
  [AddCommGroup M] [Module R M] [AddCommGroup HM] [Module O HM] {W : Submodule S N} (e₁ : M ≃+ W)
  (β : S →+* R) (hβ : ∀ c x, e₁ (β c • x) = c • e₁ x)
  (act : MvPolynomial κ O →ₐ[O] Module.End O HM) (ψ : MvPolynomial κ O →+* R) (Φ : HM →+ N)
  (h1 : ∀ v, Φ v ∈ W) (γ : O →+* S) (h2 : ∀ (o : O) v, Φ (o • v) = γ o • Φ v)
  (hψC : ∀ o, ψ (C o) = β (γ o))
  (hgen : ∀ s v, (e₁ (ψ (X s) • e₁.symm ⟨Φ v, h1 v⟩) : N) = Φ (act (X s) v))
include hβ h2 hψC hgen

theorem compat (f : MvPolynomial κ O) : ∀ v, (e₁ (ψ f • e₁.symm ⟨Φ v, h1 v⟩) : N) = Φ (act f v) := by
  induction f using MvPolynomial.induction_on with
  | C o =>
    intro v
    rw [hψC, hβ, AddEquiv.apply_symm_apply, Submodule.coe_smul]
    have : act (C o) v = o • v := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
    rw [this, h2]
  | add p p' hp hp' =>
    intro v
    rw [map_add, add_smul, map_add, Submodule.coe_add, hp, hp', map_add, LinearMap.add_apply, map_add]
  | mul_X p s hp =>
    intro v
    have hx : ψ (X s) • e₁.symm ⟨Φ v, h1 v⟩ = e₁.symm ⟨Φ (act (X s) v), h1 _⟩ := by
      apply e₁.injective; rw [AddEquiv.apply_symm_apply]; exact Subtype.ext (hgen s v)
    rw [map_mul, mul_smul, hx, hp, map_mul, Module.End.mul_apply]

theorem kill (hspan : ∀ x ∈ W, ∃ (s : Finset HM) (c : HM → S), x = ∑ v ∈ s, c v • Φ v)
    (lb : O) (hlb : γ lb = 0) (f : MvPolynomial κ O) (hf : ∀ v, ∃ v', act f v = lb • v') (x : M) :
    ψ f • x = 0 := by
  have h0 : ∀ v, ψ f • e₁.symm ⟨Φ v, h1 v⟩ = 0 := by
    intro v
    obtain ⟨v', hv'⟩ := hf v
    have := compat e₁ β hβ act ψ Φ h1 γ h2 hψC hgen f v
    rw [hv', h2, hlb, zero_smul] at this
    have h' : e₁ (ψ f • e₁.symm ⟨Φ v, h1 v⟩) = 0 := Subtype.ext this
    simpa using h'
  obtain ⟨s, c, hc⟩ := hspan _ (e₁ x).2
  have hx : x = ∑ v ∈ s, β (c v) • e₁.symm ⟨Φ v, h1 v⟩ := by
    apply e₁.injective
    rw [map_sum]
    apply Subtype.ext
    rw [hc, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hβ, AddEquiv.apply_symm_apply, Submodule.coe_smul]
  rw [hx, Finset.smul_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [smul_comm, h0, smul_zero]
end gen

end FramedDeformation.LevelCompatAnnihilation
end
end
section

noncomputable section
namespace FramedDeformation.AnnihilatorFiniteness

theorem card_of (hT : FramedDeformation.LevelCoinductionStatements.T.TrivCoh) {T M : Type} [CommRing T] [AddCommGroup M] [Module T M]
    (ρ₀ : Representation T PUnit M) (𝔟 : Ideal T) [Finite M] : ∃ c, NormFunctor.Card (NormFunctor.inhomogeneousCochainComplex ρ₀) 𝔟 c 0 := by
  obtain ⟨⟨e0⟩, hpos, -, -⟩ := hT T M ρ₀ 𝔟
  refine ⟨fun j => Nat.card ((NormFunctor.inhomogeneousCochainComplex ρ₀).H 𝔟 j), ⟨fun j => ⟨?_, rfl⟩, fun j hj => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : Finite (M ⧸ (𝔟 • ⊤ : Submodule T M)) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
      exact Finite.of_equiv _ e0.toEquiv.symm
    · have := hpos j hj; exact Finite.of_subsingleton
  · have := hpos j hj
    exact Nat.card_of_subsingleton 0

theorem ann_of (hT : FramedDeformation.LevelCoinductionStatements.T.TrivCoh) {T M : Type} [CommRing T] [AddCommGroup M] [Module T M]
    (ρ₀ : Representation T PUnit M) (f : T) (h : ∀ v : M, f • v = 0) : ∀ j, f ∈ (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator ⊥ j := by
  obtain ⟨-, -, h0, hj⟩ := hT T M ρ₀ ⊥
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · rw [h0]; intro v; rw [h v]; exact zero_mem _
  · rw [hj j hj']; trivial

theorem fin_of {O A S N HM : Type} [CommRing O] [CommRing A] [CommRing S] [AddCommGroup N] [Module S N]
    [AddCommGroup HM] [Module O HM] [Module.Free O HM] [Module.Finite O HM] [Finite A] (W : Submodule S N)
    (Φ : HM →+ N) (σ : O →+* A) (Cs : A →+* S) (h2 : ∀ (o : O) v, Φ (o • v) = Cs (σ o) • Φ v)
    (hspan : ∀ x ∈ W, ∃ (s : Finset HM) (c : HM → A), x = ∑ v ∈ s, Cs (c v) • Φ v) : Finite W := by
  let bs := Module.Free.chooseBasis O HM
  let F : (Module.Free.ChooseBasisIndex O HM → A) → N := fun a => ∑ j, Cs (a j) • Φ (bs j)
  have hΦ : ∀ v, Φ v = ∑ j, Cs (σ (bs.repr v j)) • Φ (bs j) := by
    intro v
    conv_lhs => rw [← bs.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => h2 _ _
  have hsub : (W : Set N) ⊆ Set.range F := by
    intro x hx
    obtain ⟨s, c, rfl⟩ := hspan x hx
    refine ⟨fun j => ∑ v ∈ s, c v * σ (bs.repr v j), ?_⟩
    show ∑ j, Cs (∑ v ∈ s, c v * σ (bs.repr v j)) • Φ (bs j) = _
    calc ∑ j, Cs (∑ v ∈ s, c v * σ (bs.repr v j)) • Φ (bs j)
        = ∑ v ∈ s, ∑ j, Cs (c v) • (Cs (σ (bs.repr v j)) • Φ (bs j)) := by
          simp only [map_sum, map_mul, Finset.sum_smul, mul_smul]; exact Finset.sum_comm
      _ = ∑ v ∈ s, Cs (c v) • Φ v := Finset.sum_congr rfl fun v _ => by rw [hΦ v, Finset.smul_sum]
  exact ((Set.finite_range F).subset hsub).to_subtype

end FramedDeformation.AnnihilatorFiniteness
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LevelCoefficientRingFinite

theorem lzero {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} {A : Type} [CommRing A] (σA : PS E h →+* A) (ϖ : OE E)
    (e b k : ℕ) (hle : Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e})
    (hker : RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ h (e * b) k) : σA (MvPowerSeries.C ((l : OE E) ^ b)) = 0 := by
  have hl : (l : OE E) ∈ Ideal.span {ϖ ^ e} := hle ▸ Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hl
  rw [← RingHom.mem_ker, hker]
  apply Ideal.mem_sup_left
  rw [Ideal.mem_span_singleton]
  refine ⟨MvPowerSeries.C (u ^ b), ?_⟩
  rw [← hu]
  simp only [mul_pow, ← pow_mul, map_mul, map_pow]
  ring

theorem finite_of_ker_eq_levI {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} {A : Type} [CommRing A] (σA : PS E h →+* A)
    (hs : Function.Surjective σA) (ϖ : OE E) (fd : FiniteDimensional ℚ_[l] E)
    (hϖ : ‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) {B k : ℕ} (hB : 0 < B) (hk : 0 < k)
    (hker : RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ h B k) : Finite A := by
  obtain ⟨v, hv⟩ := NormFunctor.C.filtExM l E ϖ fd hϖ
  obtain ⟨r, hr⟩ := hv h k
  have hq : Finite (PS E h ⧸ RingHom.ker σA) := by rw [hker]; exact (hr B hB hk).1
  exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective hs).toEquiv

end FramedDeformation.LevelCoefficientRingFinite

open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements in
theorem FramedDeformation.taylorWilesLevelFormsComparison_holds (hT : FramedDeformation.LevelCoinductionStatements.T.TrivCoh) (hR : FramedDeformation.LevelReduction.T.Red) : FramedDeformation.FormComparisonStatements.T.TaylorWilesLevelFormsComparison := by
  intro l _ E m D _ C iw ι wt R' q Q _ 𝒜 bA n H ϖ e b k hD hm hQ hDec hLev hϖ he hle hk hkb hbn A _ σA hsurj hker nd
    R _ M₁ _ _ ρ₁ e₁ α δ t hc hδ ht hρ
  obtain ⟨Φ, h1, h2, h3, hX, hd, hu⟩ :=
    hR l E m D C iw ι wt R' q Q 𝒜 bA n H ϖ e b k hD hm hQ hDec hLev hϖ he hle hk hkb hbn A σA hsurj hker nd
  have hA : Finite A := FramedDeformation.LevelCoefficientRingFinite.finite_of_ker_eq_levI σA hsurj ϖ hD.fd hϖ (Nat.mul_pos he (lt_of_lt_of_le hk hkb)) hk hker
  have hW : Finite (NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n))) :=
    FramedDeformation.AnnihilatorFiniteness.fin_of _ Φ (σA.comp MvPowerSeries.C) MvPolynomial.C (fun o v => h2 o v) h3
  have hM : Finite M₁ := Finite.of_equiv _ e₁.toEquiv.symm
  have hlb : (MvPolynomial.C (σA (MvPowerSeries.C ((l : OE E) ^ b))) : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) = 0 := by
    rw [FramedDeformation.LevelCoefficientRingFinite.lzero σA ϖ e b k hle hker, map_zero]
  refine ⟨FramedDeformation.AnnihilatorFiniteness.card_of hT ρ₁ _, fun f hf j => FramedDeformation.AnnihilatorFiniteness.ann_of hT ρ₁ _ ?_ j⟩
  refine FramedDeformation.LevelCompatAnnihilation.kill e₁ (α.comp MvPolynomial.C) hc H.act (psiA E q m (PlacesAwayFromTaylorWiles D Q) σA α δ t) Φ h1
    ((MvPolynomial.C : A →+* MvPolynomial (PlacesAwayFromTaylorWiles D Q) A).comp (σA.comp MvPowerSeries.C)) (fun o v => h2 o v)
    (fun o => MvPolynomial.eval₂Hom_C _ _ _) ?_
    (fun x hx => by obtain ⟨s, c, hc'⟩ := h3 x hx; exact ⟨s, fun v => MvPolynomial.C (c v), hc'⟩)
    ((l : OE E) ^ b) hlb f hf
  rintro (i | z | z) v
  · rw [psiA, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
    rw [hc, AddEquiv.apply_symm_apply, Submodule.coe_smul, hX]
  · rw [psiA, MvPolynomial.eval₂Hom_X', Sum.elim_inr, Sum.elim_inl, hδ, AddEquiv.apply_symm_apply]
    exact (hd z v).symm
  · rw [psiA, MvPolynomial.eval₂Hom_X', Sum.elim_inr, Sum.elim_inr, ht, AddEquiv.apply_symm_apply]
    exact (hu z v).symm

end
end
