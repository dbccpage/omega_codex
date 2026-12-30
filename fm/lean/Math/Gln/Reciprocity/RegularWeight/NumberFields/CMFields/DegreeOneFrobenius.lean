import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped NumberField Pointwise

noncomputable section
namespace ChangeOfWeight.ChebotarevDegreeOneFrobenius

theorem cheb_one (N : Fld) (fN : FiniteDimensional ℚ N) (nN : IsGaloisOverRat₂ N) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧ ∃ φ, IsFrob ⊥ P φ ∧ φ ∈ Gal N := by
  obtain ⟨P, hP, hB', -, φ, hφ, h⟩ :=
    WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ N fN (nN.over bot_le) 1 (AutomorphyLiftingStatement.Gal_bot 1) B hB
  have h' : φ⁻¹ ∈ Gal N := by simpa using h
  exact ⟨P, hP, hB', φ, hφ, by simpa using (Gal N).inv_mem h'⟩

theorem smul_nat (σ : G) (p : ℕ) : σ • (p : Zb) = p :=
  map_natCast (MulSemiringAction.toRingHom G Zb σ) p

theorem conj_frob {P : Ideal Zb} {p : ℕ} {φ : G} (hp : p.Prime) (hpP : (p : Zb) ∈ P) [P.IsMaximal]
    (hφ : IsFrob ⊥ P φ) (σ : G) (x : Zb) : (σ * φ * σ⁻¹) • x - x ^ p ∈ σ • P := by
  have q0 := DworkFamily.M.MonodromyResidueSums.card_bot P p hp hpP
  have h := Ideal.smul_mem_pointwise_smul σ _ _ (hφ.2 (σ⁻¹ • x))
  rw [q0, smul_sub, smul_pow', smul_inv_smul, ← mul_smul, ← mul_smul] at h
  exact h

theorem frob_conj (k : Fld) {P : Ideal Zb} {p : ℕ} {φ : G} (hp : p.Prime) (hpP : (p : Zb) ∈ P) (hP : P.IsMaximal)
    (hφ : IsFrob ⊥ P φ) (σ : G) (hk : σ * φ * σ⁻¹ ∈ Gal k) :
    IsFrob k (σ • P) (σ * φ * σ⁻¹) ∧ Nat.card (𝓞 k ⧸ (σ • P).under (𝓞 k)) = p ∧ (σ • P).IsMaximal ∧
      (p : Zb) ∈ σ • P := by
  have hM : (σ • P).IsMaximal := LocalLiftingRing.smul_max σ hP
  have hpP' : (p : Zb) ∈ σ • P := by
    have := Ideal.smul_mem_pointwise_smul σ _ _ hpP
    rwa [smul_nat] at this
  have hc : Nat.card (𝓞 k ⧸ (σ • P).under (𝓞 k)) = p := by
    have : (σ • P).IsPrime := hM.isPrime
    refine DworkFamily.M.MonodromyResidueSums.card_res k (σ • P) p hp hpP' fun y => ?_
    have h := conj_frob hp hpP hφ σ (algebraMap (𝓞 k) Zb y)
    rw [smul_alg hk y] at h
    rw [← neg_sub]; exact (σ • P).neg_mem h
  refine ⟨⟨hk, fun x => ?_⟩, hc, hM, hpP'⟩
  rw [hc]; exact conj_frob hp hpP hφ σ x

end ChangeOfWeight.ChebotarevDegreeOneFrobenius
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped NumberField Pointwise

noncomputable section
namespace ChangeOfWeight.CyclotomicFrobeniusPurity
variable {l : ℕ} [Fact l.Prime]

theorem eps_one : eps l 1 = 1 := by
  simp [AutomorphyLiftingStatement.eps, show AlgEquiv.toRingEquiv (1 : G) = 1 from rfl]

theorem eps_inv_frob {P : Ideal Zb} {p : ℕ} {φ : G} (hp : p.Prime) (hpP : (p : Zb) ∈ P) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hφ : IsFrob ⊥ P φ) : eps l φ⁻¹ = (p : Ql l)⁻¹ := by
  have h1 := LocalLiftingRing.B.eps_frob (l := l) hP hl hφ
  have q0 := DworkFamily.M.MonodromyResidueSums.card_bot P p hp hpP
  have h2 : eps l φ = p := by rw [h1]; simp only [GaloisComparison.qq, q0]
  have h3 := LocalLiftingRing.B.eps_mul (l := l) φ⁻¹ φ
  rw [inv_mul_cancel, eps_one, h2] at h3
  exact eq_inv_of_mul_eq_one_left h3.symm

theorem ratio_ne_of_purity (ι : Ql l ≃+* ℂ) {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) {x y ε : Ql l} (hε : ι ε = (p : ℂ)⁻¹)
    (hx : ‖ι x‖ ^ 2 = (p : ℝ) ^ (m - 1)) (hy : ‖ι y‖ ^ 2 = (p : ℝ) ^ (m - 1)) :
    x ≠ ε * y ∧ x * ε ≠ y ∧ ∀ e : ℤ, e ≠ (m : ℤ) - 1 → x * y * ε ^ e ≠ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hn : ‖ι ε‖ = (p : ℝ)⁻¹ := by rw [hε, norm_inv, Complex.norm_natCast]
  have hc : (0 : ℝ) < (p : ℝ) ^ (m - 1) := by positivity
  have hq : (p : ℝ)⁻¹ ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) two_ne_zero
  refine ⟨fun h => ?_, fun h => ?_, fun e he h => ?_⟩
  · have := congrArg (fun z => ‖ι z‖ ^ 2) h
    simp only [map_mul, norm_mul, mul_pow, hn, hx, hy] at this
    nlinarith
  · have := congrArg (fun z => ‖ι z‖ ^ 2) h
    simp only [map_mul, norm_mul, mul_pow, hn, hx, hy] at this
    nlinarith
  · have := congrArg (fun z => ‖ι z‖ ^ 2) h
    simp only [map_mul, norm_mul, mul_pow, map_zpow₀, norm_zpow, hn, hx, hy, map_one, norm_one, one_pow] at this
    have hm' : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have key : (p : ℝ) ^ (2 * ((m : ℤ) - 1) - 2 * e) = 1 := by
      rw [← this, inv_zpow', ← zpow_natCast (p : ℝ) (m - 1), hm', ← zpow_natCast ((p : ℝ) ^ (-e)) 2,
        ← zpow_mul, ← zpow_add₀ hp0.ne', ← zpow_add₀ hp0.ne']
      congr 1; push_cast; ring
    have := zpow_right_injective₀ hp0 hp1.ne' (key.trans (zpow_zero _).symm)
    omega

end ChangeOfWeight.CyclotomicFrobeniusPurity
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped NumberField Pointwise

noncomputable section
namespace ChangeOfWeight.GenericElementNormBound
variable {l : ℕ} [Fact l.Prime]

theorem absNorm_eq {L : Fld} [NumberField L] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (P' : Ideal Zb)
    (hw : w.asIdeal = P'.under (𝓞 L)) : Ideal.absNorm w.asIdeal = Nat.card (𝓞 L ⧸ P'.under (𝓞 L)) := by
  rw [hw, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem le_sum {L : Fld} [NumberField L] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L)))
    {w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)} (hw : w ∈ S) :
    Ideal.absNorm w.asIdeal ≤ ∑ v ∈ S, Ideal.absNorm v.asIdeal :=
  Finset.single_le_sum (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 L) => Ideal.absNorm v.asIdeal)
    (fun _ _ => Nat.zero_le _) hw

theorem exists_generic_frobenius (L K0 : Fld) [NumberField L] (hK0 : FiniteDimensional ℚ K0)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L))) (m : ℕ) (hm : 1 ≤ m) (R' : Rep m (Ol l))
    (ι : Ql l ≃+* ℂ)
    (pure : ∀ w ∉ S, ∀ (P : Ideal Zb) φ, (P.IsMaximal ∧ P.under (𝓞 L) = w.asIdeal) → IsFrob L P φ →
      ∀ α, (gen R' φ⁻¹).val.charpoly.IsRoot α → ‖ι α‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ) ^ (m - 1)) :
    ∃ g : G, ((∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
      ∀ (σ σ' : G) (x y : Ql l), (gen R' (σ * g * σ⁻¹)).val.charpoly.IsRoot x →
        (gen R' (σ' * g * σ'⁻¹)).val.charpoly.IsRoot y →
        x ≠ eps l g * y ∧ x * eps l g ≠ y ∧ ∀ e : ℤ, e ≠ (m : ℤ) - 1 → x * y * eps l g ^ e ≠ 1) ∧
      ∀ σ : G, σ * g * σ⁻¹ ∈ Gal L ⊓ Gal K0 := by
  obtain ⟨N, fN, hLN, nN, -⟩ := AutomorphyLiftingStatement.exists_normal' (AutomorphyLiftingStatement.fd_sup (inferInstance : FiniteDimensional ℚ L) hK0)
  set M := l + ∑ w ∈ S, Ideal.absNorm w.asIdeal with hMdef
  obtain ⟨P, hP, hPB, φ, hφ, hφN⟩ := ChebotarevDegreeOneFrobenius.cheb_one N fN nN ((Finset.range (M + 1)).filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.1 hp).2)
  have hB : ∀ p, p.Prime → p ≤ M → (p : Zb) ∉ P := fun p hp hpM =>
    hPB p (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)
  have : P.IsMaximal := hP
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have hl : (l : Zb) ∉ P := hB l Fact.out (by omega)
  have conjN : ∀ σ : G, σ * φ * σ⁻¹ ∈ Gal N := fun σ => nN σ φ hφN
  have galLK : Gal N ≤ Gal L ⊓ Gal K0 :=
    le_inf (Gal_anti (le_sup_left.trans hLN)) (Gal_anti (le_sup_right.trans hLN))
  have hε : eps l φ⁻¹ = (p : Ql l)⁻¹ := CyclotomicFrobeniusPurity.eps_inv_frob hp hpP hP hl hφ
  have root : ∀ σ x, (gen R' (σ * φ⁻¹ * σ⁻¹)).val.charpoly.IsRoot x → ‖ι x‖ ^ 2 = (p : ℝ) ^ (m - 1) := by
    intro σ x hx
    obtain ⟨hF, hc, hM, hpP'⟩ := ChebotarevDegreeOneFrobenius.frob_conj L hp hpP hP hφ σ (galLK (conjN σ)).1
    have : (σ • P).IsMaximal := hM
    obtain ⟨w, hw⟩ : ∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), w.asIdeal = (σ • P).under (𝓞 L) :=
      ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (σ • P), rfl⟩
    have hn : Ideal.absNorm w.asIdeal = p := (absNorm_eq w (σ • P) hw).trans hc
    have hwS : w ∉ S := by
      intro hwS
      have h1 := le_sum S hwS
      exact hB p hp (by omega) hpP
    have h := pure w hwS (σ • P) (σ * φ * σ⁻¹) ⟨hM, hw.symm⟩ hF x (by
      rwa [show (σ * φ * σ⁻¹)⁻¹ = σ * φ⁻¹ * σ⁻¹ by group])
    have hn' : (Ideal.absNorm w.asIdeal : ℝ) = p := by exact_mod_cast hn
    rw [hn'] at h; exact h
  refine ⟨φ⁻¹, ⟨fun i hi h => ?_, fun σ σ' x y hx hy => ?_⟩, fun σ => ?_⟩
  · rw [hε, inv_pow, inv_eq_one] at h
    have h2 : ((p ^ i : ℕ) : Ql l) = ((1 : ℕ) : Ql l) := by push_cast; exact h
    have h3 := Nat.cast_injective h2
    have := Nat.one_lt_pow hi.ne' hp.one_lt
    omega
  · exact CyclotomicFrobeniusPurity.ratio_ne_of_purity ι hp.two_le hm (by rw [hε, map_inv₀, map_natCast]) (root σ x hx) (root σ' y hy)
  · have h := (Gal N).inv_mem (conjN σ)
    rw [show (σ * φ * σ⁻¹)⁻¹ = σ * φ⁻¹ * σ⁻¹ by group] at h
    exact galLK h

end ChangeOfWeight.GenericElementNormBound
end
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.DecompositionGroupConjugation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem unit_of_norm {o : OE E} (h : ‖(o : Ql l)‖ = 1) : IsUnit o := by
  have ho : (o : Ql l) ≠ 0 := by intro e; rw [e, norm_zero] at h; exact zero_ne_one h
  exact isUnit_of_dvd_one (LocalLiftingRing.dvd_of_norm ho (by simp [h]))

theorem pow_mul_unit {ϖ : OE E} (hu : FramedDeformation.Unif ϖ) :
    ∀ n : ℕ, ∀ o : OE E, (o : Ql l) ≠ 0 → ‖(ϖ : Ql l)‖ ^ n ≤ ‖(o : Ql l)‖ → ∃ (e : ℕ) (w : (OE E)ˣ), o = ϖ ^ e * w := by
  intro n
  induction n with
  | zero =>
    intro o ho hn
    have : ‖(o : Ql l)‖ = 1 := le_antisymm (LocalLiftingRing.nle o) (by simpa using hn)
    exact ⟨0, (unit_of_norm this).unit, by simp⟩
  | succ n ih =>
    intro o ho hn
    rcases (LocalLiftingRing.nle o).lt_or_eq with hlt | heq
    · obtain ⟨o', rfl⟩ := hu.2 o hlt
      have hϖ : (ϖ : Ql l) ≠ 0 := by intro e; apply ho; simp [e]
      have ho' : (o' : Ql l) ≠ 0 := by intro e; apply ho; simp [e]
      have hpos : 0 < ‖(ϖ : Ql l)‖ := norm_pos_iff.2 hϖ
      have : ‖(ϖ : Ql l)‖ ^ n ≤ ‖(o' : Ql l)‖ := by
        have h2 : ‖((ϖ * o' : OE E) : Ql l)‖ = ‖(ϖ : Ql l)‖ * ‖(o' : Ql l)‖ := by
          rw [Subring.coe_mul, norm_mul]
        rw [h2, pow_succ'] at hn
        exact le_of_mul_le_mul_left hn hpos
      obtain ⟨e, w, rfl⟩ := ih o' ho' this
      exact ⟨e + 1, w, by ring⟩
    · exact ⟨0, (unit_of_norm heq).unit, by simp⟩

theorem ram_ex {ϖ : OE E} (hu : FramedDeformation.Unif ϖ) : ∃ (e : ℕ) (w : (OE E)ˣ), (l : OE E) = ϖ ^ e * w := by
  have hl : ((l : OE E) : Ql l) ≠ 0 := by simpa using LocalLiftingRing.l_ne (l := l)
  have hpos : 0 < ‖((l : OE E) : Ql l)‖ := norm_pos_iff.2 hl
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hu.1
  exact pow_mul_unit hu n _ hl hn.le

theorem max_over : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P := by
  have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 (Fact.out : l.Prime)
  have hm : (Ideal.span {(l : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  obtain ⟨P, hP, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(l : ℤ)})
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ Zb)]; exact bot_le)
  refine ⟨P, hP, ?_⟩
  have : (l : ℤ) ∈ P.comap (algebraMap ℤ Zb) := e ▸ Ideal.subset_span rfl
  simpa using this

theorem dec_conj (c r : G) (P : Ideal Zb) : c⁻¹ * r * c ∈ Dec P ↔ r ∈ Dec (c • P) := by
  simp only [Dec, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

theorem localSubgroup_comp (j : Qb →+* Ql l) (c : G) (k : Fld) (P : Ideal Zb)
    (h1 : ∀ g ∈ Gal k, c * g * c⁻¹ ∈ Gal k) (h2 : ∀ g ∈ Gal k, c⁻¹ * g * c ∈ Gal k) :
    PadicHodge.localGaloisComap (j.comp (c : Qb →+* Qb)) k P = PadicHodge.localGaloisComap j k (c • P) := by
  ext γ
  simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, AutomorphyLiftingStatement.loc, Subgroup.mem_inf, PadicHodge.res_comp, dec_conj]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => h2 _ h⟩
  have := h1 _ h
  simpa [mul_assoc] using this

end FramedDeformation.DecompositionGroupConjugation
end
end
section

open NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace TwU1

theorem conj_mem_gal {L : Fld} {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c ∈ Gal (PolarisedDeformation.kp L) :=
  mem_Gal.2 fun _ hx => (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 hx).2 c
    (Subgroup.subset_closure (show c ∈ {c | PolarisedDeformation.GreenbergWilesCohomology.Conj c} from hc))

theorem conj_ne {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {d : ℕ} {δ : Qb} (hd : 0 < d) (h2 : δ ^ 2 = -(d : Qb)) :
    c δ ≠ δ := by
  intro e1
  obtain ⟨φ, hφ⟩ := hc
  have e2 := hφ δ
  rw [e1] at e2
  have hr : (φ δ).im = 0 := Complex.conj_eq_iff_im.1 e2.symm
  have e3 : φ δ ^ 2 = -(d : ℂ) := by rw [← map_pow, h2]; simp
  have e4 := congrArg Complex.re e3
  simp only [pow_two, Complex.mul_re, hr, mul_zero, sub_zero, Complex.neg_re, Complex.natCast_re] at e4
  have : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith [mul_self_nonneg (φ δ).re]

theorem eq_sup {L E₀ : Fld} (cm : PolarisedDeformation.CM (PolarisedDeformation.kp L) L) (hE : E₀ ≤ L) {d : ℕ} {δ : Qb} (hd : 0 < d)
    (hδ : δ ∈ E₀) (h2 : δ ^ 2 = -(d : Qb)) : L = PolarisedDeformation.kp L ⊔ E₀ := by
  refine le_antisymm (fun x hx => mem_of_fixed fun g hg => ?_) (sup_le cm.le hE)
  obtain ⟨hgF, hgE⟩ := mem_Gal_sup.1 hg
  have hgL : g ∈ Gal L := by
    by_contra hgL
    obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    have h1 : g * c ∈ Gal E₀ := Gal_anti hE (cm.two g hgF c (conj_mem_gal hc) hgL (cm.cx c hc))
    have hcE : c ∈ Gal E₀ := by simpa using mul_mem (inv_mem hgE) h1
    exact conj_ne hc hd h2 (mem_Gal.1 hcE δ hδ)
  exact mem_Gal.1 hgL x hx

theorem cm_of {L : Fld} (h : PolarisedDeformation.Fd L) : FiniteDimensional ℚ L ∧ AutomorphicRepresentationsGL.Plus (PolarisedDeformation.kp L) L ∧ IsCMField L := by
  obtain ⟨cm, ⟨E₀, hE₀, hle, d, δ, hd, hδ, h2⟩, -⟩ := h
  have e := eq_sup cm hle (d := d) (by omega) hδ h2
  obtain ⟨p, c⟩ := AutomorphicRepresentationsGL.La.plus_sup (F := PolarisedDeformation.kp L) cm.tr hE₀
  rw [← e] at p c
  exact ⟨cm.fd, p, c⟩

end TwU1
end FramedDeformation
end
end
section

open NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace TwU2

variable {L : Fld} [NumberField L] [IsCMField L]

theorem mem_maximalRealSubfield_of_mem_kp {x : Qb} (hx : x ∈ PolarisedDeformation.kp L) :
    (⟨x, (IntermediateField.mem_inf.1 hx).1⟩ : L) ∈ maximalRealSubfield L := by
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  rw [← IsCMField.complexConj_eq_self_iff]
  apply Subtype.ext
  rw [AutomorphicRepresentationsGL.La.cc_eq hc]
  exact mem_Gal.1 (TwU1.conj_mem_gal hc) x hx

theorem complexConj_sub_mem_asIdeal {u : HeightOneSpectrum (𝓞 L)} (hne : ∀ b : 𝓞 L, (HeightOneSpectrum.valuation L u) (star (b : L) - b) ≠ 1)
    (b : 𝓞 L) : IsCMField.ringOfIntegersComplexConj L b - b ∈ u.asIdeal := by
  have h1 := u.valuation_le_one (K := L) (IsCMField.ringOfIntegersComplexConj L b - b)
  have e : algebraMap (𝓞 L) L (IsCMField.ringOfIntegersComplexConj L b - b) = star (b : L) - b := by
    rw [map_sub]; rfl
  have h2 := hne b
  rw [← e] at h2
  exact (u.valuation_lt_one_iff_mem _).1 (lt_of_le_of_ne h1 h2)

theorem unr_of (unr : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal (PolarisedDeformation.kp L) ≤ Gal L) : UnitaryLift.Unr L := by
  intro u _
  by_contra hne
  push Not at hne
  have hin := complexConj_sub_mem_asIdeal hne
  obtain ⟨P, hP, hPu⟩ := CharactersWithLocalConditions.exists_over u
  have hr := ((CharactersWithLocalConditions.dict (maximalRealSubfield L) L P).1).2 (fun g hg => by
    rw [galoisFixingSubgroupOfAlgebra_eq_gal]
    refine unr P hP ⟨hg.1, mem_Gal.2 fun x hx => ?_⟩
    exact hg.2 ⟨_, mem_maximalRealSubfield_of_mem_kp hx⟩)
  set Q := P.under (𝓞 L) with hQ
  have : Q.IsMaximal := Ideal.IsMaximal.under _ P
  let p := Q.under (𝓞 (maximalRealSubfield L))
  have : p.IsMaximal := Ideal.IsMaximal.under _ Q
  have : Finite (𝓞 (maximalRealSubfield L) ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot _
    (Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (NumberField.RingOfIntegers.not_isField _))
  have e1 := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[maximalRealSubfield L] L) p Q
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q (L ≃ₐ[maximalRealSubfield L] L), hr] at e1
  have hc : IsCMField.complexConj L ∈ Q.inertia (L ≃ₐ[maximalRealSubfield L] L) := fun x => by
    have : Q = u.asIdeal := by rw [← hPu]; rfl
    rw [this]; exact hin x
  rw [Subgroup.card_eq_one] at e1
  rw [e1, Subgroup.mem_bot] at hc
  exact IsCMField.complexConj_ne_one L hc

end TwU2
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace FramedDeformation.LiftChainLocalSteps.TwP1

theorem card_mem {F : Fld} {P : Ideal Zb} :
    ((Nat.card (𝓞 F ⧸ P.under (𝓞 F)) : ℕ) : Zb) ∈ P := by
  have h : ((Nat.card (𝓞 F ⧸ P.under (𝓞 F)) : ℕ) : 𝓞 F ⧸ P.under (𝓞 F)) = 0 := by
    by_cases hf : Finite (𝓞 F ⧸ P.under (𝓞 F))
    · have := Fintype.ofFinite (𝓞 F ⧸ P.under (𝓞 F))
      rw [Nat.card_eq_fintype_card]; exact Nat.cast_card_eq_zero _
    · have := not_finite_iff_infinite.mp hf
      rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero]
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.under_def,
    Ideal.mem_comap, map_natCast] at h
  exact h

theorem card_ne_zero {F : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {φ : G} (hf : IsFrob F P φ) :
    Nat.card (𝓞 F ⧸ P.under (𝓞 F)) ≠ 0 := by
  intro h0
  have := hf.2 0
  rw [h0, pow_zero, smul_zero, zero_sub, neg_mem_iff] at this
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem modEq_of_mem {P : Ideal Zb} (hP : P.IsMaximal) {m : ℕ} (hm : 0 < m) (hmP : (m : Zb) ∉ P)
    {ζ : Zb} (hζ : IsPrimitiveRoot ζ m) {c a : ℕ} (h : ζ ^ c - ζ ^ a ∈ P) : c ≡ a [MOD m] := by
  have hμm : (Ideal.Quotient.mk P ζ) ^ m = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have hprim : IsPrimitiveRoot (Ideal.Quotient.mk P ζ) m := by
    refine IsPrimitiveRoot.mk_of_lt _ hm hμm fun l hl0 hlm hl => ?_
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hprod := hζ.prod_one_sub_pow_eq_order
    have h2 : Ideal.Quotient.mk P (∏ k ∈ Finset.range n, (1 - ζ ^ (k + 1))) = 0 := by
      rw [map_prod]
      apply Finset.prod_eq_zero (i := l - 1) (Finset.mem_range.2 (by omega))
      rw [map_sub, map_one, map_pow, Nat.sub_add_cancel hl0, hl, sub_self]
    rw [hprod, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact hmP (by push_cast; exact h2)
  have e : (Ideal.Quotient.mk P ζ) ^ c = (Ideal.Quotient.mk P ζ) ^ a := by
    rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.2 h
  have hmod : ∀ t, (Ideal.Quotient.mk P ζ) ^ t = (Ideal.Quotient.mk P ζ) ^ (t % m) := fun t => by
    conv_lhs => rw [← Nat.mod_add_div t m, pow_add, pow_mul, hμm, one_pow, mul_one]
  rw [hmod c, hmod a] at e
  exact hprim.pow_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) e

theorem dvd_of_mem {P : Ideal Zb} (hP : P.IsMaximal) {r n : ℕ} (hr : r.Prime) (hrP : (r : Zb) ∈ P)
    (hn : (n : Zb) ∈ P) : r ∣ n := by
  by_contra hd
  have hc : Nat.Coprime r n := (Nat.Prime.coprime_iff_not_dvd hr).2 hd
  have e := Nat.gcd_eq_gcd_ab r n
  rw [hc, Nat.cast_one] at e
  have h1 : ((1 : ℤ) : Zb) ∈ P := by
    rw [e]; push_cast
    exact P.add_mem (P.mul_mem_right _ hrP) (P.mul_mem_right _ hn)
  rw [Int.cast_one] at h1
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem not_dvd_card {F : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {φ : G} (hf : IsFrob F P φ) {r r' : ℕ}
    (hr : r.Prime) (hr' : r'.Prime) (hrr : r ≠ r') (hrP : (r : Zb) ∈ P) (hd : r' ∣ Nat.card (𝓞 F ⧸ P.under (𝓞 F))) :
    False := by
  have := Nat.finite_of_card_ne_zero (card_ne_zero hP hf)
  have := Fintype.ofFinite (𝓞 F ⧸ P.under (𝓞 F))
  have := Fact.mk hr'
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card r' hd
  have hr0 : ((r : ℕ) : 𝓞 F ⧸ P.under (𝓞 F)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.under_def,
      Ideal.mem_comap, map_natCast]
    exact hrP
  have h0 : r • x = 0 := by rw [nsmul_eq_mul, hr0, zero_mul]
  have h1 := addOrderOf_dvd_of_nsmul_eq_zero h0
  rw [hx] at h1
  exact hrr ((Nat.prime_dvd_prime_iff_eq hr' hr).1 h1).symm

theorem frob_ne {F : Fld} {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal) {r r' : ℕ}
    (hr : r.Prime) (hr' : r'.Prime) (hrr : r ≠ r') (hrP : (r : Zb) ∈ P) (hrP' : (r' : Zb) ∈ P')
    {φ : G} (hf : IsFrob F P φ) (hf' : IsFrob F P' φ) : False := by
  obtain ⟨a, ha⟩ : ∃ a, a = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Nat.card (𝓞 F ⧸ P'.under (𝓞 F)) := ⟨_, rfl⟩
  have hpos : 0 < r * r' := Nat.mul_pos hr.pos hr'.pos
  obtain ⟨m, hm⟩ : ∃ m, m = r * r' * (a + b) + 1 := ⟨_, rfl⟩
  have hmQ : ∀ {Q : Ideal Zb} {s : ℕ}, Q.IsMaximal → (s : Zb) ∈ Q → s ∣ r * r' → (m : Zb) ∉ Q := by
    intro Q s hQ hs hd hmQ
    obtain ⟨t, ht⟩ := hd
    have h2 : ((r * r' * (a + b) : ℕ) : Zb) ∈ Q := by
      rw [ht]; push_cast; exact Q.mul_mem_right _ (Q.mul_mem_right _ hs)
    have h1 := Q.sub_mem hmQ h2
    rw [hm] at h1; push_cast at h1; rw [add_sub_cancel_left] at h1
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hm1 := hmQ hP hrP (dvd_mul_right r r')
  have hm2 := hmQ hP' hrP' (dvd_mul_left r' r)
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨ζq, hζq⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
  have hint : IsIntegral ℤ ζq := ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C _ hm0.ne',
    by simp [hζq.pow_eq_one]⟩
  have hζ : IsPrimitiveRoot (⟨ζq, hint⟩ : Zb) m :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap Zb Qb) hζq
      (FaithfulSMul.algebraMap_injective Zb Qb)
  have hpw : (φ • (⟨ζq, hint⟩ : Zb)) ^ m = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
  obtain ⟨c, -, hc⟩ := hζ.eq_pow_of_pow_eq_one hpw
  have e1 := hf.2 ⟨ζq, hint⟩
  have e2 := hf'.2 ⟨ζq, hint⟩
  erw [← hc] at e1 e2
  rw [← ha] at e1
  rw [← hb] at e2
  have k1 := modEq_of_mem hP hm0 hm1 hζ e1
  have k2 := modEq_of_mem hP' hm0 hm2 hζ e2
  have hab : a % m = b % m := k1.symm.trans k2
  have hla : a < m := by rw [hm]; nlinarith
  have hlb : b < m := by rw [hm]; nlinarith
  rw [Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hlb] at hab
  have hmem : ((Nat.card (𝓞 F ⧸ P.under (𝓞 F)) : ℕ) : Zb) ∈ P' := by
    rw [← ha, hab, hb]; exact card_mem
  exact not_dvd_card hP hf hr hr' hrr hrP (dvd_of_mem hP' hr' hrP' hmem)

end FramedDeformation.LiftChainLocalSteps.TwP1
end
end
