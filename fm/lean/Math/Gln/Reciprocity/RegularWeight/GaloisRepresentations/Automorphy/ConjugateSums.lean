import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.CliffordTheory
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
section
open scoped NumberField Matrix Polynomial Pointwise
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

theorem conjSum' (B : Basic) (L : W.Laws) (K : W.Calc) {p n m d : ℕ} [Fact p.Prime] {F Kf L1 : Fld} [NumberField F]
    [NumberField Kf] [NumberField L1] (ι : Ql p ≃+* ℂ) (ρ : Rep p n) (σ : Rep p m) (x : Fin d → AbsGaloisRat)
    (hrep : IsRep F ρ) (hunr : IsUnramifiedAlmostEverywhere F ρ) (hrepσ : IsRep Kf σ) (hunrσ : IsUnramifiedAlmostEverywhere Kf σ) (hFK : F ≤ Kf)
    (hind : IsInd F Kf x σ ρ) (hL1 : IsCMField L1) (hKL : Kf ≤ L1) (A1 : W.I L1) (w : ℤ)
    (hmt : FrobeniusSatakeMatch ι A1 w σ) (alg : Alg A1 w) (hsp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A1 P) :
    ∃ (L' : Fld) (_ : NumberField L') (A : W.I L'), IsCMField L' ∧ L1 ≤ L' ∧ FrobeniusSatakeMatch ι A w ρ ∧ Alg A w ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A P := by
  have fdL1 : IsFiniteOverRat L1 := inferInstance
  have nL1 : Nice L1 := ⟨inferInstance, Or.inr hL1⟩
  have ncL1 : IsCMNumberField₂ L1 := ⟨inferInstance, hL1⟩
  have hmv := fun i => (B.gal.2.1 L1 fdL1).2 (x i)
  choose Li fdLi mvi niLi ncLi using hmv
  have nLi : ∀ i, Nice (Li i) := fun i => niLi i nL1
  obtain ⟨L', fdL', hgL'⟩ := B.gal.2.2.1 (Gal L1 ⊓ ⨅ i, Gal (Li i)) (by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (B.gal.2.1 L1 fdL1).1.inter (isOpen_iInter_of_finite fun i => (B.gal.2.1 (Li i) (fdLi i)).1))
  have nfL' : NumberField L' := @NumberField.mk L' _ _ fdL'
  have hL'1 : Gal L' ≤ Gal L1 := hgL' ▸ inf_le_left
  have hL'i : ∀ i, Gal L' ≤ Gal (Li i) := fun i => hgL' ▸ (inf_le_right.trans (iInf_le _ i))
  have le1 : L1 ≤ L' := (B.gal.1 L1 L').1.1 hL'1
  have lei : ∀ i, Li i ≤ L' := fun i => (B.gal.1 (Li i) L').1.1 (hL'i i)
  have cmL1 := B.cm.2.2.2.2 L1 fdL1
  have cmL' := B.cm.2.2.2.2 L' fdL'
  have niceL' : Nice L' := cmL'.1.2 fun c c' hc hc' => by
    rw [hgL']
    exact Subgroup.mem_inf.2 ⟨(cmL1.1.1 nL1) c c' hc hc', Subgroup.mem_iInf.2 fun i =>
      ((B.cm.2.2.2.2 (Li i) (fdLi i)).1.1 (nLi i)) c c' hc hc'⟩
  have ncL' : IsCMNumberField₂ L' := cmL'.2.2.1.2 ⟨niceL', fun c hc h => ((cmL1.2.2.1.1 ncL1).2 c hc) (hL'1 h)⟩
  obtain ⟨_, hL'cm⟩ := id ncL'
  have cmA := (K.a L1 nL1).1 A1
  have conj := fun i => cmA.2.2.2.2.2.2.2.2 (Li i) (x i) (nLi i) (mvi i)
  choose Bi hcj hcard hsphB hinfB using conj
  have hresσ := (B.ops p m Kf σ inferInstance hrepσ).2.2.2.2.2 L1 fdL1 hKL
  have repσ1 := hresσ.1
  have unrσ1 := hresσ.2.2.2.1 hunrσ
  have cmM1 := (K.m L1 nL1 p ι m A1 w σ repσ1 unrσ1).2 hmt
  have mtB : ∀ i, FrobeniusSatakeMatch ι (Bi i) w (conjugateRep (x i) σ) := fun i =>
    (cmM1.2.2.2.2.2.2.2.1 (Li i) (x i) (Bi i) (nLi i) (mvi i)).1 (hcj i)
  have cjOps := fun i => (B.ops p m L1 σ fdL1 repσ1).2.2.2.1 (x i) (Li i) (mvi i)
  have baseChangeStatement₂ := fun i => L.bc (Li i) L' (nLi i) niceL' (lei i) (Bi i)
  choose Ci hbcC using baseChangeStatement₂
  have mtC : ∀ i, FrobeniusSatakeMatch ι (Ci i) w (conjugateRep (x i) σ) := fun i =>
    (((K.m (Li i) (nLi i) p ι m (Bi i) w (conjugateRep (x i) σ) (cjOps i).1 ((cjOps i).2.2.2.2 unrσ1)).2
      (mtB i)).2.2.2.1 L' (Ci i) niceL' (lei i)).1 (hbcC i)
  have resC := fun i => (B.ops p m (Li i) (conjugateRep (x i) σ) (fdLi i) (cjOps i).1).2.2.2.2.2 L' fdL' (lei i)
  have hFL' : F ≤ L' := hFK.trans (hKL.trans le1)
  have hresρ := (B.ops p n F ρ inferInstance hrep).2.2.2.2.2 L' fdL' hFL'
  have cs := K.s L' niceL' p ι n w ρ (Fin d) (fun _ => m) (fun i => conjugateRep (x i) σ) Ci hresρ.1 (hresρ.2.2.2.1 hunr)
    (fun i => ⟨(resC i).1, (resC i).2.2.2.1 ((cjOps i).2.2.2.2 unrσ1), mtC i⟩)
  have hL'F : Gal L' ≤ Gal F := (B.gal.1 F L').1.2 hFL'
  have hL1K : Gal L1 ≤ Gal Kf := (B.gal.1 Kf L1).1.2 hKL
  have hmtA : FrobeniusSatakeMatch ι (∑ i, Ci i) w ρ := cs.2 fun g hg => by
    have ht := ((B.ind p m F Kf (Fin d) x σ inferInstance hFK hrepσ).2 n ρ hrep hind).2.1 g (hL'F hg)
    rw [ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (x i)⁻¹ * g * x i ∈ Gal Kf := hL1K ((mvi i g).1 (hL'i i hg))
    rw [if_pos hc]
    rfl
  refine ⟨L', nfL', ∑ i, Ci i, hL'cm, le1, hmtA, fun J z hz => ?_, fun P hP hpP π hπ => ?_⟩
  · simp only [isobaricInfinityType, Multiset.mem_bind] at hz
    obtain ⟨π, hπ, hz⟩ := hz
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hπ
    have h1 : z ∈ isobaricInfinityType (Ci i) J := Multiset.mem_bind.2 ⟨π, hi, hz⟩
    rw [L.baseChangeInput (Li i) L' (nLi i) niceL' (lei i) (Bi i) (Ci i) (hbcC i) J, hinfB i J] at h1
    exact alg _ z h1
  · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hπ
    have hP' : ((x i)⁻¹ • P).IsMaximal := max_smul hP _
    have hp' : (p : Zb) ∈ (x i)⁻¹ • P := (nat_smul _).2 hpP
    have sB : isobaricSpherical (Bi i) P := by
      have h2 := (hsphB i ((x i)⁻¹ • P) hP').2 (hsp _ hP' hp')
      rwa [smul_smul, mul_inv_cancel, one_smul] at h2
    exact (L.bcx (Li i) L' (nLi i) niceL' (lei i) (Bi i) (Ci i) (hbcC i) P hP sB).1 π hi

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix Polynomial
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

theorem irr_of_irrInf {p n : ℕ} [Fact p.Prime] {K : Fld} {σ : Rep p n} (h : IrrInf K σ) : Irr K σ :=
  fun V hV => h V fun g hg _ v hv => hV g hg v hv

theorem caseCliff (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel)
    (lch : W.HeckeCharBecomesSpherical) (hp : GeometricSummands .pcr) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll .pcr) {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F]
    (hF : IsTotallyRealOrCM F) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n) (hn : 2 ≤ n) (hrg : RegGeom .pcr F μ ρ) (hirr : Irr F ρ)
    (hii : ¬ IrrInf F ρ) (π : W.C F) (w : ℤ) (hmt : FrobeniusSatakeMatch ι {π} w ρ) (hwt : WtI ι {π} w μ) :
    ∃ (L' : Fld) (_ : NumberField L') (A : W.I L'), IsCMField L' ∧ F ≤ L' ∧ IsBC {π} A ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A P := by
  have nF : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨Kf, _, m, d, x, σ, ν, hFK, hKc, hm, hrgσ, hiiσ, hind, hnorm⟩ := cliffGeo' B H hp hF μ ρ (by omega) hrg hirr
  have nK : Nice Kf := ⟨inferInstance, hKc⟩
  obtain ⟨πσ, wσ, hmtσ, hwtσ⟩ := S.fontaineMazur_irreducible_of_potentialAutomorphy hp l3 pa p m Kf ι ν σ nK hm hrgσ (irr_of_irrInf hiiσ)
  have hrkσ : W.rk πσ = m := by
    have := ((K.m Kf nK p ι m {πσ} wσ σ hrgσ.rep hrgσ.unr).2 hmtσ).1
    rwa [rank_single] at this
  have core : ∃ (L1 : Fld) (_ : NumberField L1) (A1 : W.I L1), IsCMField L1 ∧ Kf ≤ L1 ∧ IsBC {πσ} A1 ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A1 P := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · exact caseOne lch nK πσ (by omega)
    · exact caseIrrInf B H L K pa hKc ι ν σ h2 hrgσ hiiσ πσ wσ hmtσ hwtσ
  obtain ⟨L1, _, A1, hL1, hKL1, hbc1, hsp1⟩ := core
  have nL1 : Nice L1 := ⟨inferInstance, Or.inr hL1⟩
  have hmt1 : FrobeniusSatakeMatch ι A1 wσ σ :=
    (((K.m Kf nK p ι m {πσ} wσ σ hrgσ.rep hrgσ.unr).2 hmtσ).2.2.2.1 L1 A1 nL1 hKL1).1 hbc1
  have alg1 : Alg A1 wσ := fun J z hz =>
    alg_of_wtI πσ ι wσ ν hwtσ J z (by rwa [L.baseChangeInput Kf L1 nK nL1 hKL1 {πσ} A1 hbc1 J] at hz)
  obtain ⟨L', _, A, hL', hL1L', hmtA, algA, hspA⟩ :=
    conjSum' B L K ι ρ σ x hrg.rep hrg.unr hrgσ.rep hrgσ.unr hFK hind hL1 hKL1 A1 wσ hmt1 alg1 hsp1
  have hleL : F ≤ L' := hFK.trans (hKL1.trans hL1L')
  have nL : Nice L' := ⟨inferInstance, Or.inr hL'⟩
  obtain ⟨A', hbc⟩ := L.bc F L' nF nL hleL {π}
  have hres := (B.ops p n F ρ inferInstance hrg.rep).2.2.2.2.2 L' inferInstance hleL
  have hmtA' : FrobeniusSatakeMatch ι A' w ρ := (((K.m F nF p ι n {π} w ρ hrg.rep hrg.unr).2 hmt).2.2.2.1 L' A' nL hleL).1 hbc
  have un := ((K.m L' nL p ι n A' w ρ hres.1 (hres.2.2.2.1 hrg.unr)).2 hmtA').2.2.1 A wσ hmtA
  have algA' : Alg A' w := fun J z hz =>
    alg_of_wtI π ι w μ hwt J z (by rwa [L.baseChangeInput F L' nF nL hleL {π} A' hbc J] at hz)
  have tA := (((K.a L' nL).1 A').2.2.2.2.2.1 w algA').1
  have tB := (((K.a L' nL).1 A).2.2.2.2.2.1 wσ algA).1
  have hA : A' = A := un.1 (un.2 (by omega) tA tB)
  exact ⟨L', inferInstance, A, hL', hleL, hA ▸ hbc, hspA⟩

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix Polynomial Pointwise
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

theorem satI_sum {k : Fld} {J : Type} [Fintype J] (A : J → W.I k) (P : Ideal Zb) :
    satI (∑ i, A i) P = ∑ i, satI (A i) P := by
  simp only [satI]
  exact map_sum (⟨⟨fun s : W.I k => s.bind fun π => W.sat π P, Multiset.zero_bind _⟩,
    fun s t => Multiset.add_bind _ _ _⟩ : W.I k →+ Multiset ℂ) _ _

theorem qN_eq_pow_resDeg_div (B : Basic) {F L1 : Fld} [NumberField F] [NumberField L1] (hFL : F ≤ L1) {P : Ideal Zb}
    (hP : P.IsMaximal) : qN L1 P = qN F P ^ (resDeg L1 P / resDeg F P) := by
  obtain ⟨-, h2, -, -, h5, -⟩ := (B.frob F inferInstance).1 P hP
  obtain ⟨-, h2', -⟩ := (B.frob L1 inferInstance).1 P hP
  rw [h2', h2, ← pow_mul, Nat.mul_div_cancel' ((h5 L1 inferInstance hFL).1)]

theorem exists_spherical_baseChange_CM (B : Basic) (L : W.Laws) {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {n : ℕ}
    {φ : RamanujanSelberg.G F n → ℂ} (π0 : W.C F)
    (hsa : ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) a, P.IsMaximal → v.asIdeal = P.under (𝓞 F) → RamanujanSelberg.Sat v φ a →
      W.sph π0 P ∧ W.sat π0 P = a) (hps : IsPotentiallySpherical p φ) :
    ∃ (L1 : Fld) (_ : NumberField L1) (A : W.I L1), IsCMField L1 ∧ F ≤ L1 ∧ IsBC {π0} A ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A P := by
  obtain ⟨L1, _, S0, hL1, hFL, hun, -, ⟨B0, hB0⟩, hsp⟩ := hps
  have mem := fun i => L.down L1 (S0.f i).n (S0.f i).φ (Or.inr hL1) (S0.f i).pos (S0.f i).cusp
  choose πi hrki hsai hini using mem
  have key : ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl L1) (b : Multiset ℂ), P.IsMaximal → v.asIdeal = P.under (𝓞 L1) →
      S0.HasIsobaricSatakeParameters v b → isobaricSpherical (∑ i, ({πi i} : W.I L1)) P ∧ satI (∑ i, ({πi i} : W.I L1)) P = b := by
    intro P v b hP hv hS
    obtain ⟨bb, hbb, rfl⟩ := hS
    refine ⟨fun π hπ => ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hπ
      rw [Multiset.mem_singleton] at hi
      rw [hi]
      exact (hsai i P v (bb i) hP hv (hbb i)).1
    · rw [satI_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [satI_singleton, (hsai i P v (bb i) hP hv (hbb i)).2, hun i]
      simp
  refine ⟨L1, inferInstance, ∑ i, {πi i}, hL1, hFL, ⟨B0, fun P hP hO => ?_⟩, fun P hP hpP => ?_⟩
  · obtain ⟨v, hv⟩ := exists_place_under_maximal F hP
    obtain ⟨v', hv'⟩ := exists_place_under_maximal L1 hP
    obtain ⟨a, ha, hS⟩ := hB0 P v v' _ hP hO hv hv' (qN_eq_pow_resDeg_div B hFL hP)
    rw [(key P v' _ hP hv' hS).2, satI_singleton, (hsa P v a hP hv ha).2]
  · obtain ⟨v', hv'⟩ := exists_place_under_maximal L1 hP
    obtain ⟨b, hS⟩ := hsp v' (by rw [hv', Ideal.mem_comap, map_natCast]; exact hpP)
    exact (key P v' b hP hv' hS).1

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix Polynomial Pointwise
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

theorem infI_sum {k : Fld} {J : Type} [Fintype J] (A : J → W.I k) (j : Qb →+* ℂ) :
    isobaricInfinityType (∑ i, A i) j = ∑ i, isobaricInfinityType (A i) j := by
  simp only [isobaricInfinityType]
  exact map_sum (⟨⟨fun s : W.I k => s.bind fun π => W.inf π j, Multiset.zero_bind _⟩,
    fun s t => Multiset.add_bind _ _ _⟩ : W.I k →+ Multiset ℂ) _ _

theorem geo_transport (B : Basic) (H : Hodge) {p : ℕ} [Fact p.Prime] {a b : ℕ} (h : a = b) {L1 : Fld} (fd : IsFiniteOverRat L1)
    {μ : HTw p} (τ : Rep p a) (τ' : Rep p b) (hr : IsRep L1 τ) (hr' : IsRep L1 τ') (hi : Irr L1 τ)
    (htr : ∀ g ∈ Gal L1, trc τ' g = trc τ g) (g : Geo .pcr L1 μ τ) : Geo .pcr L1 μ τ' := by
  subst h
  exact H.iso p a .pcr L1 μ τ τ' fd ((B.bn p a L1 τ fd hr).2.1 τ' hr' hi fun g hg => (htr g hg).symm) g

theorem infI_singleton_le {k : Fld} {A : W.I k} {π : W.C k} (h : π ∈ A) (j : Qb →+* ℂ) : isobaricInfinityType {π} j ≤ isobaricInfinityType A j := by
  obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.1 (Multiset.singleton_le.2 h)
  rw [hC]
  simp only [isobaricInfinityType, Multiset.add_bind]
  exact Multiset.le_add_right _ _

theorem geoOfSum (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel)
    (hp : GeometricSummands .pcr) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll .pcr) (geo : W.GeoC .pcr True) {p n : ℕ} [Fact p.Prime] {L1 : Fld}
    [NumberField L1] (hL1 : IsCMField L1) (ι : Ql p ≃+* ℂ) (A : W.I L1) (w : ℤ) (ρ : Rep p n)
    (hrep : IsRep L1 ρ) (hss : IsSemisimpleOver L1 ρ) (hunr : IsUnramifiedAlmostEverywhere L1 ρ) (hmt : FrobeniusSatakeMatch ι A w ρ) (alg : Alg A w) (reg : Reg A)
    (hsp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A P) :
    ∃ μ : HTw p, Geo .pcr L1 μ ρ ∧ ∀ j, (μ j).Nodup := by
  have nL1 : Nice L1 := ⟨inferInstance, Or.inr hL1⟩
  have fd : IsFiniteOverRat L1 := inferInstance
  obtain ⟨⟨r, s, σ, hA, hinj, hσ⟩, -⟩ := R.cusp p ι False (S.galoisRepOfForms_false_of_exists l3) L1 A w nL1 alg reg fun h => h.elim
  have mem : ∀ i, s i ∈ A := fun i => by
    rw [hA]
    exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  have alg_i : ∀ i, Alg {s i} w := fun i J z hz => alg J z (Multiset.mem_of_le (infI_singleton_le (mem i) J) hz)
  have reg_i : ∀ i, Reg {s i} := fun i J => Multiset.nodup_of_le (infI_singleton_le (mem i) J) (reg J)
  have gi := fun i => geo p L1 ι (s i) w (W.rk (s i)) (σ i) ⟨inferInstance, hL1⟩ rfl (alg_i i) (reg_i i)
    (fun _ P hP hpP => hsp P hP hpP (s i) (mem i)) (hσ i).2.1 (hσ i).2.2.1 (hσ i).2.2.2.1 (hσ i).2.2.2.2
  choose μi hrgi _ using gi
  have iw := fun i => S.irr .pcr hp (S.fontaineMazur_irreducible_of_potentialAutomorphy hp l3 pa) p L1 ι (s i) w _ (μi i) (σ i) nL1 (alg_i i) (hσ i).2.2.1
    (hrgi i) (hσ i).2.2.2.2
  obtain ⟨r', d', σ', hsum', hσ'⟩ := (B.bn p n L1 ρ fd hrep).2.2.2.1 hss
  have tr' := (B.bn p n L1 ρ fd hrep).2.2.2.2 (Fin r') d' σ' hsum'
  have cs := (K.s L1 nL1 p ι n w ρ (Fin r) (fun i => W.rk (s i)) σ (fun i => {s i}) hrep hunr
    fun i => ⟨(hσ i).2.1, (hσ i).2.2.2.1, (hσ i).2.2.2.2⟩).1 (hA ▸ hmt)
  have htr : ∀ g ∈ Gal L1, ∑ x, trc (σ' x) g = ∑ i, trc (σ i) g := fun g hg => by
    rw [← cs g hg, (tr'.2.2.1 g hg).1]
  have rpos : ∀ i, 0 < W.rk (s i) := fun i => (L.bas L1 nL1 (s i)).1
  have j1 := B.jh p L1 (Fin r') (Fin r) d' (fun i => W.rk (s i)) σ' σ fd (fun x => ⟨(hσ' x).1, (hσ' x).2.1⟩)
    (fun i => ⟨rpos i, (hσ i).2.1, (iw i).1⟩) htr
  have j2 := B.jh p L1 (Fin r) (Fin r') (fun i => W.rk (s i)) d' σ σ' fd (fun i => ⟨rpos i, (hσ i).2.1⟩)
    (fun x => (hσ' x)) fun g hg => (htr g hg).symm
  simp only [Fintype.card_fin] at j1 j2
  have ex := j1.2 j2.1
  choose xi hd hxt using ex
  have inj : Function.Injective xi := by
    intro i i' h
    have t : ∀ g ∈ Gal L1, trc (σ i') g = trc (σ i) g := fun g hg => by
      have h1 := hxt i g hg
      have h2 := hxt i' g hg
      rw [h] at h1
      exact h2.symm.trans h1
    have m1 := (((K.m L1 nL1 p ι _ {s i} w (σ i) (hσ i).2.1 (hσ i).2.2.2.1).2 (hσ i).2.2.2.2).2.1 _ (σ i')
      (hσ i').2.1 (hσ i').2.2.2.1).2 t
    have u := ((K.m L1 nL1 p ι _ {s i'} w (σ i') (hσ i').2.1 (hσ i').2.2.2.1).2 (hσ i').2.2.2.2).2.2.1 {s i} w m1
    exact hinj (Multiset.singleton_inj.1 (u.1 rfl)).symm
  have bij : Function.Bijective xi := (Fintype.bijective_iff_injective_and_card xi).2 ⟨inj, by simp; omega⟩
  let e := Equiv.ofBijective xi bij
  have gx : ∀ x, Geo .pcr L1 (μi (e.symm x)) (σ' x) := fun x => by
    obtain ⟨i, rfl⟩ : ∃ i, xi i = x := ⟨e.symm x, e.apply_symm_apply x⟩
    have hei : e.symm (xi i) = i := e.symm_apply_apply i
    rw [hei]
    have g0 : Geo .pcr L1 (μi i) (σ i) := ⟨(hrgi i).rep, (hrgi i).unr, (hrgi i).loc, fun j => ((hrgi i).reg j).2⟩
    exact geo_transport B H (hd i).symm fd (σ i) (σ' (xi i)) (hσ i).2.1 (hσ' (xi i)).2.1 (iw i).1 (hxt i) g0
  have gS := H.sum p n .pcr L1 (Fin r') d' (fun x => μi (e.symm x)) ρ σ' fd hsum' gx
  refine ⟨_, gS, fun j => ?_⟩
  have hs : ∑ x, μi (e.symm x) j = ∑ i, μi i j := Equiv.sum_comp e.symm (fun i => μi i j)
  rw [hs]
  have r0 := reg (ι.toRingHom.comp j)
  rw [hA, infI_sum] at r0
  have e2 : ∑ i, isobaricInfinityType ({s i} : W.I L1) (ι.toRingHom.comp j) =
      (∑ i, μi i j).map fun m : ℤ => (w : ℂ) / 2 - m := by
    have hm := map_sum (Multiset.mapAddMonoidHom fun m : ℤ => (w : ℂ) / 2 - m) (fun i => μi i j) Finset.univ
    simp only [Multiset.mapAddMonoidHom_apply] at hm
    rw [hm]
    exact Finset.sum_congr rfl fun i _ => (iw i).2 j
  rw [e2] at r0
  exact Multiset.Nodup.of_map _ r0

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField Matrix Polynomial
open NumberField DworkFamily.St Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CliffordConjugateSum
open St World
variable {W : World}

theorem coreC (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel)
    (lch : W.HeckeCharBecomesSpherical) (hp : GeometricSummands .pcr) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll .pcr) {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F]
    (hF : IsTotallyRealOrCM F) (ι : Ql p ≃+* ℂ) (μ : HTw p) (ρ : Rep p n) (hn : 0 < n) (hrg : RegGeom .pcr F μ ρ) (hirr : Irr F ρ)
    (π : W.C F) (w : ℤ) (hmt : FrobeniusSatakeMatch ι {π} w ρ) (hwt : WtI ι {π} w μ) :
    ∃ (L' : Fld) (_ : NumberField L') (A : W.I L'), IsCMField L' ∧ F ≤ L' ∧ IsBC {π} A ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → isobaricSpherical A P := by
  have nF : Nice F := ⟨inferInstance, hF⟩
  have hrk : W.rk π = n := by
    have := ((K.m F nF p ι n {π} w ρ hrg.rep hrg.unr).2 hmt).1
    rwa [rank_single] at this
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · exact caseOne lch nF π (by omega)
  · by_cases hii : IrrInf F ρ
    · exact caseIrrInf B H L K pa hF ι μ ρ h2 hrg hii π w hmt hwt
    · exact caseCliff B H L K R S lch hp l3 pa hF ι μ ρ h2 hrg hirr hii π w hmt hwt

theorem regGeom_potCrystalline_of_potentially_spherical (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel)
    (hp : GeometricSummands .pcr) (l3 : GaloisRepExistsAlmostEverywhere) (pa : W.PotentialAutomorphyAll .pcr) (geo : W.GeoC .pcr True) {p : ℕ} [Fact p.Prime] {F : Fld}
    [NumberField F] (hF : IsTotallyRealOrCM F) (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form F) (e : ℤ) (hr : UnitaryTraceFormula.RegAlgTw f e) (hs : HasSatakeAlmostEverywhere f.φ)
    (hps : IsPotentiallySpherical p f.φ) (ρ : Rep p f.n) (hrep : IsRep F ρ) (hss : IsSemisimpleOver F ρ) (hunr : IsUnramifiedAlmostEverywhere F ρ) (hatt : AttachedAlmostEverywhere ι f.φ e ρ) :
    ∃ μ, RegGeom .pcr F μ ρ := by
  have nF : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨π0, hrk, hsa, alg, reg, hmtf⟩ := model L F hF ι f e hr
  have hmt := hmtf ρ hatt
  obtain ⟨L1, _, A, hL1, hFL, hbc, hsp⟩ := exists_spherical_baseChange_CM B L π0 hsa hps
  have nL1 : Nice L1 := ⟨inferInstance, Or.inr hL1⟩
  have fd : IsFiniteOverRat L1 := inferInstance
  have hres := (B.ops p f.n F ρ inferInstance hrep).2.2.2.2.2 L1 fd hFL
  have hssL := (B.bn p f.n F ρ inferInstance hrep).2.2.1 L1 fd hFL hss
  have hmtA : FrobeniusSatakeMatch ι A _ ρ := (((K.m F nF p ι f.n {π0} _ ρ hrep hunr).2 hmt).2.2.2.1 L1 A nL1 hFL).1 hbc
  have algA : Alg A ((f.n : ℤ) - 1 - e) := fun J z hz =>
    alg J z (by rwa [L.baseChangeInput F L1 nF nL1 hFL {π0} A hbc J] at hz)
  have regA : Reg A := fun J => by rw [L.baseChangeInput F L1 nF nL1 hFL {π0} A hbc J]; exact reg J
  obtain ⟨μ, g, nd⟩ := geoOfSum B H L K R S hp l3 pa geo hL1 ι A _ ρ hres.1 hssL (hres.2.2.2.1 hunr) hmtA algA
    regA hsp
  have gF := H.desc p f.n .pcr F L1 μ ρ fd hFL hrep g
  exact ⟨μ, ⟨gF.rep, gF.unr, gF.loc, fun j => ⟨nd j, gF.card j⟩⟩⟩

theorem redCr (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel) : W.PotCrystallineAutomorphyReduction := by
  intro lch hp l3 pa p n _ F _ ι μ ρ hF hn hrg hirr
  have nF : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨π, w, hmt, hwt⟩ := S.fontaineMazur_irreducible_of_potentialAutomorphy hp l3 pa p n F ι μ ρ nF hn hrg hirr
  have hrk : W.rk π = n := by
    have := ((K.m F nF p ι n {π} w ρ hrg.rep hrg.unr).2 hmt).1
    rwa [rank_single] at this
  obtain ⟨φ, hc, hwt', hatt, hsat⟩ := exists_form_weight_matching L hF ι μ ρ π w hrk hmt hwt
  obtain ⟨L', _, A, hL, hle, hbc, hsp⟩ := coreC B H L K R S lch hp l3 pa hF ι μ ρ hn hrg hirr π w hmt hwt
  exact ⟨φ, _, hc, hwt', hatt, isPotentiallySpherical_of B L K hF ι π w ρ hrg.rep hrg.unr hmt φ hsat L' A hL hle hbc hsp⟩

theorem redBijCr (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel) : W.PotCrystallineBijectionReduction := by
  intro lch hp l3 pa geo
  refine ⟨redCr B H L K R S lch hp l3 pa, fun p _ F _ ι f e hF hr hs hps => ?_, S.uniq.1, S.uniq.2⟩
  obtain ⟨ρ, r0, s0, u0, a0⟩ := l3 p F ι f e hF hr hs
  obtain ⟨μ, hμ⟩ := regGeom_potCrystalline_of_potentially_spherical B H L K R S hp l3 pa geo hF ι f e hr hs hps ρ r0 s0 u0 a0
  obtain ⟨π, hrk, al, rg, br⟩ := (S.ra F hF).1 f e hr hs
  have m := ((br p ι).1 ρ).1 a0
  have hi := S.irr .pcr hp (S.fontaineMazur_irreducible_of_potentialAutomorphy hp l3 pa) p F ι π _ _ μ ρ ⟨_, hF⟩ al s0 hμ m
  exact ⟨ρ, μ, hμ, hi.1, ((br p ι).2 μ).2 hi.2, a0⟩

end RegularReciprocity.CliffordConjugateSum
end
end
section
open scoped NumberField
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St

theorem ccAe (B : Basic) : CcAe := RegularReciprocity.CliffordConjugateSum.ccAe

namespace World

theorem redCr (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel) (Q : W.QuadBC) :
    W.PotCrystallineAutomorphyReduction := RegularReciprocity.CliffordConjugateSum.redCr B H L K R S

theorem redBijCr (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel)
    (Q : W.QuadBC) : W.PotCrystallineBijectionReduction := RegularReciprocity.CliffordConjugateSum.redBijCr B H L K R S

theorem redCris (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel)
    (Q : W.QuadBC) : W.RedCris := RegularReciprocity.CliffordConjugateSum.redCris B L K S Q

theorem redPure (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (S : W.Skel)
    (Q : W.QuadBC) : World.RedPure := RegularReciprocity.CliffordConjugateSum.redPure L

end World
end RegularReciprocity

end
end
section
open scoped NumberField
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CrystallineReduction
open St World
variable {W : World}

theorem redCris2 (B : Basic) (L : W.Laws) (K : W.Calc) (U : GaloisRepresentationUnique) (Q : W.QuadBC) : W.RedCris2 := by
  intro l3 cris p _ F _ ι f e hF hr hs hp ρ hrep hss hatt P hP hpP j hj
  obtain ⟨ρ0, r0, s0, u0, a0⟩ := l3 p F ι f e hF hr hs
  have hunr : IsUnramifiedAlmostEverywhere F ρ := CliffordConjugateSum.unrAE_of_iso (U p f.n F ι f.φ e ρ ρ0 f.cusp hrep r0 hss s0 hatt a0) u0
  obtain ⟨π, hrk, hsa, alg, reg, hmtf⟩ := CliffordConjugateSum.model L F hF ι f e hr
  have hmt := hmtf ρ hatt
  have hsph : ∀ P', P'.IsMaximal → (p : Zb) ∈ P' → W.sph π P' := fun P' hP' hp' => by
    obtain ⟨v, hv⟩ := CliffordConjugateSum.exists_place_under_maximal F hP'
    obtain ⟨a, ha⟩ := hp v (by rw [hv, Ideal.mem_comap, map_natCast]; exact hp')
    exact (hsa P' v a hP' hv ha).1
  have nF : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨E, π', hE, -, hcm, hbc⟩ := Q F nF π _ p F alg Fact.out inferInstance
  obtain ⟨_, hcm'⟩ := hcm
  have nK : Nice (F ⊔ E) := ⟨inferInstance, Or.inr hcm'⟩
  have hle : F ≤ F ⊔ E := le_sup_left
  have fdK : IsFiniteOverRat (F ⊔ E) := inferInstance
  have hres := (B.ops p f.n F ρ inferInstance hrep).2.2.2.2.2 (F ⊔ E) fdK hle
  have hrepK := hres.1
  have hunrK := hres.2.2.2.1 hunr
  have hssK := (B.bn p f.n F ρ inferInstance hrep).2.2.1 (F ⊔ E) fdK hle hss
  have hmt' : FrobeniusSatakeMatch ι {π'} _ ρ := (((K.m F nF p ι f.n {π} _ ρ hrep hunr).2 hmt).2.2.2.1 (F ⊔ E) {π'} nK hle).1 hbc
  have hrk' : W.rk π' = f.n := by
    have := ((K.m (F ⊔ E) nK p ι f.n {π'} _ ρ hrepK hunrK).2 hmt').1
    rwa [CliffordConjugateSum.rank_single] at this
  have alg' : Alg {π'} ((f.n : ℤ) - 1 - e) := fun J z hz =>
    alg J z (by rwa [L.baseChangeInput F (F ⊔ E) nF nK hle {π} {π'} hbc J] at hz)
  have reg' : Reg {π'} := fun J => by rw [L.baseChangeInput F (F ⊔ E) nF nK hle {π} {π'} hbc J]; exact reg J
  have sph' : ∀ P', P'.IsMaximal → (p : Zb) ∈ P' → W.sph π' P' := fun P' hP' hp' => by
    have := (L.bcx F (F ⊔ E) nF nK hle {π} {π'} hbc P' hP' ((CliffordConjugateSum.sphI_singleton_iff₂ π P').2 (hsph P' hP' hp'))).1
    exact (CliffordConjugateSum.sphI_singleton_iff₂ π' P').1 this
  have h1 := cris p (F ⊔ E) ι π' _ f.n ρ ⟨inferInstance, hcm'⟩ hrk' alg' reg' sph' hrepK hssK hunrK hmt' P hP hpP j hj
  have hloc : localGaloisSubgroup j (F ⊔ E) P = localGaloisSubgroup j F P := by
    unfold localGaloisSubgroup
    congr 1
    rw [(B.gal.1 F E).2.1]
    apply le_antisymm
    · exact inf_le_inf_left _ inf_le_left
    · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (hE.2.2 P hP hpP)))
  rwa [hloc] at h1

end RegularReciprocity.CrystallineReduction
end
end
