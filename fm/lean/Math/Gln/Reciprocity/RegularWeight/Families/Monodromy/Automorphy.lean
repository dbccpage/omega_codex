import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicTower
import Gln.Reciprocity.RegularWeight.Families.Monodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Main
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FibreAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {ρ : Rep n (kl p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

structure B1 (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ)
    (L : Fld) [NumberField L] (c : Qb) (ρ : Rep n (kl p)) (ψp : G → (Ol p)ˣ)
    (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e m : ℕ)
    (c₁ τ₁ : Zb) (B : Finset ℕ) : Prop where
  sw : PrimeSwitchData N n u p l jp jl ιp ιl Fl C L c ψp ψl D₀ e
  rs : ResOut N L ∅ p l c Fp.R Fl.R ρ Lp τ η η'
  bw : Big (Lp ⊔ L) (red (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹))
  m0 : 0 < m
  ml : ¬ l ∣ m
  hc : (c₁ : Qb) = c * (m : Qb) ^ N
  hτ : (τ₁ : Qb) = τ * m
  lB : l ∈ B
  pB : p ∈ B
  PrimeDivisorsMem : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ B
  off : ∀ P : Ideal Zb, P.IsMaximal → Off B P → c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P ∧ Unram L P (c1 ψp) ∧ Unram L P (c1 ψl) ∧
    (∀ φ, IsFrob L P φ → ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)) ∧
    ∀ g ∈ Ine P ⊓ Gal (Lp ⊔ L), CharacterTwistImage.teichmullerUnitLift l (η' g) = 1

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c ρ ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B)
include b

lemma fL : Fd (Lp ⊔ L) := hg.fd_tr b.sw.fd b.rs.tr
lemma lp : l.Prime := Fact.out
lemma N0 : 0 < N := (by have := b.sw.par.three; omega)

lemma τne : τ ^ N ≠ c := by
  obtain ⟨P, hP, hl⟩ := ex_over b.lp
  exact sub_ne_zero.1 (b.rs.good P hP hl).2.1

variable {k : Fld} (fk : Fd k) (lk : Lp ⊔ L ≤ k)
include fk lk
lemma fd : FiniteDimensional ℚ k := fk.1.fd
lemma k0 : K0 N n u ≤ k := b.sw.k0.trans (le_sup_right.trans lk)
lemma const_mem_plusField : c ∈ kp k := mh1.maximalReal_mono (le_sup_right.trans lk) b.sw.const_mem_plusField
lemma τkp : τ ∈ kp k := hf.totallyReal_le_maximalRealSubfield b.rs.tr (le_sup_left.trans lk) b.rs.mem
lemma ck : c ∈ k := (inf_le_left : kp k ≤ k) (b.const_mem_plusField fk lk)
lemma τk : τ ∈ k := (inf_le_left : kp k ≤ k) (b.τkp fk lk)
lemma z0 : (0 : Qb) ^ N ≠ c := by
  rw [zero_pow b.N0.ne']
  exact b.sw.c0.symm

lemma rl : IsRep (Gal k) (Fl.R c τ) := Fl.rep k c τ (b.fd fk lk) (b.k0 fk lk) (b.ck fk lk) (b.τk fk lk) b.sw.c0 b.τne
lemma r0 : IsRep (Gal k) (Fl.R c 0) :=
  Fl.rep k c 0 (b.fd fk lk) (b.k0 fk lk) (b.ck fk lk) (zero_mem _) b.sw.c0 (b.z0 fk lk)
lemma rp : IsRep (Gal k) (Fp.R c τ) := Fp.rep k c τ (b.fd fk lk) (b.k0 fk lk) (b.ck fk lk) (b.τk fk lk) b.sw.c0 b.τne

lemma isCharacter_inv : TensorProductLifting.IsCh (Gal k) fun g => (ψl g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk))))
lemma chp : TensorProductLifting.IsCh (Gal k) fun g => (ψp g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrp.mono (Gal_anti (le_sup_right.trans lk))))
lemma teichmullerUnitLift_condition : IsConjDualFiniteOrderChar k fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) := CharacterTwistImage.isConjDualFiniteOrderChar_mono b.fL fk lk (CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdL)
lemma chη : TensorProductLifting.IsCh (Gal k) fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) :=
  CharacterTwistImage.isCh_of_isHom_of_sm (b.teichmullerUnitLift_condition fk lk).hom (b.teichmullerUnitLift_condition fk lk).sm
lemma isCharacter_chi : TensorProductLifting.IsCh (Gal k) (chi ψl η') := WeilDeligneTheory.A.isWeilCharacter_mul (b.isCharacter_inv fk lk) (b.chη fk lk)

lemma rVl : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.rl fk lk) (b.isCharacter_inv fk lk)
lemma rW : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_inv fk lk)
lemma rR : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_chi fk lk)
lemma rVp : IsRep (Gal k) (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.rp fk lk) (b.chp fk lk)

lemma out_L {s : G} (hs : s ∈ Gal (kp k)) (sn : s ∉ Gal k) : s ∈ Gal (kp L) ∧ s ∉ Gal L :=
  ⟨Gal_anti (mh1.maximalReal_mono (le_sup_right.trans lk)) hs, fun z => sn (BrauerDescentCMFields.cm_key b.sw.fd fk (le_sup_right.trans lk) ⟨hs, z⟩)⟩

lemma polarised_twist_at_l : Pol (kp k) k (eps l) (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :=
  pol_psi' Fl b.sw.par fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (b.τkp fk lk) b.sw.c0 b.τne
    (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.ψcd s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
lemma polarised_twist_at_p : Pol (kp k) k (eps p) (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) :=
  pol_psi' Fp b.sw.par fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (b.τkp fk lk) b.sw.c0 b.τne
    (hf.isCharacter_of_isRep₂ (b.sw.ψrp.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.psiConjugateDual s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
lemma polarised_twist_fibre_zero : Pol (kp k) k (eps l) (gen (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have h := pol_psi' Fl (τ := 0) b.sw.par fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (zero_mem _) b.sw.c0 (b.z0 fk lk)
    (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.ψcd s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
  have := CharacterTwistImage.pol_tw (b.teichmullerUnitLift_condition fk lk) h
  rwa [CharacterTwistImage.tw_tw] at this

end B1

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c ρ ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B)
include b

lemma cast_m_ne_zero : (m : Qb) ≠ 0 := by exact_mod_cast b.m0.ne'
lemma c₁ne : (c₁ : Qb) ≠ 0 := by
  rw [b.hc]
  exact mul_ne_zero b.sw.c0 (pow_ne_zero _ b.cast_m_ne_zero)
lemma e₁ : (((τ₁ ^ N - c₁ : Zb)) : Qb) = (τ ^ N - c) * (((m : Zb) ^ N : Zb) : Qb) := by
  show algebraMap Zb Qb _ = _ * algebraMap Zb Qb _
  have h1 : algebraMap Zb Qb τ₁ = τ * m := b.hτ
  have h2 : algebraMap Zb Qb c₁ = c * (m : Qb) ^ N := b.hc
  simp only [map_sub, map_pow, map_natCast, h1, h2]
  ring
lemma τ₁ne : (τ₁ : Qb) ^ N ≠ (c₁ : Qb) := by
  intro z
  have : (((τ₁ ^ N - c₁ : Zb)) : Qb) = 0 := by
    show algebraMap Zb Qb _ = 0
    rw [map_sub, map_pow]
    exact sub_eq_zero.2 z
  rw [b.e₁] at this
  rcases mul_eq_zero.1 this with h | h
  · exact b.τne (sub_eq_zero.1 h)
  · have : (m : Qb) ^ N = 0 := by simpa using h
    exact pow_ne_zero _ b.cast_m_ne_zero this

lemma atl {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P := by
  have mP := not_mem_nat hP b.lp hl b.ml
  have wP : (m : Zb) ^ N ∉ P := fun z => mP (hP.isPrime.mem_of_pow_mem _ z)
  have := hP.isPrime
  refine ⟨not_mem_mul (b.sw.cl P hP hl) ?_ wP, not_mem_mul (b.rs.good P hP hl).2 b.e₁ wP⟩
  show _ = c * algebraMap Zb Qb _
  rw [map_pow, map_natCast]
  exact b.hc

lemma neg_c {P : Ideal Zb} (h : c₁ ∉ P) : (0 : Zb) ^ N - c₁ ∉ P := by
  rw [zero_pow b.N0.ne', zero_sub]
  exact fun z => h (by simpa using P.neg_mem z)
lemma hz : (((0 : Zb)) : Qb) = 0 * (m : Qb) := by simp

lemma fK : FiniteDimensional ℚ (Lp ⊔ L : Fld) := b.fL.1.fd
lemma decl {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : Dec P ≤ Gal (Lp ⊔ L) := fun g hg => by
  have h0 := b.sw.lsplit P hP hl hg
  exact mem_Gal_sup.2 ⟨b.rs.splL P hP hl ⟨hg, Gal_anti (inf_le_left : kp L ≤ L) h0⟩, h0⟩
lemma omD {P : Ideal Zb} (hP : P.IsMaximal) (h : (l : Zb) ∈ P) {g : G} (hg : g ∈ loc (Lp ⊔ L) P) :
    CharacterTwistImage.teichmullerUnitLift l (η' g) = 1 := by
  rw [b.rs.trivL P hP (.inr h) g hg, map_one]

lemma o_l {P : Ideal Zb} (o : Off B P) : (l : Zb) ∉ P := o l b.lB b.lp
lemma o_p {P : Ideal Zb} (o : Off B P) : (p : Zb) ∉ P := o p b.pB Fact.out
lemma o_N {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : (N : Zb) ∉ P := fun z => by
  obtain ⟨q, hq, hqP⟩ := CyclotomicCyclicStep.prime_in hP
  by_cases d : q ∣ N
  · exact o q (b.PrimeDivisorsMem q hq d) hq hqP
  · exact not_mem_nat hP hq hqP d z

lemma uVl {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := fun g hg => by
  obtain ⟨h0, h1, -, u2, -⟩ := b.off P hP o
  have fk := b.fL
  have e : (ψl g)⁻¹ = 1 := by rw [c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), inv_one]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fl (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (b.τk fk le_rfl) b.m0 b.hc b.hτ hP (b.o_l o) (b.o_N hP o) h0 h1 g hg

lemma uVp {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) := fun g hg => by
  obtain ⟨h0, h1, u2, -⟩ := b.off P hP o
  have fk := b.fL
  have e : (ψp g)⁻¹ = 1 := by rw [c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), inv_one]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fp (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (b.τk fk le_rfl) b.m0 b.hc b.hτ hP (b.o_p o) (b.o_N hP o) h0 h1 g hg

lemma uR {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := fun g hg => by
  obtain ⟨h0, -, -, u2, -, u3⟩ := b.off P hP o
  have fk := b.fL
  have e : chi ψl η' g = 1 := by simp [chi, c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), u3 g hg]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fl (τ := 0) (τ₁ := 0) (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (zero_mem _) b.m0 b.hc b.hz hP (b.o_l o) (b.o_N hP o) h0 (b.neg_c h0) g hg


variable (hLw : LocalLiftingRing.Laws PadicHodge.D) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
include hLw hP hl

lemma NP : (N : Zb) ∉ P := not_mem_nat hP b.lp hl b.sw.lN
lemma tK : LocalLiftingRing.At l (Lp ⊔ L) P := ⟨b.fK, hP, hl⟩
lemma condition_at_base_field : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hl⟩

lemma boxτ : TameTaylorWilesSystems.Box n (N - 2) (Lp ⊔ L) P (Fl.R c τ) := by
  have a := b.atl hP hl
  have fd := b.fL
  have lk : Lp ⊔ L ≤ Lp ⊔ L := le_rfl
  exact box_sc Fl hLw (b.fd fd lk) (b.k0 fd lk) (b.ck fd lk) (b.τk fd lk) b.m0 b.hc b.hτ hP hl (b.NP hLw hP hl) a.1 a.2
    (b.rl fd lk) (Fl.rep (Lp ⊔ L) c₁ τ₁ (b.fd fd lk) (b.k0 fd lk) (mem_c (b.ck fd lk) b.hc) (mem_t (b.τk fd lk) b.hτ) b.c₁ne b.τ₁ne)

lemma box0 : TameTaylorWilesSystems.Box n (N - 2) (Lp ⊔ L) P (Fl.R c 0) := by
  have a := b.atl hP hl
  have fd := b.fL
  have lk : Lp ⊔ L ≤ Lp ⊔ L := le_rfl
  exact box_sc Fl (τ := 0) (τ₁ := 0) hLw (b.fd fd lk) (b.k0 fd lk) (b.ck fd lk) (zero_mem _) b.m0 b.hc b.hz hP hl (b.NP hLw hP hl) a.1
    (b.neg_c a.1) (b.r0 fd lk) (Fl.rep (Lp ⊔ L) c₁ _ (b.fd fd lk) (b.k0 fd lk) (mem_c (b.ck fd lk) b.hc) (zero_mem _) b.c₁ne (by
      show (algebraMap Zb Qb 0) ^ N ≠ _
      rw [map_zero, zero_pow b.N0.ne']
      exact b.c₁ne.symm))

lemma isoRed : Iso (loc (Lp ⊔ L) P) (red (Fl.R c τ)) (red (Fl.R c 0)) := by
  obtain ⟨X, hX⟩ := b.rs.isoL
  refine iso_symm ⟨X, fun g hg => ?_⟩
  have gL : g ∈ loc (Lp ⊔ L) P := ⟨hg.1, Gal_anti (le_rfl : Lp ⊔ L ≤ Lp ⊔ L) hg.2⟩
  rw [hX g gL.2, CharacterTwistImage.tw_one (b.rs.trivL P hP (.inr hl) g gL)]

lemma dη : PadicHodge.D.dR n l (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (eta l n) := by
  have r0 : IsRep (Gal L) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep L c 0 inferInstance b.sw.k0 ((inf_le_left : kp L ≤ L) b.sw.const_mem_plusField) (zero_mem _) b.sw.c0
      (by rw [zero_pow b.N0.ne']; exact b.sw.c0.symm)) (WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ b.sw.ψrl))
  exact (hLw.res n l L (Lp ⊔ L) P _ _ (b.condition_at_base_field hLw hP hl) (b.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti (le_sup_right : L ≤ Lp ⊔ L))) (r0.mono loc_le)
    ((b.rW b.fL (le_rfl : Lp ⊔ L ≤ Lp ⊔ L)).mono loc_le) ⟨1, fun g _ => by simp⟩).2 _ (b.sw.wtW P hP hl)

lemma crisψ (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris 1 l (Lp ⊔ L) P (c1 fun g => (ψl g)⁻¹) := by
  have i1 : IsRep (loc (Lp ⊔ L) P) (c1 ψl) := hu.isRep_mono loc_le (b.sw.ψrl.mono (Gal_anti (le_sup_right : L ≤ Lp ⊔ L)))
  have c := (hLw.res 1 l L (Lp ⊔ L) P (c1 ψl) (c1 ψl) (b.condition_at_base_field hLw hP hl) (b.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti (le_sup_right : L ≤ Lp ⊔ L)))
    (b.sw.ψrl.mono loc_le) i1 ⟨1, fun g _ => by simp⟩).1 (b.sw.ψl1 P hP hl)
  exact cris_inv hS (b.tK hLw hP hl) i1 (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv b.fL (le_rfl : Lp ⊔ L ≤ Lp ⊔ L)))) c

lemma box_twist_fibre (hS : PolarisedDeformation.K.Sim) (hw : ∀ (R R' : Rep n (Ol l)) (μ : HodgeTateWeightFamily l), LocalLiftingRing.At l (Lp ⊔ L) P → Dec P ≤ Gal (Lp ⊔ L) → IsRep (loc (Lp ⊔ L) P) R →
      IsRep (loc (Lp ⊔ L) P) R' → Iso (loc (Lp ⊔ L) P) (red R) (red R') → TameTaylorWilesSystems.Box n (N - 2) (Lp ⊔ L) P R → TameTaylorWilesSystems.Box n (N - 2) (Lp ⊔ L) P R' →
      PadicHodge.D.dR n l (Lp ⊔ L) P R' μ → PadicHodge.D.dR n l (Lp ⊔ L) P R μ) :
    TameTaylorWilesSystems.Box n (n - 1) (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := by
  have fd := b.fL
  have lk : Lp ⊔ L ≤ Lp ⊔ L := le_rfl
  have B0' := b.box0 (n := n) hLw hP hl
  have Bτ := b.boxτ hLw hP hl
  obtain ⟨c0, M, d0, -⟩ := id B0'
  have i1 := (b.rl fd lk).mono (loc_le (P := P))
  have i0 := (b.r0 fd lk).mono (loc_le (P := P))
  have d1 := hw _ _ M (b.tK hLw hP hl) (b.decl hP hl) i1 i0 (b.isoRed hLw hP hl) Bτ B0' d0
  exact box_tw hS hLw (b.tK hLw hP hl) i1 i0 (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv fd lk))) Bτ.1 (b.crisψ hLw hP hl hS) d1 d0
    (b.dη hLw hP hl) ((b.rVl fd lk).mono loc_le) ((b.rW fd lk).mono loc_le)

lemma crystalline_twist_fibre_zero (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris n l (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧
    PadicHodge.D.dR n l (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) (eta l n) := by
  have fd := b.fL
  have lk : Lp ⊔ L ≤ Lp ⊔ L := le_rfl
  have t' := b.tK hLw hP hl
  have iw := (b.rW fd lk).mono (loc_le (P := P))
  have h := hLw.res n l (Lp ⊔ L) (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) t' t' le_rfl iw
    ((b.rR fd lk).mono loc_le) ⟨1, fun g hg => by
      have e := CharacterTwistImage.tw_congr (H := loc (Lp ⊔ L) P) (Fl.R c 0) (a := chi ψl η') (b := fun g => (ψl g)⁻¹) (fun g hg => by
        simp [chi, b.omD hP hl (g := g) ⟨hg.1, Gal_anti lk hg.2⟩]) g hg
      simp [gen, e]⟩
  exact ⟨h.1 (cris_tw hS t' ((b.r0 fd lk).mono loc_le) (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv fd lk)))
    (b.box0 hLw hP hl).1 (b.crisψ hLw hP hl hS)), h.2 _ (b.dη hLw hP hl)⟩

end B1
end DeRhamReciprocity.MonodromyResidualImage.FibreAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FibreAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {ρ : Rep n (kl p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c ρ ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B)
include b

lemma red_twist_fibre_iso : Iso (Gal (Lp ⊔ L)) (red (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have h := b.rs.isoL
  have h2 := iso_symm (CharacterTwistImage.iso_tw (fun g => CharacterTwistImage.residueUnit₃ l (ψl g)⁻¹) h)
  rw [CharacterTwistImage.red_tw, CharacterTwistImage.red_tw]
  rw [CharacterTwistImage.tw_tw] at h2
  convert h2 using 2
  funext g
  simp only [chi, map_mul, CharacterTwistImage.residueUnit_teichmullerUnitLift]
  exact mul_comm _ _

lemma redR : red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) = TensorProductLifting.tw (red (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹)) η' := by
  rw [CharacterTwistImage.red_tw, CharacterTwistImage.red_tw, CharacterTwistImage.tw_tw]
  congr 1
  funext g
  simp only [chi, map_mul, CharacterTwistImage.residueUnit_teichmullerUnitLift]

lemma big_red_twist_fibre_zero : Big (Lp ⊔ L) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  rw [b.redR]
  have rW := b.rW b.fL le_rfl
  refine DworkFamily.F.big_image_twist_stable l n (Lp ⊔ L) _ η' (fun a ha c hc => ?_) b.rs.cdL.hom b.rs.cdL.sm b.bw
  apply Units.ext
  simp [red, rW.1 a ha.1 c hc.1]
lemma big_red_twist_fibre : Big (Lp ⊔ L) (red (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) := big_iso (iso_symm b.red_twist_fibre_iso) b.big_red_twist_fibre_zero

lemma char_mul_conj_eq_cyclotomic_pow {s : G} (hs : s ∈ Gal (kp (Lp ⊔ L))) (sn : s ∉ Gal (Lp ⊔ L)) {g : G} (hg : g ∈ Gal (Lp ⊔ L)) :
    ((chi ψl η' g : Ol l) : Ql l) * ((chi ψl η' (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1) := by
  obtain ⟨o1, o2⟩ := b.out_L b.fL le_rfl hs sn
  have H := b.sw.ψcd s o1 o2 g (Gal_anti le_sup_right hg)
  have cd := (b.teichmullerUnitLift_condition b.fL le_rfl).cd s hs sn g hg
  have e : chi ψl η' g * chi ψl η' (s * g * s⁻¹) = (ψl g * ψl (s * g * s⁻¹))⁻¹ := by
    simp only [chi]
    rw [mul_mul_mul_comm, mul_comm (CharacterTwistImage.teichmullerUnitLift l (η' g)), cd, mul_one, mul_inv]
  rw [← coe_mul', e]
  have h := coe_inv' (ψl g * ψl (s * g * s⁻¹))
  rw [coe_mul' (ψl g)] at h
  generalize ((((ψl g * ψl (s * g * s⁻¹))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = y at h ⊢
  generalize ((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l) = a at h H
  linear_combination (-y) * H + (eps l g ^ (N - n - 1)) * h

lemma surj (i : Fin n) : ∃ g ∈ Gal (Lp ⊔ L), ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i.val) := by
  have sw := b.sw
  have par := sw.par
  have hN := one_lt par
  have lL : Gal (Lp ⊔ L) ≤ Gal L := Gal_anti le_sup_right
  have fdL : FiniteDimensional ℚ L := inferInstance
  obtain ⟨P₀, h₀, -⟩ := sw.two0
  obtain ⟨-, -, -, hP₀, -, ϑ₀, T₀, tc₀, hto₀, -⟩ := sw.tyW P₀ h₀
  have := hP₀.isPrime
  have := hP₀
  have heP : (e : Zb) ∉ P₀ := fun h => sw.ep.one_lt.ne' (Nat.Coprime.eq_one_of_dvd tc₀ (ha.prime_dvd_residue_card fdL hP₀ sw.ep h))
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob L P₀
  have oe : ActsOnRootsOfUnityByPow e φ (GaloisComparison.qq L P₀ : ZMod e) := FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast rfl fun z hz => FrobeniusMonomialShape.frob_root heP hφ hz
  obtain ⟨σ, hσ⟩ := ex_sig par sw.k0 sw.ep sw.eN hφ.1 oe hto₀
  have cL : c ∈ L := (inf_le_left : kp L ≤ L) sw.const_mem_plusField
  obtain ⟨θ, -, -, -, -, hθ, -, hind⟩ := Fl.fer L c fdL sw.k0 cL sw.c0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have ir : Irr (Gal (Lp ⊔ L)) (gen (Fl.R c 0)) := by
    have i1 := b.big_red_twist_fibre_zero.1
    rw [CharacterTwistImage.red_tw] at i1
    have i2 := CharacterTwistImage.irr_tw (fun g => (CharacterTwistImage.residueUnit₃ l (chi ψl η' g))⁻¹) i1
    rw [CharacterTwistImage.tw_inv] at i2
    exact TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left i2)
  exact ind_surj par sw.k0 lL hσ hI (irr_iso (iso_gen (iso_mono lL (iso_symm ⟨X, hX⟩))) ir) i

lemma sig : ∃ σ : Fin n → G, (∀ i, σ i ∈ Gal (Lp ⊔ L) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) ∧ σ ⟨0, b.sw.par.np.pos⟩ = 1 := by
  have hN := one_lt b.sw.par
  choose f hf hf' using fun i : Fin n => b.surj i
  refine ⟨fun i => if i.val = 0 then 1 else f i, fun i => ?_, by simp⟩
  by_cases h : i.val = 0
  · simp only [h, if_true, pow_zero]
    exact ⟨one_mem _, RootOfUnityExponent.actsByPow_one_of_mem_gal_cyclotomic hN (one_mem _)⟩
  · simp only [h, if_false]
    exact ⟨hf i, hf' i⟩

lemma split_or_inertia_le_gal_cyclotomic {σ : Fin n → G} (hσ : ∀ i, σ i ∈ Gal (Lp ⊔ L) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) (hσ0 : σ ⟨0, b.sw.par.np.pos⟩ = 1)
    [NumberField (Lp ⊔ L : Fld)] (P : Ideal Zb) (hP : P.IsMaximal) :
    Spl (Lp ⊔ L) P ∨ Ine P ⊓ Gal (Lp ⊔ L) ≤ Gal ((Lp ⊔ L) ⊔ cyc N) := by
  have sw := b.sw
  by_cases hD : P ∈ D₀
  · exact .inl (mh1.spl_mono sw.fd.1 b.fL.1 le_sup_right (sw.dv0.spl P hD))
  refine .inr fun g hg => ?_
  by_cases hl : (l : Zb) ∈ P
  · exact mem_Gal_sup.2 ⟨hg.2, RootOfUnityExponent.inertia_le_gal_cyclotomic hP (one_lt sw.par) (RootOfUnityExponent.nat_notin hP hl sw.lN) hg.1⟩
  · exact ram_M Fl sw.par b.fL (b.k0 b.fL le_rfl) (b.ck b.fL le_rfl) sw.c0 (hf.rep_of (b.isCharacter_inv b.fL le_rfl)) hσ hσ0 hg.2
      (sw.unrW P hP hD hl g ⟨hg.1, Gal_anti le_sup_right hg.2⟩)

theorem seed [NumberField (Lp ⊔ L : Fld)] (hS : SeedX) (hLw : LocalLiftingRing.Laws PadicHodge.D) (hSim : PolarisedDeformation.K.Sim) :
    ∃ π : Cusp (Lp ⊔ L : Fld) (Fin n), W0 π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ιl (AutomorphyLifting.E.hf n) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P := by
  obtain ⟨σ, hσ, hσ0⟩ := b.sig
  have sw := b.sw
  have fL := b.fL
  exact hS N n u l jl ιl Jl Fl (Lp ⊔ L) c (chi ψl η') σ sw.par sw.lN fL (b.k0 fL le_rfl) (b.const_mem_plusField fL le_rfl) sw.c0
    (hf.rep_of (b.isCharacter_chi fL le_rfl)) (fun s hs sn g hg => b.char_mul_conj_eq_cyclotomic_pow hs sn hg) (fun P hP hl => b.crystalline_twist_fibre_zero hLw hP hl hSim)
    hσ (fun i hi => (congrArg σ (Fin.ext hi)).trans hσ0) (fun P hP => b.split_or_inertia_le_gal_cyclotomic hσ hσ0 P hP) ⟨B, fun P hP o => b.uR hP o⟩
    (TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left b.big_red_twist_fibre_zero.1))

lemma fM : Fd ((Lp ⊔ L) ⊔ cyc N) := fd_M b.sw.par (one_lt b.sw.par) b.fL (b.k0 b.fL le_rfl)
lemma lM : Lp ⊔ L ≤ (Lp ⊔ L) ⊔ cyc N := le_sup_left

lemma tr_M {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) {φ : G} (hφ : IsFrob ((Lp ⊔ L) ⊔ cyc N) P φ) {k : ℕ} (k0 : 0 < k) :
    ιp (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) (φ⁻¹ ^ k)).val.trace =
      ιl (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (φ⁻¹ ^ k)).val.trace := by
  have fM := b.fM
  have lM := b.lM
  have := hP
  have fd := b.fd fM lM
  obtain ⟨h0, h1, uP, uL, cmp, -⟩ := b.off P hP o
  have hq : GaloisComparison.qq ((Lp ⊔ L) ⊔ cyc N) P ≡ 1 [MOD N] := qq_modEq_one_of_isFrob (one_lt b.sw.par) (b.o_N hP o) Gal_sup_le_right hφ
  have hr : GaloisComparison.qq ((Lp ⊔ L) ⊔ cyc N) P ^ k ≡ 1 [MOD N] := by simpa using hq.pow k
  have tl := tr_sc Fl fd (b.k0 fM lM) (b.ck fM lM) (b.τk fM lM) b.m0 b.hc b.hτ hP (b.o_l o) (b.o_N hP o) h0 h1 hφ k0 hr
  have tp := tr_sc Fp fd (b.k0 fM lM) (b.ck fM lM) (b.τk fM lM) b.m0 b.hc b.hτ hP (b.o_p o) (b.o_N hP o) h0 h1 hφ k0 hr
  rw [gen_tw_tr, gen_tw_tr, tl, tp]
  have leLM : L ≤ (Lp ⊔ L) ⊔ cyc N := le_sup_right.trans lM
  obtain ⟨ψ₀, hψ⟩ := WeilDeligneTheory.ex_frob L P
  obtain ⟨f, -, hqf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ leLM P
  have homl : IsHom (Gal L) ψl := (hf.isCharacter_of_isRep₂ b.sw.ψrl).1
  have homp : IsHom (Gal L) ψp := (hf.isCharacter_of_isRep₂ b.sw.ψrp).1
  have el := frob_gen leLM homl hqf (fun g hg => c1_one (uL g hg)) hφ hψ
  have ep := frob_gen leLM homp hqf (fun g hg => c1_one (uP g hg)) hφ hψ
  have A : cu ιp (ψp ψ₀⁻¹) = cu ιl (ψl ψ₀⁻¹) := Units.ext (cmp ψ₀ hψ)
  have mφ : φ⁻¹ ∈ Gal L := Gal_anti leLM (inv_mem hφ.1)
  have B' : cu ιp (ψp (φ⁻¹ ^ k))⁻¹ = cu ιl (ψl (φ⁻¹ ^ k))⁻¹ := by
    rw [homp.pow mφ, homl.pow mφ, ep, el, map_inv, map_inv, map_pow, map_pow, map_pow, map_pow, A]
  have B2 := congrArg (fun x : ℂˣ => (x : ℂ)) B'
  simp only [coe_complexUnit_eq] at B2
  rw [map_mul, map_mul, B2, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one, b.sw.comp]

theorem charpoly_eq_on_cyclotomic [NumberField (Lp ⊔ L : Fld)] {π : Cusp (Lp ⊔ L : Fld) (Fin n)} {R : Rep n (Ol p)} (aR : AutomorphyLifting.E.IsAttachedHalfExponent π ιp (AutomorphyLifting.E.hf n) R)
    (aV : AutomorphyLifting.E.IsAttachedHalfExponent π ιl (AutomorphyLifting.E.hf n) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :
    ∀ g ∈ Gal ((Lp ⊔ L) ⊔ cyc N), (gen R g).val.charpoly =
      (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) g).val.charpoly := fun g hg => by
  have fM := b.fM
  have lM := b.lM
  have fd := b.fd fM lM
  have rVp := b.rVp b.fL le_rfl
  obtain ⟨rR, BR, hBR⟩ := aR
  obtain ⟨rV, BV, hBV⟩ := aV
  have cR : ContinuousOn (fun g : G => (gen R g).val) (Gal ((Lp ⊔ L) ⊔ cyc N) : Set G) := (rR.mono (Gal_anti le_sup_left)).2
  have cV : ContinuousOn (fun g : G => (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) g).val) (Gal ((Lp ⊔ L) ⊔ cyc N) : Set G) :=
    (rVp.mono (Gal_anti le_sup_left)).2
  refine ka.charpoly_eq_of_trace_pow_eq₂ ιp.toRingHom fun k => ?_
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb fd (f := fun g => ((gen R g).val ^ k).trace)
    (f' := fun g => ((gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) g).val ^ k).trace)
    (((continuous_pow k).matrix_trace).comp_continuousOn cR) (((continuous_pow k).matrix_trace).comp_continuousOn cV)
    ⟨B ∪ BR ∪ BV, fun P hP o φ hφ => ?_⟩ hg
  have oB : Off B P := fun q hq => o q (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
  have oR : Off BR P := fun q hq => o q (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
  have oV : Off BV P := fun q hq => o q (Finset.mem_union_right _ hq)
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · simp
  have e1 := trace_pow_frobenius_inv_compatible hP (le_sup_left : (Lp ⊔ L) ≤ (Lp ⊔ L) ⊔ cyc N) rR rV (hBR P hP oR).2 (hBV P hP oV).2 hφ k
  have e2 := b.tr_M hP oB hφ k0
  have mφ : φ⁻¹ ∈ Gal (Lp ⊔ L) := Gal_anti le_sup_left (inv_mem hφ.1)
  have p1 : (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) φ⁻¹).val ^ k =
      (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (φ⁻¹ ^ k)).val := by
    rw [rV.1.gen.pow mφ, Units.val_pow_eq_pow_val]
  have p2 : (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) φ⁻¹).val ^ k =
      (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) (φ⁻¹ ^ k)).val := by
    rw [rVp.1.gen.pow mφ, Units.val_pow_eq_pow_val]
  apply ιp.injective
  show ιp _ = ιp _
  rw [e1, p1, p2, e2]

end B1
end DeRhamReciprocity.MonodromyResidualImage.FibreAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FibreAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {ρ : Rep n (kl p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb}

theorem b1_ex (S : PrimeSwitchData N n u p l jp jl ιp ιl Fl C L c ψp ψl D₀ e)
    (Rs : ResOut N L ∅ p l c Fp.R Fl.R ρ Lp τ η η')
    (Bo : Big (Lp ⊔ L) (red (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹))) (m0 : 0 < m) (ml : ¬ l ∣ m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) :
    ∃ B, B1 ιp ιl Fp Fl C L c ρ ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B := by
  have mne : (m : Qb) ≠ 0 := by exact_mod_cast m0.ne'
  have N0 : N ≠ 0 := by have := S.par.three; omega
  have hc' : algebraMap Zb Qb c₁ = c * (m : Qb) ^ N := hc
  have hτ' : algebraMap Zb Qb τ₁ = τ * m := hτ
  have z1 : c₁ ≠ 0 := fun e => by
    rw [e, map_zero] at hc'
    exact mul_ne_zero S.c0 (pow_ne_zero _ mne) hc'.symm
  have τne : τ ^ N ≠ c := by
    obtain ⟨P, hP, hl⟩ := ex_over (Fact.out : l.Prime)
    exact sub_ne_zero.1 (Rs.good P hP hl).2.1
  have z2 : τ₁ ^ N - c₁ ≠ 0 := fun e => by
    have h := congrArg (algebraMap Zb Qb) e
    rw [map_sub, map_pow, hτ', hc', map_zero, mul_pow, ← sub_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact τne (sub_eq_zero.1 h)
    · exact pow_ne_zero _ mne h
  obtain ⟨B₁, h₁⟩ := good_off N z1 z2
  obtain ⟨B₂, h₂⟩ := S.ψcmp
  obtain ⟨M, fM, hM⟩ := (CharacterTwistImage.cd_teichmullerUnitLift Rs.cdL).sm
  obtain ⟨B₃, h₃⟩ := CharacterTwistImage.ram_B fM
  refine ⟨B₁ ∪ B₂ ∪ B₃ ∪ {l, p} ∪ N.primeFactors, S, Rs, Bo, m0, ml, hc, hτ, by simp, by simp,
    fun q hq d => Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, d, N0⟩), fun P hP o => ?_⟩
  have o1 : Off B₁ P := fun q hq => o q (by simp [hq])
  have o2 : Off B₂ P := fun q hq => o q (by simp [hq])
  have o3 : Off B₃ P := fun q hq => o q (by simp [hq])
  have pP : (p : Zb) ∉ P := o p (by simp) Fact.out
  have lP : (l : Zb) ∉ P := o l (by simp) Fact.out
  obtain ⟨a1, a2⟩ := h₁ P hP o1
  obtain ⟨a3, a4, a5⟩ := h₂ P hP o2 pP lP
  exact ⟨a1, a2, a3, a4, a5, fun g hg => hM g hg.2 (h₃ P hP o3 hg.1)⟩

end DeRhamReciprocity.MonodromyResidualImage.FibreAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FibreAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation DworkFamily.FontaineMazurAllRanks DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false

theorem eta_range (p n : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) :
    PolarisedDeformation.eta p n j = (Multiset.range n).map fun k : ℕ => (k : ℤ) := by
  unfold PolarisedDeformation.eta
  rw [show (fun i : Fin n => ((i.val : ℕ) : ℤ)) = (fun k : ℕ => (k : ℤ)) ∘ Fin.val from rfl, ← Multiset.map_map]
  congr 1
  rw [Fin.univ_val_map]
  simp [List.ofFn_eq_map, Multiset.range]

theorem reg_eta (p n : ℕ) [Fact p.Prime] : DworkFamily.IsRegularHodgeTate n (PolarisedDeformation.eta p n) := fun j => by
  rw [eta_range]
  exact ⟨(Multiset.nodup_range n).map fun a b h => by exact_mod_cast h, by simp⟩

theorem inf_eta {p n : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) {π : Cusp K (Fin n)}
    (n0 : 0 < n) (h : π.Wt 0) (j : Qb →+* Ql p) :
    π.inf (rsC K (ι.toRingHom.comp j)) = (PolarisedDeformation.eta p n j).map fun a : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (a : ℂ) := by
  rw [DworkFamily.WeakInductionSupercuspidal.inf_w0 ι h j, eta_range]
  congr 1
  funext a
  simp [AutomorphyLifting.E.hf, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 n0.ne')]

theorem fibreAutomorphic_of (clif : DworkFamily.ResidualMatchingAllRanks.CliffordCentralExtension) (liftB : AutomorphyLifting.E.LiftB) (gal0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (seed : SeedX) (fw : DworkFamily.T.CrystallineLiftWeightsConstant)
    (hAt : AutomorphyLifting.E.At) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : FibreAutomorphic := by
  intro n N hn3
  obtain ⟨C₂, h₂⟩ := liftB n
  obtain ⟨C₁, h₁⟩ := fw n (N - 2)
  refine ⟨C₂ + C₁, ?_⟩
  intro u p l _ _ jp jl ιp ιl Jp Jl Fp Fl L _ c ρ ψp ψl Lp τ η η' D₀ e sw Rs bw irM
  have lp : l.Prime := Fact.out
  have lC := sw.lC
  have par := sw.par
  have hN := one_lt par
  obtain ⟨m, c₁, τ₁, m0, ml, hc, hτ⟩ := scale_ex lp N (by omega) (c := c) (τ := τ)
    (fun P hP hl => (sw.cl P hP hl).2.1) (fun P hP hl => (Rs.good P hP hl).1)
  obtain ⟨B, b⟩ := b1_ex (Fp := Fp) sw Rs bw m0 ml hc hτ
  have fL := b.fL
  have nf : NumberField (Lp ⊔ L : Fld) := hu.nf fL
  refine ⟨nf, ?_⟩
  have one := par.np.one_lt
  have n0 := par.np.pos
  obtain ⟨π₀, w₀, a₀, s₀⟩ := b.seed seed hLw hSim
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      TameTaylorWilesSystems.Box n (n - 1) (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) :=
    fun P hP hl => b.box_twist_fibre hLw hP hl hSim fun R R' μ => h₁ l (Lp ⊔ L) P R R' μ (by omega)
  have lf : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) :=
    ⟨b.rVl fL le_rfl, b.polarised_twist_at_l fL le_rfl, b.red_twist_fibre_iso, ⟨B, fun P hP o => b.uVl hP o⟩, b.big_red_twist_fibre⟩
  obtain ⟨π₁, w₁, a₁⟩ := h₂ l (Lp ⊔ L) ιl π₀ _ _ one fL ⟨by omega, fun P hP hl => b.decl hP hl⟩ w₀ s₀ a₀ lf box
  have ra : π₁.IsRegularAlgebraic := ⟨0, w₁.2⟩
  obtain ⟨⟨R, aR, sR⟩, cmpR⟩ := gal0 p n (Lp ⊔ L) ιp π₁ n0 fL w₁.1 ra
  have cmp := cmpR R aR sR
  have cpM := b.charpoly_eq_on_cyclotomic aR a₁
  have gal : GalOver (kp (Lp ⊔ L)) ((Lp ⊔ L) ⊔ cyc N) := ⟨inf_le_left.trans le_sup_left, fun g hg h hh =>
    mem_Gal_sup.2 ⟨mh1.conj_mem_gal_of_cm_kp fL.1 hg (Gal_sup_le_left hh), conj_mem_gal_cyclotomic g h (Gal_sup_le_right hh)⟩⟩
  have cm : ∀ s ∈ Gal (kp (Lp ⊔ L)), ∀ g ∈ Gal (Lp ⊔ L), s * g * s⁻¹ * g⁻¹ ∈ Gal ((Lp ⊔ L) ⊔ cyc N) :=
    fun s hs g hg => mem_Gal_sup.2 ⟨(Gal (Lp ⊔ L)).mul_mem (mh1.conj_mem_gal_of_cm_kp fL.1 hs hg) ((Gal (Lp ⊔ L)).inv_mem hg),
      comm_cyc' hN⟩
  have rVp := b.rVp fL le_rfl
  obtain ⟨π₃, c₃, ra₃, i₃, aV⟩ := twistM_of clif hAt hCh hL hT p n (Lp ⊔ L) ((Lp ⊔ L) ⊔ cyc N) ιp π₁ R _ n0 fL gal
    le_sup_left b.fM.1.fd cm w₁.1 ra aR sR cmp.1 rVp ⟨B, fun P hP o => b.uVp hP o⟩ irM (b.polarised_twist_at_p fL le_rfl) cpM
  refine ⟨π₃, fL, b.τne, ⟨c₃, aV, reg_eta p n, fun j => ?_⟩⟩
  rw [i₃]
  exact inf_eta ιp n0 w₁.2 j

end DeRhamReciprocity.MonodromyResidualImage.FibreAutomorphy
end
end
section

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage

theorem fibreAutomorphic_holds : FibreAutomorphic :=
  have X : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of LocalLanglandsCorrespondence.Top.coh
  FibreAutomorphy.fibreAutomorphic_of DworkFamily.ResidualMatchingAllRanks.cliffordCentralExtension_holds (AutomorphyLifting.E.automorphy_lifting_split (AutomorphyLifting.E.inp AutomorphyLifting.spec)) AutomorphyLifting.E.gal0Main
    (DworkFamily.AutomorphicInductionAllRanks.seedX_of X.S.sp X.S.desc AutomorphyLifting.E.at' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)) (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr)
    AutomorphyLifting.E.at' PolarisedDeformation.K.ch PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)

end DeRhamReciprocity.MonodromyResidualImage

end
end
