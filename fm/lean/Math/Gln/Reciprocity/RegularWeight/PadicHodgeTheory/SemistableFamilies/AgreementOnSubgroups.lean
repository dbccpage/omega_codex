import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open scoped Matrix
open PadicHodge

namespace SemistableCompatibility
noncomputable section
namespace SubgroupAgreementSmallness
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def Agree (U : Subgroup (Γ p)) (ρ ρ' : LRep p n) : Prop := ∀ g ∈ U, ρ' g = ρ g

def Small (c : ℕ) (U : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∀ g ∈ U, ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ ‖(p : Qp p)‖ ^ (c + 1)

theorem Agree.symm {U : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : Agree U ρ ρ') : Agree U ρ' ρ :=
  fun g hg => (h g hg).symm
theorem Agree.trans {U : Subgroup (Γ p)} {a b c : LRep p n} (h : Agree U a b) (h' : Agree U b c) :
    Agree U a c := fun g hg => (h' g hg).trans (h g hg)
theorem Agree.mono {U V : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : Agree U ρ ρ') (le : V ≤ U) :
    Agree V ρ ρ' := fun g hg => h g (le hg)
theorem Small.mono {c : ℕ} {U V : Subgroup (Γ p)} {ρ : LRep p n} (h : Small c U ρ) (le : V ≤ U) :
    Small c V ρ := fun g hg => h g (le hg)
theorem Small.congr {c : ℕ} {U : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : Small c U ρ)
    (e : Agree U ρ ρ') : Small c U ρ' := fun g hg i j => by rw [e g hg]; exact h g hg i j

theorem open_top : IsOpen ((⊤ : Subgroup (Γ p)) : Set (Γ p)) := by simp
theorem open_inf {U V : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (hV : IsOpen (V : Set (Γ p))) :
    IsOpen ((U ⊓ V : Subgroup (Γ p)) : Set (Γ p)) := by
  rw [Subgroup.coe_inf]; exact hU.inter hV

theorem norm_p_lt : ‖(p : Qp p)‖ < 1 := by
  have e : (p : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) := by simp
  rw [e, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
theorem norm_p_le : ‖(p : Qp p)‖ ≤ 1 := norm_p_lt.le
theorem norm_p_pow_le (c : ℕ) : ‖(p : Qp p)‖ ^ (c + 1) ≤ ‖(p : Qp p)‖ := by
  simpa using pow_le_pow_of_le_one (norm_nonneg _) norm_p_le (Nat.succ_le_succ (Nat.zero_le c))

theorem near_sub {a b : Matrix (Fin n) (Fin n) (Qp p)} {t : ℝ} {i j : Fin n} (ha : ‖(a - 1) i j‖ ≤ t)
    (hb : ‖(b - 1) i j‖ ≤ t) : ‖(a - b) i j‖ ≤ t := by
  have : (a - b) i j = (a - 1) i j + -(b - 1) i j := by simp [Matrix.sub_apply]
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

theorem int_of_near {a : Matrix (Fin n) (Fin n) (Qp p)} {i j : Fin n} (h : ‖(a - 1) i j‖ ≤ 1) :
    ‖a i j‖ ≤ 1 := by
  have : a i j = (a - 1) i j + (1 : Matrix (Fin n) (Fin n) (Qp p)) i j := by simp [Matrix.sub_apply]
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem isRepL_res {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : IsRepL H ρ) (le : H' ≤ H)
    (op : IsOpen (H' : Set (Γ p))) (e : Agree H' ρ ρ') : IsRepL H' ρ' := by
  refine ⟨op, fun a ha b hb => ?_, ?_⟩
  · rw [e a ha, e b hb, e _ (H'.mul_mem ha hb)]; exact h.2.1 a (le ha) b (le hb)
  · exact (h.2.2.mono le).congr fun g hg => congrArg Units.val (e g hg)

theorem integral_restrict_of_agree {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : IsIntegralRepOn H ρ) (le : H' ≤ H)
    (e : Agree H' ρ ρ') : IsIntegralRepOn H' ρ' := fun g hg i j => by rw [e g hg]; exact h g (le hg) i j

theorem law_res (L : T.HodgeTateDeRhamProperties p) {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (le : H' ≤ H)
    (op : IsOpen (H' : Set (Γ p))) (e : Agree H' ρ ρ') :
    (SSt H ρ → SSt H' ρ') ∧ (DeR H ρ → DeR H' ρ') ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H' ρ' ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT H' ρ' γ M) ∧
    ∀ r N, IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H' ρ' r N := by
  obtain ⟨-, h1, h2, h3, h4⟩ := L.res n H H' ρ ρ' 1 1 op (fun g hg => by simpa using le hg)
    (fun g hg => by simpa using e g hg)
  refine ⟨h1, h2, fun h => ?_, fun r N h => by simpa using h4 r N h⟩
  obtain ⟨a, b⟩ := h3 h
  exact ⟨a, fun γ M => by simpa using b γ M⟩

theorem nilpotentType_restrict_of_agree (L : T.HodgeTateDeRhamProperties p) {J : Matrix (Fin n) (Fin n) ℤ} {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n}
    (le : H' ≤ H) (op : IsOpen (H' : Set (Γ p))) (e : Agree H' ρ ρ') (h : TyL J H ρ) : TyL J H' ρ' :=
  let ⟨r, hr⟩ := h
  ⟨r, (law_res L le op e).2.2.2 r _ hr⟩

theorem typeLe_of_nilpotentType (W : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {H : Subgroup (Γ p)} {ρ : LRep p n}
    (h : TyL J H ρ) : LeL J H ρ := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, _, hr, ?_⟩
  have j := W.jordanForm (Qp p) n (J.map (Int.castRingHom _)) (J.map (Int.castRingHom _)) (W.str n H ρ r _ hr).1
  exact (j.2.2 J).1.2 fun i => ((j.2.2 J).2 i).le

theorem wt_of_ht {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (M : Γ p → Multiset ℤ)
    (h : ∀ γ, HasHT H ρ γ (M γ)) (h' : ∀ γ, HasHT H ρ' γ (M γ)) {S : Set ℤ} (w : PerfectRingCohomology.Wt H ρ S) :
    PerfectRingCohomology.Wt H ρ' S := fun γ i hi => w γ i (by rw [← h γ i, h' γ i]; exact hi)

theorem wt_res (L : T.HodgeTateDeRhamProperties p) {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (le : H' ≤ H)
    (op : IsOpen (H' : Set (Γ p))) (e : Agree H' ρ ρ') (ht : IsHodgeTateLocal H ρ) {S : Set ℤ} (w : PerfectRingCohomology.Wt H ρ S) :
    PerfectRingCohomology.Wt H' ρ' S := fun γ i hi => by
  obtain ⟨M, -, hM⟩ := ht.2 γ
  have hM' := (((law_res L le op e).2.2.1 ht).2 γ M).1 hM
  exact w γ i (by rw [← hM i, hM' i]; exact hi)

theorem one_of_hom {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) : ρ 1 = 1 := by
  have := h.2.1 1 H.one_mem 1 H.one_mem
  simpa using this

theorem near_one {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ ε := by
  have h1 := one_of_hom h
  have hc : ContinuousAt (fun g => (ρ g).val) 1 := h.2.2.continuousAt (h.1.mem_nhds H.one_mem)
  have hv : ∀ᶠ g in nhds (1 : Γ p), ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ ε := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hij : ContinuousAt (fun g => (ρ g).val i j) 1 :=
      ContinuousAt.comp (f := fun g => (ρ g).val) (g := fun M : Matrix (Fin n) (Fin n) (Qp p) => M i j)
        ((continuous_apply j).comp (continuous_apply i)).continuousAt hc
    have := hij (Metric.closedBall_mem_nhds ((ρ 1).val i j) hε)
    filter_upwards [this] with g hg
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, h1] at hg
    simpa [Matrix.sub_apply] using hg
  obtain ⟨K, hK, h3⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hv
  refine ⟨K.fixingSubgroup ⊓ H, open_inf K.fixingSubgroup_isOpen h.1, inf_le_right,
    fun g hg => h3 hg.1⟩

end SubgroupAgreementSmallness
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge

namespace SemistableCompatibility
noncomputable section
namespace MonodromyRelationChain
open SubgroupAgreementSmallness
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def Step (J : Matrix (Fin n) (Fin n) ℤ) (c : ℕ) (U : Subgroup (Γ p)) (a b : LRep p n) : Prop :=
  ∃ (H : Subgroup (Γ p)) (Y : Type) (𝒜 : Subalgebra (Qp p) (Y → ℂ_[p])) (r : Y → LRep p n)
    (M : Γ p → Multiset ℤ) (x y : Y), U ≤ H ∧ IsDomain 𝒜 ∧ LocalLiftingRing.Closed 𝒜 ∧
    (∀ g ∈ H, ∀ i j, (fun x => (((r x g).val i j : Qp p) : ℂ_[p])) ∈ 𝒜) ∧
    (∀ x, ∀ g ∈ H, ∀ i j, ‖((r x g).val - 1) i j‖ ≤ ‖(p : Qp p)‖) ∧
    (∀ x, SSt H (r x) ∧ TyL J H (r x) ∧ DeR H (r x) ∧ ∀ γ, HasHT H (r x) γ (M γ)) ∧
    (∀ x, Small c U (r x)) ∧ Agree U a (r x) ∧ Agree U b (r y)

structure Good (J : Matrix (Fin n) (Fin n) ℤ) (c : ℕ) (lo hi : ℤ) (U : Subgroup (Γ p)) (E : LocalLiftingRing.Cf p)
    (b : LRep p n) : Prop where
  rep : IsRepL U b
  int : IsIntegralRepOn U b
  sst : SSt U b
  deRham₂ : DeR U b
  ty : TyL J U b
  wt : PerfectRingCohomology.Wt U b (Set.Icc lo hi)
  sm : Small c U b
  fld : ∀ g ∈ U, ∀ i j, (b g).val i j ∈ E

def GoodJunctionStep (J : Matrix (Fin n) (Fin n) ℤ) (c : ℕ) (lo hi : ℤ) (U : Subgroup (Γ p)) (E : LocalLiftingRing.Cf p)
    (a b : LRep p n) : Prop :=
  Good J c lo hi U E a ∧ Good J c lo hi U E b ∧ Step J c U a b

theorem Step.mono {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {U V : Subgroup (Γ p)} {a b : LRep p n}
    (h : Step J c U a b) (le : V ≤ U) : Step J c V a b := by
  obtain ⟨H, Y, 𝒜, r, M, x, y, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨H, Y, 𝒜, r, M, x, y, le.trans h0, h1, h2, h3, h4, h5, fun x => (h6 x).mono le, h7.mono le,
    h8.mono le⟩

theorem Step.congr {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {U : Subgroup (Γ p)} {a b a' b' : LRep p n}
    (h : Step J c U a b) (ea : Agree U a a') (eb : Agree U b b') : Step J c U a' b' := by
  obtain ⟨H, Y, 𝒜, r, M, x, y, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨H, Y, 𝒜, r, M, x, y, h0, h1, h2, h3, h4, h5, h6, ea.symm.trans h7, eb.symm.trans h8⟩

theorem Good.mono_fld {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {lo hi : ℤ} {U : Subgroup (Γ p)}
    {E E' : LocalLiftingRing.Cf p} {b : LRep p n} (h : Good J c lo hi U E b) (le : E ≤ E') : Good J c lo hi U E' b :=
  ⟨h.rep, h.int, h.sst, h.deRham₂, h.ty, h.wt, h.sm, fun g hg i j => le (h.fld g hg i j)⟩

theorem GoodJunctionStep.mono_fld {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {lo hi : ℤ} {U : Subgroup (Γ p)}
    {E E' : LocalLiftingRing.Cf p} {a b : LRep p n} (h : GoodJunctionStep J c lo hi U E a b) (le : E ≤ E') :
    GoodJunctionStep J c lo hi U E' a b := ⟨h.1.mono_fld le, h.2.1.mono_fld le, h.2.2⟩

theorem norm_pow_pos (c : ℕ) : 0 < ‖(p : Qp p)‖ ^ (c + 1) := by
  have : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  positivity

theorem exists_open_step_of_family {J : Matrix (Fin n) (Fin n) ℤ} (c : ℕ) {a b : LRep p n} (h : AreInIrreducibleFamilyOfType J a b) :
    ∃ U₀ : Subgroup (Γ p), IsOpen (U₀ : Set (Γ p)) ∧ ∀ U ≤ U₀, Step J c U a b := by
  obtain ⟨H, Y, 𝒜, r, M, x, y, dom, cl, mem, bd, eq, pr, rfl, rfl⟩ := h
  obtain ⟨U₁, o₁, s₁⟩ := eq _ (norm_pow_pos (p := p) c)
  have oH : IsOpen (H : Set (Γ p)) := (pr x).1.1.1
  refine ⟨U₁ ⊓ H, open_inf o₁ oH, fun U hU => ⟨H, Y, 𝒜, r, M, x, y, hU.trans inf_le_right, dom, cl,
    mem, bd, pr, fun z g hg i j => s₁ g (hU hg).1 (hU hg).2 z i j, fun _ _ => rfl, fun _ _ => rfl⟩⟩

theorem exists_open_step_of_lattice_change (hC : T.LatticeChangeSwissCheeseFamily (p := p)) {J : Matrix (Fin n) (Fin n) ℤ} (c : ℕ) {a b : LRep p n}
    (h : AreLatticesInSemistableOfType J a b) :
    ∃ U₀ : Subgroup (Γ p), IsOpen (U₀ : Set (Γ p)) ∧ ∀ U ≤ U₀, Step J c U a b := by
  obtain ⟨H₀, o₀, h₀⟩ := hC n J a b h
  obtain ⟨σ, σ', e, f⟩ := h₀ H₀ o₀ le_rfl
  obtain ⟨U₁, o₁, s₁⟩ := exists_open_step_of_family c f
  refine ⟨U₁ ⊓ H₀, open_inf o₁ o₀, fun U hU => (s₁ U (hU.trans inf_le_left)).congr
    (fun g hg => (e g ((hU.trans inf_le_right) hg)).1.symm)
    (fun g hg => (e g ((hU.trans inf_le_right) hg)).2.symm)⟩

theorem exists_open_chain_of_relation (hC : T.LatticeChangeSwissCheeseFamily (p := p)) {J : Matrix (Fin n) (Fin n) ℤ} (c : ℕ) {a b : LRep p n}
    (h : OrbitConnected J a b) : ∃ U₀ : Subgroup (Γ p), IsOpen (U₀ : Set (Γ p)) ∧
      ∀ U ≤ U₀, Relation.ReflTransGen (Step J c U) a b := by
  induction h with
  | refl => exact ⟨⊤, open_top, fun _ _ => Relation.ReflTransGen.refl⟩
  | tail _ hst ih =>
    obtain ⟨U₁, o₁, h₁⟩ := ih
    obtain ⟨U₂, o₂, h₂⟩ : ∃ U₀ : Subgroup (Γ p), IsOpen (U₀ : Set (Γ p)) ∧ ∀ U ≤ U₀, Step J c U _ _ :=
      hst.elim (exists_open_step_of_lattice_change hC c) (exists_open_step_of_family c)
    exact ⟨U₁ ⊓ U₂, open_inf o₁ o₂, fun U hU =>
      (h₁ U (hU.trans inf_le_left)).tail (h₂ U (hU.trans inf_le_right))⟩

end MonodromyRelationChain
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility
noncomputable section
namespace GoodStepChainRepresentative
open SubgroupAgreementSmallness MonodromyRelationChain
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem step_rep {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {U : Subgroup (Γ p)} {a b : LRep p n}
    (h : Step J c U a b) (oU : IsOpen (U : Set (Γ p))) : IsRepL U b ∧ IsIntegralRepOn U b := by
  obtain ⟨H, Y, 𝒜, r, M, x, y, hUH, -, -, -, bd, pr, -, -, eb⟩ := h
  exact ⟨isRepL_res (pr y).1.1 hUH oU eb.symm,
    integral_restrict_of_agree (fun g hg i j => int_of_near ((bd y g hg i j).trans norm_p_le)) hUH eb.symm⟩

theorem good_step (L : T.HodgeTateDeRhamProperties p) {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {lo hi : ℤ}
    {U : Subgroup (Γ p)} {E : LocalLiftingRing.Cf p} {a b : LRep p n} (oU : IsOpen (U : Set (Γ p)))
    (ga : Good J c lo hi U E a) (h : Step J c U a b) (hE : ∀ g ∈ U, ∀ i j, (b g).val i j ∈ E) :
    Good J c lo hi U E b := by
  have rb := step_rep h oU
  obtain ⟨H, Y, 𝒜, r, M, x, y, hUH, -, -, -, bd, pr, sm, ea, eb⟩ := h
  have rf : ∀ z, Agree U (r z) (r z) := fun _ _ _ => rfl
  have ht : ∀ z γ, HasHT U (r z) γ (M γ) := fun z γ =>
    (((law_res L hUH oU (rf z)).2.2.1 (L.hodgeTateOfDeRham n H (r z) (pr z).2.2.1)).2 γ (M γ)).1 ((pr z).2.2.2 γ)
  have dU : ∀ z, DeR U (r z) := fun z => (law_res L hUH oU (rf z)).2.1 (pr z).2.2.1
  have wx : PerfectRingCohomology.Wt U (r x) (Set.Icc lo hi) := wt_res L le_rfl oU ea (L.hodgeTateOfDeRham n U a ga.deRham₂) ga.wt
  have wy : PerfectRingCohomology.Wt U (r y) (Set.Icc lo hi) := wt_of_ht M (ht x) (ht y) wx
  exact ⟨rb.1, rb.2, (law_res L hUH oU eb.symm).1 (pr y).1, (law_res L hUH oU eb.symm).2.1 (pr y).2.2.1,
    nilpotentType_restrict_of_agree L hUH oU eb.symm (pr y).2.1, wt_res L le_rfl oU eb.symm (L.hodgeTateOfDeRham n U (r y) (dU y)) wy,
    (sm y).congr eb.symm, hE⟩

theorem exists_finite_field_good_chain (L : T.HodgeTateDeRhamProperties p) (Tr : T.Trans p) {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {lo hi : ℤ}
    {U : Subgroup (Γ p)} {E₀ : LocalLiftingRing.Cf p} {a b : LRep p n} (oU : IsOpen (U : Set (Γ p)))
    (fd₀ : FiniteDimensional ℚ_[p] E₀) (ga : Good J c lo hi U E₀ a)
    (h : Relation.ReflTransGen (Step J c U) a b) :
    ∃ E : LocalLiftingRing.Cf p, E₀ ≤ E ∧ FiniteDimensional ℚ_[p] E ∧
      Relation.ReflTransGen (GoodJunctionStep J c lo hi U E) a b ∧ Good J c lo hi U E b := by
  induction h with
  | refl => exact ⟨E₀, le_rfl, fd₀, Relation.ReflTransGen.refl, ga⟩
  | @tail b' d _ hst ih =>
    obtain ⟨E, le, fd, ch, gb⟩ := ih
    have rd := step_rep hst oU
    obtain ⟨E', ρ', le', fd', e'⟩ := Tr.fld n U d rd.1 rd.2 E fd
    have gb' := gb.mono_fld le'
    have gd : Good J c lo hi U E' d := good_step L oU gb' hst fun g hg i j => by
      rw [← e' g hg]; exact ((ρ' g).val i j).2.1
    exact ⟨E', le.trans le', fd', (Relation.ReflTransGen.mono (fun _ _ s => GoodJunctionStep.mono_fld s le') _ _ ch).tail ⟨gb', gd, hst⟩, gd⟩

theorem integral_pullback₂ (j : Qb →+* Ql p) (σ : Rep n (Ol p)) (H : Subgroup (Γ p)) : IsIntegralRepOn H (localPullbackRep j σ) :=
  fun _ _ _ _ => mem_padicClosureIntegers_iff_norm_le_one₂.1 ((σ _).val _ _).2

theorem exists_nilpotentType_of_chain_start (W : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {H₀ : Subgroup (Γ p)} {a b : LRep p n}
    (h : OrbitConnected J a b) (rep : IsRepL H₀ a) (sst : SSt H₀ a) :
    ∃ (J' : Matrix (Fin n) (Fin n) ℤ) (H : Subgroup (Γ p)), IsOpen (H : Set (Γ p)) ∧ TyL J' H a ∧
      OrbitConnected J' a b := by
  rcases h.cases_head with e | ⟨d, hst, -⟩
  · subst e
    obtain ⟨rr, J', hw⟩ := W.ex n H₀ H₀ a rep le_rfl sst
    exact ⟨J', H₀, rep.1, ⟨rr, hw⟩, Relation.ReflTransGen.refl⟩
  · rcases hst with ⟨H, Y, s, t, -⟩ | ⟨H, Y, 𝒜, rr, M, x, y, -, -, -, -, -, pr, ex, -⟩
    · exact ⟨J, H, s.1.1, t, h⟩
    · subst ex; exact ⟨J, H, (pr x).1.1.1, (pr x).2.1, h⟩

theorem chain_at (L : T.HodgeTateDeRhamProperties p) (Tr : T.Trans p) (W : T.WeilDeligneLaws p) (hN : T.SemistableRepLaws p) (hC : T.LatticeChangeSwissCheeseFamily (p := p))
    (hB : T.SemistableBoxAtEmbedding) (c : ℕ) {lo hi : ℤ} {k₀ : Fld} {P : Ideal Zb} {r' r : Rep n (Ol p)}
    (hb : IsSemistableWeightsInRange n lo hi k₀ P r') (hat : LocalLiftingRing.At p k₀ P) (hr' : IsRep (loc k₀ P) r') (hrel : RelAtN P r r') :
    ∃ (j : Qb →+* Ql p) (J : Matrix (Fin n) (Fin n) ℤ) (U : Subgroup (Γ p)) (E : LocalLiftingRing.Cf p), Ind j P ∧
      IsOpen (U : Set (Γ p)) ∧ U ≤ localGaloisComap j k₀ P ∧ FiniteDimensional ℚ_[p] E ∧
      Good J c lo hi U E (localPullbackRep j r') ∧ Good J c lo hi U E (localPullbackRep j r) ∧
      Relation.ReflTransGen (GoodJunctionStep J c lo hi U E) (localPullbackRep j r') (localPullbackRep j r) := by
  obtain ⟨j, J, hj, hrel⟩ := hrel
  have fdk := hat.1
  have rep0 : IsRepL (localGaloisComap j k₀ P) (localPullbackRep j r') := (Tr.rep n P j k₀ r' hj fdk).1 hr'
  have bx := (hB p n k₀ P j r' lo hi J hat hj hr').1.1 hb
  obtain ⟨J', H₁, o₁, ty₁, rel'⟩ := exists_nilpotentType_of_chain_start W hrel rep0 bx.1
  obtain ⟨U₁, oU₁, ch⟩ := exists_open_chain_of_relation hC c rel'
  obtain ⟨U₂, oU₂, le₂, sm₂⟩ := near_one rep0 (norm_pow_pos (p := p) c)
  have oU : IsOpen ((U₁ ⊓ U₂ ⊓ H₁ : Subgroup (Γ p)) : Set (Γ p)) := open_inf (open_inf oU₁ oU₂) o₁
  have leU₀ : U₁ ⊓ U₂ ⊓ H₁ ≤ localGaloisComap j k₀ P := inf_le_left.trans (inf_le_right.trans le₂)
  have rf : Agree (U₁ ⊓ U₂ ⊓ H₁) (localPullbackRep j r') (localPullbackRep j r') := fun _ _ => rfl
  have repU := isRepL_res rep0 leU₀ oU rf
  have intU := integral_pullback₂ j r' (U₁ ⊓ U₂ ⊓ H₁)
  obtain ⟨E₀, ρ₀, -, fd₀, e₀⟩ := Tr.fld n _ _ repU intU ⊥ inferInstance
  have sstU := (law_res L leU₀ oU rf).1 bx.1
  have g0 : Good J' c lo hi (U₁ ⊓ U₂ ⊓ H₁) E₀ (localPullbackRep j r') :=
    ⟨repU, intU, sstU, hN.dR n _ _ sstU, nilpotentType_restrict_of_agree L inf_le_right oU rf ty₁,
      wt_res L leU₀ oU rf (L.hodgeTateOfDeRham n _ _ (hN.dR n _ _ bx.1)) bx.2, fun g hg => sm₂ g hg.1.2,
      fun g hg i j => by rw [← e₀ g hg]; exact ((ρ₀ g).val i j).2.1⟩
  obtain ⟨E, le, fd, chE, gr⟩ := exists_finite_field_good_chain L Tr oU fd₀ g0 (ch _ (inf_le_left.trans inf_le_left))
  exact ⟨j, J', _, E, hj, oU, leU₀, fd, g0.mono_fld le, gr, chE⟩

end GoodStepChainRepresentative
end
end SemistableCompatibility
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace SemistableCompatibility
noncomputable section
namespace IntegralPointUpdateWalk
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

abbrev toAlgClosurePoint {A : Type} [CommRing A] [Algebra (LocalLiftingRing.OE E) A] (y : A →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) :
    A →ₐ[LocalLiftingRing.OE E] Ql p := (Algebra.ofId (LocalLiftingRing.OE E) (Ql p)).comp y

theorem toQl_apply_eq_coe {A : Type} [CommRing A] [Algebra (LocalLiftingRing.OE E) A] (y : A →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (a : A) :
    toAlgClosurePoint y a = ((y a : LocalLiftingRing.OE E) : Ql p) := rfl

theorem toAlgClosurePoint_injective {A : Type} [CommRing A] [Algebra (LocalLiftingRing.OE E) A] {y y' : A →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}
    (h : toAlgClosurePoint y = toAlgClosurePoint y') : y = y' :=
  AlgHom.ext fun a => Subtype.ext (by simpa [toQl_apply_eq_coe] using DFunLike.congr_fun h a)

theorem ker_toQl_eq_ker {A : Type} [CommRing A] [Algebra (LocalLiftingRing.OE E) A] (y : A →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) :
    RingHom.ker (toAlgClosurePoint y) = RingHom.ker y := by
  ext a; simp only [RingHom.mem_ker]
  exact ⟨fun h => Subtype.ext (by simpa [toQl_apply_eq_coe] using h), fun h => by simp [toQl_apply_eq_coe, h]⟩

variable {ι : Type} {R : ι → LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {I : ∀ i, Ideal (R i).R} {z : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}
  {c : ℕ} {D : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ψ : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] D.R}

structure DilOut (I : ∀ i, Ideal (R i).R) (z : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (c : ℕ) (D : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
    (ψ : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] D.R) : Prop where
  kill : ∀ i, ∀ r ∈ I i, ψ i r = 0
  div : ∀ i r, z i r = 0 → ψ i r ∈ Ideal.span {(p : D.R) ^ c}
  pt : ∀ y : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] Ql p, (∀ i, I i ≤ RingHom.ker (y i)) →
      (∀ i r, z i r = 0 → ‖y i r‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) →
      ∃! w : D.R →ₐ[LocalLiftingRing.OE E] Ql p, ∀ i, w.comp (ψ i) = y i
  int : ∀ (y : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (w : D.R →ₐ[LocalLiftingRing.OE E] Ql p),
      (∀ i, w.comp (ψ i) = (Algebra.ofId (LocalLiftingRing.OE E) (Ql p)).comp (y i)) →
      ∃ w' : D.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E, w = (Algebra.ofId (LocalLiftingRing.OE E) (Ql p)).comp w'
  fam : ∀ (X : Type) (𝒜 : Subalgebra (Ql p) (X → ℂ_[p])) (w : X → D.R →ₐ[LocalLiftingRing.OE E] Ql p), LocalLiftingRing.Closed 𝒜 →
      (∀ x i r, z i r = 0 → ‖w x (ψ i r)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) →
      (∀ i r, (fun x => ((w x (ψ i r) : Ql p) : ℂ_[p])) ∈ 𝒜) →
      ∀ d, (fun x => ((w x d : Ql p) : ℂ_[p])) ∈ 𝒜
  sm : ∀ w : D.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E, (∀ i, FormallySmoothAtQuotient (R i).R (I i) (w.comp (ψ i))) → FormallySmoothAtQuotient D.R ⊥ w

structure GoodPt (I : ∀ i, Ideal (R i).R) (z : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (c : ℕ) (i : ι)
    (y : (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) : Prop where
  ker : I i ≤ RingHom.ker y
  near : ∀ r, z i r = 0 → ‖((y r : LocalLiftingRing.OE E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)
  fsm : FormallySmoothAtQuotient (R i).R (I i) y

def MinUnder (ψ : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] D.R) (t : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (𝔭 : Ideal D.R) :
    Prop :=
  ∃ w : D.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E, (∀ i, w.comp (ψ i) = t i) ∧ 𝔭 ∈ (⊥ : Ideal D.R).minimalPrimes ∧
    𝔭 ≤ RingHom.ker w

theorem le_ker_of_goodPoint {i : ι} {y : (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (h : GoodPt I z c i y) :
    I i ≤ RingHom.ker (toAlgClosurePoint y) := by rw [ker_toQl_eq_ker]; exact h.ker

theorem uniq (hD : DilOut I z c D ψ) {t : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (ht : ∀ i, GoodPt I z c i (t i))
    {w w' : D.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (h : ∀ i, w.comp (ψ i) = t i) (h' : ∀ i, w'.comp (ψ i) = t i) :
    w = w' :=
  toAlgClosurePoint_injective ((hD.pt (fun i => toAlgClosurePoint (t i)) (fun i => le_ker_of_goodPoint (ht i)) fun i r hr => (ht i).near r hr).unique
    (y₁ := toAlgClosurePoint w) (y₂ := toAlgClosurePoint w') (fun i => by rw [← h i]; rfl) fun i => by rw [← h' i]; rfl)

theorem pt_of (UM : T.UniqueMinimalPrimeOfFormallySmooth) (hD : DilOut I z c D ψ) (fd : FiniteDimensional ℚ_[p] E)
    (t : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (ht : ∀ i, GoodPt I z c i (t i)) :
    ∃ w : D.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E, (∀ i, w.comp (ψ i) = t i) ∧
      ∃ 𝔭 ∈ (⊥ : Ideal D.R).minimalPrimes, 𝔭 ≤ RingHom.ker w ∧
        ∀ 𝔭' ∈ (⊥ : Ideal D.R).minimalPrimes, 𝔭' ≤ RingHom.ker w → 𝔭' = 𝔭 := by
  obtain ⟨w, hw, -⟩ := hD.pt (fun i => toAlgClosurePoint (t i)) (fun i => le_ker_of_goodPoint (ht i)) fun i r hr => (ht i).near r hr
  obtain ⟨w', rfl⟩ := hD.int t w hw
  have comp : ∀ i, w'.comp (ψ i) = t i := fun i => toAlgClosurePoint_injective (hw i)
  exact ⟨w', comp, UM p E D ⊥ w' fd bot_le (hD.sm w' fun i => comp i ▸ (ht i).fsm)⟩

theorem min_step [DecidableEq ι] (UM : T.UniqueMinimalPrimeOfFormallySmooth) (hD : DilOut I z c D ψ) (fd : FiniteDimensional ℚ_[p] E)
    {t : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (ht : ∀ i, GoodPt I z c i (t i)) {i₀ : ι}
    {yb : (R i₀).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (hb : GoodPt I z c i₀ yb) {X : Type}
    {𝒜 : Subalgebra (Ql p) (X → ℂ_[p])} (dom : IsDomain 𝒜) (cl : LocalLiftingRing.Closed 𝒜)
    (yx : X → (R i₀).R →ₐ[LocalLiftingRing.OE E] Ql p) (hk : ∀ x, I i₀ ≤ RingHom.ker (yx x))
    (hn : ∀ x r, z i₀ r = 0 → ‖yx x r‖ ≤ ‖(p : Ql p)‖ ^ (c + 1))
    (hf : ∀ r, (fun x => ((yx x r : Ql p) : ℂ_[p])) ∈ 𝒜) {x₀ x₁ : X} (e₀ : yx x₀ = toAlgClosurePoint (t i₀))
    (e₁ : yx x₁ = toAlgClosurePoint yb) {𝔭 : Ideal D.R} (h𝔭 : MinUnder ψ t 𝔭) :
    MinUnder ψ (Function.update t i₀ yb) 𝔭 := by
  let yt : X → ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] Ql p := fun x => Function.update (fun i => toAlgClosurePoint (t i)) i₀ (yx x)
  have ykt : ∀ x i, I i ≤ RingHom.ker (yt x i) := by
    intro x i
    by_cases h : i = i₀
    · subst h; simp only [yt, Function.update_self]; exact hk x
    · simp only [yt, Function.update_of_ne h]; exact le_ker_of_goodPoint (ht i)
  have ynt : ∀ x i r, z i r = 0 → ‖yt x i r‖ ≤ ‖(p : Ql p)‖ ^ (c + 1) := by
    intro x i r hr
    by_cases h : i = i₀
    · subst h; simp only [yt, Function.update_self]; exact hn x r hr
    · simp only [yt, Function.update_of_ne h]; exact (ht i).near r hr
  choose w hw using fun x => (hD.pt (yt x) (ykt x) (ynt x)).exists
  have wψ : ∀ x i r, w x (ψ i r) = yt x i r := fun x i r => by rw [← AlgHom.comp_apply, hw x i]
  have fam := hD.fam X 𝒜 w cl (fun x i r hr => by rw [wψ]; exact ynt x i r hr) fun i r => by
    simp only [wψ]
    by_cases h : i = i₀
    · subst h; simp only [yt, Function.update_self]; exact hf r
    · simp only [yt, Function.update_of_ne h]
      exact 𝒜.algebraMap_mem (toAlgClosurePoint (t i) r)
  let Φ : D.R →+* 𝒜 := RingHom.codRestrict
    (RingHom.pi fun x => (algebraMap (Ql p) ℂ_[p]).comp (w x).toRingHom) 𝒜 fam
  have := RingHom.ker_isPrime Φ
  obtain ⟨𝔮, h𝔮, h𝔮le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal D.R)) (J := RingHom.ker Φ) bot_le
  have kle : ∀ x, 𝔮 ≤ RingHom.ker (w x) := fun x d hd => by
    have h1 := congrArg (fun f : 𝒜 => (f : X → ℂ_[p]) x) (RingHom.mem_ker.1 (h𝔮le hd))
    have h2 : algebraMap (Ql p) ℂ_[p] (w x d) = 0 := h1
    exact RingHom.mem_ker.2 ((algebraMap (Ql p) ℂ_[p]).injective (by rw [map_zero]; exact h2))
  have ht' : ∀ i, GoodPt I z c i (Function.update t i₀ yb i) := fun i => by
    by_cases h : i = i₀
    · subst h; simpa using hb
    · simpa [Function.update_of_ne h] using ht i
  obtain ⟨w0, hw0, 𝔭0, h0, h0le, h0u⟩ := pt_of UM hD fd t ht
  obtain ⟨w1, hw1, -⟩ := pt_of UM hD fd _ ht'
  obtain ⟨w2, hw2, h2m, h2le⟩ := h𝔭
  have e20 := uniq hD ht hw2 hw0
  subst e20
  have ex0 : w x₀ = toAlgClosurePoint w2 := (hD.pt (yt x₀) (ykt x₀) (ynt x₀)).unique (hw x₀) fun i => by
    show toAlgClosurePoint (w2.comp (ψ i)) = _
    rw [hw2 i]; simp only [yt, e₀]
    by_cases h : i = i₀
    · subst h; simp
    · simp [Function.update_of_ne h]
  have ex1 : w x₁ = toAlgClosurePoint w1 := (hD.pt (yt x₁) (ykt x₁) (ynt x₁)).unique (hw x₁) fun i => by
    show toAlgClosurePoint (w1.comp (ψ i)) = _
    rw [hw1 i]; simp only [yt, e₁]
    by_cases h : i = i₀
    · subst h; simp
    · simp [Function.update_of_ne h]
  have q0 : 𝔮 = 𝔭0 := h0u 𝔮 h𝔮 (by rw [← ker_toQl_eq_ker, ← ex0]; exact kle x₀)
  have p0 : 𝔭 = 𝔭0 := h0u 𝔭 h2m h2le
  exact ⟨w1, hw1, p0 ▸ q0 ▸ h𝔮, p0 ▸ q0 ▸ (by rw [← ker_toQl_eq_ker, ← ex1]; exact kle x₁)⟩

def OneIndexAnalyticFamily (I : ∀ i, Ideal (R i).R) (z : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (c : ℕ) (i₀ : ι)
    (ya yb : (R i₀).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) : Prop :=
  ∃ (X : Type) (𝒜 : Subalgebra (Ql p) (X → ℂ_[p])) (yx : X → (R i₀).R →ₐ[LocalLiftingRing.OE E] Ql p) (x₀ x₁ : X),
    IsDomain 𝒜 ∧ LocalLiftingRing.Closed 𝒜 ∧ (∀ x, I i₀ ≤ RingHom.ker (yx x)) ∧
    (∀ x r, z i₀ r = 0 → ‖yx x r‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) ∧
    (∀ r, (fun x => ((yx x r : Ql p) : ℂ_[p])) ∈ 𝒜) ∧ yx x₀ = toAlgClosurePoint ya ∧ yx x₁ = toAlgClosurePoint yb

def Link (I : ∀ i, Ideal (R i).R) (z : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (c : ℕ) (i₀ : ι)
    (ya yb : (R i₀).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) : Prop :=
  GoodPt I z c i₀ ya ∧ GoodPt I z c i₀ yb ∧ OneIndexAnalyticFamily I z c i₀ ya yb

theorem goodPoint_update [DecidableEq ι] {u : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (hu : ∀ i, GoodPt I z c i (u i))
    {i₀ : ι} {a : (R i₀).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (ha : GoodPt I z c i₀ a) :
    ∀ i, GoodPt I z c i (Function.update u i₀ a i) := fun i => by
  by_cases h : i = i₀
  · subst h; simpa using ha
  · simpa [Function.update_of_ne h] using hu i

theorem minUnder_update_of_reflTransGen [DecidableEq ι] (UM : T.UniqueMinimalPrimeOfFormallySmooth) (hD : DilOut I z c D ψ) (fd : FiniteDimensional ℚ_[p] E)
    {u : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (hu : ∀ i, GoodPt I z c i (u i)) {i₀ : ι}
    {a b : (R i₀).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (ha : GoodPt I z c i₀ a)
    (h : Relation.ReflTransGen (Link I z c i₀) a b) {𝔭 : Ideal D.R}
    (hm : MinUnder ψ (Function.update u i₀ a) 𝔭) : MinUnder ψ (Function.update u i₀ b) 𝔭 := by
  induction h with
  | refl => exact hm
  | @tail b' d _ hst ih =>
    obtain ⟨hb', hd, X, 𝒜, yx, x₀, x₁, dom, cl, hk, hn, hf, e₀, e₁⟩ := hst
    have := min_step UM hD fd (goodPoint_update hu hb') hd dom cl yx hk hn hf (x₀ := x₀) (x₁ := x₁)
      (by simpa using e₀) e₁ ih
    simpa using this

theorem walk [Fintype ι] [DecidableEq ι] (UM : T.UniqueMinimalPrimeOfFormallySmooth) (hD : DilOut I z c D ψ) (fd : FiniteDimensional ℚ_[p] E)
    {t t' : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (ht : ∀ i, GoodPt I z c i (t i))
    (ht' : ∀ i, GoodPt I z c i (t' i)) (h : ∀ i, Relation.ReflTransGen (Link I z c i) (t i) (t' i))
    {𝔭 : Ideal D.R} (hm : MinUnder ψ t 𝔭) : MinUnder ψ t' 𝔭 := by
  have key : ∀ S : Finset ι, MinUnder ψ (fun i => if i ∈ S then t' i else t i) 𝔭 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hm
    | @insert i S hiS ih =>
      have hg : ∀ j, GoodPt I z c j (if j ∈ S then t' j else t j) := fun j => by
        by_cases hj : j ∈ S <;> simp [hj, ht j, ht' j]
      have e1 : Function.update (fun j => if j ∈ S then t' j else t j) i (t i) =
          fun j => if j ∈ S then t' j else t j := by
        funext j; by_cases hj : j = i
        · subst hj; simp [hiS]
        · simp [Function.update_of_ne hj]
      have e2 : Function.update (fun j => if j ∈ S then t' j else t j) i (t' i) =
          fun j => if j ∈ insert i S then t' j else t j := by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, hj]
      have := minUnder_update_of_reflTransGen UM hD fd hg (ht i) (h i) (e1.symm ▸ ih)
      rwa [e2] at this
  simpa using key Finset.univ

end IntegralPointUpdateWalk
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace SemistableCompatibility
noncomputable section
namespace FormalSmoothnessOfBox
open SubgroupAgreementSmallness MonodromyRelationChain GoodStepChainRepresentative IntegralPointUpdateWalk
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem loc_surj (Tr : T.Trans p) {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) (k : Fld) :
    ∀ g ∈ loc k P, ∃ γ ∈ localGaloisComap j k P, res j γ = g := fun g hg => by
  have : g ∈ (res j).range := by rw [Tr.range P j hj]; exact hg.1
  obtain ⟨γ, rfl⟩ := this
  exact ⟨γ, hg, rfl⟩

theorem gen_agree (Tr : T.Trans p) {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) {k : Fld}
    {σ σ' : Rep n (Ol p)} (h : ∀ γ ∈ localGaloisComap j k P, localPullbackRep j σ γ = localPullbackRep j σ' γ) :
    ∀ g ∈ loc k P, gen σ g = gen σ' g := fun g hg => by
  obtain ⟨γ, hγ, rfl⟩ := loc_surj Tr hj k g hg
  exact h γ hγ

theorem isPt_congr {H : Subgroup G} {A : Type} [CommRing A] {ρ : Rep n A} {x : A →+* Ql p}
    {σ σ' : Rep n (Ol p)} (h : LocalLiftingRing.IsPt H ρ x σ) (e : ∀ g ∈ H, gen σ g = gen σ' g) : LocalLiftingRing.IsPt H ρ x σ' :=
  fun g hg => (h g hg).trans (e g hg)

theorem red_one {σ : Rep n (Ol p)} {g : G} (h : ∀ a a', ‖((gen σ g).val - 1) a a'‖ < 1) :
    red σ g = 1 := by
  ext a a'
  have e1 : ((gen σ g).val - 1) a a' =
      (((σ g).val a a' - (1 : Matrix (Fin n) (Fin n) (Ol p)) a a' : Ol p) : Ql p) := by
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [gen]
  have h2 := res_zero (by rw [← e1]; exact h a a')
  rw [map_sub, sub_eq_zero] at h2
  change residue (Ol p) ((σ g).val a a') = (1 : Matrix (Fin n) (Fin n) (kl p)) a a'
  rw [h2, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem glob (L : T.HodgeTateDeRhamProperties p) (W : T.WeilDeligneLaws p) (Tr : T.Trans p) (hB : T.SemistableBoxAtEmbedding)
    {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {lo hi : ℤ} {U : Subgroup (Γ p)} {E₀ : LocalLiftingRing.Cf p}
    {b : LRep p n} (gb : Good J c lo hi U E₀ b) {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb}
    (hj : Ind j P) (hat : LocalLiftingRing.At p k P) (hle : localGaloisComap j k P ≤ U) (σ : Rep n (Ol p))
    (hσ : ∀ γ ∈ localGaloisComap j k P, localPullbackRep j σ γ = b γ) : IsRep (loc k P) σ ∧
      IsSemistableInRangeMonodromyLe J lo hi k P σ ∧ HasMonodromyTypeAt J k P σ ∧ (∀ g ∈ loc k P, ∀ a a', (gen σ g).val a a' ∈ E₀) ∧
      (∀ g ∈ loc k P, ∀ a a', ‖((gen σ g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) ∧
      σ ∈ LocalLiftingRing.Lifts (loc k P) (fun _ => 1) := by
  have oK := (Tr.op P j k hj hat.1).1
  have ag : Agree (localGaloisComap j k P) b (localPullbackRep j σ) := hσ
  have repK : IsRepL (localGaloisComap j k P) (localPullbackRep j σ) := isRepL_res gb.rep hle oK ag
  have rep : IsRep (loc k P) σ := (Tr.rep n P j k σ hj hat.1).2 repK
  have bs := hB p n k P j σ lo hi J hat hj rep
  have sstK := (law_res L hle oK ag).1 gb.sst
  have wtK := wt_res L hle oK ag (L.hodgeTateOfDeRham n U b gb.deRham₂) gb.wt
  have tyK := nilpotentType_restrict_of_agree L hle oK ag gb.ty
  have val : ∀ g ∈ loc k P, ∃ γ ∈ U, gen σ g = b γ := fun g hg => by
    obtain ⟨γ, hγ, rfl⟩ := loc_surj Tr hj k g hg
    exact ⟨γ, hle hγ, hσ γ hγ⟩
  have sm : ∀ g ∈ loc k P, ∀ a a', ‖((gen σ g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1) :=
    fun g hg a a' => by obtain ⟨γ, hγ, e⟩ := val g hg; rw [e]; exact gb.sm γ hγ a a'
  refine ⟨rep, ⟨bs.1.2 ⟨sstK, wtK⟩, bs.2.1.2 (typeLe_of_nilpotentType W tyK)⟩,
    bs.2.2.2 tyK, fun g hg a a' => ?_, sm, rep, fun g hg => red_one fun a a' =>
      lt_of_le_of_lt (sm g hg a a') (pow_lt_one₀ (norm_nonneg _) SubgroupAgreementSmallness.norm_p_lt (Nat.succ_ne_zero c))⟩
  obtain ⟨γ, hγ, e⟩ := val g hg; rw [e]; exact gb.fld γ hγ a a'

def descendToIntegralPoint {E : LocalLiftingRing.Cf p} {A : Type} [CommRing A] [Algebra (LocalLiftingRing.OE E) A] (x : A →ₐ[LocalLiftingRing.OE E] Ql p)
    (h : ∀ a, x a ∈ LocalLiftingRing.OE E) : A →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E :=
  { toRingHom := x.toRingHom.codRestrict (LocalLiftingRing.OE E) h
    commutes' := fun o => Subtype.ext (x.commutes o) }

theorem toQl_descO_eq_self {E : LocalLiftingRing.Cf p} {A : Type} [CommRing A] [Algebra (LocalLiftingRing.OE E) A] (x : A →ₐ[LocalLiftingRing.OE E] Ql p)
    (h : ∀ a, x a ∈ LocalLiftingRing.OE E) : toAlgClosurePoint (descendToIntegralPoint x h) = x := AlgHom.ext fun _ => rfl

theorem exists_integralPoint_of_mem {E : LocalLiftingRing.Cf p} (fd : FiniteDimensional ℚ_[p] E) {k : Fld} {P : Ideal Zb} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E}
    {ρ : Rep n R.R} (u : LocalLiftingRing.IsUniv E (loc k P) (fun _ => 1) R ρ) {σ : Rep n (Ol p)}
    (hσ : σ ∈ LocalLiftingRing.Lifts (loc k P) (fun _ => 1)) (e : ∀ g ∈ loc k P, ∀ a a', (gen σ g).val a a' ∈ E) :
    ∃ y : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E, LocalLiftingRing.IsPt (loc k P) ρ (toAlgClosurePoint y : R.R →+* Ql p) σ := by
  obtain ⟨x, hx, hE⟩ := LocalLiftingRing.A.alg.pt_in fd u hσ e
  have hn := (LocalLiftingRing.A.alg.ptInt p E R x fd).1
  refine ⟨descendToIntegralPoint x fun a => by unfold LocalLiftingRing.OE; exact Subring.mem_inf.2 ⟨hE a, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hn a)⟩, ?_⟩
  rwa [toQl_descO_eq_self]

theorem kill_of (hCl : T.ClJ) {lo hi : ℤ} (hlh : lo ≤ hi) {E : LocalLiftingRing.Cf p} {k : Fld} {P : Ideal Zb}
    {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} {J : Matrix (Fin n) (Fin n) ℤ} (S : PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ)
    {y : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {σ : Rep n (Ol p)} (hy : LocalLiftingRing.IsPt (loc k P) ρ (toAlgClosurePoint y : R.R →+* Ql p) σ)
    (hb : IsSemistableInRangeMonodromyLe J lo hi k P σ) : idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker y := by
  rw [← ker_toQl_eq_ker]; exact ((hCl n p k P E _ R ρ J lo hi hlh S).1.pts (toAlgClosurePoint y) σ hy).2 hb

theorem near_of (hK : T.CongruentPointSmallOnKernel) {c : ℕ} {E : LocalLiftingRing.Cf p} {k : Fld} {P : Ideal Zb} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E}
    {ρ : Rep n R.R} (S : PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ) {y z : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}
    {σ σ' : Rep n (Ol p)} (hy : LocalLiftingRing.IsPt (loc k P) ρ (toAlgClosurePoint y : R.R →+* Ql p) σ)
    (hz : LocalLiftingRing.IsPt (loc k P) ρ (toAlgClosurePoint z : R.R →+* Ql p) σ')
    (sy : ∀ g ∈ loc k P, ∀ a a', ‖((gen σ g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1))
    (sz : ∀ g ∈ loc k P, ∀ a a', ‖((gen σ' g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) :
    ∀ r, z r = 0 → ‖((y r : LocalLiftingRing.OE E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1) := fun r hr =>
  hK p n E (loc k P) _ R ρ (toAlgClosurePoint z) (toAlgClosurePoint y) c S.fd (LocalLiftingRing.goodLoc p k P Fact.out S.at'.1 S.at'.2.1) S.univ
    (fun g hg s t => by
      have e1 : toAlgClosurePoint y ((ρ g).val s t) = (gen σ g).val s t :=
        congrArg (fun M : GL (Fin n) (Ql p) => M.val s t) (hy g hg)
      have e2 : toAlgClosurePoint z ((ρ g).val s t) = (gen σ' g).val s t :=
        congrArg (fun M : GL (Fin n) (Ql p) => M.val s t) (hz g hg)
      rw [e1, e2]; exact near_sub (sy g hg s t) (sz g hg s t)) r (by simp [toQl_apply_eq_coe, hr])

theorem formallySmoothAt_of_box_of_type (hS : T.SmJ) {lo hi : ℤ} (hlh : lo ≤ hi) {E : LocalLiftingRing.Cf p} {k : Fld} {P : Ideal Zb}
    {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} {J : Matrix (Fin n) (Fin n) ℤ} (S : PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ)
    {y : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {σ : Rep n (Ol p)} (hy : LocalLiftingRing.IsPt (loc k P) ρ (toAlgClosurePoint y : R.R →+* Ql p) σ)
    (hb : IsSemistableWeightsInRange n lo hi k P σ) (ht : HasMonodromyTypeAt J k P σ) :
    FormallySmoothAtQuotient R.R (idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P)) y :=
  hS n p k P E _ R ρ J lo hi y σ hlh S hy hb ht

end FormalSmoothnessOfBox
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace SemistableCompatibility
noncomputable section
namespace JordanTypePointFamily
open SubgroupAgreementSmallness MonodromyRelationChain GoodStepChainRepresentative IntegralPointUpdateWalk FormalSmoothnessOfBox
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def IsPointOfGlobalLifts {E : LocalLiftingRing.Cf p} (j : Qb →+* Ql p) (k : Fld) (P : Ideal Zb) {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (ρ : Rep n R.R)
    (b : LRep p n) (y : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) : Prop :=
  ∀ σ : Rep n (Ol p), (∀ γ ∈ localGaloisComap j k P, localPullbackRep j σ γ = b γ) → LocalLiftingRing.IsPt (loc k P) ρ (toAlgClosurePoint y : R.R →+* Ql p) σ

theorem boxIdeal_le_ker (hCl : T.ClJ) {lo hi : ℤ} (hlh : lo ≤ hi) {E : LocalLiftingRing.Cf p} {k : Fld} {P : Ideal Zb}
    {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} {J : Matrix (Fin n) (Fin n) ℤ} (S : PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ)
    {x : R.R →ₐ[LocalLiftingRing.OE E] Ql p} {σ : Rep n (Ol p)} (hx : LocalLiftingRing.IsPt (loc k P) ρ (x : R.R →+* Ql p) σ)
    (hb : IsSemistableInRangeMonodromyLe J lo hi k P σ) : idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker x :=
  ((hCl n p k P E _ R ρ J lo hi hlh S).1.pts x σ hx).2 hb

theorem norm_point_le_of_eq_zero (hK : T.CongruentPointSmallOnKernel) {c : ℕ} {E : LocalLiftingRing.Cf p} {k : Fld} {P : Ideal Zb} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E}
    {ρ : Rep n R.R} (S : PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ) {x : R.R →ₐ[LocalLiftingRing.OE E] Ql p}
    {z : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {σ σ' : Rep n (Ol p)} (hx : LocalLiftingRing.IsPt (loc k P) ρ (x : R.R →+* Ql p) σ)
    (hz : LocalLiftingRing.IsPt (loc k P) ρ (toAlgClosurePoint z : R.R →+* Ql p) σ')
    (sx : ∀ g ∈ loc k P, ∀ a a', ‖((gen σ g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1))
    (sz : ∀ g ∈ loc k P, ∀ a a', ‖((gen σ' g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) :
    ∀ r, z r = 0 → ‖x r‖ ≤ ‖(p : Ql p)‖ ^ (c + 1) := fun r hr =>
  hK p n E (loc k P) _ R ρ (toAlgClosurePoint z) x c S.fd (LocalLiftingRing.goodLoc p k P Fact.out S.at'.1 S.at'.2.1) S.univ
    (fun g hg s t => by
      have e1 : x ((ρ g).val s t) = (gen σ g).val s t :=
        congrArg (fun M : GL (Fin n) (Ql p) => M.val s t) (hx g hg)
      have e2 : toAlgClosurePoint z ((ρ g).val s t) = (gen σ' g).val s t :=
        congrArg (fun M : GL (Fin n) (Ql p) => M.val s t) (hz g hg)
      rw [e1, e2]; exact near_sub (sx g hg s t) (sz g hg s t)) r (by simp [toQl_apply_eq_coe, hr])

theorem exists_point_of_goodJunction (L : T.HodgeTateDeRhamProperties p) (W : T.WeilDeligneLaws p) (Tr : T.Trans p) (hB : T.SemistableBoxAtEmbedding) (hCl : T.ClJ) (hS : T.SmJ)
    {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {lo hi : ℤ} (hlh : lo ≤ hi) {U : Subgroup (Γ p)}
    {E₀ : LocalLiftingRing.Cf p} {b : LRep p n} (gb : Good J c lo hi U E₀ b) {j : Qb →+* Ql p} {k : Fld}
    {P : Ideal Zb} (hj : Ind j P) (hat : LocalLiftingRing.At p k P) (hle : localGaloisComap j k P ≤ U) {E : LocalLiftingRing.Cf p}
    (fd : FiniteDimensional ℚ_[p] E) (le : E₀ ≤ E) {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
    (S : PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ) :
    ∃ y : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E, IsPointOfGlobalLifts j k P ρ b y ∧
      (∃ σ : Rep n (Ol p), LocalLiftingRing.IsPt (loc k P) ρ (toAlgClosurePoint y : R.R →+* Ql p) σ ∧
        ∀ g ∈ loc k P, ∀ a a', ‖((gen σ g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) ∧
      idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker y ∧
      FormallySmoothAtQuotient R.R (idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P)) y := by
  obtain ⟨σ, hσ⟩ := Tr.push n P j U b hj gb.rep gb.int
  have hσ' : ∀ γ ∈ localGaloisComap j k P, localPullbackRep j σ γ = b γ := fun γ hγ => hσ γ (hle hγ)
  obtain ⟨-, bj, ty, vals, sm, lifts⟩ := glob L W Tr hB gb hj hat hle σ hσ'
  obtain ⟨y, hy⟩ := exists_integralPoint_of_mem fd S.univ lifts (fun g hg a a' => le (vals g hg a a'))
  exact ⟨y, fun σ' h' => isPt_congr hy (gen_agree Tr hj fun γ hγ => (hσ' γ hγ).trans (h' γ hγ).symm),
    ⟨σ, hy, sm⟩, kill_of hCl hlh S hy bj, formallySmoothAt_of_box_of_type hS hlh S hy bj.1 ty⟩

theorem fam_good (L : T.HodgeTateDeRhamProperties p) {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {lo hi : ℤ} {U : Subgroup (Γ p)}
    (oU : IsOpen (U : Set (Γ p))) {H : Subgroup (Γ p)} {Y : Type} {r : Y → LRep p n}
    {M : Γ p → Multiset ℤ} (hUH : U ≤ H) (bd : ∀ x, ∀ g ∈ H, ∀ i j, ‖((r x g).val - 1) i j‖ ≤ ‖(p : Qp p)‖)
    (pr : ∀ x, SSt H (r x) ∧ TyL J H (r x) ∧ DeR H (r x) ∧ ∀ γ, HasHT H (r x) γ (M γ))
    (sm : ∀ x, Small c U (r x)) (x₀ : Y) (w₀ : PerfectRingCohomology.Wt U (r x₀) (Set.Icc lo hi)) :
    ∀ x, Good J c lo hi U ⊤ (r x) := fun x => by
  have rf : ∀ z, Agree U (r z) (r z) := fun _ _ _ => rfl
  have ht : ∀ z γ, HasHT U (r z) γ (M γ) := fun z γ =>
    (((law_res L hUH oU (rf z)).2.2.1 (L.hodgeTateOfDeRham n H (r z) (pr z).2.2.1)).2 γ (M γ)).1 ((pr z).2.2.2 γ)
  exact ⟨isRepL_res (pr x).1.1 hUH oU (rf x),
    integral_restrict_of_agree (fun g hg i j => int_of_near ((bd x g hg i j).trans norm_p_le)) hUH (rf x),
    (law_res L hUH oU (rf x)).1 (pr x).1, (law_res L hUH oU (rf x)).2.1 (pr x).2.2.1,
    nilpotentType_restrict_of_agree L hUH oU (rf x) (pr x).2.1, wt_of_ht M (ht x₀) (ht x) w₀, sm x,
    fun _ _ _ _ => IntermediateField.mem_top⟩

theorem link (L : T.HodgeTateDeRhamProperties p) (W : T.WeilDeligneLaws p) (Tr : T.Trans p) (hB : T.SemistableBoxAtEmbedding) (hCl : T.ClJ)
    (hPF : T.PtFam) (hK : T.CongruentPointSmallOnKernel) {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {lo hi : ℤ} (hlh : lo ≤ hi)
    {U : Subgroup (Γ p)} (oU : IsOpen (U : Set (Γ p))) {E₀ : LocalLiftingRing.Cf p} {a b : LRep p n}
    (h : GoodJunctionStep J c lo hi U E₀ a b) {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb} (hj : Ind j P)
    (hat : LocalLiftingRing.At p k P) (hle : localGaloisComap j k P ≤ U) {E : LocalLiftingRing.Cf p} (fd : FiniteDimensional ℚ_[p] E)
    {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (S : PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ)
    {ya yb z0 : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {σ0 : Rep n (Ol p)}
    (hz0 : LocalLiftingRing.IsPt (loc k P) ρ (toAlgClosurePoint z0 : R.R →+* Ql p) σ0)
    (sz0 : ∀ g ∈ loc k P, ∀ a a', ‖((gen σ0 g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1))
    (pa : IsPointOfGlobalLifts j k P ρ a ya) (pb : IsPointOfGlobalLifts j k P ρ b yb) :
    ∃ (X : Type) (𝒜 : Subalgebra (Ql p) (X → ℂ_[p])) (yx : X → R.R →ₐ[LocalLiftingRing.OE E] Ql p) (x₀ x₁ : X),
      IsDomain 𝒜 ∧ LocalLiftingRing.Closed 𝒜 ∧ (∀ x, idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker (yx x)) ∧
      (∀ x r, z0 r = 0 → ‖yx x r‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) ∧
      (∀ r, (fun x => ((yx x r : Ql p) : ℂ_[p])) ∈ 𝒜) ∧ yx x₀ = toAlgClosurePoint ya ∧ yx x₁ = toAlgClosurePoint yb := by
  obtain ⟨ga, -, H, Y, 𝒜, r, M, x, y, hUH, dom, cl, mem, bd, pr, sm, ea, eb⟩ := h
  have gm := fam_good L oU hUH bd pr sm x (wt_res L le_rfl oU ea (L.hodgeTateOfDeRham n U a ga.deRham₂) ga.wt)
  have lifts : ∀ w, ∃ σ ∈ LocalLiftingRing.Lifts (loc k P) (fun _ => 1), ∀ g ∈ localGaloisComap j k P, localPullbackRep j σ g = r w g :=
    fun w => by
      obtain ⟨σ, hσ⟩ := Tr.push n P j U (r w) hj (gm w).rep (gm w).int
      have hσ' : ∀ γ ∈ localGaloisComap j k P, localPullbackRep j σ γ = r w γ := fun γ hγ => hσ γ (hle hγ)
      exact ⟨σ, (glob L W Tr hB (gm w) hj hat hle σ hσ').2.2.2.2.2, hσ'⟩
  obtain ⟨yx, hyx, hf⟩ := hPF p n E k P _ R ρ j Y 𝒜 r H fd S hj cl (hle.trans hUH) mem
    (fun w => ⟨(pr w).1.1, fun g hg s t => int_of_near ((bd w g hg s t).trans norm_p_le)⟩)
    (fun w w' g hg s t => near_sub (bd w g hg s t) (bd w' g hg s t)) lifts
  have hc : IsClosed ((loc k P : Subgroup G) : Set G) := (LocalLiftingRing.goodLoc p k P Fact.out hat.1 hat.2.1).1
  refine ⟨Y, 𝒜, yx, x, y, dom, cl, fun w => ?_, fun w => ?_, hf, ?_, ?_⟩
  · obtain ⟨σ, hσ, hpt⟩ := hyx w
    exact boxIdeal_le_ker hCl hlh S hpt (glob L W Tr hB (gm w) hj hat hle σ hσ).2.1
  · obtain ⟨σ, hσ, hpt⟩ := hyx w
    exact norm_point_le_of_eq_zero hK S hpt hz0 (glob L W Tr hB (gm w) hj hat hle σ hσ).2.2.2.2.1 sz0
  · obtain ⟨σ, hσ, hpt⟩ := hyx x
    exact LocalLiftingRing.A.alg.pt_uniq fd hc S.univ hpt (pa σ fun γ hγ => (hσ γ hγ).trans (ea γ (hle hγ)))
      fun _ _ => rfl
  · obtain ⟨σ, hσ, hpt⟩ := hyx y
    exact LocalLiftingRing.A.alg.pt_uniq fd hc S.univ hpt (pb σ fun γ hγ => (hσ γ hγ).trans (eb γ (hle hγ)))
      fun _ _ => rfl

end JordanTypePointFamily
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace SemistableCompatibility
noncomputable section
namespace ChainOfIntegralPoints
open SubgroupAgreementSmallness MonodromyRelationChain GoodStepChainRepresentative IntegralPointUpdateWalk FormalSmoothnessOfBox JordanTypePointFamily
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem chain_pts (L : T.HodgeTateDeRhamProperties p) (W : T.WeilDeligneLaws p) (Tr : T.Trans p) (hB : T.SemistableBoxAtEmbedding) (hCl : T.ClJ)
    (hS : T.SmJ) (hPF : T.PtFam) (hK : T.CongruentPointSmallOnKernel) {E : LocalLiftingRing.Cf p} (fd : FiniteDimensional ℚ_[p] E) {ι : Type}
    {R : ι → LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : ∀ i, Rep n (R i).R} {I : ∀ i, Ideal (R i).R}
    {z : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (i : ι) {J : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} {lo hi : ℤ}
    (hlh : lo ≤ hi) {U : Subgroup (Γ p)} (oU : IsOpen (U : Set (Γ p))) {E₀ : LocalLiftingRing.Cf p} (le : E₀ ≤ E)
    {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb} (hj : Ind j P) (hat : LocalLiftingRing.At p k P) (hle : localGaloisComap j k P ≤ U)
    (S : PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) (R i) (ρ i)) (hI : I i = idS (R i) (ρ i) (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P))
    {σ0 : Rep n (Ol p)} (hz0 : LocalLiftingRing.IsPt (loc k P) (ρ i) (toAlgClosurePoint (z i) : (R i).R →+* Ql p) σ0)
    (sz0 : ∀ g ∈ loc k P, ∀ a a', ‖((gen σ0 g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1))
    {a b : LRep p n} (h : Relation.ReflTransGen (GoodJunctionStep J c lo hi U E₀) a b)
    {ya : (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} (pa : IsPointOfGlobalLifts j k P (ρ i) a ya) (gpa : GoodPt I z c i ya) :
    ∃ yb : (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E, IsPointOfGlobalLifts j k P (ρ i) b yb ∧ GoodPt I z c i yb ∧
      Relation.ReflTransGen (Link I z c i) ya yb := by
  induction h with
  | refl => exact ⟨ya, pa, gpa, Relation.ReflTransGen.refl⟩
  | @tail b' d _ hst ih =>
    obtain ⟨yb', pb', gb', ch⟩ := ih
    obtain ⟨yd, pd, ⟨σ, hσ, smσ⟩, kd, fsd⟩ := exists_point_of_goodJunction L W Tr hB hCl hS hlh hst.2.1 hj hat hle fd le S
    have gd : GoodPt I z c i yd := ⟨hI ▸ kd, fun r hr => norm_point_le_of_eq_zero hK S hσ hz0 smσ sz0 r hr, hI ▸ fsd⟩
    obtain ⟨X, 𝒜, yx, x₀, x₁, dom, cl, hk, hn, hf, e₀, e₁⟩ :=
      link L W Tr hB hCl hPF hK hlh oU hst hj hat hle fd S hz0 sz0 pb' pd
    exact ⟨yd, pd, gd, ch.tail ⟨gb', gd, X, 𝒜, yx, x₀, x₁, dom, cl, fun x => hI ▸ hk x, hn, hf, e₀, e₁⟩⟩

end ChainOfIntegralPoints
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace SemistableCompatibility
noncomputable section
namespace MatrixEntrySpanFamily
open IntegralPointUpdateWalk
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem span_of_norm {x : Ol p} {c : ℕ} (h : ‖(x : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) :
    x ∈ Ideal.span {(p : Ol p) ^ (c + 1)} := by
  have hp : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : 0 < ‖(p : Ql p)‖ ^ (c + 1) := pow_pos (norm_pos_iff.2 hp) _
  have ht : ‖(x : Ql p) / (p : Ql p) ^ (c + 1)‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one hp']; exact h
  refine Ideal.mem_span_singleton'.2 ⟨⟨_, mem_padicClosureIntegers_iff_norm_le_one₂.2 ht⟩, Subtype.ext ?_⟩
  push_cast
  field_simp

theorem one_entry {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a a' : Fin n) :
    f ((1 : Matrix (Fin n) (Fin n) A) a a') = (1 : Matrix (Fin n) (Fin n) B) a a' := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem sub_entry {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : GL (Fin n) A) (a a' : Fin n) :
    ((Matrix.GeneralLinearGroup.map f u).val - 1) a a' = f ((u.val - 1) a a') := by
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, one_entry]; rfl

theorem fam_body (hCl : T.ClJ) {E : LocalLiftingRing.Cf p} {ι : Type}
    {R : ι → LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : ∀ i, Rep n (R i).R} {I : ∀ i, Ideal (R i).R}
    {z : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {c : ℕ} {D : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ψ : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] D.R}
    (hD : DilOut I z c D ψ) {k : ι → Fld} {Q : ι → Ideal Zb} {J : ι → Matrix (Fin n) (Fin n) ℤ}
    {lo hi : ℤ} (hlh : lo ≤ hi) (S : ∀ i, PerfectRingCohomology.UniversalLiftingRingData (k i) (Q i) E (fun _ => 1) (R i) (ρ i))
    (hI : ∀ i, I i = idS (R i) (ρ i) (loc (k i) (Q i)) (IsSemistableInRangeMonodromyLe (J i) lo hi (k i) (Q i)))
    (x y : ι → Rep n (Ol p)) {t₁ : ∀ i, (R i).R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E}
    (hx : ∀ i, LocalLiftingRing.IsPt (loc (k i) (Q i)) (ρ i) (toAlgClosurePoint (z i) : (R i).R →+* Ql p) (x i))
    (hy : ∀ i, LocalLiftingRing.IsPt (loc (k i) (Q i)) (ρ i) (toAlgClosurePoint (t₁ i) : (R i).R →+* Ql p) (y i))
    (sx : ∀ i, ∀ g ∈ loc (k i) (Q i), ∀ a a', ‖((gen (x i) g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1))
    {𝔭 : Ideal D.R} (h₀ : MinUnder ψ z 𝔭) (h₁ : MinUnder ψ t₁ 𝔭) :
    ∃ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (b b' : FramedDeformation.OPt B) (s : ι → Rep n B.R), IsDomain B.R ∧ ∀ i,
      IsHom (loc (k i) (Q i)) (s i) ∧ LocalLiftingRing.Cont (loc (k i) (Q i)) (maximalIdeal B.R) (s i) ∧
      (∀ g ∈ loc (k i) (Q i), ∀ a a', ((s i g).val - 1) a a' ∈ Ideal.span {(p : B.R) ^ c}) ∧
      LocalLiftingRing.IsPt (loc (k i) (Q i)) (s i) (b.pt : B.R →+* Ql p) (x i) ∧
      LocalLiftingRing.IsPt (loc (k i) (Q i)) (s i) (b'.pt : B.R →+* Ql p) (y i) ∧
      ∀ (w : PolarisedDeformation.Pt B) σ, LocalLiftingRing.IsPt (loc (k i) (Q i)) (s i) (w : B.R →+* Ql p) σ →
        IsSemistableWeightsInRange n lo hi (k i) (Q i) σ := by
  obtain ⟨w₀, hw₀, hm₀, hle₀⟩ := h₀
  obtain ⟨w₁, hw₁, -, hle₁⟩ := h₁
  have hpr : 𝔭.IsPrime := hm₀.1.1
  have hmax : 𝔭 ≤ maximalIdeal D.R := IsLocalRing.le_maximalIdeal hpr.ne_top
  let B := LocalLiftingRing.A.quotientCompleteLocal D 𝔭 hmax
  let φ : D.R →ₐ[LocalLiftingRing.OE E] B.R := Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) 𝔭
  let b : FramedDeformation.OPt B := Ideal.Quotient.liftₐ 𝔭 w₀ (fun a ha => hle₀ ha)
  let b' : FramedDeformation.OPt B := Ideal.Quotient.liftₐ 𝔭 w₁ (fun a ha => hle₁ ha)
  have hBd : IsDomain B.R := Ideal.Quotient.isDomain 𝔭
  refine ⟨B, b, b', fun i => LocalLiftingRing.push (φ.comp (ψ i) : (R i).R →+* B.R) (ρ i), hBd, fun i => ?_⟩
  have u := (S i).univ
  refine ⟨LocalLiftingRing.IsHom.isHom_push₂ _ u.1.hom,
    LocalLiftingRing.Cont.push _ (fun a ha => LocalLiftingRing.A.map_max (A := B) (φ.comp (ψ i)) ha) u.1.cont, ?_, ?_, ?_, ?_⟩
  · intro g hg a a'
    show ((Matrix.GeneralLinearGroup.map (φ.comp (ψ i) : (R i).R →+* B.R) (ρ i g)).val - 1) a a' ∈ _
    rw [sub_entry]
    set e := ((ρ i g).val - 1) a a'
    have hz : toAlgClosurePoint (z i) e = ((gen (x i) g).val - 1) a a' := by
      have h1 : toAlgClosurePoint (z i) ((ρ i g).val a a') = (gen (x i) g).val a a' :=
        congrArg (fun M : GL (Fin n) (Ql p) => M.val a a') (hx i g hg)
      rw [show e = (ρ i g).val a a' - (1 : Matrix (Fin n) (Fin n) (R i).R) a a' from rfl, map_sub, h1,
        Matrix.sub_apply]
      congr 1
      exact one_entry (toAlgClosurePoint (z i) : (R i).R →+* Ql p) a a'
    have hn : ‖((z i e : LocalLiftingRing.OE E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1) := by
      rw [← toQl_apply_eq_coe, hz]; exact sx i g hg a a'
    have hs : z i e ∈ Ideal.span {(p : LocalLiftingRing.OE E) ^ c} := FramedDeformation.JoinReflexivity.mem_span_prime_pow_of_mem_span_succ (span_of_norm hn)
    have hk : z i (e - algebraMap (LocalLiftingRing.OE E) (R i).R (z i e)) = 0 := by simp
    have h2 := hD.div i _ hk
    have h3 : ψ i (algebraMap (LocalLiftingRing.OE E) (R i).R (z i e)) ∈ Ideal.span {(p : D.R) ^ c} := by
      rw [AlgHom.commutes]
      have h4 := Ideal.mem_map_of_mem (algebraMap (LocalLiftingRing.OE E) D.R) hs
      rwa [Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at h4
    have h5 : ψ i e ∈ Ideal.span {(p : D.R) ^ c} := by
      have := add_mem h2 h3
      rwa [map_sub, sub_add_cancel] at this
    have h6 := Ideal.mem_map_of_mem φ h5
    rwa [Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at h6
  · intro g hg
    refine (LocalLiftingRing.push_push (φ.comp (ψ i) : (R i).R →+* B.R) (b.pt : B.R →+* Ql p) (ρ i) g).trans ?_
    refine Eq.trans ?_ (hx i g hg)
    congr 1
    ext r
    show ((b (φ (ψ i r)) : LocalLiftingRing.OE E) : Ql p) = ((z i r : LocalLiftingRing.OE E) : Ql p)
    rw [← hw₀ i]; rfl
  · intro g hg
    refine (LocalLiftingRing.push_push (φ.comp (ψ i) : (R i).R →+* B.R) (b'.pt : B.R →+* Ql p) (ρ i) g).trans ?_
    refine Eq.trans ?_ (hy i g hg)
    congr 1
    ext r
    show ((b' (φ (ψ i r)) : LocalLiftingRing.OE E) : Ql p) = ((t₁ i r : LocalLiftingRing.OE E) : Ql p)
    rw [← hw₁ i]; rfl
  · intro w σ hw
    have hpt : LocalLiftingRing.IsPt (loc (k i) (Q i)) (ρ i) ((w.comp (φ.comp (ψ i)) : (R i).R →ₐ[LocalLiftingRing.OE E] Ql p) :
        (R i).R →+* Ql p) σ := fun g hg =>
      (LocalLiftingRing.push_push (φ.comp (ψ i) : (R i).R →+* B.R) (w : B.R →+* Ql p) (ρ i) g).symm.trans (hw g hg)
    have hk : I i ≤ RingHom.ker (w.comp (φ.comp (ψ i))) := fun r hr => by
      simp [RingHom.mem_ker, hD.kill i r hr]
    rw [hI i] at hk
    exact (((hCl n p (k i) (Q i) E _ (R i) (ρ i) (J i) lo hi hlh (S i)).1.pts _ σ hpt).1 hk).1

end MatrixEntrySpanFamily
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace SemistableCompatibility
noncomputable section
namespace FamilyOverExtension
open SubgroupAgreementSmallness MonodromyRelationChain GoodStepChainRepresentative IntegralPointUpdateWalk FormalSmoothnessOfBox JordanTypePointFamily ChainOfIntegralPoints MatrixEntrySpanFamily
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem over_one (E : LocalLiftingRing.Cf p) (H : Subgroup G) : LocalLiftingRing.Over E H (fun _ => (1 : GL (Fin n) (kl p))) :=
  ⟨fun _ _ _ _ => by simp, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, fun _ _ a a' =>
    ⟨if a = a' then 1 else 0, by
      rw [Units.val_one, Matrix.one_apply]; split_ifs <;> simp⟩⟩

theorem famE (L : T.HodgeTateDeRhamProperties p) (W : T.WeilDeligneLaws p) (Tr : T.Trans p) (hB : T.SemistableBoxAtEmbedding) (hCl : T.ClJ) (hS : T.SmJ)
    (hPF : T.PtFam) (hK : T.CongruentPointSmallOnKernel) (UM : T.UniqueMinimalPrimeOfFormallySmooth) (hDil : T.JointDilation) {lo hi : ℤ} (hlh : lo ≤ hi) (c : ℕ)
    {V : Type} {P : V → Ideal Zb} {r' r : V → Rep n (Ol p)} {j : V → Qb →+* Ql p}
    {J : V → Matrix (Fin n) (Fin n) ℤ} {U : V → Subgroup (Γ p)} {E₀ : V → LocalLiftingRing.Cf p}
    (hj : ∀ w, Ind (j w) (P w)) (oU : ∀ w, IsOpen (U w : Set (Γ p)))
    (g0 : ∀ w, Good (J w) c lo hi (U w) (E₀ w) (localPullbackRep (j w) (r' w)))
    (ch : ∀ w, Relation.ReflTransGen (GoodJunctionStep (J w) c lo hi (U w) (E₀ w)) (localPullbackRep (j w) (r' w)) (localPullbackRep (j w) (r w)))
    {ι : Type} [Fintype ι] (v : ι → V) (k : ι → Fld) (hat : ∀ i, LocalLiftingRing.At p (k i) (P (v i)))
    (hle : ∀ i, localGaloisComap (j (v i)) (k i) (P (v i)) ≤ U (v i)) {E : LocalLiftingRing.Cf p} (fd : FiniteDimensional ℚ_[p] E)
    (hE : ∀ i, E₀ (v i) ≤ E) (hL : ∀ i, LocalLiftingRing.Large E (k i) (P (v i))) :
    ∃ (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (b b' : FramedDeformation.OPt B) (s : ι → Rep n B.R), IsDomain B.R ∧ ∀ i,
      IsHom (loc (k i) (P (v i))) (s i) ∧ LocalLiftingRing.Cont (loc (k i) (P (v i))) (maximalIdeal B.R) (s i) ∧
      (∀ g ∈ loc (k i) (P (v i)), ∀ a a', ((s i g).val - 1) a a' ∈ Ideal.span {(p : B.R) ^ c}) ∧
      LocalLiftingRing.IsPt (loc (k i) (P (v i))) (s i) (b.pt : B.R →+* Ql p) (r' (v i)) ∧
      LocalLiftingRing.IsPt (loc (k i) (P (v i))) (s i) (b'.pt : B.R →+* Ql p) (r (v i)) ∧
      ∀ (w : PolarisedDeformation.Pt B) σ, LocalLiftingRing.IsPt (loc (k i) (P (v i))) (s i) (w : B.R →+* Ql p) σ →
        IsSemistableWeightsInRange n lo hi (k i) (P (v i)) σ := by
  classical
  choose R ρ u using fun i => LocalLiftingRing.A.alg.univEx p n E (loc (k i) (P (v i))) (fun _ => 1) fd
    (LocalLiftingRing.goodLoc p (k i) (P (v i)) Fact.out (hat i).1 (hat i).2.1) (over_one E _)
  have S : ∀ i, PerfectRingCohomology.UniversalLiftingRingData (k i) (P (v i)) E (fun _ => 1) (R i) (ρ i) := fun i => ⟨hat i, fd, hL i, u i⟩
  let I : ∀ i, Ideal (R i).R := fun i =>
    idS (R i) (ρ i) (loc (k i) (P (v i))) (IsSemistableInRangeMonodromyLe (J (v i)) lo hi (k i) (P (v i)))
  choose z hz using fun i =>
    exists_point_of_goodJunction L W Tr hB hCl hS hlh (g0 (v i)) (hj (v i)) (hat i) (hle i) fd (hE i) (S i)
  choose σ0 hσ0 using fun i => (hz i).2.1
  have gz : ∀ i, GoodPt I z c i (z i) := fun i => ⟨(hz i).2.2.1, fun r hr => by simp [hr], (hz i).2.2.2⟩
  choose t₁ pt₁ gt₁ lt₁ using fun i => chain_pts (R := R) (ρ := ρ) (I := I) (z := z) L W Tr hB hCl hS
    hPF hK fd i hlh (oU (v i)) (hE i) (hj (v i)) (hat i) (hle i) (S i) rfl (hσ0 i).1 (hσ0 i).2
    (ch (v i)) (hz i).1 (gz i)
  obtain ⟨D, ψ, d1, d2, d3, d4, d5, d6⟩ := hDil p E ι R I z c fd fun i => (hz i).2.2.1
  have hD : DilOut I z c D ψ := ⟨d1, d2, d3, d4, d5, d6⟩
  obtain ⟨w0, hw0, 𝔭, h𝔭, h𝔭le, -⟩ := pt_of UM hD fd z gz
  have m0 : MinUnder ψ z 𝔭 := ⟨w0, hw0, h𝔭, h𝔭le⟩
  have m1 := walk UM hD fd gz gt₁ lt₁ m0
  have hx : ∀ i, LocalLiftingRing.IsPt (loc (k i) (P (v i))) (ρ i) (toAlgClosurePoint (z i) : (R i).R →+* Ql p) (r' (v i)) :=
    fun i => (hz i).1 (r' (v i)) fun _ _ => rfl
  have hy : ∀ i, LocalLiftingRing.IsPt (loc (k i) (P (v i))) (ρ i) (toAlgClosurePoint (t₁ i) : (R i).R →+* Ql p) (r (v i)) :=
    fun i => pt₁ i (r (v i)) fun _ _ => rfl
  have sx : ∀ i, ∀ g ∈ loc (k i) (P (v i)), ∀ a a',
      ‖((gen (r' (v i)) g).val - 1) a a'‖ ≤ ‖(p : Ql p)‖ ^ (c + 1) := fun i g hg a a' => by
    rw [(hx i g hg).symm.trans ((hσ0 i).1 g hg)]; exact (hσ0 i).2 g hg a a'
  exact fam_body hCl hD hlh S (fun i => rfl) _ _ hx hy sx m0 m1

end FamilyOverExtension
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace SemistableCompatibility
noncomputable section
open SubgroupAgreementSmallness MonodromyRelationChain GoodStepChainRepresentative FamilyOverExtension

theorem famSt (hS : T.SmJ) (UM : T.UniqueMinimalPrimeOfFormallySmooth) (hDil : T.JointDilation) (hC : ∀ (p : ℕ) [Fact p.Prime], T.LatticeChangeSwissCheeseFamily (p := p))
    (hB : T.SemistableBoxAtEmbedding) (hK : T.CongruentPointSmallOnKernel) (hPF : T.PtFam) (hCl : T.ClJ) (hN : ∀ (p : ℕ) [Fact p.Prime], T.SemistableRepLaws p)
    (hW : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneLaws p) : T.FamSt := by
  intro p _ m lo hi V _ k₀ P r' r hlh hw c
  have L := PadicHodge.local_admissibility_laws p
  have Tr := PadicHodge.trans p
  choose j J U E₀ hj oU hleU fd₀ g0 g1 ch using fun w => GoodStepChainRepresentative.chain_at L Tr (hW p) (hN p) (hC p) hB c
    (hw w).2.1 (hw w).2.2.1 (hw w).2.2.2.1 (hw w).2.2.2.2
  choose k' hk' fdk' hk'U using fun w => (Tr.op (P w) (j w) k₀ (hj w) (hw w).2.2.1.1).2.2 (U w) (oU w)
  have : ∀ w, FiniteDimensional ℚ (k' w) := fdk'
  refine ⟨⨆ w, k' w, IntermediateField.finiteDimensional_iSup_of_finite, fun ι _ v k hk => ?_⟩
  have hat : ∀ i, LocalLiftingRing.At p (k i) (P (v i)) := fun i =>
    ⟨(hk i).1, (hw (v i)).2.2.1.2.1, (hw (v i)).2.2.1.2.2⟩
  have hle : ∀ i, localGaloisComap (j (v i)) (k i) (P (v i)) ≤ U (v i) := fun i γ hγ =>
    hk'U (v i) ⟨hγ.1, IntermediateField.fixingSubgroup_le (le_iSup k' (v i)) ((hk i).2 hγ)⟩
  choose EL fdL hEL using fun i => LocalLiftingRing.largeEx p (k i) (P (v i)) (hk i).1
  have : ∀ i, FiniteDimensional ℚ_[p] (E₀ (v i)) := fun i => fd₀ (v i)
  have : ∀ i, FiniteDimensional ℚ_[p] (EL i) := fdL
  refine ⟨(⨆ i, E₀ (v i)) ⊔ ⨆ i, EL i, IntermediateField.finiteDimensional_sup _ _,
    fun E hE fd => ?_⟩
  exact famE L (hW p) Tr hB hCl hS hPF hK UM hDil hlh c hj oU g0 ch v k hat hle fd
    (fun i => (le_iSup (fun i => E₀ (v i)) i).trans (le_sup_left.trans hE))
    (fun i => (hEL i).mono ((le_iSup EL i).trans (le_sup_right.trans hE)))

end
end SemistableCompatibility
end
