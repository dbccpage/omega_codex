import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.SmoothPoints
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace CoefficientIntegersDVR
variable {l : ℕ} [Fact l.Prime] (E : LocalLiftingRing.Cf l) [Algebra (LocalLiftingRing.OE E) E] [Algebra ℤ_[l] (LocalLiftingRing.OE E)]

omit [Algebra (LocalLiftingRing.OE E) E] [Algebra ℤ_[l] (LocalLiftingRing.OE E)] in
theorem isDiscreteValuationRing_coeffIntegers₂ (fd : FiniteDimensional ℚ_[l] E) : IsDiscreteValuationRing (LocalLiftingRing.OE E) := by
  obtain ⟨-, ⟨ϖ, h1, h2⟩, hN, -⟩ := LocalLiftingRing.oEx l E fd
  have hl : (l : LocalLiftingRing.OE E) ∈ maximalIdeal (LocalLiftingRing.OE E) := by rw [LocalLiftingRing.mem_lam]; simpa using LocalLiftingRing.norm_l (l := l)
  have hnf : ¬ IsField (LocalLiftingRing.OE E) := fun hF => by
    rw [isField_iff_maximalIdeal_eq.1 hF, Ideal.mem_bot] at hl
    have e : ((l : LocalLiftingRing.OE E) : Ql l) = 0 := by rw [hl]; rfl
    norm_cast at e
    exact (Fact.out : l.Prime).ne_zero e
  have hp : (maximalIdeal (LocalLiftingRing.OE E)).IsPrincipal := ⟨⟨ϖ, le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o (LocalLiftingRing.mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (LocalLiftingRing.mem_lam.2 h1))⟩⟩
  exact ((IsDiscreteValuationRing.TFAE (LocalLiftingRing.OE E) hnf).out 1 5).2 hp

theorem coeffIntegers_admissible_of_irreducible (hc : ∀ o : LocalLiftingRing.OE E, ((algebraMap (LocalLiftingRing.OE E) E o : E) : Ql l) = o)
    (hz : ∀ x : ℤ_[l], ((algebraMap ℤ_[l] (LocalLiftingRing.OE E) x : LocalLiftingRing.OE E) : Ql l) = algebraMap ℚ_[l] (Ql l) x)
    (fd : FiniteDimensional ℚ_[l] E) [IsDiscreteValuationRing (LocalLiftingRing.OE E)] (ϖ : LocalLiftingRing.OE E) (hϖ : Irreducible ϖ) :
    Classicality.CoefficientRingConditions l (LocalLiftingRing.OE E) E ϖ where
  frac := by
    have e : ‹Algebra (LocalLiftingRing.OE E) E› = (LocalLiftingRing.A.oe E).toAlgebra :=
      Algebra.algebra_ext _ _ fun r => Subtype.ext (hc r)
    have h := LocalLiftingRing.A.frac E
    rw [← e] at h
    exact h
  cpl := LocalLiftingRing.complO' fd
  fin := by
    have h1 := (LocalLiftingRing.oEx l E fd).1
    have hk : RingHom.ker (LocalLiftingRing.rs E) = maximalIdeal (LocalLiftingRing.OE E) :=
      Ideal.ext fun o => by rw [RingHom.mem_ker, LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃, LocalLiftingRing.mem_lam]
    exact Finite.of_equiv _ ((Ideal.quotEquivOfEq hk).symm.trans (RingHom.quotientKerEquivRange (LocalLiftingRing.rs E))).symm.toEquiv
  irr := hϖ
  cmp x := Subtype.ext (by rw [hc, hz]; rfl)
  pm := by
    rw [LocalLiftingRing.mem_lam]
    simpa using LocalLiftingRing.norm_l (l := l)

end CoefficientIntegersDVR
end PhiModuleTheory
end
end
section

open IsLocalRing

namespace PhiModuleTheory.WeaklyRegularArtinRees
section
variable {B : Type} [CommRing B]

theorem mem_smul_top (J L : Ideal B) (b : B) :
    (Ideal.Quotient.mk J b) ∈ (L • ⊤ : Submodule B (B ⧸ J)) ↔ b ∈ L ⊔ J := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq,
    Ideal.mem_quotient_iff_mem_sup]

theorem artinRees_of_regular_mod [IsNoetherianRing B] (I J : Ideal B) (x : B) (hx : ∀ y, x * y ∈ J → y ∈ J) :
    ∃ c, ∀ n y, x * y ∈ I ^ (n + c) ⊔ J → y ∈ I ^ n ⊔ J := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I ((Ideal.span {x}) • (⊤ : Submodule B (B ⧸ J)))
  refine ⟨k, fun n y hy => ?_⟩
  have h1 : Ideal.Quotient.mk J (x * y) ∈ I ^ (n + k) • (⊤ : Submodule B (B ⧸ J)) ⊓ (Ideal.span {x}) • ⊤ :=
    ⟨(mem_smul_top J _ _).2 hy, (mem_smul_top J _ _).2
      (Ideal.mem_sup_left (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self x)))⟩
  rw [hk (n + k) (Nat.le_add_left k n), Nat.add_sub_cancel] at h1
  have h2 : Ideal.Quotient.mk J (x * y) ∈ (I ^ n * Ideal.span {x}) • (⊤ : Submodule B (B ⧸ J)) := by
    rw [← Ideal.smul_eq_mul, Submodule.smul_assoc]
    exact Submodule.smul_mono le_rfl inf_le_right h1
  rw [mem_smul_top] at h2
  obtain ⟨a, ha, w, hw, haw⟩ := Submodule.mem_sup.1 h2
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.1 ha
  have h3 : y - z ∈ J := hx _ (by
    have e : x * (y - z) = w := by rw [mul_sub, ← haw]; ring
    rw [e]; exact hw)
  have e : y = z + (y - z) := by ring
  rw [e]; exact Ideal.add_mem _ (Ideal.mem_sup_left hz) (Ideal.mem_sup_right h3)

theorem isWeaklyRegular_quotient_mem_of_mul_mem (I : Ideal B) (l : List B) (h : RingTheory.Sequence.IsWeaklyRegular (B ⧸ I) l)
    (t : ℕ) (ht : t < l.length) (y : B) (hy : l[t] * y ∈ Ideal.ofList (l.take t) ⊔ I) :
    y ∈ Ideal.ofList (l.take t) ⊔ I := by
  have hr := h.regular_mod_prev t ht
  rw [← mem_smul_top] at hy ⊢
  rw [← Submodule.Quotient.mk_eq_zero] at hy ⊢
  refine hr ?_
  change l[t] • Submodule.Quotient.mk (Ideal.Quotient.mk I y) = l[t] • (0 : (B ⧸ I) ⧸ _)
  rw [smul_zero, ← Submodule.Quotient.mk_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  exact hy

theorem isWeaklyRegular_mem_take_of_mul_mem (l : List B) (h : RingTheory.Sequence.IsWeaklyRegular B l)
    (t : ℕ) (ht : t < l.length) (y : B) (hy : l[t] * y ∈ Ideal.ofList (l.take t)) :
    y ∈ Ideal.ofList (l.take t) := by
  have hr := h.regular_mod_prev t ht
  have e : (Ideal.ofList (l.take t) • ⊤ : Submodule B B) = Ideal.ofList (l.take t) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hy' : (Submodule.Quotient.mk (l[t] * y) : B ⧸ (Ideal.ofList (l.take t) • ⊤ : Submodule B B)) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero, e]; exact hy
  have h2 := @hr (Submodule.Quotient.mk y) 0 (by
    show l[t] • Submodule.Quotient.mk y = l[t] • (0 : B ⧸ (Ideal.ofList (l.take t) • ⊤ : Submodule B B))
    rw [smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul]; exact hy')
  rw [Submodule.Quotient.mk_eq_zero, e] at h2; exact h2

theorem isWeaklyRegular_append_mem_of_mul_mem (xs : List B) (x : B) (h : RingTheory.Sequence.IsWeaklyRegular B (xs ++ [x])) (y : B)
    (hy : x * y ∈ Ideal.ofList xs) : y ∈ Ideal.ofList xs := by
  have := isWeaklyRegular_mem_take_of_mul_mem (xs ++ [x]) h xs.length (by simp) y (by simpa using hy)
  simpa using this

theorem fin_pow [IsLocalRing B] [IsNoetherianRing B] (J : Ideal B) (h : Finite (B ⧸ J)) :
    ∃ t, maximalIdeal B ^ t ≤ J := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg (fun x hx => ?_) (isNoetherian_def.mp inferInstance _)
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => Ideal.Quotient.mk J (x ^ n)
  have key : ∀ a b, a < b → Ideal.Quotient.mk J (x ^ a) = Ideal.Quotient.mk J (x ^ b) → x ∈ J.radical := by
    intro a b hlt he
    refine ⟨a, ?_⟩
    have hm : x ^ (b - a) ∈ maximalIdeal B := Ideal.pow_mem_of_mem _ hx _ (by omega)
    obtain ⟨u, hu⟩ := isUnit_one_sub_self_of_mem_nonunits _ hm
    have h1 : x ^ a * (1 - x ^ (b - a)) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, map_pow, map_pow]
      have e2 : Ideal.Quotient.mk J x ^ a = Ideal.Quotient.mk J x ^ b := by simpa using he
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le, e2, sub_self]
    have e3 : x ^ a = x ^ a * (1 - x ^ (b - a)) * ↑u⁻¹ := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [e3]; exact J.mul_mem_right _ h1
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b hlt he
  · exact key b a hlt he.symm
end
end PhiModuleTheory.WeaklyRegularArtinRees
end
section

noncomputable section
namespace PhiModuleTheory.MonomialQuotientDescription
open Classicality ChangeOfWeight

structure MonomialQuotientPresentation {B Δ Mo : Type} [CommRing B] [Monoid Δ] (A : Δ → (Mo → B) → (Mo → B)) (G : ℕ → Mo → Ideal B)
    (J : Mo → Ideal B) (N : ProfiniteCoefficientModule B Δ) : Type where
  pr : (Mo → B) →ₗ[B] N.X
  sj : Function.Surjective pr
  ker : ∀ μ, pr μ = 0 ↔ ∀ j, μ j ∈ J j
  fil : ∀ i v, v ∈ N.F i ↔ ∃ μ, pr μ = v ∧ ∀ j, μ j ∈ G i j
  act : ∀ δ μ, N.act δ (pr μ) = pr (A δ μ)

section
variable {B Δ Mo : Type} [CommRing B] [Monoid Δ] {A : Δ → (Mo → B) → (Mo → B)} {G : ℕ → Mo → Ideal B}
  {J : Mo → Ideal B} {N : ProfiniteCoefficientModule B Δ}

theorem monomialQuotientPresentation_pr_eq_iff (D : MonomialQuotientPresentation A G J N) (μ μ' : Mo → B) : D.pr μ = D.pr μ' ↔ ∀ j, μ j - μ' j ∈ J j := by
  rw [← sub_eq_zero, ← map_sub, D.ker]; rfl

def presentationCast (D : MonomialQuotientPresentation A G J N) {J' : Mo → Ideal B} (h : ∀ j, J j = J' j) : MonomialQuotientPresentation A G J' N where
  pr := D.pr
  sj := D.sj
  ker μ := by rw [D.ker]; exact forall_congr' fun j => by rw [h j]
  fil := D.fil
  act := D.act

def presentationQuotient (D : MonomialQuotientPresentation A G J N) (K : Mo → Ideal B) (S : Submodule B N.X) (h : ∀ δ, ∀ v ∈ S, N.act δ v ∈ S)
    (hS : ∀ v, v ∈ S ↔ ∃ μ, D.pr μ = v ∧ ∀ j, μ j ∈ K j) : MonomialQuotientPresentation A G (fun j => J j ⊔ K j) (filteredQuotient₂ N S h) where
  pr := S.mkQ ∘ₗ D.pr
  sj := (Submodule.mkQ_surjective S).comp D.sj
  ker μ := by
    change Submodule.Quotient.mk (D.pr μ) = (0 : N.X ⧸ S) ↔ _
    rw [Submodule.Quotient.mk_eq_zero, hS]
    constructor
    · rintro ⟨μ', h1, h2⟩ j
      have h3 := (monomialQuotientPresentation_pr_eq_iff D μ' μ).1 h1 j
      have e : μ j = -(μ' j - μ j) + μ' j := by ring
      rw [e]; exact Ideal.add_mem _ (Ideal.mem_sup_left (neg_mem h3)) (Ideal.mem_sup_right (h2 j))
    · intro hμ
      choose y hy z hz hyz using fun j => Submodule.mem_sup.1 (hμ j)
      refine ⟨z, (monomialQuotientPresentation_pr_eq_iff D z μ).2 fun j => ?_, hz⟩
      have e : z j - μ j = -y j := by rw [← hyz j]; ring
      rw [e]; exact neg_mem (hy j)
  fil i w := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨μ, rfl, hμ⟩ := (D.fil i v).1 hv
      exact ⟨μ, rfl, hμ⟩
    · rintro ⟨μ, rfl, hμ⟩
      exact ⟨D.pr μ, (D.fil i _).2 ⟨μ, rfl, hμ⟩, rfl⟩
  act δ μ := by
    change Submodule.Quotient.mk (N.act δ (D.pr μ)) = (Submodule.Quotient.mk (D.pr (A δ μ)) : N.X ⧸ S)
    rw [D.act]

def presentationModElement (D : MonomialQuotientPresentation A G J N) (x : B) : MonomialQuotientPresentation A G (fun j => J j ⊔ Ideal.span {x}) (filteredQuotientSMul N x) :=
  presentationQuotient D (fun _ => Ideal.span {x}) _ _ fun v => by
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨μ, rfl⟩ := D.sj u
      refine ⟨x • μ, by simp, fun j => ?_⟩
      exact Ideal.mul_mem_right (μ j) _ (Ideal.mem_span_singleton_self x)
    · rintro ⟨μ, rfl, hμ⟩
      choose c hc using fun j => Ideal.mem_span_singleton'.1 (hμ j)
      refine ⟨D.pr c, ?_⟩
      change x • D.pr c = D.pr μ
      rw [← map_smul]; congr 1; funext j; rw [← hc j, Pi.smul_apply, smul_eq_mul, mul_comm]

def presentationModList : ∀ (xs : List B) (J : Mo → Ideal B) (N : ProfiniteCoefficientModule B Δ), MonomialQuotientPresentation A G J N →
    MonomialQuotientPresentation A G (fun j => J j ⊔ Ideal.ofList xs) (xs.foldl filteredQuotientSMul N)
  | [], J, N, D => presentationCast D fun j => by simp
  | x :: xs, J, N, D => presentationCast (presentationModList xs _ _ (presentationModElement D x)) fun j => by rw [Ideal.ofList_cons, sup_assoc]

end
end PhiModuleTheory.MonomialQuotientDescription
end
end
section

open IsLocalRing

noncomputable section
namespace PhiModuleTheory.MonomialDescriptionRegularity
open Classicality ChangeOfWeight PhiModuleTheory.MonomialQuotientDescription

def gMono (B : Type) [CommRing B] [IsLocalRing B] {Mo : Type} (deg : Mo → ℕ) (C : ℕ) : ℕ → Mo → Ideal B :=
  fun i j => maximalIdeal B ^ ((i - deg j) / C)

section
variable {B Δ Mo : Type} [CommRing B] [IsLocalRing B] [Monoid Δ] {A : Δ → (Mo → B) → (Mo → B)} {deg : Mo → ℕ}
  {C : ℕ} {J : Mo → Ideal B} {N : ProfiniteCoefficientModule B Δ}

theorem nilP_of_monomialQuotientPresentation (D : MonomialQuotientPresentation A (gMono B deg C) J N) : IsTopologicallyNilpotentOn (maximalIdeal B) N := by
  intro i
  refine ⟨i, Submodule.smul_le.2 fun r hr v _ => ?_⟩
  obtain ⟨μ, rfl⟩ := D.sj v
  refine (D.fil i _).2 ⟨r • μ, map_smul _ _ _, fun j => ?_⟩
  exact Ideal.mul_mem_right (μ j) _
    (Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) hr)

theorem eq_zero_of_smul_eq_zero_of_presentation (D : MonomialQuotientPresentation A (gMono B deg C) J N) (x : B) (hx : ∀ j y, x * y ∈ J j → y ∈ J j) (v : N.X)
    (hv : x • v = 0) : v = 0 := by
  obtain ⟨μ, rfl⟩ := D.sj v
  rw [← map_smul, D.ker] at hv
  exact (D.ker μ).2 fun j => hx j _ (hv j)

theorem regP_of_monomialQuotientPresentation (D : MonomialQuotientPresentation A (gMono B deg C) J N) (hC : 0 < C) (x : B) (c : ℕ)
    (hc : ∀ j n y, x * y ∈ maximalIdeal B ^ (n + c) ⊔ J j → y ∈ maximalIdeal B ^ n ⊔ J j) : IsContinuouslyRegular N x := by
  intro i
  refine ⟨i + C * c, fun v hv => ?_⟩
  obtain ⟨μ, rfl⟩ := D.sj v
  rw [← map_smul] at hv
  obtain ⟨μ', h1, h2⟩ := (D.fil _ _).1 hv
  have h3 := (monomialQuotientPresentation_pr_eq_iff D μ' (x • μ)).1 h1
  have h4 : ∀ j, μ j ∈ maximalIdeal B ^ ((i - deg j) / C) ⊔ J j := by
    intro j
    by_cases hd : deg j ≤ i
    · refine hc j _ _ ?_
      have e : x * μ j = μ' j - -(x * μ j - μ' j) := by ring
      have e2 : (i + C * c - deg j) / C = (i - deg j) / C + c := by
        rw [← Nat.add_mul_div_right _ _ hC]; congr 1; rw [Nat.mul_comm]; omega
      have h5 : μ' j ∈ maximalIdeal B ^ ((i - deg j) / C + c) := by
        have := h2 j; simp only [gMono] at this; rwa [e2] at this
      rw [e]
      refine Ideal.sub_mem _ (Ideal.mem_sup_left h5) (Ideal.mem_sup_right (neg_mem ?_))
      have := h3 j; rw [← neg_sub, Pi.smul_apply, smul_eq_mul] at this; exact neg_mem_iff.1 this
    · have e : (i - deg j) / C = 0 := by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div]
      rw [e, pow_zero, Ideal.one_eq_top]; exact Ideal.mem_sup_left Submodule.mem_top
  choose z hz w hw hzw using fun j => Submodule.mem_sup.1 (h4 j)
  refine (D.fil i _).2 ⟨z, (monomialQuotientPresentation_pr_eq_iff D z μ).2 fun j => ?_, hz⟩
  have e : z j - μ j = -w j := by rw [← hzw j]; ring
  rw [e]; exact neg_mem (hw j)

theorem regL_of_monomialQuotientPresentation (hC : 0 < C) (l : List B) : ∀ (J : Mo → Ideal B) (N : ProfiniteCoefficientModule B Δ), MonomialQuotientPresentation A (gMono B deg C) J N →
    (∀ t (ht : t < l.length), (∀ j y, l[t] * y ∈ J j ⊔ Ideal.ofList (l.take t) → y ∈ J j ⊔ Ideal.ofList (l.take t)) ∧
      ∃ c, ∀ j n y, l[t] * y ∈ maximalIdeal B ^ (n + c) ⊔ (J j ⊔ Ideal.ofList (l.take t)) →
        y ∈ maximalIdeal B ^ n ⊔ (J j ⊔ Ideal.ofList (l.take t))) →
    (∃ i, ∀ j, maximalIdeal B ^ ((i - deg j) / C) ≤ J j ⊔ Ideal.ofList l) → IsRegularSeqFiniteQuotient l N := by
  induction l with
  | nil =>
    intro J N D _ ⟨i, hi⟩
    refine ⟨i, eq_bot_iff.2 fun v hv => ?_⟩
    obtain ⟨μ, rfl, hμ⟩ := (D.fil i v).1 hv
    exact (D.ker μ).2 fun j => by simpa using hi j (hμ j)
  | cons x l ih =>
    intro J N D H hb
    obtain ⟨H1, c, H2⟩ := H 0 (by simp)
    simp only [List.take_zero, Ideal.ofList_nil, sup_bot_eq, List.getElem_cons_zero] at H1 H2
    refine ⟨eq_zero_of_smul_eq_zero_of_presentation D x H1, regP_of_monomialQuotientPresentation D hC x c H2, ?_⟩
    have eq : ∀ t j, J j ⊔ Ideal.span {x} ⊔ Ideal.ofList (l.take t) = J j ⊔ Ideal.ofList ((x :: l).take (t + 1)) := by
      intro t j; rw [List.take_succ_cons, Ideal.ofList_cons, sup_assoc]
    refine ih _ _ (presentationModElement D x) (fun t ht => ?_) ?_
    · obtain ⟨K1, c', K2⟩ := H (t + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at K1 K2
      refine ⟨fun j y => ?_, c', fun j n y => ?_⟩
      · rw [eq]; exact K1 j y
      · rw [eq]; exact K2 j n y
    · obtain ⟨i, hi⟩ := hb
      refine ⟨i, fun j => ?_⟩
      rw [sup_assoc, ← Ideal.ofList_cons]; exact hi j
end
end PhiModuleTheory.MonomialDescriptionRegularity
end
end
section

open IsLocalRing

noncomputable section
namespace PhiModuleTheory.MonomialModuleExponent
open Classicality ChangeOfWeight PhiModuleTheory.MonomialQuotientDescription PhiModuleTheory.MonomialDescriptionRegularity

def expo (k C d : ℕ) : ℕ := (k * C + k + C - 1 - d) / C

theorem le_add_decayExponent (k C d : ℕ) (hC : 0 < C) : k ≤ d + expo k C d := by
  by_cases hd : k ≤ d
  · omega
  · have : k ≤ expo k C d := by
      unfold expo; rw [Nat.le_div_iff_mul_le hC]
      generalize k * C = P; omega
    omega

theorem add_mul_expo_sub_le (k C d d' : ℕ) (hC : 0 < C) (h : expo k C d' < expo k C d) :
    d + C * (expo k C d - expo k C d') ≤ d' + (C - 1) := by
  unfold expo at h ⊢
  obtain ⟨q1, hq1⟩ : ∃ q, q = (k * C + k + C - 1 - d) / C := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, q = (k * C + k + C - 1 - d') / C := ⟨_, rfl⟩
  rw [← hq1, ← hq2] at h ⊢
  have h1 : q1 * C ≤ k * C + k + C - 1 - d := hq1 ▸ Nat.div_mul_le_self _ _
  have h2 := Nat.lt_mul_div_succ (k * C + k + C - 1 - d') hC
  rw [← hq2, Nat.mul_add, Nat.mul_one, Nat.mul_comm C q2] at h2
  have h3 : 1 * C ≤ q1 * C := Nat.mul_le_mul_right C (by omega)
  have h4 : C * (q1 - q2) = q1 * C - q2 * C := by rw [Nat.mul_comm, Nat.sub_mul]
  have h5 : q2 * C < q1 * C := Nat.mul_lt_mul_of_pos_right h hC
  rw [h4, Nat.one_mul] at *
  clear hq1 hq2 h4
  generalize q1 * C = P at *
  generalize q2 * C = Q at *
  generalize k * C = R at *
  omega

theorem decayExponent_le_at_zero (k C d : ℕ) : expo k C d ≤ expo k C 0 :=
  Nat.div_le_div_right (by omega)

theorem decayExponent_eq_zero_of_le (k C d : ℕ) (hC : 0 < C) (h : k * C + k ≤ d) : expo k C d = 0 := by
  unfold expo; exact Nat.div_eq_of_lt (by omega)

section
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}

def toUniv (B Mo : Type) [CommRing B] : (Mo → B) →ₗ[B] (↥(Set.univ : Set Mo) → B) := LinearMap.funLeft B B Subtype.val

def liftedCoordinateAction {M : ProfiniteCoefficientModule B Δ} (e : M.X ≃ₗ[B] (↥(Set.univ : Set Mo) → B)) (δ : Δ) (μ : Mo → B) : Mo → B :=
  fun j => e (M.act δ (e.symm (toUniv B Mo μ))) ⟨j, trivial⟩

def monomialModulePresentation {M : ProfiniteCoefficientModule B Δ} (e : M.X ≃ₗ[B] (↥(Set.univ : Set Mo) → B))
    (hF : ∀ i μ, μ ∈ M.F i ↔ ∀ j : ↥(Set.univ : Set Mo), e μ j ∈ maximalIdeal B ^ ((i - deg j) / C)) :
    MonomialQuotientPresentation (liftedCoordinateAction e) (gMono B deg C) (fun _ => ⊥) M where
  pr := e.symm.toLinearMap ∘ₗ toUniv B Mo
  sj v := ⟨fun j => e v ⟨j, trivial⟩, e.symm_apply_apply v⟩
  ker μ := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, Ideal.mem_bot]
    constructor
    · intro h j; exact (congrFun h ⟨j, trivial⟩ :)
    · intro h; funext j; exact h j.1
  fil i v := by
    rw [hF]; constructor
    · intro h; exact ⟨fun j => e v ⟨j, trivial⟩, e.symm_apply_apply v, fun j => h ⟨j, trivial⟩⟩
    · rintro ⟨μ, rfl, hμ⟩ j
      change e (e.symm (toUniv B Mo μ)) j ∈ _
      rw [e.apply_symm_apply]; exact hμ j.1
  act δ μ := (e.symm_apply_apply _).symm

omit [IsLocalRing B] in
theorem act_cong {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} (e : M.X ≃ₗ[B] (↥(Set.univ : Set Mo) → B))
    (hact : ∀ δ μ (j : ↥(Set.univ : Set Mo)) (r : ℕ) (T : Finset ↥(Set.univ : Set Mo)),
      (∀ l : ↥(Set.univ : Set Mo), deg l ≤ deg j + C * r → l ∈ T) →
      f ϖ ^ r ∣ e (M.act δ μ) j - ∑ l ∈ T, f (𝔞.a δ j l) * e μ l)
    (δ : Δ) (μ : Mo → B) (j : Mo) (r : ℕ) (T : Finset Mo) (hT : ∀ l, deg l ≤ deg j + C * r → l ∈ T) :
    f ϖ ^ r ∣ liftedCoordinateAction e δ μ j - ∑ l ∈ T, f (𝔞.a δ j l) * μ l := by
  have h := hact δ (e.symm (toUniv B Mo μ)) ⟨j, trivial⟩ r
    (T.map ⟨fun l => ⟨l, trivial⟩, fun a b h => congrArg Subtype.val h⟩)
    (fun l hl => Finset.mem_map.2 ⟨l.1, hT _ hl, rfl⟩)
  simp only [Finset.sum_map, LinearEquiv.apply_symm_apply] at h
  exact h
end
end PhiModuleTheory.MonomialModuleExponent
end
end
section

open IsLocalRing

noncomputable section
namespace PhiModuleTheory.CompactPartCoordinateAction
open Classicality ChangeOfWeight PhiModuleTheory.MonomialQuotientDescription PhiModuleTheory.MonomialDescriptionRegularity PhiModuleTheory.MonomialModuleExponent

section
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
  (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (A : Δ → (Mo → B) → (Mo → B))

def ActionCoordinateCongruence₂ : Prop := ∀ δ μ j r (T : Finset Mo), (∀ l, deg l ≤ deg j + C * r → l ∈ T) →
  f ϖ ^ r ∣ A δ μ j - ∑ l ∈ T, f (𝔞.a δ j l) * μ l

variable {𝔞 f A}

theorem stab_coord (hA : ActionCoordinateCongruence₂ 𝔞 f A) (k : ℕ) (δ : Δ) (μ : Mo → B)
    (hμ : ∀ l, μ l ∈ Ideal.span {f ϖ ^ expo k C (deg l)}) (j : Mo) :
    A δ μ j ∈ Ideal.span {f ϖ ^ expo k C (deg j)} := by
  have hC := 𝔞.pos
  set r := expo k C (deg j)
  obtain ⟨c, hc⟩ := hA δ μ j r (𝔞.fin (deg j + C * r)).toFinset fun l hl => (Set.Finite.mem_toFinset _).2 hl
  have e : A δ μ j = f ϖ ^ r * c + ∑ l ∈ (𝔞.fin (deg j + C * r)).toFinset, f (𝔞.a δ j l) * μ l := by
    rw [← hc]; ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) (Ideal.sum_mem _ fun l _ => ?_)
  by_cases hl : r ≤ expo k C (deg l)
  · exact Ideal.mul_mem_left _ _
      (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hl) (hμ l))
  · rw [not_le] at hl
    have h1 := 𝔞.bnd δ j l (r - expo k C (deg l)) (add_mul_expo_sub_le k C (deg j) (deg l) hC hl)
    have h2 : f ϖ ^ (r - expo k C (deg l)) ∣ f (𝔞.a δ j l) := by
      rw [← map_pow]; exact map_dvd f h1
    rw [Ideal.mem_span_singleton, ← pow_sub_mul_pow (f ϖ) hl.le]
    exact mul_dvd_mul h2 (Ideal.mem_span_singleton.1 (hμ l))

theorem diag_coord (hA : ActionCoordinateCongruence₂ 𝔞 f A) (k : ℕ) (τ : Δ) (hd : ∀ j l, j ≠ l → 𝔞.a τ j l = 0)
    (hv : ∀ j, ϖ ^ deg j ∣ 𝔞.a τ j j) (μ : Mo → B)
    (hμ : ∀ l, μ l ∈ Ideal.span {f ϖ ^ expo k C (deg l)}) (j : Mo) : f ϖ ^ k ∣ A τ μ j := by
  have hC := 𝔞.pos
  obtain ⟨c, hc⟩ := hA τ μ j k (𝔞.fin (deg j + C * k)).toFinset fun l hl => (Set.Finite.mem_toFinset _).2 hl
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [hd j l (Ne.symm hl), map_zero, zero_mul])
    (fun hj => (hj ((Set.Finite.mem_toFinset _).2 (show j ∈ {l | deg l ≤ deg j + C * k} from Nat.le_add_right _ _))).elim)] at hc
  have e : A τ μ j = f ϖ ^ k * c + f (𝔞.a τ j j) * μ j := by rw [← hc]; ring
  rw [e]
  refine dvd_add (dvd_mul_right _ _) ?_
  have h2 : f ϖ ^ deg j ∣ f (𝔞.a τ j j) := by rw [← map_pow]; exact map_dvd f (hv j)
  have h3 := mul_dvd_mul h2 (Ideal.mem_span_singleton.1 (hμ j))
  rw [← pow_add] at h3
  exact (pow_dvd_pow _ (le_add_decayExponent k C (deg j) hC)).trans h3

theorem compact_part [IsLocalRing B] [IsNoetherianRing B] (hA : ActionCoordinateCongruence₂ 𝔞 f A) {I0 : Ideal B} {N : ProfiniteCoefficientModule B Δ}
    (D : MonomialQuotientPresentation A (gMono B deg C) (fun _ => I0) N) (k : ℕ) (τ : Δ) (hd : ∀ j l, j ≠ l → 𝔞.a τ j l = 0)
    (hv : ∀ j, ϖ ^ deg j ∣ 𝔞.a τ j j) (l : List B)
    (hR : ∀ r : ℕ, RingTheory.Sequence.IsWeaklyRegular (B ⧸ (I0 ⊔ Ideal.span {f ϖ ^ r})) l ∧
      Finite (B ⧸ (I0 ⊔ Ideal.span {f ϖ ^ r} ⊔ Ideal.ofList l))) :
    ∃ (S : Submodule B N.X) (h : ∀ δ, ∀ v ∈ S, N.act δ v ∈ S),
      (∀ v ∈ S, ∃ w, N.act τ v = f ϖ ^ k • w) ∧ IsRegularSeqFiniteQuotient l (filteredQuotient₂ N S h) := by
  have hC := 𝔞.pos
  let Kf : Mo → Ideal B := fun j => Ideal.span {f ϖ ^ expo k C (deg j)}
  let S := Submodule.map D.pr (Submodule.pi Set.univ Kf)
  have hS : ∀ v, v ∈ S ↔ ∃ μ, D.pr μ = v ∧ ∀ j, μ j ∈ Kf j := fun v =>
    ⟨fun ⟨μ, hμ, h⟩ => ⟨μ, h, fun j => hμ j trivial⟩, fun ⟨μ, h, hμ⟩ => ⟨μ, fun j _ => hμ j, h⟩⟩
  have hst : ∀ δ, ∀ v ∈ S, N.act δ v ∈ S := by
    intro δ v hv'
    obtain ⟨μ, rfl, hμ⟩ := (hS v).1 hv'
    rw [D.act]; exact (hS _).2 ⟨_, rfl, stab_coord hA k δ μ hμ⟩
  refine ⟨S, hst, ?_, ?_⟩
  · intro v hv'
    obtain ⟨μ, rfl, hμ⟩ := (hS v).1 hv'
    choose w hw using diag_coord hA k τ hd hv μ hμ
    refine ⟨D.pr w, ?_⟩
    rw [D.act, ← map_smul]; congr 1; funext j; exact hw j
  refine regL_of_monomialQuotientPresentation hC l _ _ (presentationQuotient D Kf S hst hS) (fun t ht => ?_) ?_
  · have hreg : ∀ r : ℕ, ∀ y, l[t] * y ∈ I0 ⊔ Ideal.span {f ϖ ^ r} ⊔ Ideal.ofList (l.take t) →
        y ∈ I0 ⊔ Ideal.span {f ϖ ^ r} ⊔ Ideal.ofList (l.take t) := by
      intro r y hy
      rw [sup_comm] at hy ⊢
      exact PhiModuleTheory.WeaklyRegularArtinRees.isWeaklyRegular_quotient_mem_of_mul_mem _ l (hR r).1 t ht y hy
    refine ⟨fun j y hy => hreg _ y hy, ?_⟩
    choose c hc using fun r : ℕ => PhiModuleTheory.WeaklyRegularArtinRees.artinRees_of_regular_mod (maximalIdeal B) _ _ (hreg r)
    refine ⟨∑ r ∈ Finset.range (expo k C 0 + 1), c r, fun j n y hy => hc (expo k C (deg j)) n y ?_⟩
    have hle : c (expo k C (deg j)) ≤ ∑ r ∈ Finset.range (expo k C 0 + 1), c r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le (decayExponent_le_at_zero k C (deg j))))
    have hle' : maximalIdeal B ^ (n + ∑ r ∈ Finset.range (expo k C 0 + 1), c r) ≤
        maximalIdeal B ^ (n + c (expo k C (deg j))) := Ideal.pow_le_pow_right (by omega)
    exact (sup_le_sup_right hle' _) hy
  · choose tt htt using fun r : ℕ => PhiModuleTheory.WeaklyRegularArtinRees.fin_pow _ (hR r).2
    refine ⟨k * C + k + C * ∑ r ∈ Finset.range (expo k C 0 + 1), tt r, fun j => ?_⟩
    by_cases hj : k * C + k ≤ deg j
    · have hK : Kf j = ⊤ := by
        simp only [Kf, decayExponent_eq_zero_of_le k C (deg j) hC hj, pow_zero, Ideal.span_singleton_one]
      change _ ≤ I0 ⊔ Kf j ⊔ _
      rw [hK, sup_top_eq, top_sup_eq]; exact le_top
    · have h1 : tt (expo k C (deg j)) ≤ ∑ r ∈ Finset.range (expo k C 0 + 1), tt r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le (decayExponent_le_at_zero k C (deg j))))
      have h2 : ∑ r ∈ Finset.range (expo k C 0 + 1), tt r ≤
          (k * C + k + C * ∑ r ∈ Finset.range (expo k C 0 + 1), tt r - deg j) / C := by
        rw [Nat.le_div_iff_mul_le hC, Nat.mul_comm C]
        generalize (∑ r ∈ Finset.range (expo k C 0 + 1), tt r) * C = Q
        generalize k * C = R at *
        omega
      exact (Ideal.pow_le_pow_right (h1.trans h2)).trans (htt _)
end
end PhiModuleTheory.CompactPartCoordinateAction
end
end
section

open IsLocalRing

namespace Classicality
open ChangeOfWeight PhiModuleTheory.MonomialQuotientDescription PhiModuleTheory.MonomialDescriptionRegularity PhiModuleTheory.MonomialModuleExponent PhiModuleTheory.CompactPartCoordinateAction

theorem monoF_holds : T.MonomialModuleCompactness := by
  intro B₀ B Γ 𝒢 σ Mo _ _ _ _ _ P ϖ deg C 𝔞 f a M xs l k hG hM hd hv hm hW hR
  have := hG.noe
  have hC := 𝔞.pos
  obtain ⟨e, hF, hact⟩ := hM
  have hA : ActionCoordinateCongruence₂ 𝔞 f (liftedCoordinateAction e) := act_cong e hact
  have D := presentationCast (presentationModList xs _ _ (monomialModulePresentation (C := C) e hF)) (J' := fun _ => Ideal.ofList xs) fun j => bot_sup_eq _
  have hreg : ∀ x : B, RingTheory.Sequence.IsWeaklyRegular B (xs ++ [x]) → IsContinuouslyRegular (xs.foldl filteredQuotientSMul M) x := by
    intro x hx
    obtain ⟨c, hc⟩ := PhiModuleTheory.WeaklyRegularArtinRees.artinRees_of_regular_mod (maximalIdeal B) (Ideal.ofList xs) x (PhiModuleTheory.WeaklyRegularArtinRees.isWeaklyRegular_append_mem_of_mul_mem xs x hx)
    exact regP_of_monomialQuotientPresentation D hC x c fun j => hc
  refine ⟨⟨eq_zero_of_smul_eq_zero_of_presentation D (f ϖ) (fun _ y hy => PhiModuleTheory.WeaklyRegularArtinRees.isWeaklyRegular_append_mem_of_mul_mem xs (f ϖ) hW y hy), hreg _ hW,
    compact_part hA D k (P.t a) hd hv l fun r => hR r⟩, nilP_of_monomialQuotientPresentation D, fun x _ hx => hreg x hx⟩

end Classicality
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.IwahoriMatrixLift

variable {K : Type} [Field K] (A : ValuationSubring K) (ϖ : Kˣ) {N : ℕ}

def IsIwahoriMatrix₂ (g : GL (Fin N) K) : Prop := ∀ i j, g.val i j ∈ A ∧ g⁻¹.val i j ∈ A ∧
  (j < i → g.val i j * ((ϖ⁻¹ : Kˣ) : K) ∈ A)

variable {A ϖ}

theorem sum_mem' {s : Finset (Fin N)} {f : Fin N → K} (h : ∀ k ∈ s, f k ∈ A) : ∑ k ∈ s, f k ∈ A :=
  A.toSubring.sum_mem h

theorem mul_mem_A {g h : Matrix (Fin N) (Fin N) K} (hg : ∀ i j, g i j ∈ A) (hh : ∀ i j, h i j ∈ A) (i j : Fin N) :
    (g * h) i j ∈ A := by
  rw [Matrix.mul_apply]
  exact sum_mem' fun k _ => mul_mem (hg i k) (hh k j)

theorem IsIwahoriMatrix₂.mul {g h : GL (Fin N) K} (hg : IsIwahoriMatrix₂ A ϖ g) (hh : IsIwahoriMatrix₂ A ϖ h) : IsIwahoriMatrix₂ A ϖ (g * h) := by
  intro i j
  refine ⟨mul_mem_A (fun a b => (hg a b).1) (fun a b => (hh a b).1) i j, ?_, fun hji => ?_⟩
  · rw [_root_.mul_inv_rev, Units.val_mul]
    exact mul_mem_A (fun a b => (hh a b).2.1) (fun a b => (hg a b).2.1) i j
  · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
    refine sum_mem' fun k _ => ?_
    rcases lt_or_ge k i with hk | hk
    · rw [mul_right_comm]
      exact mul_mem ((hg i k).2.2 hk) (hh k j).1
    · rw [mul_assoc]
      exact mul_mem (hg i k).1 ((hh k j).2.2 (lt_of_lt_of_le hji hk))

def uniformizerInSubring (hϖ : (ϖ : K) ∈ A) : A := ⟨ϖ, hϖ⟩

theorem mem_span_uniformizerInSubring_iff (hϖ : (ϖ : K) ∈ A) (x : A) :
    x ∈ Ideal.span {uniformizerInSubring hϖ} ↔ (x : K) * ((ϖ⁻¹ : Kˣ) : K) ∈ A := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    show ((c : K) * ϖ) * ((ϖ⁻¹ : Kˣ) : K) ∈ A
    rw [mul_assoc, Units.mul_inv, mul_one]
    exact c.2
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    show (x : K) * ((ϖ⁻¹ : Kˣ) : K) * ϖ = x
    rw [mul_assoc, Units.inv_mul, mul_one]

theorem not_isUnit_uniformizerInSubring (hϖ : (ϖ : K) ∈ A) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ A) : ¬ IsUnit (uniformizerInSubring hϖ) := by
  rintro ⟨u, hu⟩
  apply hϖ'
  have e : ((ϖ⁻¹ : Kˣ) : K) = ((u⁻¹ : Aˣ) : A) := by
    have h1 : (ϖ : K) * ((u⁻¹ : Aˣ) : A) = 1 := by
      have := congrArg Subtype.val (Units.mul_inv u)
      rw [hu] at this
      exact this
    rw [← one_mul ((ϖ⁻¹ : Kˣ) : K), ← h1, mul_comm (ϖ : K), mul_assoc, Units.mul_inv, mul_one]
  rw [e]
  exact ((u⁻¹ : Aˣ) : A).2

def liftMatrixToSubring (g : Matrix (Fin N) (Fin N) K) (hg : ∀ i j, g i j ∈ A) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun i j => ⟨g i j, hg i j⟩

theorem map_liftMatrixToSubring (g : Matrix (Fin N) (Fin N) K) (hg : ∀ i j, g i j ∈ A) :
    (liftMatrixToSubring g hg).map A.subtype = g := by
  ext i j
  rfl

theorem IsIwahoriMatrix₂.inv (hϖ : (ϖ : K) ∈ A) {g : GL (Fin N) K} (hg : IsIwahoriMatrix₂ A ϖ g) : IsIwahoriMatrix₂ A ϖ g⁻¹ := by
  intro i j
  refine ⟨(hg i j).2.1, by rw [inv_inv]; exact (hg i j).1, fun hji => ?_⟩
  set G := liftMatrixToSubring g.val fun a b => (hg a b).1
  set H := liftMatrixToSubring (g⁻¹).val fun a b => (hg a b).2.1
  have hGH : G * H = 1 := by
    have e : (G * H).map A.subtype = (1 : Matrix (Fin N) (Fin N) A).map A.subtype := by
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), map_liftMatrixToSubring, map_liftMatrixToSubring,
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact Matrix.map_injective Subtype.val_injective e
  set q := Ideal.Quotient.mk (Ideal.span {uniformizerInSubring hϖ})
  have hb : G.map q * H.map q = 1 := by
    rw [← Matrix.map_mul, hGH, Matrix.map_one _ (map_zero _) (map_one _)]
  have hut : (G.map q).BlockTriangular id := fun a b hba => by
    show q (G a b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_uniformizerInSubring_iff]
    exact (hg a b).2.2 hba
  let _ := invertibleOfRightInverse _ _ hb
  have h1 := blockTriangular_inv_of_blockTriangular hut
  rw [Matrix.inv_eq_right_inv hb] at h1
  have h2 := h1 hji
  rw [Matrix.map_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_uniformizerInSubring_iff] at h2
  exact h2

theorem IsIwahoriMatrix₂.diag (hϖ : (ϖ : K) ∈ A) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ A) {g : GL (Fin N) K} (hg : IsIwahoriMatrix₂ A ϖ g)
    (a : Fin N) : ∃ w ∈ A, g.val a a * w = 1 := by
  have hh := hg.inv hϖ
  have e1 : ∑ k, g.val a k * (g⁻¹).val k a = 1 := by
    rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at e1
  set s := ∑ k ∈ Finset.univ.erase a, g.val a k * (g⁻¹).val k a
  have hs : s * ((ϖ⁻¹ : Kˣ) : K) ∈ A := by
    rw [Finset.sum_mul]
    refine sum_mem' fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hka | hka
    · rw [mul_right_comm]
      exact mul_mem ((hg a k).2.2 hka) (hh k a).1
    · rw [mul_assoc]
      exact mul_mem (hg a k).1 ((hh k a).2.2 hka)
  set y : A := ⟨g.val a a * (g⁻¹).val a a, mul_mem (hg a a).1 (hh a a).1⟩
  have hsA : (⟨s, by
      have := mul_mem hs hϖ
      rwa [mul_assoc, Units.inv_mul, mul_one] at this⟩ : A) = ⟨_, hs⟩ * uniformizerInSubring hϖ := by
    apply Subtype.ext
    show s = s * ((ϖ⁻¹ : Kˣ) : K) * ϖ
    rw [mul_assoc, Units.inv_mul, mul_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := y) (b := ⟨s, _⟩) (Subtype.ext e1) with hy | hy
  · obtain ⟨u, hu⟩ := hy
    refine ⟨(g⁻¹).val a a * ((u⁻¹ : Aˣ) : A), mul_mem (hh a a).1 (u⁻¹ : Aˣ).val.2, ?_⟩
    have := congrArg Subtype.val (Units.mul_inv u)
    rw [hu] at this
    rw [← mul_assoc]
    exact this
  · rw [hsA] at hy
    exact absurd (isUnit_of_mul_isUnit_right hy) (not_isUnit_uniformizerInSubring hϖ hϖ')

end PhiModuleTheory.IwahoriMatrixLift
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.UnipotentTriangularElimination
open PhiModuleTheory.IwahoriMatrixLift

variable {K : Type} [Field K] {A : ValuationSubring K} {ϖ : Kˣ} {N : ℕ}

def UpUni (g : GL (Fin N) K) : Prop := ∀ i j, (j < i → g.val i j = 0) ∧ g.val i i = 1
def IsLowerTriangularGL (g : GL (Fin N) K) : Prop := ∀ i j, i < j → g.val i j = 0

theorem upperUnitriangularGL_mul {g h : GL (Fin N) K} (hg : UpUni g) (hh : UpUni h) : UpUni (g * h) := by
  intro i j
  refine ⟨fun hji => ?_, ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hk | hk
    · rw [(hg i k).1 hk, zero_mul]
    · rw [(hh k j).1 (lt_of_lt_of_le hji hk), mul_zero]
  · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, (hg i i).2, (hh i i).2, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [(hg i k).1 hk, zero_mul]
      · rw [(hh k i).1 hk, mul_zero]
    · simp

theorem upperUnitriangularGL_inv {g : GL (Fin N) K} (hg : UpUni g) : UpUni g⁻¹ := by
  have hb : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hut : g.val.BlockTriangular id := fun a b hba => (hg a b).1 hba
  let _ := invertibleOfRightInverse _ _ hb
  have h1 := blockTriangular_inv_of_blockTriangular hut
  rw [Matrix.inv_eq_right_inv hb] at h1
  intro i j
  refine ⟨fun hji => h1 hji, ?_⟩
  have e := congrFun (congrFun hb i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, (hg i i).2, one_mul, Matrix.one_apply_eq] at e
  · exact e
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [(hg i k).1 hk, zero_mul]
    · rw [h1 hk, mul_zero]
  · simp

theorem isLowerTriangularGL_mul {g h : GL (Fin N) K} (hg : IsLowerTriangularGL g) (hh : IsLowerTriangularGL h) : IsLowerTriangularGL (g * h) := by
  intro i j hij
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge i k with hk | hk
  · rw [hg i k hk, zero_mul]
  · rw [hh k j (lt_of_le_of_lt hk hij), mul_zero]

theorem isLowerTriangularGL_inv {g : GL (Fin N) K} (hg : IsLowerTriangularGL g) : IsLowerTriangularGL g⁻¹ := by
  have hb : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hut : g.val.BlockTriangular OrderDual.toDual := fun a b hba => hg a b hba
  let _ := invertibleOfRightInverse _ _ hb
  have h1 := blockTriangular_inv_of_blockTriangular hut
  rw [Matrix.inv_eq_right_inv hb] at h1
  exact fun i j hij => h1 hij

def columnEliminationMatrix (m : Matrix (Fin N) (Fin N) K) (w : K) (a : Fin N) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j => if j = a ∧ i < a then m i a * w else 0

theorem columnEliminationMatrix_mul_self (m : Matrix (Fin N) (Fin N) K) (w : K) (a : Fin N) : columnEliminationMatrix m w a * columnEliminationMatrix m w a = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = a
  · subst hk; simp [columnEliminationMatrix]
  · simp [columnEliminationMatrix, hk]

theorem columnEliminationMatrix_mul_apply (m : Matrix (Fin N) (Fin N) K) (w : K) (a i j : Fin N) :
    (columnEliminationMatrix m w a * m) i j = if i < a then m i a * w * m a j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · by_cases h : i < a <;> simp [columnEliminationMatrix, h]
  · intro k _ hk; simp [columnEliminationMatrix, hk]
  · simp

def columnEliminationUnit (m : Matrix (Fin N) (Fin N) K) (w : K) (a : Fin N) : GL (Fin N) K :=
  ⟨1 - columnEliminationMatrix m w a, 1 + columnEliminationMatrix m w a, by rw [sub_mul, mul_add, mul_add, columnEliminationMatrix_mul_self]; simp,
    by rw [add_mul, mul_sub, mul_sub, columnEliminationMatrix_mul_self]; simp⟩

theorem columnEliminationUnit_iwahori_and_unitriangular (m : Matrix (Fin N) (Fin N) K) {w : K} (hw : w ∈ A) (hm : ∀ i j, m i j ∈ A) (a : Fin N) :
    IsIwahoriMatrix₂ A ϖ (columnEliminationUnit m w a) ∧ UpUni (columnEliminationUnit m w a) := by
  have hR : ∀ i j, columnEliminationMatrix m w a i j ∈ A := fun i j => by
    unfold columnEliminationMatrix; rw [Matrix.of_apply]; split_ifs
    · exact mul_mem (hm i a) hw
    · exact zero_mem _
  have hR0 : ∀ i j, j ≤ i → columnEliminationMatrix m w a i j = 0 := fun i j hji => by
    unfold columnEliminationMatrix; rw [Matrix.of_apply, if_neg]; rintro ⟨rfl, h⟩; exact absurd hji (not_le.mpr h)
  have h1 : ∀ i j, (1 : Matrix (Fin N) (Fin N) K) i j ∈ A := fun i j => by
    rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  refine ⟨fun i j => ⟨sub_mem (h1 i j) (hR i j), add_mem (h1 i j) (hR i j), fun hji => ?_⟩,
    fun i j => ⟨fun hji => ?_, ?_⟩⟩
  · show (1 - columnEliminationMatrix m w a) i j * _ ∈ A
    rw [Matrix.sub_apply, hR0 i j hji.le, Matrix.one_apply_ne hji.ne', sub_zero, zero_mul]
    exact zero_mem _
  · show (1 - columnEliminationMatrix m w a) i j = 0
    rw [Matrix.sub_apply, hR0 i j hji.le, Matrix.one_apply_ne hji.ne', sub_zero]
  · show (1 - columnEliminationMatrix m w a) i i = 1
    rw [Matrix.sub_apply, hR0 i i le_rfl, Matrix.one_apply_eq, sub_zero]

end PhiModuleTheory.UnipotentTriangularElimination
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.IwahoriMatrixFactorisation
open PhiModuleTheory.IwahoriMatrixLift PhiModuleTheory.UnipotentTriangularElimination

variable {K : Type} [Field K] {A : ValuationSubring K} {ϖ : Kˣ} {N : ℕ}

theorem iwahoriMatrix_one : IsIwahoriMatrix₂ A ϖ (1 : GL (Fin N) K) := by
  intro i j
  have h1 : (1 : Matrix (Fin N) (Fin N) K) i j ∈ A := by
    rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  refine ⟨h1, by rw [inv_one]; exact h1, fun hji => ?_⟩
  rw [Units.val_one, Matrix.one_apply_ne hji.ne', zero_mul]
  exact zero_mem _

theorem upperUnitriangularGL_one : UpUni (1 : GL (Fin N) K) := fun i j =>
  ⟨fun hji => by rw [Units.val_one, Matrix.one_apply_ne hji.ne'], by rw [Units.val_one, Matrix.one_apply_eq]⟩

theorem clear (hϖ : (ϖ : K) ∈ A) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ A) {g : GL (Fin N) K} (hg : IsIwahoriMatrix₂ A ϖ g)
    (s : Finset (Fin N)) :
    ∃ x, IsIwahoriMatrix₂ A ϖ x ∧ UpUni x ∧ ∀ i j, j ∈ s → i < j → (x * g).val i j = 0 := by
  classical
  refine Finset.induction_on_min_value (id : Fin N → Fin N) s
    ⟨1, iwahoriMatrix_one, upperUnitriangularGL_one, fun i j hj => absurd hj (Finset.notMem_empty j)⟩ ?_
  intro a s ha hmin ih
  obtain ⟨x, hx1, hx2, hx3⟩ := ih
  have hm : IsIwahoriMatrix₂ A ϖ (x * g) := hx1.mul hg
  obtain ⟨w, hw, hmw⟩ := hm.diag hϖ hϖ' a
  obtain ⟨e1, e2⟩ := columnEliminationUnit_iwahori_and_unitriangular (ϖ := ϖ) (x * g).val hw (fun i j => (hm i j).1) a
  refine ⟨columnEliminationUnit (x * g).val w a * x, e1.mul hx1, upperUnitriangularGL_mul e2 hx2, fun i j hj hij => ?_⟩
  rw [mul_assoc, Units.val_mul]
  show ((1 - columnEliminationMatrix (x * g).val w a) * (x * g).val) i j = 0
  rw [sub_mul, one_mul, Matrix.sub_apply, columnEliminationMatrix_mul_apply]
  rcases Finset.mem_insert.mp hj with rfl | hj
  · rw [if_pos hij, mul_assoc, mul_comm w, hmw, mul_one, sub_self]
  · have haj : a < j := lt_of_le_of_ne (hmin j hj) (fun h => ha (h ▸ hj))
    rw [hx3 i j hj hij, hx3 a j hj haj]
    simp

theorem iwahoriMatrix_exists_upper_mul_lower (hϖ : (ϖ : K) ∈ A) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ A) {g : GL (Fin N) K} (hg : IsIwahoriMatrix₂ A ϖ g) :
    ∃ x, IsIwahoriMatrix₂ A ϖ x ∧ UpUni x ∧ ∃ y, IsIwahoriMatrix₂ A ϖ y ∧ IsLowerTriangularGL y ∧ g = x * y := by
  obtain ⟨x, h1, h2, h3⟩ := clear hϖ hϖ' hg Finset.univ
  exact ⟨x⁻¹, h1.inv hϖ, upperUnitriangularGL_inv h2, x * g, h1.mul hg, fun i j hij => h3 i j (Finset.mem_univ _) hij,
    (inv_mul_cancel_left x g).symm⟩

end PhiModuleTheory.IwahoriMatrixFactorisation
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.IwahoriTorusMembership
open PhiModuleTheory.IwahoriMatrixLift PhiModuleTheory.UnipotentTriangularElimination PhiModuleTheory.IwahoriMatrixFactorisation Classicality

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) {N : ℕ}

theorem mem_iwahori_iff_forall_place₂ (g : L.G N) : g ∈ L.SemilocalIwahoriSubgroup N ↔ ∀ v, IsIwahoriMatrix₂ (L.Ov v) (L.ϖ v) (g v) := by
  constructor
  · intro h
    unfold LocalDataAtPrime.SemilocalIwahoriSubgroup at h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact fun v => iwahoriMatrix_one
    | mul x y _ _ hx hy => exact fun v => (hx v).mul (hy v)
    | inv x _ hx => exact fun v => (hx v).inv (L.mem v).1
  · intro h
    exact Subgroup.subset_closure h

theorem tor_val (a : L.V → Fin N → ℤ) (v : L.V) :
    ((L.tor a) v).val = Matrix.diagonal fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v) := rfl

theorem tor_inv_val (a : L.V → Fin N → ℤ) (v : L.V) :
    (((L.tor a)⁻¹) v).val = Matrix.diagonal fun i => ((L.ϖ v ^ (-a v i) : (L.K v)ˣ) : L.K v) := rfl

theorem tor_add (a b : L.V → Fin N → ℤ) : L.tor (a + b) = L.tor a * L.tor b := by
  funext v
  apply Units.ext
  rw [Pi.mul_apply, Units.val_mul, tor_val, tor_val, tor_val, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Units.val_mul, ← _root_.zpow_add]
  rfl

theorem tor_zero : L.tor (0 : L.V → Fin N → ℤ) = 1 := by
  funext v
  apply Units.ext
  rw [tor_val]
  simp

theorem mem_dominantTorus_iff (t : L.G N) : t ∈ L.Tp N ↔ ∃ a, (∀ v, Antitone (a v)) ∧ t = L.tor a := by
  constructor
  · intro h
    unfold LocalDataAtPrime.Tp at h
    induction h using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨0, fun v => antitone_const, (tor_zero L).symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, fun v => (ha v).add (hb v), (tor_add L a b).symm⟩
  · intro h
    exact Submonoid.subset_closure h

end PhiModuleTheory.IwahoriTorusMembership
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.IwahoriCosetCrossSection

variable {𝒢 : Type} [Group 𝒢]

structure IwahoriCosetHypotheses (K Kp Km : Subgroup 𝒢) (Tp : Submonoid 𝒢) : Prop where
  lp : Kp ≤ K
  lm : Km ≤ K
  fac : ∀ k ∈ K, ∃ x ∈ Kp, ∃ y ∈ Km, k = x * y
  cp : ∀ t ∈ Tp, ∀ x ∈ Kp, t * x * t⁻¹ ∈ Kp
  cm : ∀ t ∈ Tp, ∀ y ∈ Km, t⁻¹ * y * t ∈ Km
  cap : ∀ t ∈ Tp, ∀ x ∈ Kp, t⁻¹ * x * t ∈ K → t⁻¹ * x * t ∈ Kp

variable {K Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢}

theorem coset_plus (h : IwahoriCosetHypotheses K Kp Km Tp) {t : 𝒢} (ht : t ∈ Tp) {k : 𝒢} (hk : k ∈ K) :
    ∃ p ∈ Kp, (k * t)⁻¹ * (p * t) ∈ K := by
  obtain ⟨x, hx, y, hy, rfl⟩ := h.fac k hk
  refine ⟨x, hx, ?_⟩
  have e : (x * y * t)⁻¹ * (x * t) = (t⁻¹ * y * t)⁻¹ := by group
  rw [e]
  exact inv_mem (h.lm (h.cm t ht y hy))

theorem coset_iff (h : IwahoriCosetHypotheses K Kp Km Tp) {t : 𝒢} (ht : t ∈ Tp) {r p : 𝒢} (hr : r ∈ Kp) (hp : p ∈ Kp) :
    (r * t)⁻¹ * (p * t) ∈ K ↔ t⁻¹ * (r⁻¹ * p) * t ∈ Kp := by
  have e : (r * t)⁻¹ * (p * t) = t⁻¹ * (r⁻¹ * p) * t := by group
  rw [e]
  exact ⟨h.cap t ht _ (mul_mem (inv_mem hr) hp), fun h' => h.lp h'⟩

def CrossSec (Kp : Subgroup 𝒢) (t : 𝒢) (R : Finset 𝒢) : Prop :=
  (∀ r ∈ R, r ∈ Kp) ∧ ∀ p ∈ Kp, ∃! r, r ∈ R ∧ t⁻¹ * (r⁻¹ * p) * t ∈ Kp

theorem cs_exists {t : 𝒢} (hf : (Kp.map (MulAut.conj t).toMonoidHom).relIndex Kp ≠ 0) : ∃ R, CrossSec Kp t R := by
  set H := (Kp.map (MulAut.conj t).toMonoidHom).subgroupOf Kp with hH
  have : H.FiniteIndex := ⟨hf⟩
  have : Fintype (Kp ⧸ H) := Fintype.ofFinite _
  have key : ∀ a b : Kp, t⁻¹ * ((a : 𝒢)⁻¹ * b) * t ∈ Kp ↔ (QuotientGroup.mk a : Kp ⧸ H) = QuotientGroup.mk b := by
    intro a b
    rw [QuotientGroup.eq, hH, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.mem_map]
    constructor
    · intro hm
      refine ⟨_, hm, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · rintro ⟨y, hy, e⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e
      have e' : t⁻¹ * ((a : 𝒢)⁻¹ * b) * t = y := by rw [← e]; group
      rw [e']
      exact hy
  refine ⟨Finset.univ.image fun q : Kp ⧸ H => ((Quotient.out q : Kp) : 𝒢), ?_, ?_⟩
  · intro r hr
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    exact (Quotient.out q).2
  · intro p hp
    refine ⟨((Quotient.out (QuotientGroup.mk (⟨p, hp⟩ : Kp) : Kp ⧸ H) : Kp) : 𝒢),
      ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · exact (key _ ⟨p, hp⟩).2 (QuotientGroup.out_eq' _)
    · rintro r ⟨hr, hr'⟩
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
      have := (key (Quotient.out q) ⟨p, hp⟩).1 hr'
      rw [QuotientGroup.out_eq'] at this
      subst this
      rfl

end PhiModuleTheory.IwahoriCosetCrossSection
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.CosetRepresentativeProduct
open PhiModuleTheory.IwahoriCosetCrossSection

variable {𝒢 : Type} [Group 𝒢] {K Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢}

def IsDoubleCosetTransversal₂ (K : Subgroup 𝒢) (t : 𝒢) (R : Finset 𝒢) : Prop :=
  (∀ x ∈ R, ∃ k ∈ K, ∃ k' ∈ K, x = k * t * k') ∧ ∀ k ∈ K, ∃! x, x ∈ R ∧ x⁻¹ * (k * t) ∈ K

theorem val_distinct {t : 𝒢} {R : Finset 𝒢} (hR : IsDoubleCosetTransversal₂ K t R) {x y : 𝒢} (hx : x ∈ R) (hy : y ∈ R)
    (hxy : x⁻¹ * y ∈ K) : x = y := by
  obtain ⟨k, hk, k', hk', rfl⟩ := hR.1 x hx
  refine (hR.2 k hk).unique ⟨hx, ?_⟩ ⟨hy, ?_⟩
  · rw [show (k * t * k')⁻¹ * (k * t) = k'⁻¹ by group]; exact inv_mem hk'
  · rw [show y⁻¹ * (k * t) = ((k * t * k')⁻¹ * y)⁻¹ * k'⁻¹ by group]
    exact mul_mem (inv_mem hxy) (inv_mem hk')

theorem val_plus (h : IwahoriCosetHypotheses K Kp Km Tp) {t : 𝒢} (ht : t ∈ Tp) {R : Finset 𝒢} (hR : IsDoubleCosetTransversal₂ K t R) {x : 𝒢} (hx : x ∈ R) :
    ∃ p ∈ Kp, x⁻¹ * (p * t) ∈ K := by
  obtain ⟨k, hk, k', hk', rfl⟩ := hR.1 x hx
  obtain ⟨p, hp, e⟩ := coset_plus h ht hk
  refine ⟨p, hp, ?_⟩
  rw [show (k * t * k')⁻¹ * (p * t) = k'⁻¹ * ((k * t)⁻¹ * (p * t)) by group]
  exact mul_mem (inv_mem hk') e

theorem exists_second_factor_mul_mem (h : IwahoriCosetHypotheses K Kp Km Tp) {t' : 𝒢} (ht' : t' ∈ Tp) {R' : Finset 𝒢} (hR' : IsDoubleCosetTransversal₂ K t' R') {y : 𝒢} (hy : y ∈ R')
    {a : 𝒢} (ha : a ∈ K) : ∃ q ∈ Kp, y⁻¹ * a * q * t' ∈ K := by
  obtain ⟨k₂, hk₂, k₂', hk₂', rfl⟩ := hR'.1 y hy
  obtain ⟨q, hq, e⟩ := coset_plus h ht' (mul_mem (inv_mem ha) hk₂)
  refine ⟨q, hq, ?_⟩
  rw [show (k₂ * t' * k₂')⁻¹ * a * q * t' = k₂'⁻¹ * ((a⁻¹ * k₂ * t')⁻¹ * (q * t')) by group]
  exact mul_mem (inv_mem hk₂') e

theorem prod_cov (h : IwahoriCosetHypotheses K Kp Km Tp) {t t' : 𝒢} (ht : t ∈ Tp) (ht' : t' ∈ Tp) {R R' : Finset 𝒢} (hR : IsDoubleCosetTransversal₂ K t R)
    (hR' : IsDoubleCosetTransversal₂ K t' R') {x y : 𝒢} (hx : x ∈ R) (hy : y ∈ R') : ∃ z ∈ Kp, (x * y)⁻¹ * (z * (t * t')) ∈ K := by
  obtain ⟨p, hp, ha⟩ := val_plus h ht hR hx
  obtain ⟨q, hq, hb⟩ := exists_second_factor_mul_mem h ht' hR' hy ha
  refine ⟨p * (t * q * t⁻¹), mul_mem hp (h.cp t ht q hq), ?_⟩
  rw [show (x * y)⁻¹ * (p * (t * q * t⁻¹) * (t * t')) = y⁻¹ * (x⁻¹ * (p * t)) * q * t' by group]
  exact hb

theorem first_eq (h : IwahoriCosetHypotheses K Kp Km Tp) {t t' : 𝒢} (ht : t ∈ Tp) (ht' : t' ∈ Tp) {p₁ p₂ q₁ q₂ : 𝒢} (hp₁ : p₁ ∈ Kp)
    (hp₂ : p₂ ∈ Kp) (hq₁ : q₁ ∈ Kp) (hq₂ : q₂ ∈ Kp) (e : (p₁ * t * q₁ * t')⁻¹ * (p₂ * t * q₂ * t') ∈ K) :
    t⁻¹ * (p₁⁻¹ * p₂) * t ∈ Kp := by
  have hs : t * t' ∈ Tp := mul_mem ht ht'
  have hX : (t * q₁ * t⁻¹)⁻¹ * (p₁⁻¹ * p₂) * (t * q₂ * t⁻¹) ∈ Kp :=
    mul_mem (mul_mem (inv_mem (h.cp t ht q₁ hq₁)) (mul_mem (inv_mem hp₁) hp₂)) (h.cp t ht q₂ hq₂)
  have e' : (p₁ * t * q₁ * t')⁻¹ * (p₂ * t * q₂ * t') =
      (t * t')⁻¹ * ((t * q₁ * t⁻¹)⁻¹ * (p₁⁻¹ * p₂) * (t * q₂ * t⁻¹)) * (t * t') := by group
  rw [e'] at e
  have hw := h.cap _ hs _ hX e
  have e'' : t⁻¹ * (p₁⁻¹ * p₂) * t =
      q₁ * (t' * ((t * t')⁻¹ * ((t * q₁ * t⁻¹)⁻¹ * (p₁⁻¹ * p₂) * (t * q₂ * t⁻¹)) * (t * t')) * t'⁻¹) * q₂⁻¹ := by group
  rw [e'']
  exact mul_mem (mul_mem hq₁ (h.cp t' ht' _ hw)) (inv_mem hq₂)

theorem prod_inj (h : IwahoriCosetHypotheses K Kp Km Tp) {t t' : 𝒢} (ht : t ∈ Tp) (ht' : t' ∈ Tp) {R R' : Finset 𝒢} (hR : IsDoubleCosetTransversal₂ K t R)
    (hR' : IsDoubleCosetTransversal₂ K t' R') {x₁ x₂ y₁ y₂ : 𝒢} (hx₁ : x₁ ∈ R) (hx₂ : x₂ ∈ R) (hy₁ : y₁ ∈ R') (hy₂ : y₂ ∈ R')
    (e : (x₁ * y₁)⁻¹ * (x₂ * y₂) ∈ K) : x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨p₁, hp₁, ha₁⟩ := val_plus h ht hR hx₁
  obtain ⟨p₂, hp₂, ha₂⟩ := val_plus h ht hR hx₂
  obtain ⟨q₁, hq₁, hb₁⟩ := exists_second_factor_mul_mem h ht' hR' hy₁ ha₁
  obtain ⟨q₂, hq₂, hb₂⟩ := exists_second_factor_mul_mem h ht' hR' hy₂ ha₂
  have key : (p₁ * t * q₁ * t')⁻¹ * (p₂ * t * q₂ * t') ∈ K := by
    have e' : (p₁ * t * q₁ * t')⁻¹ * (p₂ * t * q₂ * t') =
        (y₁⁻¹ * (x₁⁻¹ * (p₁ * t)) * q₁ * t')⁻¹ * ((x₁ * y₁)⁻¹ * (x₂ * y₂)) * (y₂⁻¹ * (x₂⁻¹ * (p₂ * t)) * q₂ * t') := by
      group
    rw [e']
    exact mul_mem (mul_mem (inv_mem hb₁) e) hb₂
  have h1 := h.lp (first_eq h ht ht' hp₁ hp₂ hq₁ hq₂ key)
  have hx : x₁ = x₂ := by
    refine val_distinct hR hx₁ hx₂ ?_
    rw [show x₁⁻¹ * x₂ = (x₁⁻¹ * (p₁ * t)) * (t⁻¹ * (p₁⁻¹ * p₂) * t) * (x₂⁻¹ * (p₂ * t))⁻¹ by group]
    exact mul_mem (mul_mem ha₁ h1) (inv_mem ha₂)
  subst hx
  refine ⟨rfl, val_distinct hR' hy₁ hy₂ ?_⟩
  rwa [show (x₁ * y₁)⁻¹ * (x₁ * y₂) = y₁⁻¹ * y₂ by group] at e

theorem prod_surj {t t' : 𝒢} {R R' : Finset 𝒢} (hR : IsDoubleCosetTransversal₂ K t R) (hR' : IsDoubleCosetTransversal₂ K t' R') {k : 𝒢} (hk : k ∈ K) :
    ∃ x ∈ R, ∃ y ∈ R', (x * y)⁻¹ * (k * (t * t')) ∈ K := by
  obtain ⟨x, ⟨hx, ha⟩, -⟩ := hR.2 k hk
  obtain ⟨y, ⟨hy, hb⟩, -⟩ := hR'.2 _ ha
  refine ⟨x, hx, y, hy, ?_⟩
  rwa [show (x * y)⁻¹ * (k * (t * t')) = y⁻¹ * (x⁻¹ * (k * t) * t') by group]

def pr2 (R R' : Finset 𝒢) : Finset 𝒢 := (R ×ˢ R').image fun z => z.1 * z.2

theorem prod_val (h : IwahoriCosetHypotheses K Kp Km Tp) {t t' : 𝒢} (ht : t ∈ Tp) (ht' : t' ∈ Tp) {R R' : Finset 𝒢} (hR : IsDoubleCosetTransversal₂ K t R)
    (hR' : IsDoubleCosetTransversal₂ K t' R') : IsDoubleCosetTransversal₂ K (t * t') (pr2 R R') := by
  refine ⟨fun z hz => ?_, fun k hk => ?_⟩
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
    obtain ⟨w, hw, e⟩ := prod_cov h ht ht' hR hR' hx hy
    exact ⟨w, h.lp hw, _, inv_mem e, by group⟩
  · obtain ⟨x, hx, y, hy, e⟩ := prod_surj hR hR' hk
    refine ⟨x * y, ⟨Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩, e⟩, ?_⟩
    rintro z ⟨hz, e'⟩
    obtain ⟨⟨x', y'⟩, hxy', rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hx', hy'⟩ := Finset.mem_product.1 hxy'
    have : (x' * y')⁻¹ * (x * y) ∈ K := by
      rw [show (x' * y')⁻¹ * (x * y) = ((x' * y')⁻¹ * (k * (t * t'))) * ((x * y)⁻¹ * (k * (t * t')))⁻¹ by group]
      exact mul_mem e' (inv_mem e)
    obtain ⟨rfl, rfl⟩ := prod_inj h ht ht' hR hR' hx' hx hy' hy this
    rfl

theorem doubleCosetTransversal_mul_injOn (h : IwahoriCosetHypotheses K Kp Km Tp) {t t' : 𝒢} (ht : t ∈ Tp) (ht' : t' ∈ Tp) {R R' : Finset 𝒢} (hR : IsDoubleCosetTransversal₂ K t R)
    (hR' : IsDoubleCosetTransversal₂ K t' R') : Set.InjOn (fun z : 𝒢 × 𝒢 => z.1 * z.2) ↑(R ×ˢ R') := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ e
  obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.1 h₁
  obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.1 h₂
  have e' : (x₁ * y₁)⁻¹ * (x₂ * y₂) ∈ K := by
    simp only at e
    rw [e, inv_mul_cancel]; exact one_mem K
  obtain ⟨rfl, rfl⟩ := prod_inj h ht ht' hR hR' hx₁ hx₂ hy₁ hy₂ e'
  rfl

end PhiModuleTheory.CosetRepresentativeProduct
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.MonoidCosetRepresentatives
open PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.CosetRepresentativeProduct

variable {𝒢 : Type} [Group 𝒢] {K Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢} {Δ : Submonoid 𝒢}

def IsMonoidDoubleCosetTransversal (K : Subgroup 𝒢) (t : 𝒢) (R : Finset Δ) : Prop :=
  (∀ x ∈ R, ∃ k ∈ K, ∃ k' ∈ K, (x : 𝒢) = k * t * k') ∧ ∀ k ∈ K, ∃! x, x ∈ R ∧ (x : 𝒢)⁻¹ * (k * t) ∈ K

theorem memMap {R : Finset Δ} {x : Δ} (hx : x ∈ R) : (x : 𝒢) ∈ R.map (Function.Embedding.subtype _) :=
  Finset.mem_map_of_mem _ hx

theorem isDoubleCosetTransversal_map_subtype {t : 𝒢} {R : Finset Δ} (hR : IsMonoidDoubleCosetTransversal K t R) : IsDoubleCosetTransversal₂ K t (R.map (Function.Embedding.subtype _)) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
    exact hR.1 x hx'
  · obtain ⟨x, ⟨hx, e⟩, hu⟩ := hR.2 k hk
    refine ⟨x, ⟨memMap hx, e⟩, ?_⟩
    rintro y ⟨hy, e'⟩
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
    exact congrArg Subtype.val (hu y ⟨hy', e'⟩)

theorem distinctD {t : 𝒢} {R : Finset Δ} (hR : IsMonoidDoubleCosetTransversal K t R) {x y : Δ} (hx : x ∈ R) (hy : y ∈ R)
    (e : (x : 𝒢)⁻¹ * y ∈ K) : x = y :=
  Subtype.ext (val_distinct (isDoubleCosetTransversal_map_subtype hR) (memMap hx) (memMap hy) e)

theorem cover {t : 𝒢} {R R' : Finset Δ} (hR : IsMonoidDoubleCosetTransversal K t R) (hR' : IsMonoidDoubleCosetTransversal K t R') {x : Δ} (hx : x ∈ R) :
    ∃ y ∈ R', (x : 𝒢)⁻¹ * y ∈ K := by
  obtain ⟨k, hk, k', hk', e⟩ := hR.1 x hx
  obtain ⟨y, ⟨hy, hy'⟩, -⟩ := hR'.2 k hk
  refine ⟨y, hy, ?_⟩
  rw [e, show (k * t * k')⁻¹ * (y : 𝒢) = k'⁻¹ * ((y : 𝒢)⁻¹ * (k * t))⁻¹ by group]
  exact mul_mem (inv_mem hk') (inv_mem hy')

theorem coset_sum {V : Type} [AddCommMonoid V] (Φ : Δ → V) (hΦ : ∀ x y : Δ, (x : 𝒢)⁻¹ * y ∈ K → Φ x = Φ y)
    {t : 𝒢} {R R' : Finset Δ} (hR : IsMonoidDoubleCosetTransversal K t R) (hR' : IsMonoidDoubleCosetTransversal K t R') : ∑ x ∈ R, Φ x = ∑ x ∈ R', Φ x := by
  choose! j hj hjK using fun x (hx : x ∈ R) => cover hR hR' hx
  refine Finset.sum_bij (fun x _ => j x) (fun x hx => hj x hx) (fun x₁ h₁ x₂ h₂ e => ?_) (fun y hy => ?_)
    (fun x hx => hΦ _ _ (hjK x hx))
  · refine distinctD hR h₁ h₂ ?_
    have := mul_mem (hjK x₁ h₁) (inv_mem (hjK x₂ h₂))
    have e' : ((j x₁ : Δ) : 𝒢) = j x₂ := congrArg Subtype.val e
    rw [e', show (x₁ : 𝒢)⁻¹ * (j x₂ : 𝒢) * ((x₂ : 𝒢)⁻¹ * (j x₂ : 𝒢))⁻¹ = (x₁ : 𝒢)⁻¹ * x₂ by group] at this
    exact this
  · obtain ⟨x, hx, e⟩ := cover hR' hR hy
    refine ⟨x, hx, distinctD hR' (hj x hx) hy ?_⟩
    rw [show ((j x : Δ) : 𝒢)⁻¹ * (y : 𝒢) = ((x : 𝒢)⁻¹ * (j x : 𝒢))⁻¹ * ((y : 𝒢)⁻¹ * x)⁻¹ by group]
    exact mul_mem (inv_mem (hjK x hx)) (inv_mem e)

def representativeProducts (R R' : Finset Δ) : Finset Δ := (R ×ˢ R').image fun z => z.1 * z.2

theorem representativeProducts_inj (h : IwahoriCosetHypotheses K Kp Km Tp) {t t' : 𝒢} (ht : t ∈ Tp) (ht' : t' ∈ Tp) {R R' : Finset Δ} (hR : IsMonoidDoubleCosetTransversal K t R)
    (hR' : IsMonoidDoubleCosetTransversal K t' R') : Set.InjOn (fun z : Δ × Δ => z.1 * z.2) ↑(R ×ˢ R') := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ e
  obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.1 h₁
  obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.1 h₂
  have e₀ : (x₁ : 𝒢) * y₁ = (x₂ : 𝒢) * y₂ := by
    have := congrArg Subtype.val e
    simpa only [Submonoid.coe_mul] using this
  have e' : ((x₁ : 𝒢) * y₁)⁻¹ * ((x₂ : 𝒢) * y₂) ∈ K := by
    rw [e₀, inv_mul_cancel]; exact one_mem K
  obtain ⟨e₁, e₂⟩ := prod_inj h ht ht' (isDoubleCosetTransversal_map_subtype hR) (isDoubleCosetTransversal_map_subtype hR') (memMap hx₁) (memMap hx₂) (memMap hy₁) (memMap hy₂) e'
  exact Prod.ext (Subtype.ext e₁) (Subtype.ext e₂)

theorem representativeProducts_val (h : IwahoriCosetHypotheses K Kp Km Tp) {t t' : 𝒢} (ht : t ∈ Tp) (ht' : t' ∈ Tp) {R R' : Finset Δ} (hR : IsMonoidDoubleCosetTransversal K t R)
    (hR' : IsMonoidDoubleCosetTransversal K t' R') : IsMonoidDoubleCosetTransversal K (t * t') (representativeProducts R R') := by
  refine ⟨fun z hz => ?_, fun k hk => ?_⟩
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
    obtain ⟨w, hw, e⟩ := prod_cov h ht ht' (isDoubleCosetTransversal_map_subtype hR) (isDoubleCosetTransversal_map_subtype hR') (memMap hx) (memMap hy)
    refine ⟨w, h.lp hw, _, inv_mem e, ?_⟩
    simp only [Submonoid.coe_mul]
    group
  · obtain ⟨x, hx, y, hy, e⟩ := prod_surj (isDoubleCosetTransversal_map_subtype hR) (isDoubleCosetTransversal_map_subtype hR') hk
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
    refine ⟨x * y, ⟨Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx', hy'⟩, rfl⟩, ?_⟩, ?_⟩
    · simpa only [Submonoid.coe_mul, Function.Embedding.coe_subtype] using e
    · rintro z ⟨hz, e'⟩
      obtain ⟨⟨x', y'⟩, hxy', rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨hx'', hy''⟩ := Finset.mem_product.1 hxy'
      simp only [Submonoid.coe_mul] at e'
      have : ((x' : 𝒢) * y')⁻¹ * ((x : 𝒢) * y) ∈ K := by
        rw [show ((x' : 𝒢) * y')⁻¹ * ((x : 𝒢) * y) =
          (((x' : 𝒢) * y')⁻¹ * (k * (t * t'))) * (((x : 𝒢) * y)⁻¹ * (k * (t * t')))⁻¹ by group]
        exact mul_mem e' (inv_mem e)
      obtain ⟨e₁, e₂⟩ := prod_inj h ht ht' (isDoubleCosetTransversal_map_subtype hR) (isDoubleCosetTransversal_map_subtype hR') (memMap hx'') (memMap hx') (memMap hy'') (memMap hy') this
      exact congrArg₂ (· * ·) (Subtype.ext e₁) (Subtype.ext e₂)

theorem one_val : IsMonoidDoubleCosetTransversal K 1 ({1} : Finset Δ) := by
  refine ⟨fun x hx => ?_, fun k hk => ⟨1, ⟨Finset.mem_singleton_self _, ?_⟩, fun y hy => Finset.mem_singleton.1 hy.1⟩⟩
  · rw [Finset.mem_singleton.1 hx]
    exact ⟨1, one_mem K, 1, one_mem K, by simp⟩
  · simpa using hk

end PhiModuleTheory.MonoidCosetRepresentatives
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.HeckeSumOperator
open PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.CosetRepresentativeProduct PhiModuleTheory.MonoidCosetRepresentatives Classicality

variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} R Γ)) (M : ChangeOfWeight.FiniteCoefficientModule A P.Δ)

def heckeSum (S : Finset P.Δ) (f : 𝒢 → FX P F M) (g : 𝒢) : FX P F M := ∑ x ∈ S, fm F (M.act x) (f (g * x))

theorem heckeSum_congr_transversal (f : IndS P F M) {t : 𝒢} {S S' : Finset P.Δ} (hS : IsMonoidDoubleCosetTransversal P.K t S) (hS' : IsMonoidDoubleCosetTransversal P.K t S') (g : 𝒢) :
    heckeSum P F M S f.1 g = heckeSum P F M S' f.1 g :=
  coset_sum (fun x => fm F (M.act x) (f.1 (g * x))) (fun x y e => (induced_act_eq_of_coset P F M f g x y e).symm) hS hS'

theorem heckeSum_representativeProducts (S S' : Finset P.Δ) (f : 𝒢 → FX P F M) (g : 𝒢)
    (hinj : Set.InjOn (fun z : P.Δ × P.Δ => z.1 * z.2) ↑(S ×ˢ S')) :
    heckeSum P F M (representativeProducts S S') f g = heckeSum P F M S (heckeSum P F M S' f) g := by
  unfold heckeSum representativeProducts
  rw [Finset.sum_image hinj, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul]
  simp only [Submonoid.coe_mul, mul_assoc]

theorem functorMap_id_apply₂ {X : Type} [AddCommGroup X] [Module A X] (v : (F.obj (ModuleCat.of A X)).V) :
    fm F (LinearMap.id : X →ₗ[A] X) v = v := by
  unfold fm
  rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

theorem heckeSum_singleton_one (f : 𝒢 → FX P F M) (g : 𝒢) : heckeSum P F M {1} f g = f g := by
  unfold heckeSum
  rw [Finset.sum_singleton, map_one, Submonoid.coe_one, mul_one, Module.End.one_eq_id]
  exact functorMap_id_apply₂ F _

def tprod (l : List σ) : 𝒢 := (l.map fun b => (P.t b : 𝒢)).prod

def repList : List σ → Finset P.Δ
  | [] => {1}
  | b :: l => representativeProducts (P.rep b) (repList l)

theorem rep_val (b : σ) : IsMonoidDoubleCosetTransversal P.K (P.t b : 𝒢) (P.rep b) := ⟨P.dc b, P.uniq b⟩

variable {Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢}

theorem repList_isMonoidDoubleCosetTransversal (h : IwahoriCosetHypotheses P.K Kp Km Tp) (ht : ∀ a, (P.t a : 𝒢) ∈ Tp) :
    ∀ l : List σ, IsMonoidDoubleCosetTransversal P.K (tprod P l) (repList P l) ∧ tprod P l ∈ Tp
  | [] => ⟨one_val, one_mem Tp⟩
  | b :: l => by
    obtain ⟨h1, h2⟩ := repList_isMonoidDoubleCosetTransversal h ht l
    have e : tprod P (b :: l) = (P.t b : 𝒢) * tprod P l := by simp [tprod]
    rw [e]
    exact ⟨representativeProducts_val h (ht b) h2 (rep_val P b) h1, mul_mem (ht b) h2⟩

theorem heckeSum_repList_eq_prod (h : IwahoriCosetHypotheses P.K Kp Km Tp) (ht : ∀ a, (P.t a : 𝒢) ∈ Tp) (f : IndS P F M) :
    ∀ (l : List σ) (g : 𝒢), heckeSum P F M (repList P l) f.1 g = (((l.map (indU P F M)).prod) f).1 g
  | [], g => by
    show heckeSum P F M {1} f.1 g = _
    rw [heckeSum_singleton_one]
    rfl
  | b :: l, g => by
    obtain ⟨h1, h2⟩ := repList_isMonoidDoubleCosetTransversal P h ht l
    show heckeSum P F M (representativeProducts (P.rep b) (repList P l)) f.1 g = _
    rw [heckeSum_representativeProducts P F M _ _ _ _ (representativeProducts_inj h (ht b) h2 (rep_val P b) h1), List.map_cons, List.prod_cons,
      Module.End.mul_apply]
    have e : heckeSum P F M (repList P l) f.1 = (((l.map (indU P F M)).prod) f).1 := funext (heckeSum_repList_eq_prod h ht f l)
    rw [e]
    rfl

end PhiModuleTheory.HeckeSumOperator
end
end
section

open scoped Classical
open MvPolynomial

noncomputable section
namespace PhiModuleTheory.TwistedRestrictionBijection
open PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.CosetRepresentativeProduct PhiModuleTheory.MonoidCosetRepresentatives PhiModuleTheory.HeckeSumOperator Classicality ChangeOfWeight

theorem mono_list {S σ : Type} [CommRing S] (c : S) :
    ∀ l : List σ, monomial (Multiset.toFinsupp (l : Multiset σ)) c = C c * (l.map X).prod
  | [] => by
    rw [Multiset.coe_nil, Multiset.toFinsupp_zero, List.map_nil, List.prod_nil, mul_one]
    exact MvPolynomial.C_apply.symm
  | b :: l => by
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
      monomial_single_add, mono_list c l, pow_one, List.map_cons, List.prod_cons]
    ring

variable {A Γ 𝒢 σ σ' : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (P' : HeckeMonoidDatum Γ 𝒢 σ') (φ : P'.Δ →* P.Δ) (χ : P'.Δ →* A)
  (M : ProfiniteCoefficientModule A P.Δ)

abbrev twRes : ProfiniteCoefficientModule A P'.Δ := twP χ (resP φ M)

theorem act_tw (i : ℕ) (x : P'.Δ) (v : M.X ⧸ M.F i) :
    ((twRes P P' φ χ M).q i).act x v = χ x • (M.q i).act (φ x) v := by
  induction v using Submodule.Quotient.induction_on
  rfl

theorem fm_eq_smul_of_eq_smul (n : ℕ) {X : Type} [AddCommGroup X] [Module A X] (L L' : X →ₗ[A] X) (c : A)
    (hL : ∀ v, L v = c • L' v) (w : ((𝒳.F n).obj (ModuleCat.of A X)).V) :
    fm (𝒳.F n) L w = 𝒳.s n c • fm (𝒳.F n) L' w := by
  have e : L = (c • LinearMap.id) ∘ₗ L' := LinearMap.ext hL
  rw [e, ← functorMap_comp₂, 𝒳.smul]

theorem fm_twRes_act (n i : ℕ) (x : P'.Δ) (w : FX P (𝒳.F n) (M.q i)) :
    fm (𝒳.F n) (((twRes P P' φ χ M).q i).act x) w = 𝒳.s n (χ x) • fm (𝒳.F n) ((M.q i).act (φ x)) w :=
  fm_eq_smul_of_eq_smul 𝒳 n (X := (M.q i).X) _ _ _ (act_tw P P' φ χ M i x) w

theorem functorMap_congr₂ {Rr : Type} [CommRing Rr] (F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} Rr Γ)) {X : Type}
    [AddCommGroup X] [Module A X] (L L' : X →ₗ[A] X) (hL : ∀ v, L v = L' v) (w : (F.obj (ModuleCat.of A X)).V) :
    fm F L w = fm F L' w := by
  rw [LinearMap.ext hL]

variable {P P' φ χ}

theorem mem_level_of_level_eq (hK : P'.K = P.K) {k : 𝒢} (hk : k ∈ P.K) : k ∈ P'.K := by rw [hK]; exact hk
theorem mem_level_of_level_eq_symm (hK : P'.K = P.K) {k : 𝒢} (hk : k ∈ P'.K) : k ∈ P.K := by rw [← hK]; exact hk

theorem act_K (hφ : ∀ δ, (φ δ : 𝒢) = δ) (hχ : ∀ δ : P'.Δ, (δ : 𝒢) ∈ P.K → χ δ = 1) (i : ℕ) (k : 𝒢) (hk : k ∈ P.K)
    (hk' : k ∈ P'.K) (v : M.X ⧸ M.F i) :
    ((twRes P P' φ χ M).q i).act ⟨k, P'.le k hk'⟩ v = (M.q i).act ⟨k, P.le k hk⟩ v := by
  rw [act_tw, hχ _ hk, one_smul, show φ ⟨k, P'.le k hk'⟩ = ⟨k, P.le k hk⟩ from Subtype.ext (hφ _)]

variable (hK : P'.K = P.K) (hφ : ∀ δ, (φ δ : 𝒢) = δ) (hχ : ∀ δ : P'.Δ, (δ : 𝒢) ∈ P.K → χ δ = 1)

def uFun (n i : ℕ) (f : IndS P' (𝒳.F n) ((twRes P P' φ χ M).q i)) : IndS P (𝒳.F n) (M.q i) :=
  ⟨f.1, fun k hk g => (functorMap_congr₂ (𝒳.F n) (X := (M.q i).X) _ _ (act_K M hφ hχ i k hk (mem_level_of_level_eq hK hk)) _).symm.trans
    (f.2 k (mem_level_of_level_eq hK hk) g)⟩

theorem twistComparison_bijective (n i : ℕ) : Function.Bijective (uFun 𝒳 M hK hφ hχ n i) := by
  refine ⟨fun f f' e => ?_, fun f => ?_⟩
  · have e' := congrArg Subtype.val e
    exact Subtype.ext e'
  refine ⟨⟨f.1, fun k hk g => ?_⟩, rfl⟩
  exact (functorMap_congr₂ (𝒳.F n) (X := (M.q i).X) _ _ (act_K M hφ hχ i k (mem_level_of_level_eq_symm hK hk) hk) _).trans (f.2 k (mem_level_of_level_eq_symm hK hk) g)

end PhiModuleTheory.TwistedRestrictionBijection
end
end
section

open scoped Classical
open MvPolynomial

noncomputable section
namespace PhiModuleTheory.InducedModuleActionComparison
open PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.CosetRepresentativeProduct PhiModuleTheory.MonoidCosetRepresentatives PhiModuleTheory.HeckeSumOperator PhiModuleTheory.TwistedRestrictionBijection Classicality ChangeOfWeight

variable {A Γ 𝒢 σ σ' : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) {P : HeckeMonoidDatum Γ 𝒢 σ} {P' : HeckeMonoidDatum Γ 𝒢 σ'} {φ : P'.Δ →* P.Δ} {χ : P'.Δ →* A}
  (M : ProfiniteCoefficientModule A P.Δ) (hK : P'.K = P.K) (hφ : ∀ δ, (φ δ : 𝒢) = δ) (hχ : ∀ δ : P'.Δ, (δ : 𝒢) ∈ P.K → χ δ = 1)
  {Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢}

include hK hχ in
theorem chi_rep (a : σ') (x : P'.Δ) (hx : x ∈ P'.rep a) : χ x = χ (P'.t a) := by
  obtain ⟨k, hk, k', hk', e⟩ := P'.dc a x hx
  have e' : x = ⟨k, P'.le k hk⟩ * P'.t a * ⟨k', P'.le k' hk'⟩ := Subtype.ext (by simpa using e)
  rw [e', map_mul, map_mul, hχ ⟨k, P'.le k hk⟩ (mem_level_of_level_eq_symm hK hk), hχ ⟨k', P'.le k' hk'⟩ (mem_level_of_level_eq_symm hK hk'), one_mul, mul_one]

include hK hφ in
theorem image_val (a : σ') {t : 𝒢} (hta : (P'.t a : 𝒢) = t) : IsMonoidDoubleCosetTransversal P.K t ((P'.rep a).image φ) := by
  subst hta
  refine ⟨fun y hy => ?_, fun k hk => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k, hk, k', hk', e⟩ := P'.dc a x hx
    exact ⟨k, mem_level_of_level_eq_symm hK hk, k', mem_level_of_level_eq_symm hK hk', by rw [hφ, e]⟩
  · obtain ⟨x, ⟨hx, e⟩, hu⟩ := P'.uniq a k (mem_level_of_level_eq hK hk)
    refine ⟨φ x, ⟨Finset.mem_image_of_mem _ hx, ?_⟩, ?_⟩
    · rw [hφ]; exact mem_level_of_level_eq_symm hK e
    · rintro y ⟨hy, e'⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy
      rw [hφ] at e'
      rw [hu x' ⟨hx', mem_level_of_level_eq hK e'⟩]

include hK hφ hχ in
theorem twistComparison_heckeOperator_apply (h : IwahoriCosetHypotheses P.K Kp Km Tp) (ht : ∀ b, (P.t b : 𝒢) ∈ Tp) (a : σ') (l : List σ) (hta : (P'.t a : 𝒢) = tprod P l)
    (n i : ℕ) (f : IndS P' (𝒳.F n) ((twRes P P' φ χ M).q i)) (g : 𝒢) :
    (uFun 𝒳 M hK hφ hχ n i (indU P' (𝒳.F n) ((twRes P P' φ χ M).q i) a f)).1 g =
      𝒳.s n (χ (P'.t a)) • (((l.map (indU P (𝒳.F n) (M.q i))).prod) (uFun 𝒳 M hK hφ hχ n i f)).1 g := by
  have hinj : Set.InjOn φ ↑(P'.rep a) := fun x _ y _ e => Subtype.ext (by rw [← hφ x, ← hφ y, e])
  calc (uFun 𝒳 M hK hφ hχ n i (indU P' (𝒳.F n) ((twRes P P' φ χ M).q i) a f)).1 g
      = (∑ x ∈ P'.rep a, fm (𝒳.F n) (((twRes P P' φ χ M).q i).act x) (f.1 (g * x)) : FX P (𝒳.F n) (M.q i)) := rfl
    _ = ∑ x ∈ P'.rep a, 𝒳.s n (χ (P'.t a)) •
          fm (𝒳.F n) ((M.q i).act (φ x)) ((uFun 𝒳 M hK hφ hχ n i f).1 (g * (φ x : 𝒢))) :=
        Finset.sum_congr rfl fun x hx => (fm_twRes_act 𝒳 P P' φ χ M n i x (f.1 (g * x))).trans
          (by rw [chi_rep hK hχ a x hx, hφ]; rfl)
    _ = 𝒳.s n (χ (P'.t a)) • heckeSum P (𝒳.F n) (M.q i) ((P'.rep a).image φ) (uFun 𝒳 M hK hφ hχ n i f).1 g := by
        rw [← Finset.smul_sum]; unfold heckeSum; rw [Finset.sum_image hinj]
    _ = 𝒳.s n (χ (P'.t a)) • heckeSum P (𝒳.F n) (M.q i) (repList P l) (uFun 𝒳 M hK hφ hχ n i f).1 g := by
        rw [heckeSum_congr_transversal P _ _ (uFun 𝒳 M hK hφ hχ n i f) (image_val hK hφ a hta) (repList_isMonoidDoubleCosetTransversal P h ht l).1 g]
    _ = _ := by rw [heckeSum_repList_eq_prod P _ _ h ht (uFun 𝒳 M hK hφ hχ n i f) l g]

omit [Group Γ] in
theorem indA_C {Rr : Type} [CommRing Rr] {Γ' : Type} [Group Γ'] (Q : HeckeMonoidDatum Γ' 𝒢 σ)
    (F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} Rr Γ')) (N : FiniteCoefficientModule A Q.Δ) (c : Rr) (w : IndS Q F N) :
    indA Q F N (C c) w = c • w := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl

omit [Group Γ] in
theorem indA_list {Rr : Type} [CommRing Rr] {Γ' : Type} [Group Γ'] (Q : HeckeMonoidDatum Γ' 𝒢 σ)
    (F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} Rr Γ')) (N : FiniteCoefficientModule A Q.Δ) (l : List σ) :
    indA Q F N (l.map X).prod = (l.map (indU Q F N)).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun b _ => indA_X Q F N b)

include hK hφ hχ in
theorem twistComparison_heckeOperator_eq_action (h : IwahoriCosetHypotheses P.K Kp Km Tp) (ht : ∀ b, (P.t b : 𝒢) ∈ Tp) (m : σ' → σ →₀ ℕ)
    (hm : ∀ a, ∃ l : List σ, Multiset.toFinsupp (l : Multiset σ) = m a ∧ (P'.t a : 𝒢) = (l.map fun b => (P.t b : 𝒢)).prod)
    (n i : ℕ) (a : σ') (f : IndS P' (𝒳.F n) ((twRes P P' φ χ M).q i)) :
    uFun 𝒳 M hK hφ hχ n i (indU P' (𝒳.F n) ((twRes P P' φ χ M).q i) a f) =
      indA P (𝒳.F n) (M.q i) (monomialSubstitution₂ 𝒳 (fun a => χ (P'.t a)) m n (X a)) (uFun 𝒳 M hK hφ hχ n i f) := by
  obtain ⟨l, hl, hta⟩ := hm a
  have e : monomialSubstitution₂ 𝒳 (fun a => χ (P'.t a)) m n (X a) = monomial (m a) (𝒳.s n (χ (P'.t a))) := by
    unfold monomialSubstitution₂
    rw [eval₂Hom_X']
  rw [e, ← hl, mono_list, map_mul, Module.End.mul_apply, indA_list, indA_C]
  exact Subtype.ext (funext fun g => twistComparison_heckeOperator_apply 𝒳 M hK hφ hχ h ht a l hta n i f g)

end PhiModuleTheory.InducedModuleActionComparison
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

noncomputable section
namespace PhiModuleTheory.AdicSeparatedExtensionality
section sepr
variable {B : Type} [CommRing B] [IsLocalRing B]

theorem sep_zero {p x : B} (hH : IsHausdorff (maximalIdeal B) B) (hp : p ∈ maximalIdeal B)
    (h : ∀ r : ℕ, p ^ r ∣ x) : x = 0 := by
  refine hH.haus x fun n => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨c, hc⟩ := h n
  rw [hc]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n)

theorem sep_eq {p x y : B} (hH : IsHausdorff (maximalIdeal B) B) (hp : p ∈ maximalIdeal B)
    (h : ∀ r : ℕ, p ^ r ∣ x - y) : x = y :=
  sub_eq_zero.mp (sep_zero hH hp h)
end sepr
end PhiModuleTheory.AdicSeparatedExtensionality

namespace PhiModuleTheory.AdicSeparatedExtensionality
section ball
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}

def ball (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) (S : Set Mo) (n : ℕ) : Finset S :=
  ((𝔞.fin n).preimage Subtype.val_injective.injOn).toFinset

theorem mem_ball (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) {S : Set Mo} {n : ℕ} {l : S} :
    l ∈ ball 𝔞 S n ↔ deg l ≤ n := by
  simp [ball]

theorem dvd_far (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) (δ : Δ) {j l : Mo} {r : ℕ} (h : ¬ deg l ≤ deg j + C * r) :
    ϖ ^ r ∣ 𝔞.a δ j l := 𝔞.bnd δ j l r (by omega)

theorem sum_sub_ball (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (δ : Δ) {S : Set Mo} (j : S) (r : ℕ)
    (μ : S → B) (T : Finset S) (hT : ∀ l : S, deg l ≤ deg j + C * r → l ∈ T) :
    f ϖ ^ r ∣ ∑ l ∈ T, f (𝔞.a δ j l) * μ l - ∑ l ∈ ball 𝔞 S (deg j + C * r), f (𝔞.a δ j l) * μ l := by
  have hsub : ball 𝔞 S (deg j + C * r) ⊆ T := fun l hl => hT l ((mem_ball 𝔞).1 hl)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Finset.dvd_sum fun l hl => ?_
  have : ¬ deg l ≤ deg j + C * r := fun h => (Finset.mem_sdiff.1 hl).2 ((mem_ball 𝔞).2 h)
  obtain ⟨c, hc⟩ := dvd_far 𝔞 δ this
  exact ⟨f c * μ l, by rw [hc, map_mul, map_pow]; ring⟩

theorem sum_sub_sum (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (δ : Δ) {S : Set Mo} (j : S) (r : ℕ)
    (μ : S → B) (T T' : Finset S) (hT : ∀ l : S, deg l ≤ deg j + C * r → l ∈ T)
    (hT' : ∀ l : S, deg l ≤ deg j + C * r → l ∈ T') :
    f ϖ ^ r ∣ ∑ l ∈ T, f (𝔞.a δ j l) * μ l - ∑ l ∈ T', f (𝔞.a δ j l) * μ l := by
  have := dvd_sub (sum_sub_ball 𝔞 f δ j r μ T hT) (sum_sub_ball 𝔞 f δ j r μ T' hT')
  rwa [sub_sub_sub_cancel_right] at this
end ball

section mono
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ}
  {C : ℕ} {𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {S : Set Mo} {M : ProfiniteCoefficientModule B Δ}

def coord (h : Classicality.IsMono 𝔞 f S M) : M.X ≃ₗ[B] (S → B) := h.choose

theorem mem_F (h : Classicality.IsMono 𝔞 f S M) {i : ℕ} {μ : M.X} :
    μ ∈ M.F i ↔ ∀ j : S, coord h μ j ∈ maximalIdeal B ^ ((i - deg j) / C) := h.choose_spec.1 i μ

theorem act_dvd (h : Classicality.IsMono 𝔞 f S M) (δ : Δ) (μ : M.X) (j : S) (r : ℕ) (T : Finset S)
    (hT : ∀ l : S, deg l ≤ deg j + C * r → l ∈ T) :
    f ϖ ^ r ∣ coord h (M.act δ μ) j - ∑ l ∈ T, f (𝔞.a δ j l) * coord h μ l :=
  h.choose_spec.2 δ μ j r T hT

theorem act_dvd_ball (h : Classicality.IsMono 𝔞 f S M) (δ : Δ) (μ : M.X) (j : S) (r : ℕ) :
    f ϖ ^ r ∣ coord h (M.act δ μ) j - ∑ l ∈ ball 𝔞 S (deg j + C * r), f (𝔞.a δ j l) * coord h μ l :=
  act_dvd h δ μ j r _ fun _ hl => (mem_ball 𝔞).2 hl

theorem ext_dvd (hH : IsHausdorff (maximalIdeal B) B) (hp : f ϖ ∈ maximalIdeal B) (h : Classicality.IsMono 𝔞 f S M)
    {v w : M.X} (hvw : ∀ (j : S) (r : ℕ), f ϖ ^ r ∣ coord h v j - coord h w j) : v = w :=
  (coord h).injective (funext fun j => sep_eq hH hp (hvw j))

theorem act_eq (hH : IsHausdorff (maximalIdeal B) B) (hp : f ϖ ∈ maximalIdeal B) (h : Classicality.IsMono 𝔞 f S M)
    {δ : Δ} {μ w : M.X} (hw : ∀ (j : S) (r : ℕ), ∃ T : Finset S, (∀ l : S, deg l ≤ deg j + C * r → l ∈ T) ∧
      f ϖ ^ r ∣ coord h w j - ∑ l ∈ T, f (𝔞.a δ j l) * coord h μ l) : M.act δ μ = w := by
  refine ext_dvd hH hp h fun j r => ?_
  obtain ⟨T, hT, hd⟩ := hw j r
  have := dvd_sub (act_dvd h δ μ j r T hT) hd
  rwa [sub_sub_sub_cancel_right] at this

theorem act_eq' (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (h : Classicality.IsMono 𝔞 f S M)
    {δ : Δ} {μ w : M.X} (hw : ∀ (j : S) (r : ℕ), ∃ T : Finset S, (∀ l : S, deg l ≤ deg j + C * r → l ∈ T) ∧
      f ϖ ^ r ∣ coord h w j - ∑ l ∈ T, f (𝔞.a δ j l) * coord h μ l) : M.act δ μ = w :=
  act_eq hB.cpl.toIsHausdorff hB.mem h hw

theorem ext_dvd' (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (h : Classicality.IsMono 𝔞 f S M)
    {v w : M.X} (hvw : ∀ (j : S) (r : ℕ), f ϖ ^ r ∣ coord h v j - coord h w j) : v = w :=
  ext_dvd hB.cpl.toIsHausdorff hB.mem h hvw
end mono
end PhiModuleTheory.AdicSeparatedExtensionality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

set_option linter.unusedVariables false

noncomputable section
namespace PhiModuleTheory.PowerDivisibilityVanishing
variable {B : Type} [CommRing B] [IsLocalRing B]

theorem zero_of_pow (hH : IsHausdorff (maximalIdeal B) B) {y : B} (h : ∀ n : ℕ, y ∈ maximalIdeal B ^ n) :
    y = 0 := by
  refine hH.haus y fun n => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  exact h n

theorem pow_div_le (i d C : ℕ) : maximalIdeal B ^ i ≤ maximalIdeal B ^ ((i - d) / C) :=
  Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
end PhiModuleTheory.PowerDivisibilityVanishing

namespace Classicality
open PhiModuleTheory.PowerDivisibilityVanishing

theorem monoA2 : T.ForallMonoidMatrices fun B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f =>
    ∀ S M M', IsMono 𝔞 f S M → IsMono 𝔞 f S M' → FilteredModuleIsomorphic M M' := by
  intro B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f hB S M M' h h'
  let E : M.X ≃ₗ[B] M'.X := (coord h).trans (coord h').symm
  have hE : ∀ v, coord h' (E v) = coord h v := fun v => by simp [E]
  have hE' : ∀ w, coord h (E.symm w) = coord h' w := fun w => by simp [E]
  refine ⟨E, fun δ v => ?_, fun i => ?_⟩
  · symm
    refine act_eq' hB h' fun j r => ⟨ball 𝔞 S (deg j + C * r), fun _ hl => (mem_ball 𝔞).2 hl, ?_⟩
    simp only [hE]
    exact act_dvd_ball h δ v j r
  · ext w
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_F h, mem_F h']
    simp only [LinearEquiv.coe_coe, hE']

theorem monoA3 : T.ForallMonoidMatrices fun B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f =>
    ∀ S M, IsMono 𝔞 f S M → IsTopologicallyNilpotentOn (maximalIdeal B) M ∧
      ∀ x : B, (∀ i, ∃ k, ∀ y, x * y ∈ maximalIdeal B ^ k → y ∈ maximalIdeal B ^ i) →
        IsContinuouslyRegular M x ∧ ∀ v : M.X, x • v = 0 → v = 0 := by
  intro B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f hB S M h
  refine ⟨fun i => ⟨i, Submodule.smul_le.2 fun b hb v _ => (mem_F h).2 fun j => ?_⟩, fun x hx => ⟨fun i => ?_, fun v hv => ?_⟩⟩
  · rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact pow_div_le i (deg j) C (Ideal.mul_mem_right _ _ hb)
  · obtain ⟨K, hK⟩ := hx i
    refine ⟨i + C * K, fun v hv => (mem_F h).2 fun j => ?_⟩
    have hv := (mem_F h).1 hv j
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hv
    by_cases hj : deg j ≤ i
    · have hle : K ≤ (i + C * K - deg j) / C :=
        (Nat.le_div_iff_mul_le 𝔞.pos).2 (by rw [mul_comm]; omega)
      exact pow_div_le i (deg j) C (hK _ (Ideal.pow_le_pow_right hle hv))
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  · refine (coord h).injective (funext fun j => ?_)
    rw [map_zero, Pi.zero_apply]
    refine zero_of_pow hB.cpl.toIsHausdorff fun n => ?_
    obtain ⟨K, hK⟩ := hx n
    refine hK _ ?_
    have := congrFun (congrArg (coord h) hv) j
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply] at this
    rw [this]
    exact Ideal.zero_mem _
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory.LimitMonoidAction
section lim
variable {B : Type} [CommRing B] [IsLocalRing B]

theorem dvd_closed (hnoe : IsNoetherianRing B) {x y : B}
    (h : ∀ n : ℕ, ∃ a ∈ maximalIdeal B ^ n, y ∣ x - a) : y ∣ x := by
  have key := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := B ⧸ Ideal.span {y})
    (maximalIdeal B) (Ideal.IsMaximal.ne_top inferInstance)
  have hx : Ideal.Quotient.mk (Ideal.span {y}) x ∈
      (⨅ n : ℕ, maximalIdeal B ^ n • ⊤ : Submodule B (B ⧸ Ideal.span {y})) := by
    refine Submodule.mem_iInf _ |>.2 fun n => ?_
    obtain ⟨a, ha, hd⟩ := h n
    have e1 : Ideal.Quotient.mk (Ideal.span {y}) x = Ideal.Quotient.mk (Ideal.span {y}) a :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hd)
    have e2 : Ideal.Quotient.mk (Ideal.span {y}) a = a • (1 : B ⧸ Ideal.span {y}) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [e1, e2]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  rw [key, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact Ideal.mem_span_singleton.1 hx

theorem lim_ex {p : B} (hB : Classicality.CompleteLocalCoefficient B p) (s : ℕ → B) (hs : ∀ m n : ℕ, m ≤ n → p ^ m ∣ s n - s m) :
    ∃ L, ∀ r : ℕ, p ^ r ∣ L - s r := by
  have hpm : ∀ m : ℕ, p ^ m ∈ maximalIdeal B ^ m := fun m => Ideal.pow_mem_pow hB.mem m
  obtain ⟨L, hL⟩ := hB.cpl.toIsPrecomplete.prec (f := s) fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨c, hc⟩ := hs m n hmn
    rw [← neg_sub, hc]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (hpm m))
  refine ⟨L, fun r => dvd_closed hB.noe fun n => ⟨L - s (max n r), ?_, ?_⟩⟩
  · have := hL (max n r)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    rw [← neg_sub]
    exact Ideal.pow_le_pow_right (le_max_left n r) ((Ideal.neg_mem_iff _).2 this)
  · rw [sub_sub_sub_cancel_left]
    exact hs r (max n r) (le_max_right n r)
end lim
end PhiModuleTheory.LimitMonoidAction

namespace PhiModuleTheory.LimitMonoidAction
section act
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ}
  {C : ℕ} (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B)

def psum (δ : Δ) (μ : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) (r : ℕ) : B :=
  ∑ l ∈ ball 𝔞 Set.univ (deg j + C * r), f (𝔞.a δ j l) * μ l

theorem psum_cau (δ : Δ) (μ : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) :
    ∀ m n : ℕ, m ≤ n → f ϖ ^ m ∣ psum 𝔞 f δ μ j n - psum 𝔞 f δ μ j m := fun m n h =>
  sum_sub_ball 𝔞 f δ j m μ _ fun l hl => (mem_ball 𝔞).2 (hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C h) _))

def limitAction (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (δ : Δ) (μ : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) : B :=
  (lim_ex hB (psum 𝔞 f δ μ j) (psum_cau 𝔞 f δ μ j)).choose

variable {𝔞 f}
theorem pow_dvd_actv_sub_psum (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (δ : Δ) (μ : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) (r : ℕ) :
    f ϖ ^ r ∣ limitAction 𝔞 f hB δ μ j - psum 𝔞 f δ μ j r :=
  (lim_ex hB (psum 𝔞 f δ μ j) (psum_cau 𝔞 f δ μ j)).choose_spec r

theorem eq_actv_of_pow_dvd_sub_psum (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) {δ : Δ} {μ : ↥(Set.univ : Set Mo) → B} {j : (Set.univ : Set Mo)} {w : B}
    (hw : ∀ r : ℕ, f ϖ ^ r ∣ w - psum 𝔞 f δ μ j r) : w = limitAction 𝔞 f hB δ μ j :=
  sep_eq hB.cpl.toIsHausdorff hB.mem fun r => by
    have := dvd_sub (hw r) (pow_dvd_actv_sub_psum (𝔞 := 𝔞) hB δ μ j r)
    rwa [sub_sub_sub_cancel_right] at this

theorem pow_dvd_actv_sub_sum (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (δ : Δ) (μ : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) (r : ℕ)
    (T : Finset (Set.univ : Set Mo)) (hT : ∀ l : (Set.univ : Set Mo), deg l ≤ deg j + C * r → l ∈ T) :
    f ϖ ^ r ∣ limitAction 𝔞 f hB δ μ j - ∑ l ∈ T, f (𝔞.a δ j l) * μ l := by
  have h1 := pow_dvd_actv_sub_psum (𝔞 := 𝔞) hB δ μ j r
  unfold psum at h1
  have := dvd_sub h1 (sum_sub_ball 𝔞 f δ j r μ T hT)
  rwa [sub_sub_sub_cancel_right] at this

theorem actv_map_add (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (δ : Δ) (μ ν : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) :
    limitAction 𝔞 f hB δ (μ + ν) j = limitAction 𝔞 f hB δ μ j + limitAction 𝔞 f hB δ ν j := by
  refine (eq_actv_of_pow_dvd_sub_psum hB fun r => ?_).symm
  have e : psum 𝔞 f δ (μ + ν) j r = psum 𝔞 f δ μ j r + psum 𝔞 f δ ν j r := by
    simp only [psum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [e, add_sub_add_comm]
  exact dvd_add (pow_dvd_actv_sub_psum hB δ μ j r) (pow_dvd_actv_sub_psum hB δ ν j r)

theorem actv_map_smul (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (δ : Δ) (b : B) (μ : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) :
    limitAction 𝔞 f hB δ (b • μ) j = b * limitAction 𝔞 f hB δ μ j := by
  refine (eq_actv_of_pow_dvd_sub_psum hB fun r => ?_).symm
  have e : psum 𝔞 f δ (b • μ) j r = b * psum 𝔞 f δ μ j r := by
    simp only [psum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  rw [e, ← mul_sub]
  exact Dvd.dvd.mul_left (pow_dvd_actv_sub_psum hB δ μ j r) b

theorem psum_one (μ : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) (r : ℕ) : psum 𝔞 f 1 μ j r = μ j := by
  unfold psum
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [𝔞.one, if_neg (fun h => hl (Subtype.ext h).symm), map_zero, zero_mul])
    (fun hj => absurd ((mem_ball 𝔞).2 (Nat.le_add_right _ _)) hj), 𝔞.one, if_pos rfl, map_one, one_mul]

theorem actv_one_apply (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (μ : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) :
    limitAction 𝔞 f hB 1 μ j = μ j :=
  (eq_actv_of_pow_dvd_sub_psum hB fun r => by rw [psum_one, sub_self]; exact dvd_zero _).symm
end act
end PhiModuleTheory.LimitMonoidAction

namespace PhiModuleTheory.LimitMonoidAction
section mul
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ}
  {C : ℕ} (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B)

theorem actv_mul_apply (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (δ δ' : Δ) (μ : ↥(Set.univ : Set Mo) → B) (j : (Set.univ : Set Mo)) :
    limitAction 𝔞 f hB (δ * δ') μ j = limitAction 𝔞 f hB δ (limitAction 𝔞 f hB δ' μ) j := by
  refine (eq_actv_of_pow_dvd_sub_psum hB fun r => ?_).symm
  set ν := limitAction 𝔞 f hB δ' μ
  set T := ball 𝔞 Set.univ (deg j + C * r)
  set T' := ball 𝔞 Set.univ (deg j + C * r + C * r)
  have h1 : f ϖ ^ r ∣ limitAction 𝔞 f hB δ ν j - ∑ l ∈ T, f (𝔞.a δ j l) * ν l :=
    pow_dvd_actv_sub_sum hB δ ν j r T fun l hl => (mem_ball 𝔞).2 hl
  have h2 : f ϖ ^ r ∣ ∑ l ∈ T, f (𝔞.a δ j l) * ν l -
      ∑ l ∈ T, f (𝔞.a δ j l) * ∑ l' ∈ T', f (𝔞.a δ' l l') * μ l' := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l hl => ?_
    rw [← mul_sub]
    refine Dvd.dvd.mul_left (pow_dvd_actv_sub_sum hB δ' μ l r T' fun l' hl' => (mem_ball 𝔞).2 ?_) _
    have := (mem_ball 𝔞).1 hl
    omega
  have h3 : f ϖ ^ r ∣ ∑ l' ∈ T', f (𝔞.a (δ * δ') j l') * μ l' -
      ∑ l ∈ T, f (𝔞.a δ j l) * ∑ l' ∈ T', f (𝔞.a δ' l l') * μ l' := by
    have e : ∑ l ∈ T, f (𝔞.a δ j l) * ∑ l' ∈ T', f (𝔞.a δ' l l') * μ l' =
        ∑ l' ∈ T', (∑ l ∈ T, f (𝔞.a δ j l) * f (𝔞.a δ' l l')) * μ l' := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [e, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l' _ => ?_
    rw [← sub_mul]
    refine Dvd.dvd.mul_right ?_ _
    have hm := map_dvd f (𝔞.mul δ δ' j l' r (T.map (Function.Embedding.subtype _))
      fun l hl => Finset.mem_map.2 ⟨⟨l, Set.mem_univ l⟩, (mem_ball 𝔞).2 hl, rfl⟩)
    simpa only [map_sub, map_sum, Finset.sum_map, map_mul, map_pow, Function.Embedding.coe_subtype] using hm
  have h4 : f ϖ ^ r ∣ ∑ l' ∈ T', f (𝔞.a (δ * δ') j l') * μ l' - psum 𝔞 f (δ * δ') μ j r :=
    sum_sub_ball 𝔞 f (δ * δ') j r μ T' fun l hl => (mem_ball 𝔞).2 (by omega)
  have e : limitAction 𝔞 f hB δ ν j - psum 𝔞 f (δ * δ') μ j r =
      (limitAction 𝔞 f hB δ ν j - ∑ l ∈ T, f (𝔞.a δ j l) * ν l) +
      (∑ l ∈ T, f (𝔞.a δ j l) * ν l - ∑ l ∈ T, f (𝔞.a δ j l) * ∑ l' ∈ T', f (𝔞.a δ' l l') * μ l') -
      (∑ l' ∈ T', f (𝔞.a (δ * δ') j l') * μ l' -
        ∑ l ∈ T, f (𝔞.a δ j l) * ∑ l' ∈ T', f (𝔞.a δ' l l') * μ l') +
      (∑ l' ∈ T', f (𝔞.a (δ * δ') j l') * μ l' - psum 𝔞 f (δ * δ') μ j r) := by ring
  rw [e]
  exact dvd_add (dvd_sub (dvd_add h1 h2) h3) h4
end mul
end PhiModuleTheory.LimitMonoidAction
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality PhiModuleTheory.LimitMonoidAction
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace PhiModuleTheory.FullMonomialModule

theorem arith {C : ℕ} (hC : 0 < C) (i dj dl : ℕ) : (i - dj) / C ≤ (dl + (C - 1) - dj) / C + (i - dl) / C := by
  have h1 := Nat.lt_mul_div_succ (i - dl) hC
  have h2 := Nat.lt_mul_div_succ (dl + (C - 1) - dj) hC
  rw [mul_add, mul_one] at h1 h2
  have h3 : i - dj < ((dl + (C - 1) - dj) / C + (i - dl) / C + 1) * C := by
    rw [add_mul, add_mul, one_mul, mul_comm ((dl + (C - 1) - dj) / C), mul_comm ((i - dl) / C)]
    omega
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hC).2 h3)

section filt
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ}
  {C : ℕ} (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B)

theorem dvd_ent (δ : Δ) (j l : Mo) : ϖ ^ ((deg l + (C - 1) - deg j) / C) ∣ 𝔞.a δ j l := by
  by_cases hx : deg j ≤ deg l + (C - 1)
  · refine 𝔞.bnd δ j l _ ?_
    have := Nat.mul_div_le (deg l + (C - 1) - deg j) C
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div, pow_zero]
    exact one_dvd _

def filt (C : ℕ) (i : ℕ) : Submodule B (↥(Set.univ : Set Mo) → B) where
  carrier := {μ | ∀ j : (Set.univ : Set Mo), μ j ∈ maximalIdeal B ^ ((i - deg j) / C)}
  add_mem' ha hb j := Ideal.add_mem _ (ha j) (hb j)
  zero_mem' j := Ideal.zero_mem _
  smul_mem' c μ hμ j := Ideal.mul_mem_left _ c (hμ j)

theorem mem_fil {i : ℕ} {μ : ↥(Set.univ : Set Mo) → B} :
    μ ∈ filt (deg := deg) C i ↔ ∀ j : (Set.univ : Set Mo), μ j ∈ maximalIdeal B ^ ((i - deg j) / C) := Iff.rfl

theorem fil_anti : Antitone (filt (B := B) (deg := deg) C) := fun i i' h μ hμ j =>
  Ideal.pow_le_pow_right (Nat.div_le_div_right (Nat.sub_le_sub_right h _)) (hμ j)

theorem fil_stab (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (i : ℕ) (δ : Δ) (μ : ↥(Set.univ : Set Mo) → B) (hμ : μ ∈ filt (deg := deg) C i) :
    (fun j => limitAction 𝔞 f hB δ μ j) ∈ filt (deg := deg) C i := by
  intro j
  set k := (i - deg j) / C
  obtain ⟨c, hc⟩ := pow_dvd_actv_sub_psum (𝔞 := 𝔞) hB δ μ j k
  show limitAction 𝔞 f hB δ μ j ∈ _
  rw [← sub_add_cancel (limitAction 𝔞 f hB δ μ j) (psum 𝔞 f δ μ j k), hc]
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hB.mem k)) (Ideal.sum_mem _ fun l _ => ?_)
  obtain ⟨d, hd⟩ := dvd_ent 𝔞 δ j l
  have hm : f (𝔞.a δ j l) * μ l ∈ maximalIdeal B ^ ((deg l + (C - 1) - deg j) / C + (i - deg l) / C) := by
    rw [pow_add]
    refine Ideal.mul_mem_mul ?_ (hμ l)
    rw [hd, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hB.mem _)
  exact Ideal.pow_le_pow_right (arith 𝔞.pos i (deg j) (deg l)) hm
end filt
end PhiModuleTheory.FullMonomialModule

namespace PhiModuleTheory.FullMonomialModule
section pm
variable {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ}
  {C : ℕ} (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B)

include 𝔞 in
theorem fil_fin (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (i : ℕ) :
    Finite ((↥(Set.univ : Set Mo) → B) ⧸ filt (B := B) (deg := deg) C i) := by
  have := hB.noe
  have : Finite (B ⧸ maximalIdeal B) := hB.fin
  have hfg : (maximalIdeal B).FG := IsNoetherian.noetherian _
  have : ∀ j : ↥(ball 𝔞 Set.univ i), Finite (B ⧸ maximalIdeal B ^ ((i - deg (j.1 : Mo)) / C)) :=
    fun j => Ideal.finite_quotient_pow hfg _
  let φ : (↥(Set.univ : Set Mo) → B) →ₗ[B]
      ((j : ↥(ball 𝔞 Set.univ i)) → B ⧸ maximalIdeal B ^ ((i - deg (j.1 : Mo)) / C)) :=
    LinearMap.pi fun j => (maximalIdeal B ^ ((i - deg (j.1 : Mo)) / C)).mkQ ∘ₗ LinearMap.proj j.1
  have hker : filt (B := B) (deg := deg) C i = LinearMap.ker φ := by
    ext μ
    simp only [LinearMap.mem_ker, funext_iff, φ, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Pi.zero_apply, mem_fil]
    constructor
    · intro h j
      exact h j.1
    · intro h j
      by_cases hj : deg (j : Mo) ≤ i
      · exact h ⟨j, (mem_ball 𝔞).2 hj⟩
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
  exact Finite.of_injective _ (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ φ hker))

def coordinateActionEnd (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) (δ : Δ) : Module.End B (↥(Set.univ : Set Mo) → B) where
  toFun μ j := limitAction 𝔞 f hB δ μ j
  map_add' μ ν := funext fun j => actv_map_add hB δ μ ν j
  map_smul' b μ := funext fun j => actv_map_smul hB δ b μ j

def fullMonomialModule₂ (hB : Classicality.CompleteLocalCoefficient B (f ϖ)) : ProfiniteCoefficientModule B Δ where
  X := ↥(Set.univ : Set Mo) → B
  act :=
    { toFun := coordinateActionEnd 𝔞 f hB
      map_one' := LinearMap.ext fun μ => funext fun j => actv_one_apply hB μ j
      map_mul' := fun δ δ' => LinearMap.ext fun μ => funext fun j => actv_mul_apply 𝔞 f hB δ δ' μ j }
  F := filt C
  anti := fil_anti
  stab i δ v hv := fil_stab 𝔞 f hB i δ v hv
  fin := fil_fin 𝔞 f hB
end pm
end PhiModuleTheory.FullMonomialModule

namespace Classicality
open PhiModuleTheory.FullMonomialModule

theorem monoA1 : T.ForallMonoidMatrices fun B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f => ∃ M, IsMono 𝔞 f Set.univ M := by
  intro B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f hB
  refine ⟨fullMonomialModule₂ 𝔞 f hB, LinearEquiv.refl B _, fun i μ => Iff.rfl, fun δ μ j r T hT => ?_⟩
  exact pow_dvd_actv_sub_sum hB δ μ j r T hT
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical

namespace PhiModuleTheory.KrullIntersectionPullback

theorem krull {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {y z : B}
    (hy : y ∈ maximalIdeal B) (h : ∀ r : ℕ, y ^ r ∣ z) : z = 0 := by
  have hI : Ideal.span {y} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal y).mp hy
  have hz : z ∈ ⨅ i : ℕ, Ideal.span {y} ^ i := by
    refine Submodule.mem_iInf _ |>.mpr fun i => ?_
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact h i
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hI] at hz
  simpa using hz

theorem eqOfDvd {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {y a b : B}
    (hy : y ∈ maximalIdeal B) (h : ∀ r : ℕ, ∃ s, y ^ r ∣ a - s ∧ y ^ r ∣ b - s) : a = b := by
  have : a - b = 0 := krull hy fun r => by
    obtain ⟨s, h1, h2⟩ := h r
    have := dvd_sub h1 h2
    rwa [sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.mp this

def pull {B₀ Δ Mo Δ'' : Type} [CommRing B₀] [Monoid Δ] [Monoid Δ''] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
    (𝔞 : Classicality.MonoidActionMatrices B₀ Δ Mo ϖ deg C) (φ : Δ'' →* Δ) : Classicality.MonoidActionMatrices B₀ Δ'' Mo ϖ deg C where
  a δ := 𝔞.a (φ δ)
  pos := 𝔞.pos
  fin := 𝔞.fin
  bnd δ := 𝔞.bnd (φ δ)
  one j l := by
    show 𝔞.a (φ 1) j l = _
    rw [map_one]
    exact 𝔞.one j l
  mul δ δ' j l' r S hS := by
    show ϖ ^ r ∣ 𝔞.a (φ (δ * δ')) j l' - ∑ l ∈ S, 𝔞.a (φ δ) j l * 𝔞.a (φ δ') l l'
    rw [map_mul]
    exact 𝔞.mul (φ δ) (φ δ') j l' r S hS

end PhiModuleTheory.KrullIntersectionPullback
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical

namespace PhiModuleTheory.MonomialModuleIso
open Classicality

theorem iso {B₀ B Δ Mo Δ' Mo' Δ'' : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [Monoid Δ] [Monoid Δ'] [Monoid Δ''] {ϖ : B₀} {deg : Mo → ℕ} {deg' : Mo' → ℕ} {C : ℕ}
    (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (𝔟 : MonoidActionMatrices B₀ Δ' Mo' ϖ deg' C) (𝔠 : MonoidActionMatrices B₀ Δ'' Mo ϖ deg C) (f : B₀ →+* B)
    (hϖ : f ϖ ∈ maximalIdeal B) (φ : Δ'' →* Δ) (φ' : Δ'' →* Δ') (ι : Mo' → Mo) (χ : Δ'' →* B₀)
    (M₀ : ProfiniteCoefficientModule B Δ'') (M' : ProfiniteCoefficientModule B Δ') (hc : ∀ δ, 𝔠.a δ = 𝔞.a (φ δ)) (hR : 𝔞.Res 𝔟 φ φ' ι χ)
    (h₀ : IsMono 𝔠 f (Set.range ι) M₀) (h' : IsMono 𝔟 f Set.univ M') :
    FilteredModuleIsomorphic M₀ (twP ((f : B₀ →* B).comp χ) (resP φ' M')) := by
  obtain ⟨hinj, hdeg, ha⟩ := hR
  obtain ⟨e₀, hF₀, hA₀⟩ := h₀
  obtain ⟨e', hF', hA'⟩ := h'
  let κ : (Set.univ : Set Mo') ≃ Set.range ι := (Equiv.Set.univ Mo').trans (Equiv.ofInjective ι hinj)
  have hκ : ∀ j', κ j' = ⟨ι j'.1, j'.1, rfl⟩ := fun j' => Subtype.ext (by simp [κ])
  let E : M₀.X ≃ₗ[B] M'.X := e₀.trans ((LinearEquiv.funCongrLeft B B κ).trans e'.symm)
  have hE : ∀ μ j', e' (E μ) j' = e₀ μ ⟨ι j'.1, j'.1, rfl⟩ := by
    intro μ j'
    rw [← hκ]
    simp [E, LinearEquiv.funCongrLeft_apply]
  have key : ∀ i μ, μ ∈ M₀.F i ↔ E μ ∈ M'.F i := by
    intro i μ
    rw [hF₀, hF']
    constructor
    · intro h j'
      rw [hE]
      have := h ⟨ι j'.1, j'.1, rfl⟩
      simpa [hdeg] using this
    · rintro h ⟨_, j', rfl⟩
      have := h ⟨j', trivial⟩
      rw [hE] at this
      simpa [hdeg] using this
  have hmap : ∀ i, (M₀.F i).map (E : M₀.X →ₗ[B] M'.X) = M'.F i := by
    intro i
    ext v
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact (key i μ).mp hμ
    · intro hv
      exact ⟨E.symm v, (key i _).mpr (by rwa [E.apply_symm_apply]), E.apply_symm_apply v⟩
  refine ⟨E, ?_, ?_⟩
  · intro δ v
    apply e'.injective
    funext j'
    show e' (E (M₀.act δ v)) j' = e' (f (χ δ) • M'.act (φ' δ) (E v)) j'
    rw [hE, map_smul, Pi.smul_apply, smul_eq_mul]
    refine PhiModuleTheory.KrullIntersectionPullback.eqOfDvd hϖ fun r => ?_
    let T' : Finset Mo' := (𝔟.fin (deg' j'.1 + C * r)).toFinset
    refine ⟨f (χ δ) * ∑ l ∈ T', f (𝔟.a (φ' δ) j'.1 l) * e₀ v ⟨ι l, l, rfl⟩, ?_, ?_⟩
    · have h1 := hA₀ δ v ⟨ι j'.1, j'.1, rfl⟩ r (T'.image fun l => ⟨ι l, l, rfl⟩) (by
        rintro ⟨_, l, rfl⟩ hl
        refine Finset.mem_image.mpr ⟨l, ?_, rfl⟩
        simp only [T', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        simpa [hdeg] using hl)
      rw [Finset.sum_image (fun a _ b _ h => hinj (congrArg Subtype.val h))] at h1
      convert h1 using 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc, ha, map_mul, mul_assoc]
    · have h2 := hA' (φ' δ) (E v) j' r (T'.image fun l => ⟨l, trivial⟩) (by
        rintro ⟨l, hlu⟩ hl
        refine Finset.mem_image.mpr ⟨l, ?_, rfl⟩
        simp only [T', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact hl)
      rw [Finset.sum_image (fun a _ b _ h => congrArg Subtype.val h)] at h2
      have h3 := dvd_mul_of_dvd_right h2 (f (χ δ))
      rw [mul_sub] at h3
      convert h3 using 3
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hE]
  · exact hmap

end PhiModuleTheory.MonomialModuleIso
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical

namespace PhiModuleTheory.MonomialModuleBaseChange
open Classicality

theorem memRange {B B' X S : Type} [CommRing B] [CommRing B'] [AddCommGroup X] [Module B X] (g : B →+* B') (x : B)
    (hk : RingHom.ker g = Ideal.span {x}) (eM : X ≃ₗ[B] (S → B)) (ρ : X) (h : ∀ j, g (eM ρ j) = 0) :
    ρ ∈ LinearMap.range (LinearMap.lsmul B X x) := by
  have : ∀ j, ∃ c, eM ρ j = x * c := fun j => by
    have hm : eM ρ j ∈ RingHom.ker g := h j
    rw [hk, Ideal.mem_span_singleton] at hm
    exact hm
  choose c hc using this
  refine ⟨eM.symm c, ?_⟩
  apply eM.injective
  funext j
  simp [hc]

theorem mapPow {B B' : Type} [CommRing B] [CommRing B'] [IsLocalRing B] [IsLocalRing B'] (g : B →+* B')
    (hg : Function.Surjective g) (k : ℕ) : (maximalIdeal B ^ k).map g = maximalIdeal B' ^ k := by
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective g hg]

def psi {B B' X X' S : Type} [CommRing B] [CommRing B'] [AddCommGroup X] [Module B X] [AddCommGroup X'] [Module B' X']
    (g : B →+* B') (eM : X ≃ₗ[B] (S → B)) (e' : X' ≃ₗ[B'] (S → B')) : X →ₛₗ[g] X' where
  toFun μ := e'.symm fun j => g (eM μ j)
  map_add' a b := by
    rw [← map_add]
    congr 1
    funext j
    simp
  map_smul' c μ := by
    rw [← map_smul]
    congr 1
    funext j
    simp

theorem psi_apply {B B' X X' S : Type} [CommRing B] [CommRing B'] [AddCommGroup X] [Module B X] [AddCommGroup X']
    [Module B' X'] (g : B →+* B') (eM : X ≃ₗ[B] (S → B)) (e' : X' ≃ₗ[B'] (S → B')) (μ : X) (j : S) :
    e' (psi g eM e' μ) j = g (eM μ j) := by
  simp [psi]

theorem base {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Monoid Δ]
    {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ} (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (hϖ : f ϖ ∈ maximalIdeal B)
    (x : B) (B' : Type) [CommRing B'] [IsLocalRing B'] (g : B →+* B') (M : ProfiniteCoefficientModule B Δ) (M' : ProfiniteCoefficientModule B' Δ)
    (hg : Function.Surjective g) (hk : RingHom.ker g = Ideal.span {x})
    (hM : IsMono 𝔞 f Set.univ M) (hM' : IsMono 𝔞 (g.comp f) Set.univ M') :
    ∃ e : (filteredQuotientSMul M x).X ≃+ M'.X, (∀ b v, e (b • v) = g b • e v) ∧ (∀ δ v, e ((filteredQuotientSMul M x).act δ v) = M'.act δ (e v)) ∧
      ∀ i v, v ∈ (filteredQuotientSMul M x).F i ↔ e v ∈ M'.F i := by
  obtain ⟨eM, hFM, hAM⟩ := hM
  obtain ⟨e', hF', hA'⟩ := hM'
  have : IsNoetherianRing B' := isNoetherianRing_of_surjective B B' g hg
  have hgx : g x = 0 := by
    have : x ∈ RingHom.ker g := hk ▸ Ideal.subset_span rfl
    exact this
  have hϖ' : g (f ϖ) ∈ maximalIdeal B' := by
    rw [← map_maximalIdeal_of_surjective g hg]
    exact Ideal.mem_map_of_mem g hϖ
  let Ψ := psi g eM e'
  have hle : LinearMap.range (LinearMap.lsmul B M.X x) ≤ LinearMap.ker Ψ := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, Ψ.map_smulₛₗ, hgx, zero_smul]
  let Φ := (LinearMap.range (LinearMap.lsmul B M.X x)).liftQ Ψ hle
  have hΦ : ∀ μ, Φ (Submodule.Quotient.mk μ) = Ψ μ := fun μ => rfl
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).mpr fun v hv => ?_
    obtain ⟨μ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [hΦ] at hv
    rw [Submodule.Quotient.mk_eq_zero]
    refine memRange g x hk eM μ fun j => ?_
    rw [← psi_apply g eM e' μ j]
    show e' (Ψ μ) j = 0
    rw [hv, map_zero, Pi.zero_apply]
  have hsurj : Function.Surjective Φ := by
    intro w
    choose b hb using fun j => hg (e' w j)
    refine ⟨Submodule.Quotient.mk (eM.symm b), ?_⟩
    rw [hΦ]
    apply e'.injective
    funext j
    show e' (psi g eM e' _) j = _
    rw [psi_apply]
    simp [hb]
  refine ⟨AddEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun b v => Φ.map_smulₛₗ b v, ?_, ?_⟩
  · intro δ v
    obtain ⟨μ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    show Φ (Submodule.Quotient.mk (M.act δ μ)) = M'.act δ (Φ (Submodule.Quotient.mk μ))
    rw [hΦ, hΦ]
    apply e'.injective
    funext j
    show e' (psi g eM e' _) j = _
    rw [psi_apply]
    refine PhiModuleTheory.KrullIntersectionPullback.eqOfDvd hϖ' fun r => ?_
    let T : Finset (Set.univ : Set Mo) := (𝔞.fin (deg j.1 + C * r)).toFinset.image fun l => ⟨l, trivial⟩
    have hT : ∀ l : (Set.univ : Set Mo), deg l ≤ deg j + C * r → l ∈ T := by
      rintro ⟨l, hlu⟩ hl
      refine Finset.mem_image.mpr ⟨l, ?_, rfl⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact hl
    refine ⟨∑ l ∈ T, g (f (𝔞.a δ j l)) * g (eM μ l), ?_, ?_⟩
    · have h1 := map_dvd g (hAM δ μ j r T hT)
      simpa [map_sub, map_sum, map_mul, map_pow] using h1
    · have h2 := hA' δ (Ψ μ) j r T hT
      simpa [Ψ, psi_apply] using h2
  · intro i v
    obtain ⟨μ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    show Submodule.Quotient.mk μ ∈ (M.F i).map (Submodule.mkQ _) ↔ Φ (Submodule.Quotient.mk μ) ∈ M'.F i
    rw [hΦ, hF']
    constructor
    · rintro ⟨ν, hν, hνμ⟩ j
      have hq : Φ (Submodule.Quotient.mk ν) = Φ (Submodule.Quotient.mk μ) := congrArg Φ hνμ
      rw [hΦ, hΦ] at hq
      rw [← hq, psi_apply, ← mapPow g hg]
      exact Ideal.mem_map_of_mem g ((hFM i ν).mp hν j)
    · intro h
      have h' : ∀ j : (Set.univ : Set Mo), ∃ c ∈ maximalIdeal B ^ ((i - deg j) / C), g c = g (eM μ j) := by
        intro j
        have := h j
        rw [psi_apply, ← mapPow g hg, Ideal.mem_map_iff_of_surjective g hg] at this
        exact this
      choose c hc hgc using h'
      refine ⟨eM.symm c, (hFM i _).mpr fun j => by simpa using hc j, ?_⟩
      show Submodule.Quotient.mk (eM.symm c) = Submodule.Quotient.mk μ
      rw [Submodule.Quotient.eq]
      refine memRange g x hk eM _ fun j => ?_
      simp [hgc]

end PhiModuleTheory.MonomialModuleBaseChange
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
namespace Classicality

theorem monoA4 : T.ForallMonoidMatrices fun B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f =>
  (∀ (Δ' Mo' Δ'' : Type) [Monoid Δ'] [Monoid Δ''] (deg' : Mo' → ℕ) (𝔟 : MonoidActionMatrices B₀ Δ' Mo' ϖ deg' C) (𝔠 : MonoidActionMatrices B₀ Δ'' Mo ϖ deg C)
    (φ : Δ'' →* Δ) (φ' : Δ'' →* Δ') (ι : Mo' → Mo) (χ : Δ'' →* B₀) M₀ M', (∀ δ, 𝔠.a δ = 𝔞.a (φ δ)) → 𝔞.Res 𝔟 φ φ' ι χ →
    IsMono 𝔠 f (Set.range ι) M₀ → IsMono 𝔟 f Set.univ M' → FilteredModuleIsomorphic M₀ (twP ((f : B₀ →* B).comp χ) (resP φ' M'))) := by
  intro B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f hG Δ' Mo' Δ'' _ _ deg' 𝔟 𝔠 φ φ' ι χ M₀ M' hc hR h₀ h'
  have := hG.noe
  exact PhiModuleTheory.MonomialModuleIso.iso 𝔞 𝔟 𝔠 f hG.mem φ φ' ι χ M₀ M' hc hR h₀ h'

theorem monoA5 : T.ForallMonoidMatrices fun B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f =>
  (∀ (Δ'' : Type) [Monoid Δ''] (φ : Δ'' →* Δ), ∃ 𝔠 : MonoidActionMatrices B₀ Δ'' Mo ϖ deg C, (∀ δ, 𝔠.a δ = 𝔞.a (φ δ)) ∧
    ∀ S M, IsMono 𝔞 f S M → IsMono 𝔠 f S (resP φ M)) := by
  intro B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f hG Δ'' _ φ
  refine ⟨PhiModuleTheory.KrullIntersectionPullback.pull 𝔞 φ, fun δ => rfl, ?_⟩
  rintro S M ⟨e, hF, hA⟩
  exact ⟨e, hF, fun δ μ j r T hT => hA (φ δ) μ j r T hT⟩

theorem monoA6 : T.ForallMonoidMatrices fun B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f =>
  ∀ (x : B) (B' : Type) [CommRing B'] [IsLocalRing B'] (g : B →+* B') M M', Function.Surjective g → RingHom.ker g = Ideal.span {x} →
    IsMono 𝔞 f Set.univ M → IsMono 𝔞 (g.comp f) Set.univ M' →
    ∃ e : (filteredQuotientSMul M x).X ≃+ M'.X, (∀ b v, e (b • v) = g b • e v) ∧ (∀ δ v, e ((filteredQuotientSMul M x).act δ v) = M'.act δ (e v)) ∧
      ∀ i v, v ∈ (filteredQuotientSMul M x).F i ↔ e v ∈ M'.F i := by
  intro B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f hG x B' _ _ g M M' hg hk hM hM'
  have := hG.noe
  exact PhiModuleTheory.MonomialModuleBaseChange.base 𝔞 f hG.mem x B' g M M' hg hk hM hM'

end Classicality
end
section

namespace Classicality

theorem monoA_holds : T.MonomialModuleProperties := by
  intro B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f hB
  exact ⟨monoA1 _ _ _ _ _ _ _ 𝔞 f hB, monoA2 _ _ _ _ _ _ _ 𝔞 f hB, monoA3 _ _ _ _ _ _ _ 𝔞 f hB,
    monoA4 _ _ _ _ _ _ _ 𝔞 f hB, monoA5 _ _ _ _ _ _ _ 𝔞 f hB, monoA6 _ _ _ _ _ _ _ 𝔞 f hB⟩
end Classicality
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.CosetPairEquivalence
open PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.CosetRepresentativeProduct

variable {𝒢 : Type} [Group 𝒢] {K Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢}

theorem cs_val (h : IwahoriCosetHypotheses K Kp Km Tp) {t : 𝒢} (ht : t ∈ Tp) {R : Finset 𝒢} (hR : CrossSec Kp t R) :
    IsDoubleCosetTransversal₂ K t (R.image (· * t)) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨r, h.lp (hR.1 r hr), 1, one_mem K, (mul_one _).symm⟩
  · obtain ⟨p, hp, e⟩ := coset_plus h ht hk
    have conv : ∀ r ∈ R, (r * t)⁻¹ * (k * t) ∈ K ↔ t⁻¹ * (r⁻¹ * p) * t ∈ Kp := fun r hr => by
      rw [← coset_iff h ht (hR.1 r hr) hp]
      constructor
      · intro h1
        rw [show (r * t)⁻¹ * (p * t) = ((r * t)⁻¹ * (k * t)) * ((k * t)⁻¹ * (p * t)) by group]
        exact mul_mem h1 e
      · intro h1
        rw [show (r * t)⁻¹ * (k * t) = ((r * t)⁻¹ * (p * t)) * ((k * t)⁻¹ * (p * t))⁻¹ by group]
        exact mul_mem h1 (inv_mem e)
    obtain ⟨r, ⟨hr, hr'⟩, hu⟩ := hR.2 p hp
    refine ⟨r * t, ⟨Finset.mem_image_of_mem _ hr, (conv r hr).2 hr'⟩, ?_⟩
    rintro x ⟨hx, hx'⟩
    obtain ⟨r', hr'', rfl⟩ := Finset.mem_image.1 hx
    rw [hu r' ⟨hr'', (conv r' hr'').1 hx'⟩]

variable {Δ : Submonoid 𝒢}

def productCoset (K : Subgroup 𝒢) (Sa Sb : Finset Δ) (z : Sa × Sb) : 𝒢 ⧸ K :=
  QuotientGroup.mk (((z.1 : Δ) : 𝒢) * ((z.2 : Δ) : 𝒢))

theorem productCoset_inj (h : IwahoriCosetHypotheses K Kp Km Tp) {ta tb : 𝒢} (hta : ta ∈ Tp) (htb : tb ∈ Tp) {Ra Rb : Finset 𝒢}
    (hVa : IsDoubleCosetTransversal₂ K ta Ra) (hVb : IsDoubleCosetTransversal₂ K tb Rb) {Sa Sb : Finset Δ} (hSa : ∀ x : Δ, x ∈ Sa → (x : 𝒢) ∈ Ra)
    (hSb : ∀ x : Δ, x ∈ Sb → (x : 𝒢) ∈ Rb) : Function.Injective (productCoset K Sa Sb) := by
  rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ e
  have e' := QuotientGroup.eq.1 e
  obtain ⟨e₁, e₂⟩ := prod_inj h hta htb hVa hVb (hSa _ hx₁) (hSa _ hx₂) (hSb _ hy₁) (hSb _ hy₂) e'
  exact Prod.ext (Subtype.ext (Subtype.ext e₁)) (Subtype.ext (Subtype.ext e₂))

theorem productCoset_range (h : IwahoriCosetHypotheses K Kp Km Tp) {ta tb : 𝒢} (hta : ta ∈ Tp) (htb : tb ∈ Tp) {Ra Rb : Finset 𝒢}
    (hVa : IsDoubleCosetTransversal₂ K ta Ra) (hVb : IsDoubleCosetTransversal₂ K tb Rb) {Sa Sb : Finset Δ} (hSa : ∀ x : Δ, x ∈ Sa ↔ (x : 𝒢) ∈ Ra)
    (hSb : ∀ x : Δ, x ∈ Sb ↔ (x : 𝒢) ∈ Rb) (hRa : ∀ x ∈ Ra, x ∈ Δ) (hRb : ∀ x ∈ Rb, x ∈ Δ) :
    Set.range (productCoset K Sa Sb) = {c | ∃ k ∈ K, c = QuotientGroup.mk (k * (ta * tb))} := by
  ext c
  constructor
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    obtain ⟨w, hw, e⟩ := prod_cov h hta htb hVa hVb ((hSa _).1 hx) ((hSb _).1 hy)
    exact ⟨w, h.lp hw, QuotientGroup.eq.2 e⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, hx, y, hy, e⟩ := prod_surj hVa hVb hk
    exact ⟨⟨⟨⟨x, hRa x hx⟩, (hSa _).2 hx⟩, ⟨⟨y, hRb y hy⟩, (hSb _).2 hy⟩⟩, QuotientGroup.eq.2 e⟩

theorem comm_equiv (h : IwahoriCosetHypotheses K Kp Km Tp) {ta tb : 𝒢} (hta : ta ∈ Tp) (htb : tb ∈ Tp) (hc : ta * tb = tb * ta)
    {Ra Rb : Finset 𝒢} (hVa : IsDoubleCosetTransversal₂ K ta Ra) (hVb : IsDoubleCosetTransversal₂ K tb Rb) {Sa Sb : Finset Δ} (hSa : ∀ x : Δ, x ∈ Sa ↔ (x : 𝒢) ∈ Ra)
    (hSb : ∀ x : Δ, x ∈ Sb ↔ (x : 𝒢) ∈ Rb) (hRa : ∀ x ∈ Ra, x ∈ Δ) (hRb : ∀ x ∈ Rb, x ∈ Δ) :
    ∃ e : Sa × Sb ≃ Sb × Sa, ∀ z, ((z.1 : Δ) * z.2 : 𝒢)⁻¹ * (((e z).1 : Δ) * ((e z).2 : Δ) : 𝒢) ∈ K := by
  have i₁ := productCoset_inj h hta htb hVa hVb (fun x hx => (hSa x).1 hx) (fun x hx => (hSb x).1 hx)
  have i₂ := productCoset_inj h htb hta hVb hVa (fun x hx => (hSb x).1 hx) (fun x hx => (hSa x).1 hx)
  have hr : Set.range (productCoset K Sa Sb) = Set.range (productCoset K Sb Sa) := by
    rw [productCoset_range h hta htb hVa hVb hSa hSb hRa hRb, productCoset_range h htb hta hVb hVa hSb hSa hRb hRa, hc]
  refine ⟨(Equiv.ofInjective _ i₁).trans ((CompatibilityTheory.Equiv.setCongr hr).trans (Equiv.ofInjective _ i₂).symm), fun z => ?_⟩
  have key : productCoset K Sb Sa ((Equiv.ofInjective _ i₂).symm ((CompatibilityTheory.Equiv.setCongr hr) ((Equiv.ofInjective _ i₁) z))) =
      productCoset K Sa Sb z :=
    (Equiv.apply_ofInjective_symm i₂ _).trans rfl
  have := QuotientGroup.eq.1 key.symm
  simpa only [productCoset, Submonoid.coe_mul, Equiv.trans_apply] using this

theorem datum_of_iwahoriFactorization_aux : Classicality.T.MkP := by
  intro Γ 𝒢 σ _ _ ι K Kp Km Tp Δ t h ht hKΔ hTΔ
  have hI : IwahoriCosetHypotheses K Kp Km Tp := ⟨h.lp, h.lm, h.fac, h.cp, h.cm, h.cap⟩
  choose R hR using fun a => cs_exists (h.fin _ (ht a))
  have hV : ∀ a, IsDoubleCosetTransversal₂ K (t a) ((R a).image (· * t a)) := fun a => cs_val hI (ht a) (hR a)
  have hΔ : ∀ a, ∀ x ∈ (R a).image (· * t a), x ∈ Δ := fun a x hx => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    exact mul_mem (hKΔ _ (h.lp ((hR a).1 r hr))) (hTΔ (ht a))
  refine ⟨Classicality.HeckeMonoidDatum.mk ι K Δ hKΔ (fun a => ⟨t a, hTΔ (ht a)⟩) (fun a => ((R a).image (· * t a)).subtype (· ∈ Δ))
    (fun a x hx => (hV a).1 x (Finset.mem_subtype.1 hx)) (fun a k hk => ?_) (fun a b => ?_), rfl, rfl, rfl, fun a => rfl⟩
  · obtain ⟨y, ⟨hy, hyk⟩, hu⟩ := (hV a).2 k hk
    exact ⟨⟨y, hΔ a y hy⟩, ⟨Finset.mem_subtype.2 hy, hyk⟩,
      fun x hx => Subtype.ext (hu x ⟨Finset.mem_subtype.1 hx.1, hx.2⟩)⟩
  · exact comm_equiv hI (ht a) (ht b) (h.com _ (ht a) _ (ht b)).eq (hV a) (hV b)
      (fun x => Finset.mem_subtype) (fun x => Finset.mem_subtype) (hΔ a) (hΔ b)

end PhiModuleTheory.CosetPairEquivalence
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.SemilinearCochainBijection
open Classicality ChangeOfWeight

theorem cohomologyMap_bijective_of_bijective {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') (hf : ∀ j, Function.Bijective (f.f j)) (j : ℕ) :
    Function.Bijective (hm f j) := by
  let e : ∀ j, C.X j ≃ₗ[S] C'.X j := fun j => LinearEquiv.ofBijective (f.f j) (hf j)
  have he : ∀ j v, f.f j ((e j).symm v) = v := fun j v => (e j).apply_symm_apply v
  let g : NonnegCochainMap C' C := ⟨fun j => (e j).symm.toLinearMap, fun j v => (hf (j + 1)).1 (by
    show f.f (j + 1) ((e (j + 1)).symm (C'.d j v)) = f.f (j + 1) (C.d j ((e j).symm v))
    rw [he, f.comm, he])⟩
  have gf : ∀ v, (g.comp f).f j v = v := fun v => (e j).symm_apply_apply v
  have fg : ∀ v, (f.comp g).f j v = v := fun v => he j v
  have idl : ∀ x, hm (g.comp f) j x = x := fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (gf v.1))
  have idr : ∀ x, hm (f.comp g) j x = x := fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (fg v.1))
  refine Function.bijective_iff_has_inverse.2 ⟨hm g j, fun x => ?_, fun x => ?_⟩
  · rw [cohomologyMap_comp₅]; exact idl x
  · rw [cohomologyMap_comp₅]; exact idr x

section
variable {S S' Γ Y : Type} [CommRing S] [CommRing S'] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (ρ : S' →+* S)
  {N' : Rep.{0} S' Γ} {N : Rep.{0} S Γ} (u : N'.V →+ N.V)

def semilinearCochainMap (hρ : ∀ γ v, u (N'.ρ γ v) = N.ρ γ (u v)) (hs : ∀ (c : S') v, u (c • v) = ρ c • u v) (j : ℕ) :
    IntegralDuality.coch 𝒜.fr ℬ.fr N' j →ₗ[S'] (complexRestrictScalars ρ (cyC 𝒜 ℬ N)).X j where
  toFun v := (⟨fun y => u (v.1 y), fun γ y => by
      show u (v.1 (γ • y)) = N.ρ γ (u (v.1 y))
      rw [v.2.1 γ y, hρ], fun y hy => by
      show u (v.1 y) = 0
      rw [v.2.2 y hy, map_zero]⟩ : IntegralDuality.coch 𝒜.fr ℬ.fr N j)
  map_add' v w := Subtype.ext (funext fun y => map_add u _ _)
  map_smul' c v := Subtype.ext (funext fun y => hs c (v.1 y))

variable (hρ : ∀ γ v, u (N'.ρ γ v) = N.ρ γ (u v)) (hs : ∀ (c : S') v, u (c • v) = ρ c • u v)

def semilinearComplexHom : NonnegCochainMap (cyC 𝒜 ℬ N') (complexRestrictScalars ρ (cyC 𝒜 ℬ N)) where
  f := semilinearCochainMap 𝒜 ℬ ρ u hρ hs
  comm := fun j (v : IntegralDuality.coch 𝒜.fr ℬ.fr N' j) => Subtype.ext (funext fun y => by
    show u ((IntegralDuality.dCo 𝒜.fr ℬ.fr N' j v).1 y) = (IntegralDuality.dCo 𝒜.fr ℬ.fr N j (semilinearCochainMap 𝒜 ℬ ρ u hρ hs j v)).1 y
    rw [IntegralDuality.dCo_val]
    show _ = (if 𝒜.fr.mem (Set.range y) then IntegralDuality.alternatingFaceSum (j + 1) (fun z => u (v.1 z)) y else 0)
    split_ifs
    · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]
    · exact map_zero u)

theorem semilinearComplexHom_val (j : ℕ) (v : IntegralDuality.coch 𝒜.fr ℬ.fr N' j) (y) : ((semilinearComplexHom 𝒜 ℬ ρ u hρ hs).f j v).1 y = u (v.1 y) := rfl

theorem semilinearComplexHom_bij (hu : Function.Bijective u) (j : ℕ) : Function.Bijective ((semilinearComplexHom 𝒜 ℬ ρ u hρ hs).f j) := by
  refine ⟨fun v w e => Subtype.ext (funext fun y => hu.1 ?_), fun w => ?_⟩
  · have := congrArg (fun z : IntegralDuality.coch 𝒜.fr ℬ.fr N j => z.1 y) e
    exact this
  · obtain ⟨g, hg⟩ := Function.bijective_iff_has_inverse.1 hu
    have hg' : ∀ v, g (u v) = v := hg.1
    have hu' : ∀ v, u (g v) = v := hg.2
    refine ⟨⟨fun y => g (w.1 y), fun γ y => hu.1 ?_, fun y hy => hu.1 ?_⟩, Subtype.ext (funext fun y => hu' _)⟩
    · rw [hρ, hu', hu', w.2.1 γ y]
    · rw [hu', map_zero, w.2.2 y hy]
end

end PhiModuleTheory.SemilinearCochainBijection
end
end
section

open scoped Classical
open MvPolynomial

noncomputable section
namespace PhiModuleTheory.SemilinearCoefficientMap
open PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.MonoidCosetRepresentatives PhiModuleTheory.HeckeSumOperator PhiModuleTheory.TwistedRestrictionBijection PhiModuleTheory.InducedModuleActionComparison PhiModuleTheory.SemilinearCochainBijection Classicality ChangeOfWeight

variable {A Γ 𝒢 σ σ' : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) {P : HeckeMonoidDatum Γ 𝒢 σ} {P' : HeckeMonoidDatum Γ 𝒢 σ'} {φ : P'.Δ →* P.Δ} {χ : P'.Δ →* A}
  (M : ProfiniteCoefficientModule A P.Δ) (hK : P'.K = P.K) (hφ : ∀ δ, (φ δ : 𝒢) = δ) (hχ : ∀ δ : P'.Δ, (δ : 𝒢) ∈ P.K → χ δ = 1)

def uAdd (n i : ℕ) : (indRep P' (𝒳.F n) ((twRes P P' φ χ M).q i)).V →+ (indRep P (𝒳.F n) (M.q i)).V where
  toFun := uFun 𝒳 M hK hφ hχ n i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem twistComparisonAddHom_rho (hι : P'.ι = P.ι) (n i : ℕ) (γ : Γ) (v : (indRep P' (𝒳.F n) ((twRes P P' φ χ M).q i)).V) :
    uAdd 𝒳 M hK hφ hχ n i ((indRep P' (𝒳.F n) ((twRes P P' φ χ M).q i)).ρ γ v) =
      (indRep P (𝒳.F n) (M.q i)).ρ γ (uAdd 𝒳 M hK hφ hχ n i v) := by
  refine Subtype.ext (funext fun g => ?_)
  show ((𝒳.F n).obj _).ρ γ (v.1 (P'.ι γ⁻¹ * g)) = ((𝒳.F n).obj _).ρ γ (v.1 (P.ι γ⁻¹ * g))
  rw [hι]

variable {Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢}

theorem twistComparison_action (h : IwahoriCosetHypotheses P.K Kp Km Tp) (ht : ∀ b, (P.t b : 𝒢) ∈ Tp) (m : σ' → σ →₀ ℕ)
    (hm : ∀ a, ∃ l : List σ, Multiset.toFinsupp (l : Multiset σ) = m a ∧ (P'.t a : 𝒢) = (l.map fun b => (P.t b : 𝒢)).prod)
    (n i : ℕ) (c : MvPolynomial σ' (R n)) (v : IndS P' (𝒳.F n) ((twRes P P' φ χ M).q i)) :
    uFun 𝒳 M hK hφ hχ n i (indA P' (𝒳.F n) ((twRes P P' φ χ M).q i) c v) =
      indA P (𝒳.F n) (M.q i) (monomialSubstitution₂ 𝒳 (fun a => χ (P'.t a)) m n c) (uFun 𝒳 M hK hφ hχ n i v) := by
  induction c using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [indA_C, show monomialSubstitution₂ 𝒳 (fun a => χ (P'.t a)) m n (C r) = C r from eval₂Hom_C _ _ _, indA_C]
    rfl
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, ← hp, ← hq]
    rfl
  | mul_X p a hp =>
    rw [map_mul, Module.End.mul_apply, indA_X, hp, map_mul, map_mul, Module.End.mul_apply,
      twistComparison_heckeOperator_eq_action 𝒳 M hK hφ hχ h ht m hm n i a v]

theorem twistComparisonAddHom_smul (h : IwahoriCosetHypotheses P.K Kp Km Tp) (ht : ∀ b, (P.t b : 𝒢) ∈ Tp) (m : σ' → σ →₀ ℕ)
    (hm : ∀ a, ∃ l : List σ, Multiset.toFinsupp (l : Multiset σ) = m a ∧ (P'.t a : 𝒢) = (l.map fun b => (P.t b : 𝒢)).prod)
    (n i : ℕ) (c : MvPolynomial σ' (R n)) (v : (indRep P' (𝒳.F n) ((twRes P P' φ χ M).q i)).V) :
    uAdd 𝒳 M hK hφ hχ n i (c • v) = monomialSubstitution₂ 𝒳 (fun a => χ (P'.t a)) m n c • uAdd 𝒳 M hK hφ hχ n i v := by
  exact twistComparison_action 𝒳 M hK hφ hχ h ht m hm n i c v

section
variable {S S' Γ' Y : Type} [CommRing S] [CommRing S'] [Group Γ'] [MulAction Γ' Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (ρ : S' →+* S)
  {N₁' N₂' : Rep.{0} S' Γ'} {N₁ N₂ : Rep.{0} S Γ'}

theorem semilinearComplexHom_coefficientChangeMap (u₁ : N₁'.V →+ N₁.V) (u₂ : N₂'.V →+ N₂.V) (hρ₁ : ∀ γ v, u₁ (N₁'.ρ γ v) = N₁.ρ γ (u₁ v))
    (hs₁ : ∀ (c : S') v, u₁ (c • v) = ρ c • u₁ v) (hρ₂ : ∀ γ v, u₂ (N₂'.ρ γ v) = N₂.ρ γ (u₂ v))
    (hs₂ : ∀ (c : S') v, u₂ (c • v) = ρ c • u₂ v) (w' : N₁' ⟶ N₂') (w : N₁ ⟶ N₂)
    (hw : ∀ x, u₂ (w'.hom x) = w.hom (u₁ x)) (j : ℕ) (v : IntegralDuality.coch 𝒜.fr ℬ.fr N₁' j) :
    (semilinearComplexHom 𝒜 ℬ ρ u₂ hρ₂ hs₂).f j ((coefficientChangeMap 𝒜 ℬ w').f j v) =
      (cochainMapRestrictScalars ρ (coefficientChangeMap 𝒜 ℬ w)).f j ((semilinearComplexHom 𝒜 ℬ ρ u₁ hρ₁ hs₁).f j v) := by
  refine Subtype.ext (funext fun y => ?_)
  show u₂ (((coefficientChangeMap 𝒜 ℬ w').f j v).1 y) = ((coefficientChangeMap 𝒜 ℬ w).f j ((semilinearComplexHom 𝒜 ℬ ρ u₁ hρ₁ hs₁).f j v)).1 y
  show u₂ (if 𝒜.fr.mem (Set.range y) then w'.hom (v.1 _) else 0) =
    (if 𝒜.fr.mem (Set.range y) then w.hom (u₁ (v.1 _)) else 0)
  split_ifs
  · exact hw _
  · exact map_zero u₂
end

end PhiModuleTheory.SemilinearCoefficientMap
end
end
section

open scoped Classical

noncomputable section
namespace Classicality
open PhiModuleTheory.IwahoriCosetCrossSection PhiModuleTheory.TwistedRestrictionBijection PhiModuleTheory.SemilinearCochainBijection PhiModuleTheory.SemilinearCoefficientMap

theorem datum_of_iwahoriFactorization : T.MkP := PhiModuleTheory.CosetPairEquivalence.datum_of_iwahoriFactorization_aux

theorem reidx_holds : T.ReindexAndUnramifiedTwist := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ σ' P' Kp Km Tp φ χ m M hι hK hIw ht hφ hχ hm
  have hI : IwahoriCosetHypotheses P.K Kp Km Tp := ⟨hIw.lp, hIw.lm, hIw.fac, hIw.cp, hIw.cm, hIw.cap⟩
  refine ⟨⟨fun n i => semilinearComplexHom 𝒜 ℬ (monomialSubstitution₂ 𝒳 (fun a => χ (P'.t a)) m n) (uAdd 𝒳 M hK hφ hχ n i)
      (twistComparisonAddHom_rho 𝒳 M hK hφ hχ hι n i) (twistComparisonAddHom_smul 𝒳 M hK hφ hχ hI ht m hm n i), fun n i i' hii' j v => ?_⟩,
    rfl, fun i => Filter.Eventually.of_forall fun n j => cohomologyMap_bijective_of_bijective _ (semilinearComplexHom_bij _ _ _ _ _ _ (twistComparison_bijective 𝒳 M hK hφ hχ n i) ) j⟩
  exact semilinearComplexHom_coefficientChangeMap 𝒜 ℬ (monomialSubstitution₂ 𝒳 (fun a => χ (P'.t a)) m n) _ _ _ _ _ _ _ _ (fun x => rfl) j v

end Classicality
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.IwahoriTriangularSubgroups
open PhiModuleTheory.IwahoriMatrixLift PhiModuleTheory.UnipotentTriangularElimination PhiModuleTheory.IwahoriMatrixFactorisation PhiModuleTheory.IwahoriTorusMembership Classicality

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) {N : ℕ}

def UpperUnipotentIwahori : Subgroup (L.G N) where
  carrier := {g | ∀ v, IsIwahoriMatrix₂ (L.Ov v) (L.ϖ v) (g v) ∧ UpUni (g v)}
  mul_mem' hx hy v := ⟨(hx v).1.mul (hy v).1, upperUnitriangularGL_mul (hx v).2 (hy v).2⟩
  one_mem' _ := ⟨iwahoriMatrix_one, upperUnitriangularGL_one⟩
  inv_mem' hx v := ⟨(hx v).1.inv (L.mem v).1, upperUnitriangularGL_inv (hx v).2⟩

def LowerTriangularIwahoriSubgroup : Subgroup (L.G N) where
  carrier := {g | ∀ v, IsIwahoriMatrix₂ (L.Ov v) (L.ϖ v) (g v) ∧ IsLowerTriangularGL (g v)}
  mul_mem' hx hy v := ⟨(hx v).1.mul (hy v).1, isLowerTriangularGL_mul (hx v).2 (hy v).2⟩
  one_mem' _ := ⟨iwahoriMatrix_one, fun i j hij => by rw [Pi.one_apply, Units.val_one, Matrix.one_apply_ne hij.ne]⟩
  inv_mem' hx v := ⟨(hx v).1.inv (L.mem v).1, isLowerTriangularGL_inv (hx v).2⟩

theorem tor_inv (a : L.V → Fin N → ℤ) : (L.tor a)⁻¹ = L.tor (-a) := by
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  rw [← tor_add, add_neg_cancel, tor_zero]

theorem conj_apply (b : L.V → Fin N → ℤ) (z : L.G N) (v : L.V) (i j : Fin N) :
    ((L.tor b * z * (L.tor b)⁻¹) v).val i j =
      (z v).val i j * ((L.ϖ v ^ (b v i - b v j) : (L.K v)ˣ) : L.K v) := by
  rw [Pi.mul_apply, Pi.mul_apply, Units.val_mul, Units.val_mul, tor_val, tor_inv_val, mul_diagonal,
    diagonal_mul, mul_comm (((L.ϖ v ^ b v i : (L.K v)ˣ)) : L.K v), mul_assoc, ← Units.val_mul,
    ← _root_.zpow_add, ← sub_eq_add_neg]

variable {L}

theorem zpow_mem {v : L.V} {n : ℤ} (hn : 0 ≤ n) : ((L.ϖ v ^ n : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
  exact pow_mem (L.mem v).1 k

theorem upperUnitriangular_torus_conj (b : L.V → Fin N → ℤ) {z : L.G N} (v : L.V) (hz : UpUni (z v)) :
    UpUni ((L.tor b * z * (L.tor b)⁻¹) v) := fun i j => by
  rw [conj_apply, conj_apply, (hz i j).2, sub_self, zpow_zero, Units.val_one, mul_one]
  exact ⟨fun hji => by rw [(hz i j).1 hji, zero_mul], rfl⟩

theorem isLowerTriangularGL_torus_conj (b : L.V → Fin N → ℤ) {z : L.G N} (v : L.V) (hz : IsLowerTriangularGL (z v)) :
    IsLowerTriangularGL ((L.tor b * z * (L.tor b)⁻¹) v) := fun i j hij => by
  rw [conj_apply, hz i j hij, zero_mul]

end PhiModuleTheory.IwahoriTriangularSubgroups
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.IwahoriTorusConjugation
open PhiModuleTheory.IwahoriMatrixLift PhiModuleTheory.UnipotentTriangularElimination PhiModuleTheory.IwahoriMatrixFactorisation PhiModuleTheory.IwahoriTorusMembership PhiModuleTheory.IwahoriTriangularSubgroups Classicality

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {L : LocalDataAtPrime p O E} {N : ℕ}

theorem iwahoriMatrix_torus_conj (b : L.V → Fin N → ℤ) {z : L.G N} (v : L.V) (hz : IsIwahoriMatrix₂ (L.Ov v) (L.ϖ v) (z v))
    (h1 : ∀ i j, (z v).val i j = 0 ∨ 0 ≤ b v i - b v j) (h2 : ∀ i j, (z⁻¹ v).val i j = 0 ∨ 0 ≤ b v i - b v j) :
    IsIwahoriMatrix₂ (L.Ov v) (L.ϖ v) ((L.tor b * z * (L.tor b)⁻¹) v) := by
  have hinv : ((L.tor b * z * (L.tor b)⁻¹) v)⁻¹ = (L.tor b * z⁻¹ * (L.tor b)⁻¹) v := by
    rw [← Pi.inv_apply]
    group
  have hz' : IsIwahoriMatrix₂ (L.Ov v) (L.ϖ v) (z⁻¹ v) := hz.inv (L.mem v).1
  intro i j
  refine ⟨?_, ?_, fun hji => ?_⟩
  · rw [conj_apply]
    rcases h1 i j with h | h
    · rw [h, zero_mul]; exact zero_mem _
    · exact mul_mem (hz i j).1 (zpow_mem h)
  · rw [hinv, conj_apply]
    rcases h2 i j with h | h
    · rw [h, zero_mul]; exact zero_mem _
    · exact mul_mem (hz' i j).1 (zpow_mem h)
  · rw [conj_apply]
    rcases h1 i j with h | h
    · rw [h, zero_mul, zero_mul]; exact zero_mem _
    · rw [mul_right_comm]
      exact mul_mem ((hz i j).2.2 hji) (zpow_mem h)

theorem torus_conj_mem_upperUnipotentIwahori {a : L.V → Fin N → ℤ} (ha : ∀ v, Antitone (a v)) {x : L.G N} (hx : x ∈ UpperUnipotentIwahori L) :
    L.tor a * x * (L.tor a)⁻¹ ∈ UpperUnipotentIwahori L := by
  have hx' : x⁻¹ ∈ UpperUnipotentIwahori L := inv_mem hx
  have hpos : ∀ z ∈ UpperUnipotentIwahori L, ∀ v i j, (z v).val i j = 0 ∨ 0 ≤ a v i - a v j := fun z hz v i j => by
    rcases lt_or_ge j i with h | h
    · exact Or.inl (((hz v).2 i j).1 h)
    · exact Or.inr (sub_nonneg.mpr (ha v h))
  exact fun v => ⟨iwahoriMatrix_torus_conj a v (hx v).1 (hpos x hx v) (hpos _ hx' v), upperUnitriangular_torus_conj a v (hx v).2⟩

theorem torus_inv_conj_mem_lowerTriangularIwahori {a : L.V → Fin N → ℤ} (ha : ∀ v, Antitone (a v)) {y : L.G N} (hy : y ∈ LowerTriangularIwahoriSubgroup L) :
    (L.tor a)⁻¹ * y * L.tor a ∈ LowerTriangularIwahoriSubgroup L := by
  have e : (L.tor a)⁻¹ * y * L.tor a = L.tor (-a) * y * (L.tor (-a))⁻¹ := by
    rw [← tor_inv, inv_inv]
  rw [e]
  have hy' : y⁻¹ ∈ LowerTriangularIwahoriSubgroup L := inv_mem hy
  have hpos : ∀ z ∈ LowerTriangularIwahoriSubgroup L, ∀ v i j, (z v).val i j = 0 ∨ 0 ≤ (-a) v i - (-a) v j := fun z hz v i j => by
    rcases lt_or_ge i j with h | h
    · exact Or.inl ((hz v).2 i j h)
    · refine Or.inr ?_
      have := ha v h
      simp only [Pi.neg_apply]
      omega
  exact fun v => ⟨iwahoriMatrix_torus_conj (-a) v (hy v).1 (hpos y hy v) (hpos _ hy' v), isLowerTriangularGL_torus_conj (-a) v (hy v).2⟩

theorem conj_cap {a : L.V → Fin N → ℤ} {x : L.G N} (hx : x ∈ UpperUnipotentIwahori L) (h : (L.tor a)⁻¹ * x * L.tor a ∈ L.SemilocalIwahoriSubgroup N) :
    (L.tor a)⁻¹ * x * L.tor a ∈ UpperUnipotentIwahori L := by
  have e : (L.tor a)⁻¹ * x * L.tor a = L.tor (-a) * x * (L.tor (-a))⁻¹ := by
    rw [← tor_inv, inv_inv]
  refine fun v => ⟨(mem_iwahori_iff_forall_place₂ L _).mp h v, ?_⟩
  rw [e]
  exact upperUnitriangular_torus_conj (-a) v (hx v).2

theorem tor_comm (a b : L.V → Fin N → ℤ) : Commute (L.tor a) (L.tor b) := by
  show L.tor a * L.tor b = L.tor b * L.tor a
  rw [← tor_add, ← tor_add, add_comm]

theorem exists_upper_mul_lower_of_mem_iwahori {g : L.G N} (hg : g ∈ L.SemilocalIwahoriSubgroup N) : ∃ x ∈ UpperUnipotentIwahori L, ∃ y ∈ LowerTriangularIwahoriSubgroup L, g = x * y := by
  have h := fun v => iwahoriMatrix_exists_upper_mul_lower (L.mem v).1 (L.mem v).2 ((mem_iwahori_iff_forall_place₂ L g).mp hg v)
  choose x hx1 hx2 y hy1 hy2 e using h
  exact ⟨x, fun v => ⟨hx1 v, hx2 v⟩, y, fun v => ⟨hy1 v, hy2 v⟩, funext e⟩

end PhiModuleTheory.IwahoriTorusConjugation
end
end
section

noncomputable section
namespace PhiModuleTheory.IwahoriTorusDoubleCoset
open PhiModuleTheory.IwahoriTorusMembership PhiModuleTheory.IwahoriTriangularSubgroups PhiModuleTheory.IwahoriTorusConjugation Classicality

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {L : LocalDataAtPrime p O E} {N : ℕ}

theorem upperUnipotentIwahori_le_iwahori : UpperUnipotentIwahori L ≤ L.SemilocalIwahoriSubgroup N := fun x hx => (mem_iwahori_iff_forall_place₂ L x).mpr fun v => (hx v).1
theorem lowerTriangularIwahori_le_iwahori : LowerTriangularIwahoriSubgroup L ≤ L.SemilocalIwahoriSubgroup N := fun x hx => (mem_iwahori_iff_forall_place₂ L x).mpr fun v => (hx v).1

theorem torus_mul_iwahori_mul_torus_mem_doubleCoset {t₁ t₂ k : L.G N} (h₁ : t₁ ∈ L.Tp N) (h₂ : t₂ ∈ L.Tp N) (hk : k ∈ L.SemilocalIwahoriSubgroup N) :
    ∃ x ∈ L.SemilocalIwahoriSubgroup N, ∃ y ∈ L.SemilocalIwahoriSubgroup N, t₁ * k * t₂ = x * (t₁ * t₂) * y := by
  obtain ⟨a, ha, rfl⟩ := (mem_dominantTorus_iff L t₁).mp h₁
  obtain ⟨b, hb, rfl⟩ := (mem_dominantTorus_iff L t₂).mp h₂
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_upper_mul_lower_of_mem_iwahori hk
  refine ⟨_, upperUnipotentIwahori_le_iwahori (torus_conj_mem_upperUnipotentIwahori ha hx), _, lowerTriangularIwahori_le_iwahori (torus_inv_conj_mem_lowerTriangularIwahori hb hy), ?_⟩
  group

theorem mem_iwahoriMonoid_iff (g : L.G N) : g ∈ L.IwahoriDominantMonoid N ↔ ∃ k ∈ L.SemilocalIwahoriSubgroup N, ∃ t ∈ L.Tp N, ∃ k' ∈ L.SemilocalIwahoriSubgroup N, g = k * t * k' := by
  constructor
  · intro h
    rw [LocalDataAtPrime.IwahoriDominantMonoid, Submonoid.sup_eq_closure] at h
    induction h using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨x, hx, 1, one_mem _, 1, one_mem _, by rw [mul_one, mul_one]⟩
      · exact ⟨1, one_mem _, x, hx, 1, one_mem _, by rw [mul_one, one_mul]⟩
    | one => exact ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by rw [mul_one, mul_one]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k₁, hk₁, t₁, ht₁, k₁', hk₁', rfl⟩ := hx
      obtain ⟨k₂, hk₂, t₂, ht₂, k₂', hk₂', rfl⟩ := hy
      obtain ⟨x, hx, y, hy, e⟩ := torus_mul_iwahori_mul_torus_mem_doubleCoset ht₁ ht₂ (mul_mem hk₁' hk₂)
      refine ⟨k₁ * x, mul_mem hk₁ hx, t₁ * t₂, mul_mem ht₁ ht₂, y * k₂', mul_mem hy hk₂', ?_⟩
      calc k₁ * t₁ * k₁' * (k₂ * t₂ * k₂') = k₁ * (t₁ * (k₁' * k₂) * t₂) * k₂' := by group
        _ = _ := by rw [e]; group
  · rintro ⟨k, hk, t, ht, k', hk', rfl⟩
    exact mul_mem (mul_mem (Submonoid.mem_sup_left hk) (Submonoid.mem_sup_right ht))
      (Submonoid.mem_sup_left hk')

end PhiModuleTheory.IwahoriTorusDoubleCoset
end
end
section

noncomputable section
namespace PhiModuleTheory.LocalBasisCoordinateDivisibility

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K] {A : ValuationSubring K} {d : ℕ}
  (bs : Module.Basis (Fin d) ℚ_[p] K) (hint : ∀ x, x ∈ A ↔ ∀ i, ‖bs.repr x i‖ ≤ 1)
theorem repr_smul_one (q : ℚ_[p]) (k : Fin d) : bs.repr (algebraMap ℚ_[p] K q) k = q * bs.repr 1 k := by
  rw [Algebra.algebraMap_eq_smul_one, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]

include hint in
theorem inv_p_not_mem : (algebraMap ℚ_[p] K p)⁻¹ ∉ A := by
  intro h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : bs.repr 1 ≠ 0 := fun h0 => one_ne_zero (bs.repr.map_eq_zero_iff.mp h0)
  obtain ⟨k, hk⟩ : ∃ k, bs.repr 1 k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h1 (Finsupp.ext hc)
  have hpos : 0 < ‖bs.repr 1 k‖ := norm_pos_iff.mpr hk
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖bs.repr 1 k‖)⁻¹ hp1
  have hm := (hint _).mp (pow_mem h n) k
  rw [← map_inv₀, ← map_pow, repr_smul_one bs, norm_mul, norm_pow, norm_inv, Padic.norm_p,
    inv_inv] at hm
  have := mul_lt_mul_of_pos_right hn hpos
  rw [inv_mul_cancel₀ hpos.ne'] at this
  linarith

include hint in
theorem p_div {ϖ : Kˣ} (hϖ : (ϖ : K) ∈ A)
    (fac : ∀ x : Kˣ, ∃ (k : ℤ) (u : Kˣ), u.val ∈ A ∧ (u⁻¹).val ∈ A ∧ x = ϖ ^ k * u) :
    algebraMap ℚ_[p] K p * ((ϖ⁻¹ : Kˣ) : K) ∈ A := by
  have hp0 : algebraMap ℚ_[p] K p ≠ 0 :=
    (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have zm : ∀ n : ℤ, 0 ≤ n → ((ϖ ^ n : Kˣ) : K) ∈ A := fun n hn => by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact pow_mem hϖ k
  obtain ⟨k, u, hu, hu', e⟩ := fac (Units.mk0 _ hp0)
  by_cases hk : 1 ≤ k
  · have e2 : Units.mk0 _ hp0 * ϖ⁻¹ = ϖ ^ (k - 1) * u := by
      rw [e, zpow_sub_one, mul_right_comm]
    have := congrArg Units.val e2
    rw [Units.val_mul, Units.val_mk0, Units.val_mul] at this
    rw [this]
    exact mul_mem (zm _ (by omega)) hu
  · have e2 : (Units.mk0 _ hp0)⁻¹ = ϖ ^ (-k) * u⁻¹ := by
      rw [e, mul_inv, zpow_neg]
    have := congrArg Units.val e2
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mul] at this
    exact absurd (this ▸ mul_mem (zm _ (by omega)) hu') (inv_p_not_mem bs hint)

include hint in
theorem sub_smul_mem {a b : K} (za zb : Fin d → ℤ_[p]) (ha : ∀ k, (za k : ℚ_[p]) = bs.repr a k)
    (hb : ∀ k, (zb k : ℚ_[p]) = bs.repr b k) (M : ℕ)
    (h : ∀ k, PadicInt.toZModPow M (za k) = PadicInt.toZModPow M (zb k)) :
    ((p : ℚ_[p]) ^ M)⁻¹ • (a - b) ∈ A := by
  rw [hint]
  intro k
  rw [map_smul, Finsupp.smul_apply, map_sub, Finsupp.sub_apply, smul_eq_mul]
  have hk := h k
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
  obtain ⟨w, hw⟩ := hk
  have hw' := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hw
  simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, ha, hb] at hw'
  rw [hw', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)),
    one_mul]
  exact PadicInt.norm_le_one w

end PhiModuleTheory.LocalBasisCoordinateDivisibility
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.NearIdentityConjugation
open PhiModuleTheory.IwahoriMatrixLift PhiModuleTheory.UnipotentTriangularElimination PhiModuleTheory.IwahoriTorusMembership PhiModuleTheory.IwahoriTriangularSubgroups Classicality

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {L : LocalDataAtPrime p O E} {N : ℕ}

theorem near_inv_mul {x y : L.G N} (hx : x ∈ UpperUnipotentIwahori L) (D : ℤ)
    (hxy : ∀ v i j, ((y v).val i j - (x v).val i j) * ((L.ϖ v ^ (-D) : (L.K v)ˣ) : L.K v) ∈ L.Ov v)
    (v : L.V) (i j : Fin N) (hij : i ≠ j) :
    ((x⁻¹ * y) v).val i j * ((L.ϖ v ^ (-D) : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  have e : ((x v)⁻¹).val * (y v).val = 1 + ((x v)⁻¹).val * ((y v).val - (x v).val) := by
    rw [mul_sub, ← Units.val_mul (x v)⁻¹ (x v), inv_mul_cancel, Units.val_one]
    abel
  rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, e, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add,
    Matrix.mul_apply, Finset.sum_mul]
  refine sum_mem' fun k _ => ?_
  rw [mul_assoc, Matrix.sub_apply]
  exact mul_mem ((hx v).1 i k).2.1 (hxy v k j)

theorem conj_near {x y : L.G N} (hx : x ∈ UpperUnipotentIwahori L) (hy : y ∈ UpperUnipotentIwahori L) (a : L.V → Fin N → ℤ) (D : ℤ)
    (hD : ∀ v i j, a v i - a v j ≤ D)
    (hxy : ∀ v i j, ((y v).val i j - (x v).val i j) * ((L.ϖ v ^ (-D) : (L.K v)ˣ) : L.K v) ∈ L.Ov v)
    (hyx : ∀ v i j, ((x v).val i j - (y v).val i j) * ((L.ϖ v ^ (-D) : (L.K v)ˣ) : L.K v) ∈ L.Ov v) :
    (L.tor a)⁻¹ * (x⁻¹ * y) * L.tor a ∈ UpperUnipotentIwahori L := by
  have e : ∀ z : L.G N, (L.tor a)⁻¹ * z * L.tor a = L.tor (-a) * z * (L.tor (-a))⁻¹ := fun z => by
    rw [← tor_inv, inv_inv]
  have hz : x⁻¹ * y ∈ UpperUnipotentIwahori L := mul_mem (inv_mem hx) hy
  have hent : ∀ z ∈ UpperUnipotentIwahori L, (∀ v i j, i ≠ j → (z v).val i j * ((L.ϖ v ^ (-D) : (L.K v)ˣ) : L.K v) ∈ L.Ov v) →
      ∀ v i j, ((L.tor (-a) * z * (L.tor (-a))⁻¹ : L.G N) v).val i j ∈ L.Ov v := fun z hz hd v i j => by
    rw [conj_apply]
    by_cases hij : i = j
    · subst hij
      rw [sub_self, zpow_zero, Units.val_one, mul_one]
      exact ((hz v).1 i i).1
    · have ee : ((L.ϖ v ^ ((-a) v i - (-a) v j) : (L.K v)ˣ) : L.K v) =
          ((L.ϖ v ^ (-D) : (L.K v)ˣ) : L.K v) * ((L.ϖ v ^ (D + ((-a) v i - (-a) v j)) : (L.K v)ˣ) : L.K v) := by
        rw [← Units.val_mul, ← _root_.zpow_add, neg_add_cancel_left]
      rw [ee, ← mul_assoc]
      refine mul_mem (hd v i j hij) (zpow_mem ?_)
      have := hD v i j
      simp only [Pi.neg_apply]
      omega
  rw [e]
  refine fun v => ⟨fun i j => ⟨hent _ hz (near_inv_mul hx D hxy) v i j, ?_, fun hji => ?_⟩,
    upperUnitriangular_torus_conj (-a) v (hz v).2⟩
  · have hinv : ((L.tor (-a) * (x⁻¹ * y) * (L.tor (-a))⁻¹) v)⁻¹ =
        (L.tor (-a) * (y⁻¹ * x) * (L.tor (-a))⁻¹) v := by
      rw [← Pi.inv_apply]
      group
    rw [hinv]
    exact hent _ (mul_mem (inv_mem hy) hx) (near_inv_mul hy D hyx) v i j
  · rw [((upperUnitriangular_torus_conj (-a) v (hz v).2) i j).1 hji, zero_mul]
    exact zero_mem _

end PhiModuleTheory.NearIdentityConjugation
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.IwahoriFiniteIndex
open PhiModuleTheory.IwahoriMatrixLift PhiModuleTheory.UnipotentTriangularElimination PhiModuleTheory.IwahoriTorusMembership PhiModuleTheory.IwahoriTriangularSubgroups PhiModuleTheory.LocalBasisCoordinateDivisibility PhiModuleTheory.NearIdentityConjugation Classicality

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {L : LocalDataAtPrime p O E} {N : ℕ}

def coordZ (v : L.V) (b : L.K v) (hb : b ∈ L.Ov v) : Fin (L.d v) → ℤ_[p] :=
  fun k => ⟨(L.bs v).repr b k, (L.int v b).mp hb k⟩

theorem close (v : L.V) (D : ℕ) {b c : L.K v} (hb : b ∈ L.Ov v) (hc : c ∈ L.Ov v)
    (h : ∀ k, PadicInt.toZModPow D (coordZ v b hb k) = PadicInt.toZModPow D (coordZ v c hc k)) :
    (b - c) * ((L.ϖ v ^ (-(D : ℤ)) : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  have h1 := sub_smul_mem (L.bs v) (L.int v) (coordZ v b hb) (coordZ v c hc) (fun k => rfl) (fun k => rfl) D h
  have h2 := p_div (L.bs v) (L.int v) (L.mem v).1 (L.fac v)
  have hp0 : algebraMap ℚ_[p] (L.K v) p ≠ 0 :=
    (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have e : (b - c) * ((L.ϖ v ^ (-(D : ℤ)) : (L.K v)ˣ) : L.K v) =
      (((p : ℚ_[p]) ^ D)⁻¹ • (b - c)) * (algebraMap ℚ_[p] (L.K v) p * ((L.ϖ v)⁻¹ : (L.K v)ˣ)) ^ D := by
    rw [Algebra.smul_def, mul_pow, map_inv₀, map_pow, _root_.zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
    field_simp
  rw [e]
  exact mul_mem h1 (pow_mem h2 D)

theorem fin_index (a : L.V → Fin N → ℤ) :
    ((UpperUnipotentIwahori L).map (MulAut.conj (L.tor a)).toMonoidHom).relIndex (UpperUnipotentIwahori L) ≠ 0 := by
  classical
  obtain ⟨M, hM⟩ := Finite.exists_le (fun q : L.V × Fin N × Fin N => a q.1 q.2.1 - a q.1 q.2.2)
  set D : ℕ := M.toNat
  have hD : ∀ v i j, a v i - a v j ≤ (D : ℤ) := fun v i j => (hM (v, i, j)).trans (Int.self_le_toNat M)
  have : NeZero (p ^ D) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set H := (UpperUnipotentIwahori L).map (MulAut.conj (L.tor a)).toMonoidHom
  let φ : UpperUnipotentIwahori L → (∀ v, Fin N → Fin N → Fin (L.d v) → ZMod (p ^ D)) := fun x v i j k =>
    PadicInt.toZModPow D (coordZ v ((x.1 v).val i j) (((x.2 v).1 i j).1) k)
  have key : ∀ x y : UpperUnipotentIwahori L, φ x = φ y → (x : UpperUnipotentIwahori L ⧸ H.subgroupOf (UpperUnipotentIwahori L)) = y := by
    intro x y h
    have hc : ∀ v i j k, PadicInt.toZModPow D (coordZ v ((x.1 v).val i j) (((x.2 v).1 i j).1) k) =
        PadicInt.toZModPow D (coordZ v ((y.1 v).val i j) (((y.2 v).1 i j).1) k) := fun v i j k =>
      congrFun (congrFun (congrFun (congrFun h v) i) j) k
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    refine ⟨_, conj_near x.2 y.2 a D hD (fun v i j => close v D _ _ fun k => (hc v i j k).symm)
      (fun v i j => close v D _ _ fun k => hc v i j k), ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have : Finite (UpperUnipotentIwahori L ⧸ H.subgroupOf (UpperUnipotentIwahori L)) := by
    let f : (∀ v, Fin N → Fin N → Fin (L.d v) → ZMod (p ^ D)) → UpperUnipotentIwahori L ⧸ H.subgroupOf (UpperUnipotentIwahori L) :=
      fun c => if h : ∃ x, φ x = c then QuotientGroup.mk (s := H.subgroupOf (UpperUnipotentIwahori L)) h.choose else QuotientGroup.mk (s := H.subgroupOf (UpperUnipotentIwahori L)) (1 : UpperUnipotentIwahori L)
    refine Finite.of_surjective f fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H x =>
      have h : ∃ y, φ y = φ x := ⟨x, rfl⟩
      refine ⟨φ x, ?_⟩
      simp only [f, dif_pos h]
      exact key _ _ h.choose_spec
  exact Subgroup.index_ne_zero_of_finite

end PhiModuleTheory.IwahoriFiniteIndex
end
end
section

noncomputable section
namespace PhiModuleTheory.IwahoriFactorMembership
open PhiModuleTheory.IwahoriTorusMembership PhiModuleTheory.IwahoriTriangularSubgroups PhiModuleTheory.IwahoriTorusConjugation PhiModuleTheory.IwahoriTorusDoubleCoset PhiModuleTheory.IwahoriFiniteIndex Classicality

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {L : LocalDataAtPrime p O E} {N : ℕ}

theorem iwFac : IwahoriFactorization (L.SemilocalIwahoriSubgroup N) (UpperUnipotentIwahori L) (LowerTriangularIwahoriSubgroup L) (L.Tp N) where
  lp := upperUnipotentIwahori_le_iwahori
  lm := lowerTriangularIwahori_le_iwahori
  fac _ hk := exists_upper_mul_lower_of_mem_iwahori hk
  com t ht t' ht' := by
    obtain ⟨a, _, rfl⟩ := (mem_dominantTorus_iff L t).mp ht
    obtain ⟨b, _, rfl⟩ := (mem_dominantTorus_iff L t').mp ht'
    exact tor_comm a b
  cp t ht _ hx := by
    obtain ⟨a, ha, rfl⟩ := (mem_dominantTorus_iff L t).mp ht
    exact torus_conj_mem_upperUnipotentIwahori ha hx
  cm t ht _ hy := by
    obtain ⟨a, ha, rfl⟩ := (mem_dominantTorus_iff L t).mp ht
    exact torus_inv_conj_mem_lowerTriangularIwahori ha hy
  cap t ht _ hx h := by
    obtain ⟨a, _, rfl⟩ := (mem_dominantTorus_iff L t).mp ht
    exact conj_cap hx h
  fin t ht := by
    obtain ⟨a, _, rfl⟩ := (mem_dominantTorus_iff L t).mp ht
    exact fin_index a

theorem mem_upperUnipotentIwahori_iff (g : L.G N) : g ∈ UpperUnipotentIwahori L ↔ g ∈ L.SemilocalIwahoriSubgroup N ∧ ∀ v i j, (j < i → (g v).val i j = 0) ∧ (g v).val i i = 1 :=
  ⟨fun h => ⟨upperUnipotentIwahori_le_iwahori h, fun v i j => (h v).2 i j⟩, fun h v => ⟨(mem_iwahori_iff_forall_place₂ L g).mp h.1 v, fun i j => h.2 v i j⟩⟩

end PhiModuleTheory.IwahoriFactorMembership
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.DecompositionDiagonal

variable {F : Type} [Field F] {N : ℕ}

theorem dec_diag (π : Fin N → F) (U U' b : Matrix (Fin N) (Fin N) F) (hU : U.BlockTriangular id)
    (hUd : ∀ i, U i i = 1) (hU' : U'.BlockTriangular id) (hU'd : ∀ i, U' i i = 1)
    (hb : ∀ i j, i < j → b i j = 0) (h : diagonal π * U = U' * b) :
    (∀ i, b i i = π i) ∧ ∀ i j, U' i j * π j = π i * U i j := by
  have hdet : IsUnit U'.det := by
    rw [det_of_isUpperTriangular hU', Finset.prod_eq_one fun i _ => hU'd i]
    exact isUnit_one
  let _ := invertibleOfIsUnitDet U' hdet
  have hW := blockTriangular_inv_of_blockTriangular hU'
  have hbe : b = U'⁻¹ * (diagonal π * U) := by
    rw [h, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hbu : b.BlockTriangular id := by
    rw [hbe]
    exact hW.mul ((blockTriangular_diagonal π).mul hU)
  have hbd : ∀ i j, i ≠ j → b i j = 0 := fun i j hij => by
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact hb i j hij
    · exact hbu hij
  have hent : ∀ i j, (diagonal π * U) i j = U' i j * b j j := fun i j => by
    rw [h, Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk; rw [hbd k j hk, mul_zero]
    · simp
  have hdiag : ∀ i, b i i = π i := fun i => by
    have := hent i i
    rw [diagonal_mul, hUd, hU'd, mul_one, one_mul] at this
    exact this.symm
  refine ⟨hdiag, fun i j => ?_⟩
  have := hent i j
  rw [diagonal_mul, hdiag] at this
  exact this.symm

end PhiModuleTheory.DecompositionDiagonal
end
end
section

open Matrix

noncomputable section
namespace PhiModuleTheory.UnipotentMatrixTorusDecomposition
open PhiModuleTheory.DecompositionDiagonal PhiModuleTheory.IwahoriTorusMembership Classicality

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {L : LocalDataAtPrime p O E} {N : ℕ}

theorem unitriangularMatrix_of_lt {S : Type} [CommRing S] (y : {x : Fin N × Fin N // x.1 < x.2} → S) {i j : Fin N} (h : i < j) :
    upperUnipotentMatrix y i j = y ⟨(i, j), h⟩ := by
  simp [upperUnipotentMatrix, h]

theorem unitriangularMatrix_map_blockTriangular {S : Type} [CommRing S] (y : {x : Fin N × Fin N // x.1 < x.2} → S) (f : S →+* E) :
    ((upperUnipotentMatrix y).map f).BlockTriangular id := fun i j hji => by
  simp only [id] at hji
  have h1 : ¬ i < j := not_lt.mpr hji.le
  simp [upperUnipotentMatrix, h1, hji.ne']

theorem unitriangularMatrix_map_diag {S : Type} [CommRing S] (y : {x : Fin N × Fin N // x.1 < x.2} → S) (f : S →+* E) (i : Fin N) :
    (upperUnipotentMatrix y).map f i i = 1 := by
  simp [upperUnipotentMatrix]

theorem unit_eq_one (hinj : Function.Injective (algebraMap O E)) {w : O} (hw : ¬ IsUnit w)
    (hw0 : algebraMap O E w ≠ 0) (u : Oˣ) (n : ℤ)
    (h : algebraMap O E u = algebraMap O E w ^ n) : u = 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, ← map_pow] at h
    have h2 := hinj h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Units.ext (by rw [h2, pow_zero, Units.val_one])
    · exact absurd ((isUnit_pow_iff hm.ne').mp (h2 ▸ u.isUnit)) hw
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, neg_zero, zpow_zero, ← map_one (algebraMap O E)] at h
      exact Units.ext (hinj h)
    · have h3 : algebraMap O E (u * w ^ m) = 1 := by
        rw [map_mul, h, map_pow, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hw0)]
      have h4 : (u : O) * w ^ m = 1 := hinj (h3.trans (map_one _).symm)
      exact absurd ((isUnit_pow_iff hm.ne').mp (isUnit_of_mul_isUnit_right (h4 ▸ isUnit_one))) hw

theorem dec_tor (hinj : Function.Injective (algebraMap O E)) {a : L.V → Fin N → ℤ} (ha : ∀ v, Antitone (a v))
    {y y' : L.Var N → O} {u : L.Emb → Fin N → Oˣ} (hdec : LocalDataAtPrime.Dec (L.tor a) y y' u) (w0 : L.Emb → O)
    (hw0 : ∀ e, algebraMap O E (w0 e) = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e))) :
    (∀ e i, u e i = 1) ∧
      ∀ x : L.Var N, y' x = w0 x.1 ^ (a (L.pl x.1) x.2.1.1 - a (L.pl x.1) x.2.1.2).toNat * y x := by
  have key : ∀ e, (∀ i, u e i = 1) ∧ ∀ (i j : Fin N) (h : i < j),
      y' (e, ⟨(i, j), h⟩) = w0 e ^ (a (L.pl e) i - a (L.pl e) j).toNat * y (e, ⟨(i, j), h⟩) := by
    intro e
    obtain ⟨b, k, hb, hbd, heq⟩ := hdec e
    set W := L.τ e (L.ϖ (L.pl e) : L.K (L.pl e))
    have hW : W ≠ 0 := fun h0 => (L.ϖ (L.pl e)).ne_zero
      ((L.τ e : L.K (L.pl e) →+* E).injective (h0.trans (map_zero _).symm))
    have hmap : ((L.tor a) (L.pl e)).val.map (L.τ e) = diagonal fun i => W ^ (a (L.pl e) i) := by
      rw [tor_val, diagonal_map (map_zero _)]
      congr 1
      funext i
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
    rw [hmap] at heq
    obtain ⟨hd1, hd2⟩ := dec_diag _ _ _ b (unitriangularMatrix_map_blockTriangular _ _) (unitriangularMatrix_map_diag _ _) (unitriangularMatrix_map_blockTriangular _ _) (unitriangularMatrix_map_diag _ _) hb heq
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · have h1 := (hbd i).symm.trans (hd1 i)
      refine unit_eq_one hinj (L.τϖ e (w0 e) (hw0 e)) (by rw [hw0]; exact hW) (u e i) (a (L.pl e) i - k i) ?_
      rw [hw0, zpow_sub₀ hW, eq_div_iff (zpow_ne_zero _ hW), mul_comm]
      exact h1
    · have h2 := hd2 i j
      rw [Matrix.map_apply, Matrix.map_apply, unitriangularMatrix_of_lt _ h, unitriangularMatrix_of_lt _ h] at h2
      apply hinj
      rw [map_mul, map_pow, hw0]
      have hle := ha (L.pl e) h.le
      have hd : a (L.pl e) i = a (L.pl e) j + ((a (L.pl e) i - a (L.pl e) j).toNat : ℤ) := by omega
      rw [hd, zpow_add₀ hW, zpow_natCast] at h2
      refine mul_right_cancel₀ (zpow_ne_zero (a (L.pl e) j) hW) ?_
      rw [h2]
      ring
  refine ⟨fun e i => (key e).1 i, fun x => ?_⟩
  obtain ⟨e, ⟨⟨i, j⟩, h⟩⟩ := x
  exact (key e).2 i j h

end PhiModuleTheory.UnipotentMatrixTorusDecomposition
end
end
section

noncomputable section
namespace PhiModuleTheory.AntitoneGapProductDivisibility

theorem gapAnti {N : ℕ} {f : Fin N → ℤ} (hf : StrictAnti f) {i j : Fin N} (h : i ≤ j) :
    (j : ℕ) - (i : ℕ) ≤ (f i - f j).toNat := by
  have key : ∀ n : ℕ, ∀ i j : Fin N, (j : ℕ) = i + n → f j + n ≤ f i := by
    intro n
    induction n with
    | zero =>
      intro i j hij
      have : j = i := Fin.ext (by simpa using hij)
      subst this
      simp
    | succ n ih =>
      intro i j hij
      have hj' : (i : ℕ) + n < N := by omega
      have h1 := ih i ⟨i + n, hj'⟩ rfl
      have h2 : f j < f ⟨i + n, hj'⟩ := hf (Fin.mk_lt_of_lt_val (by omega))
      push_cast
      omega
  have := key ((j : ℕ) - i) i j (by have : (i : ℕ) ≤ j := h; omega)
  omega

variable {O ι : Type} [CommRing O]

theorem prod_subst (j : ι →₀ ℕ) (w y : ι → O) (n : ι → ℕ) :
    (j.prod fun x k => (w x ^ n x * y x) ^ k) = (j.prod fun x k => w x ^ (n x * k)) * j.prod fun x k => y x ^ k := by
  rw [← Finsupp.prod_mul]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [mul_pow, pow_mul]

theorem dvd_prod_pow (j : ι →₀ ℕ) {ϖ : O} (w : ι → O) (n d : ι → ℕ) (hw : ∀ x, ϖ ∣ w x) (hnd : ∀ x, d x ≤ n x) :
    ϖ ^ (j.sum fun x k => k * d x) ∣ j.prod fun x k => w x ^ (n x * k) := by
  rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun x _ => ?_
  refine (pow_dvd_pow ϖ ?_).trans (pow_dvd_pow_of_dvd (hw x) _)
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (hnd x)

end PhiModuleTheory.AntitoneGapProductDivisibility
end
end
section

open IsLocalRing

noncomputable section
namespace PhiModuleTheory.TorusDiagonalAction
open PhiModuleTheory.UnipotentMatrixTorusDecomposition PhiModuleTheory.AntitoneGapProductDivisibility Classicality

theorem torus_diag {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field E] [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} {L : LocalDataAtPrime p O E} (hO : CoefficientRingConditions p O E ϖ)
    {N C : ℕ} {β η : L.Emb → Fin N → ℤ}
    {𝔞 : MonoidActionMatrices (PowerSeries O) (L.IwahoriDominantMonoid N) (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C} (hP : LocalDataAtPrime.Pts β η 𝔞)
    (hId : T.PtsId) {a : L.V → Fin N → ℤ} (h : L.tor a ∈ L.IwahoriDominantMonoid N) (ha : ∀ v, StrictAnti (a v)) :
    (∀ j l, j ≠ l → 𝔞.a ⟨_, h⟩ j l = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a ⟨_, h⟩ j j := by
  have := hO.frac
  have hinj : Function.Injective (algebraMap O E) := IsFractionRing.injective O E
  choose w0 hw0 using fun e => RingHom.mem_range.mp (L.τint e _ (L.mem (L.pl e)).1)
  have hϖw : ∀ e, ϖ ∣ w0 e := fun e => by
    have hm : w0 e ∈ maximalIdeal O := (mem_maximalIdeal _).mpr (L.τϖ e _ (hw0 e))
    rw [hO.irr.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    exact hm
  set δ : L.IwahoriDominantMonoid N := ⟨_, h⟩
  let n : L.Var N → ℕ := fun x => (a (L.pl x.1) x.2.1.1 - a (L.pl x.1) x.2.1.2).toNat
  let cj : L.MonomialExponent N → O := fun j => j.prod fun x k => w0 x.1 ^ (n x * k)
  let c : L.MonomialExponent N → L.MonomialExponent N → PowerSeries O := fun j l => 𝔞.a δ j l - if l = j then PowerSeries.C (cj j) else 0
  have hc : ∀ j l, c j l = 0 := by
    intro j
    refine hId p O E ϖ L hO (L.Var N) (c j) (fun R => ?_) (fun y ev r hev R => ?_)
    · refine (𝔞.fin (LocalDataAtPrime.deg j + C * R)).subset fun l hl => ?_
      by_contra hdeg
      apply hl
      have hlj : l ≠ j := fun e => hdeg (e ▸ Nat.le_add_right _ _)
      simp only [c, if_neg hlj, sub_zero]
      exact 𝔞.bnd δ j l R (by simp only [Set.mem_ofPred_eq] at hdeg; omega)
    · have hC : ∀ x, ev (PowerSeries.C x) = x := fun x => by
        simpa [PowerSeries.algebraMap_apply] using ev.commutes x
      refine ⟨(𝔞.fin (LocalDataAtPrime.deg j + C * R)).toFinset ∪ {j}, fun S hS => ?_⟩
      obtain ⟨y', u, hdec, hpts⟩ := hP δ y
      obtain ⟨hu, hy'⟩ := dec_tor hinj (fun v => (ha v).antitone) hdec w0 hw0
      have hjS : j ∈ S := hS (Finset.mem_union_right _ (Finset.mem_singleton_self j))
      have hd := hpts ev r hev j R S fun l hl => hS (Finset.mem_union_left _ (by simpa using hl))
      simp only [hu, one_zpow, Finset.prod_const_one, Units.val_one, one_mul, hy'] at hd
      rw [prod_subst j (fun x => w0 x.1) y n] at hd
      have e1 : ∀ l, ev (c j l) * (l.prod fun x k => y x ^ k) =
          ev (𝔞.a δ j l) * (l.prod fun x k => y x ^ k) -
            (if l = j then cj j * (j.prod fun x k => y x ^ k) else 0) := fun l => by
        by_cases hl : l = j
        · subst hl
          simp only [c, if_true, map_sub, hC, sub_mul]
        · simp only [c, if_neg hl, sub_zero]
      rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_sub_distrib, Finset.sum_ite_eq' S j, if_pos hjS]
      exact hd
  refine ⟨fun j l hjl => ?_, fun j => ?_⟩
  · have := hc j l
    simp only [c, if_neg (Ne.symm hjl), sub_zero] at this
    exact this
  · have := hc j j
    simp only [c, if_true, sub_eq_zero] at this
    rw [this, ← map_pow]
    refine map_dvd PowerSeries.C (dvd_prod_pow j (fun x => w0 x.1) n (fun x => x.2.1.2.val - x.2.1.1.val)
      (fun x => hϖw x.1) fun x => gapAnti (ha (L.pl x.1)) x.2.2.le)

end PhiModuleTheory.TorusDiagonalAction
end
end
