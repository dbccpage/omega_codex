import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.WeightRangeLaw
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.HodgeTypeIntersection
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.Saturation
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace MaximalIdealGenerators₂

variable {l : ℕ} [Fact l.Prime]

theorem adj_const {E : Cf l} (R : CompleteNoetherianLocalAlgebra E) (S : Set R.R) {a : R.R}
    (ha : a ∈ Algebra.adjoin (OE E) S) :
    ∃ c : OE E, a - algebraMap (OE E) R.R c ∈ Ideal.span S := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, by simpa using Ideal.subset_span hx⟩
  | algebraMap r => exact ⟨r, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    have e : x + y - algebraMap (OE E) R.R (c + d) =
        (x - algebraMap (OE E) R.R c) + (y - algebraMap (OE E) R.R d) := by
      rw [map_add]; ring
    rw [e]; exact add_mem hc hd
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c * d, ?_⟩
    have e : x * y - algebraMap (OE E) R.R (c * d) =
        (x - algebraMap (OE E) R.R c) * y + algebraMap (OE E) R.R c * (y - algebraMap (OE E) R.R d) := by
      rw [map_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hd)

theorem maxGen : FramedDeformation.BlockLiftStatements.MaxGen := by
  intro l _ E R S fd hS hgen
  obtain ⟨-, ⟨ϖ, hϖ, hdiv⟩, -, -, hloc, -, hmem⟩ := LocalLiftingRing.oEx l E fd
  set w := algebraMap (OE E) R.R ϖ with hw
  set J : Ideal R.R := Ideal.span (insert w S) with hJdef
  have h1 : maximalIdeal R.R ≤ J ⊔ maximalIdeal R.R • maximalIdeal R.R := by
    intro f hf
    obtain ⟨a, ha, hfa⟩ := hgen f 2
    obtain ⟨c, hc⟩ := adj_const R S ha
    have hfa1 : f - a ∈ maximalIdeal R.R := Ideal.pow_le_self two_ne_zero hfa
    have ham : a ∈ maximalIdeal R.R := by
      have e : a = f - (f - a) := by ring
      rw [e]; exact sub_mem hf hfa1
    have hcm : algebraMap (OE E) R.R c ∈ maximalIdeal R.R := by
      have h' : a - algebraMap (OE E) R.R c ∈ maximalIdeal R.R := Ideal.span_le.2 hS hc
      have e : algebraMap (OE E) R.R c = a - (a - algebraMap (OE E) R.R c) := by ring
      rw [e]; exact sub_mem ham h'
    have hc1 : ‖(c : Ql l)‖ < 1 := by
      by_contra h
      have hu : IsUnit c := by
        letI := hloc
        by_contra hu
        exact h ((hmem c).1 ((IsLocalRing.mem_maximalIdeal _).2 hu))
      exact (IsLocalRing.mem_maximalIdeal _).1 hcm (hu.map _)
    obtain ⟨d, hd⟩ := hdiv c hc1
    have hcJ : algebraMap (OE E) R.R c ∈ J := by
      rw [hd, map_mul]
      exact J.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))
    have haJ : a ∈ J := by
      have h' : a - algebraMap (OE E) R.R c ∈ J := Ideal.span_mono (Set.subset_insert _ _) hc
      have e : a = (a - algebraMap (OE E) R.R c) + algebraMap (OE E) R.R c := by ring
      rw [e]; exact J.add_mem h' hcJ
    have e : f = a + (f - a) := by ring
    rw [e]
    exact Submodule.add_mem_sup haJ (by rw [Ideal.smul_eq_mul, ← sq]; exact hfa)
  have h2 : maximalIdeal R.R ≤ J :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson _) h1
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (maximalIdeal R.R)
  have hT : ∀ g ∈ G, ∃ T : Finset R.R, (↑T : Set R.R) ⊆ insert w S ∧ g ∈ Ideal.span (↑T : Set R.R) :=
    fun g hg => Submodule.mem_span_finite_of_mem_span (h2 (hG ▸ Submodule.subset_span hg))
  choose T hT1 hT2 using hT
  let F : Finset R.R := (G.attach.biUnion fun g => T g.1 g.2).filter (· ∈ S)
  refine ⟨ϖ, F, hϖ, fun x hx => (Finset.mem_filter.1 hx).2, le_antisymm ?_ ?_⟩
  · rw [← hG, Ideal.span, Submodule.span_le]
    intro g hg
    refine Ideal.span_mono ?_ (hT2 g hg)
    intro x hx
    rcases hT1 g hg hx with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, hx⟩, h⟩)
  · exact Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨R.lam ϖ hϖ, fun x hx => hS (Finset.mem_filter.1 hx).2⟩)

end MaximalIdealGenerators₂
end FramedDeformation
end

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace DilationRingAssembly
open BlockLiftStatements TriangularBlockAlgebra BlockEntryFormulas BlockQuotientRepresentation BlockQuotientLift DilationDatum

theorem dilCore_of (hP : DilationPointStatement.Pts) : DilationRingStatements.DilCore := by
  intro l _ m lo hi c k P hlh hAt E fd hL
  have hG : Good l (loc k P) := LocalLiftingRing.goodLoc l k P Fact.out hAt.1 hAt.2.1
  obtain ⟨T2, ρ2, u2⟩ := LocalLiftingRing.univEx l (m + m) E (loc k P) (fun _ => 1) fd hG (over_one k hAt.1 _ _)
  obtain ⟨T1, ρT, uT⟩ := LocalLiftingRing.univEx l m E (loc k P) (fun _ => 1) fd hG (over_one k hAt.1 _ _)
  obtain ⟨I, hI⟩ := BoxCuttingElement.cut l m lo hi hlh k P E T1 ρT ⟨hAt, fd, hL, uT⟩
  obtain ⟨v, hv, -⟩ := uT.2 (R1 c u2.1) (upperLeftBlockRep c (loc k P) ρ2) (upperLeftBlockRep_isLift c u2.1)
  let D : Dat l m c E (loc k P) := ⟨T2, ρ2, u2, T1, ρT, uT, I, v, hv⟩
  obtain ⟨ϖ, F, hϖ, hF, hm⟩ :=
    MaximalIdealGenerators₂.maxGen l E D.R (DilationCoordinateGenerators.DilatedCoordinateImage D) fd (DilationCoordinateGenerators.zset_subset_maximalIdeal D) (DilationCoordinateGenerators.gen D fd hG.1)
  refine ⟨D.R, D.rho, ⟨D.rho_hom, D.rho_cont, fun g hg a b => D.rho_span hg a b, fun z σ h => ?_⟩,
    fun f N => ?_, ⟨ϖ, F, hϖ, hF.trans (DilationCoordinateGenerators.zset_subset_zs D), hm⟩, hP l m lo hi c k P E D fd hG hI⟩
  · exact (hI _ σ (D.pt_T1 z h)).1 (D.pt_I z)
  · obtain ⟨a, ha, h⟩ := DilationCoordinateGenerators.gen D fd hG.1 f N
    exact ⟨a, Algebra.adjoin_mono (DilationCoordinateGenerators.zset_subset_zs D) ha, h⟩

end DilationRingAssembly

theorem DilationRingStatements.dilCore_holds : DilationRingStatements.DilCore := DilationRingAssembly.dilCore_of DilationPointProof.pts

end FramedDeformation
end

end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace FiniteCompleteLocalAlgebra
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section gen
variable {R : Type} [CommRing R] [Algebra (OE E) R] {𝔭 : Ideal R} {y : R → OE E}
  (hy : ∀ r, r - algebraMap (OE E) R (y r) ∈ 𝔭) {s : Set R} (hs : Ideal.span s = 𝔭)
include hy hs

theorem exists_adjoin_sub_mem_sq : ∀ w ∈ 𝔭, ∃ a ∈ Algebra.adjoin (OE E) s, a ∈ 𝔭 ∧ w - a ∈ 𝔭 ^ 2 := by
  intro w hw
  rw [← hs] at hw
  induction hw using Submodule.span_induction with
  | mem p hp => exact ⟨p, Algebra.subset_adjoin hp, hs ▸ Ideal.subset_span hp, by simp⟩
  | zero => exact ⟨0, zero_mem _, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', h1, h2, h3⟩ := ha
    obtain ⟨b', h4, h5, h6⟩ := hb
    exact ⟨a' + b', add_mem h1 h4, add_mem h2 h5, by rw [add_sub_add_comm]; exact add_mem h3 h6⟩
  | smul r w hw' hw =>
    obtain ⟨a, h1, h2, h3⟩ := hw
    refine ⟨algebraMap (OE E) R (y r) * a, mul_mem (Subalgebra.algebraMap_mem _ _) h1,
      Ideal.mul_mem_left _ _ h2, ?_⟩
    have e : r • w - algebraMap (OE E) R (y r) * a =
        (r - algebraMap (OE E) R (y r)) * w + algebraMap (OE E) R (y r) * (w - a) := by
      rw [smul_eq_mul]; ring
    rw [e, pow_two]
    exact add_mem (Ideal.mul_mem_mul (hy r) (hs ▸ hw')) (Ideal.mul_mem_left _ _ (pow_two 𝔭 ▸ h3))

theorem exists_adjoin_mem_pow_sub_mem_pow_succ : ∀ n : ℕ, ∀ q ∈ 𝔭 ^ n, ∃ a ∈ Algebra.adjoin (OE E) s, a ∈ 𝔭 ^ n ∧ q - a ∈ 𝔭 ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro q _
    exact ⟨algebraMap (OE E) R (y q), Subalgebra.algebraMap_mem _ _, by simp, by simpa using hy q⟩
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq (fun x hx w hw => ?_) (fun u v hu hv => ?_)
    · obtain ⟨a, h1, h2, h3⟩ := ih x hx
      obtain ⟨b, h4, h5, h6⟩ := exists_adjoin_sub_mem_sq hy hs w hw
      refine ⟨a * b, mul_mem h1 h4, pow_succ 𝔭 n ▸ Ideal.mul_mem_mul h2 h5, ?_⟩
      have e : x * w - a * b = (x - a) * w + a * (w - b) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · rw [pow_succ 𝔭 (n + 1)]; exact Ideal.mul_mem_mul h3 hw
      · rw [show n + 1 + 1 = n + 2 by omega, pow_add]; exact Ideal.mul_mem_mul h2 h6
    · obtain ⟨a, h1, h2, h3⟩ := hu
      obtain ⟨b, h4, h5, h6⟩ := hv
      exact ⟨a + b, add_mem h1 h4, add_mem h2 h5, by rw [add_sub_add_comm]; exact add_mem h3 h6⟩

theorem exists_adjoin_sub_mem_pow : ∀ n : ℕ, ∀ r : R, ∃ a ∈ Algebra.adjoin (OE E) s, r - a ∈ 𝔭 ^ n := by
  intro n
  induction n with
  | zero => exact fun r => ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    intro r
    obtain ⟨a, h1, h2⟩ := ih r
    obtain ⟨b, h4, -, h6⟩ := exists_adjoin_mem_pow_sub_mem_pow_succ hy hs n (r - a) h2
    exact ⟨a + b, add_mem h1 h4, by rw [← sub_sub]; exact h6⟩

theorem img_mem {B : Type} [CommRing B] [Algebra (OE E) B] (f : R →ₐ[OE E] B) {d : ℕ}
    (hf : ∀ r ∈ 𝔭 ^ d, f r = 0) (B₀ : Subalgebra (OE E) B) (hB : ∀ p ∈ s, f p ∈ B₀) (r : R) :
    f r ∈ B₀ := by
  obtain ⟨a, ha, h⟩ := exists_adjoin_sub_mem_pow hy hs d r
  have e : f r = f a + f (r - a) := by rw [map_sub]; ring
  rw [e, hf _ h, add_zero]
  exact (Algebra.adjoin_le (S := B₀.comap f) hB) ha

end gen

end FiniteCompleteLocalAlgebra
end FramedDeformation
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace FiniteCompleteLocalAlgebra
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section loc
variable {B : Type} [CommRing B] [Algebra E B] [Algebra (OE E) B]
  (hOB : ∀ o : OE E, algebraMap (OE E) B o = algebraMap E B ⟨o, o.2.1⟩) [IsLocalRing B]
  (π : B →ₐ[E] E) {D : ℕ} (hD : maximalIdeal B ^ D = ⊥) (B₀ : Subalgebra (OE E) B)
  (hπ : ∀ b ∈ B₀, ∃ o : OE E, ((π b : E) : Ql l) = o)

include hOB in
theorem pi_alg (o : OE E) : ((π (algebraMap (OE E) B o) : E) : Ql l) = o := by
  rw [hOB, π.commutes]; rfl

theorem ker_pi {x : B} (h : ((π x : E) : Ql l) = 0) : x ∈ maximalIdeal B := by
  have m := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π fun a => ⟨_, π.commutes a⟩)
  rw [← m, RingHom.mem_ker]
  exact Subtype.ext h

include hD in
theorem nilp {x : B} (h : ((π x : E) : Ql l) = 0) : x ^ D = 0 := by
  have := Ideal.pow_mem_pow (ker_pi π h) D
  rwa [hD, Ideal.mem_bot] at this

include hOB hD hπ in
theorem sub_nil (b : B₀) : ∃ o : OE E, ((π b : E) : Ql l) = o ∧
    (b - algebraMap (OE E) B₀ o) ^ D = 0 := by
  obtain ⟨o, ho⟩ := hπ b b.2
  refine ⟨o, ho, Subtype.ext ?_⟩
  have : ((b - algebraMap (OE E) B₀ o : B₀) : B) = (b : B) - algebraMap (OE E) B o := rfl
  rw [SubmonoidClass.coe_pow, this, ZeroMemClass.coe_zero]
  refine nilp π hD ?_
  rw [map_sub]
  push_cast
  rw [ho, pi_alg hOB π o, sub_self]

include hπ in
theorem norm_pi_le (b : B₀) : ‖((π b : E) : Ql l)‖ ≤ 1 := by
  obtain ⟨o, ho⟩ := hπ b b.2
  rw [ho]; exact nle o

include hOB hD hπ in
theorem unit_of (b : B₀) (h : ‖((π b : E) : Ql l)‖ = 1) : IsUnit b := by
  obtain ⟨o, ho, hn⟩ := sub_nil hOB π hD B₀ hπ b
  have o0 : (o : Ql l) ≠ 0 := fun e => by rw [ho, e, norm_zero] at h; exact zero_ne_one h
  have hi : ((o : Ql l))⁻¹ ∈ OE E := mem_coefficientRing_iff.2 ⟨inv_mem (mem_coefficientRing_iff.1 o.2).1, by
    rw [norm_inv, ← ho, h, inv_one]⟩
  let u : B₀ := algebraMap (OE E) B₀ ⟨_, hi⟩
  have e : b * u = 1 + (b - algebraMap (OE E) B₀ o) * u := by
    have : algebraMap (OE E) B₀ o * u = 1 := by
      rw [← map_mul, ← map_one (algebraMap (OE E) B₀)]
      congr 1
      exact Subtype.ext (mul_inv_cancel₀ o0)
    linear_combination this
  have hnu : IsNilpotent ((b - algebraMap (OE E) B₀ o) * u) :=
    (Commute.all _ _).isNilpotent_mul_right ⟨D, hn⟩
  exact isUnit_of_mul_isUnit_left (e ▸ hnu.isUnit_one_add)

include hOB hD hπ in
theorem isLocalRing_subring : IsLocalRing B₀ := by
  have : Nontrivial B₀ := ⟨⟨0, 1, fun e => by
    have := congrArg (fun b : B₀ => ((π b : E) : Ql l)) e
    simp at this⟩⟩
  refine .of_isUnit_or_isUnit_one_sub_self fun b => ?_
  by_cases h : ‖((π b : E) : Ql l)‖ = 1
  · exact Or.inl (unit_of hOB π hD B₀ hπ b h)
  · right
    have hlt : ‖((π b : E) : Ql l)‖ < 1 := lt_of_le_of_ne (norm_pi_le π B₀ hπ b) h
    refine unit_of hOB π hD B₀ hπ _ (le_antisymm (norm_pi_le π B₀ hπ _) ?_)
    have e : ((π ((1 - b : B₀) : B) : E) : Ql l) = 1 - ((π b : E) : Ql l) := by
      simp
    rw [e]
    by_contra hc
    have := IsUltrametricDist.norm_add_le_max (1 - ((π b : E) : Ql l)) ((π b : E) : Ql l)
    rw [sub_add_cancel, norm_one] at this
    exact absurd this (not_le.2 (max_lt (not_le.1 hc) hlt))

end loc

end FiniteCompleteLocalAlgebra
end FramedDeformation
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace FiniteCompleteLocalAlgebra
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section cnl
variable {B : Type} [CommRing B] [Algebra E B] [Algebra (OE E) B]
  (hOB : ∀ o : OE E, algebraMap (OE E) B o = algebraMap E B ⟨o, o.2.1⟩) [IsLocalRing B]
  (π : B →ₐ[E] E) {D : ℕ} (hD : maximalIdeal B ^ D = ⊥) (B₀ : Subalgebra (OE E) B)
  (hπ : ∀ b ∈ B₀, ∃ o : OE E, ((π b : E) : Ql l) = o)

include hOB hD hπ in
theorem mem_maximalIdeal_iff_norm_lt_one (b : B₀) : b ∈ @maximalIdeal B₀ _ (isLocalRing_subring hOB π hD B₀ hπ) ↔
    ‖((π b : E) : Ql l)‖ < 1 := by
  have := isLocalRing_subring hOB π hD B₀ hπ
  constructor
  · intro h
    refine lt_of_le_of_ne (norm_pi_le π B₀ hπ b) fun e => ?_
    exact (mem_maximalIdeal _ |>.1 h) (unit_of hOB π hD B₀ hπ b e)
  · intro h
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    have e := congrArg (fun x : B₀ => ‖((π x : E) : Ql l)‖) hc
    simp only [Subalgebra.coe_mul, map_mul, IntermediateField.coe_mul, norm_mul, OneMemClass.coe_one,
      map_one, IntermediateField.coe_one, norm_one] at e
    have := norm_pi_le π B₀ hπ c
    nlinarith [norm_nonneg ((π b : E) : Ql l), norm_nonneg ((π c : E) : Ql l)]

def nI : Ideal B₀ := RingHom.ker ((π : B →+* E).comp B₀.val.toRingHom)

include hD in
theorem nI_pow_eq_bot : nI π B₀ ^ D = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 : (nI π B₀).map B₀.val.toRingHom ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.2 fun y hy =>
    ker_pi π (by rw [show π (B₀.val.toRingHom y) = 0 from hy]; rfl)
  have h2 := Ideal.mem_map_of_mem B₀.val.toRingHom hx
  rw [Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono h1 D h2
  rw [hD, Ideal.mem_bot] at h3
  exact (Ideal.mem_bot).2 (Subtype.ext h3)

theorem sup_pow_le {R : Type} [CommRing R] (J N : Ideal R) (n : ℕ) : (J ⊔ N) ^ (n + 1) ≤ J ⊔ N ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (J ⊔ N) ^ (n + 1 + 1) = (J ⊔ N) ^ (n + 1) * (J ⊔ N) := pow_succ _ _
      _ ≤ (J ⊔ N ^ (n + 1)) * (J ⊔ N) := Ideal.mul_mono_left ih
      _ ≤ J ⊔ N ^ (n + 1 + 1) := by
        refine Ideal.mul_le.2 fun a ha b hb => ?_
        obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.1 ha
        obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 hb
        have e : (a1 + a2) * (b1 + b2) = (a1 * (b1 + b2) + a2 * b1) + a2 * b2 := by ring
        rw [e]
        refine add_mem (Ideal.mem_sup_left (add_mem (Ideal.mul_mem_right _ _ ha1)
          (Ideal.mul_mem_left _ _ hb1))) (Ideal.mem_sup_right ?_)
        rw [pow_succ N (n + 1)]
        exact Ideal.mul_mem_mul ha2 hb2

include hOB hD hπ in
theorem compl0 (fd : FiniteDimensional ℚ_[l] E) [Module.Finite (OE E) B₀] :
    @IsAdicComplete B₀ _ (@maximalIdeal B₀ _ (isLocalRing_subring hOB π hD B₀ hπ)) B₀ _ _ := by
  have := isLocalRing_subring hOB π hD B₀ hπ
  have := noethO fd
  have : IsNoetherianRing B₀ := IsNoetherianRing.of_finite (OE E) B₀
  have := (complO' fd).toIsPrecomplete
  have h1 : IsPrecomplete (maximalIdeal (OE E)) B₀ := TameTaylorWilesSystems.IdempotentFactorisation.prec _ B₀
  have h2 : IsPrecomplete ((maximalIdeal (OE E)).map (algebraMap (OE E) B₀)) B₀ :=
    (IsPrecomplete.map_algebraMap_iff (I := maximalIdeal (OE E)) (S := B₀) (M := B₀)).2 h1
  set J := (maximalIdeal (OE E)).map (algebraMap (OE E) B₀) with hJ
  have hJm : J ≤ maximalIdeal B₀ := Ideal.map_le_iff_le_comap.2 fun o ho =>
    (mem_maximalIdeal_iff_norm_lt_one hOB π hD B₀ hπ _).2 (by
      show ‖((π (algebraMap (OE E) B o) : E) : Ql l)‖ < 1
      rw [pi_alg hOB π o]; exact mem_lam.1 ho)
  have hmJ : maximalIdeal B₀ ≤ J ⊔ nI π B₀ := fun b hb => by
    obtain ⟨o, ho⟩ := hπ b b.2
    have hlt := (mem_maximalIdeal_iff_norm_lt_one hOB π hD B₀ hπ b).1 hb
    have e : b = algebraMap (OE E) B₀ o + (b - algebraMap (OE E) B₀ o) := by ring
    rw [e]
    refine add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (mem_lam.2 (ho ▸ hlt))))
      (Ideal.mem_sup_right ?_)
    show π ((b - algebraMap (OE E) B₀ o : B₀) : B) = 0
    apply Subtype.ext
    have : ((b - algebraMap (OE E) B₀ o : B₀) : B) = (b : B) - algebraMap (OE E) B o := rfl
    rw [this, map_sub]
    push_cast
    rw [ho, pi_alg hOB π o, sub_self]
  have hpow : maximalIdeal B₀ ^ (D + 1) ≤ J := by
    refine (Ideal.pow_right_mono hmJ _).trans ((sup_pow_le J _ D).trans (sup_le le_rfl ?_))
    rw [pow_succ, nI_pow_eq_bot π hD B₀, Ideal.bot_mul]
    exact bot_le
  have : IsPrecomplete (maximalIdeal B₀) B₀ := LocalLiftingRing.prec_cof D hpow hJm
  exact {}

end cnl

end FiniteCompleteLocalAlgebra
end FramedDeformation
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace FiniteCompleteLocalAlgebra
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section cnl
variable {B : Type} [CommRing B] [Algebra E B] [Algebra (OE E) B]
  (hOB : ∀ o : OE E, algebraMap (OE E) B o = algebraMap E B ⟨o, o.2.1⟩) [IsLocalRing B]
  (π : B →ₐ[E] E) {D : ℕ} (hD : maximalIdeal B ^ D = ⊥) (B₀ : Subalgebra (OE E) B)
  (hπ : ∀ b ∈ B₀, ∃ o : OE E, ((π b : E) : Ql l) = o)

include hOB in
theorem pi_sub (b : B₀) (o : OE E) (ho : ((π b : E) : Ql l) = o) :
    ((π ((b - algebraMap (OE E) B₀ o : B₀) : B) : E) : Ql l) = 0 := by
  have : ((b - algebraMap (OE E) B₀ o : B₀) : B) = (b : B) - algebraMap (OE E) B o := rfl
  rw [this, map_sub]
  push_cast
  rw [ho, pi_alg hOB π o, sub_self]

def finiteAlgebraCompleteLocal (fd : FiniteDimensional ℚ_[l] E) [Module.Finite (OE E) B₀] : CompleteNoetherianLocalAlgebra E :=
  have := isLocalRing_subring hOB π hD B₀ hπ
  have := noethO fd
  have : IsNoetherianRing B₀ := IsNoetherianRing.of_finite (OE E) B₀
  { R := B₀
    complete := compl0 hOB π hD B₀ hπ fd
    lam := fun o ho => (mem_maximalIdeal_iff_norm_lt_one hOB π hD B₀ hπ _).2 (by
      show ‖((π (algebraMap (OE E) B o) : E) : Ql l)‖ < 1
      rw [pi_alg hOB π o]; exact ho)
    res := fun r => by
      obtain ⟨o, ho⟩ := hπ r r.2
      exact ⟨o, (mem_maximalIdeal_iff_norm_lt_one hOB π hD B₀ hπ _).2 (by rw [pi_sub hOB π B₀ r o ho, norm_zero]; exact one_pos)⟩ }

theorem finiteAlgebraCompleteLocal_R (fd : FiniteDimensional ℚ_[l] E) [Module.Finite (OE E) B₀] :
    (finiteAlgebraCompleteLocal hOB π hD B₀ hπ fd).R = B₀ := rfl

end cnl

def oE (E : Cf l) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end FiniteCompleteLocalAlgebra
end FramedDeformation
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation

theorem artFin_holds : ArtinianFinitenessStatements.ArtFin := by
  intro l _ E ι _ R N B _ _ fd hArt f z hf hz
  obtain ⟨hfin, hloc, ⟨π⟩⟩ := hArt
  letI : Algebra (OE E) B := ((algebraMap E B).comp (FiniteCompleteLocalAlgebra.oE E)).toAlgebra
  have hOB : ∀ o : OE E, algebraMap (OE E) B o = algebraMap E B ⟨o, o.2.1⟩ := fun o => rfl
  have : IsArtinianRing B := IsArtinianRing.of_finite E B
  obtain ⟨D, hD⟩ : IsNilpotent (maximalIdeal B) := by
    have := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this
  have hD' : maximalIdeal B ^ D = ⊥ := hD
  let fA : ∀ i, (R i).R →ₐ[OE E] B := fun i => { f i with commutes' := fun o => hf i o }
  let xi : ∀ i, Pt (R i) := fun i =>
    { toFun := fun r => ((π (f i r) : E) : Ql l)
      map_one' := by simp
      map_mul' := fun a b => by simp
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun o => by
        show ((π (f i (algebraMap (OE E) (R i).R o)) : E) : Ql l) = (o : Ql l)
        rw [hf i o, π.commutes]
        rfl }
  have hyi : ∀ i r, ((π (f i r) : E) : Ql l) ∈ OE E := fun i r =>
    mem_coefficientRing_iff.2 ⟨(π (f i r)).2, pt_le (R i) (xi i) r⟩
  let y : ∀ i, (R i).R → OE E := fun i r => ⟨_, hyi i r⟩
  let 𝔭 : ∀ i, Ideal (R i).R := fun i => RingHom.ker ((π : B →+* E).comp (f i))
  have hy : ∀ i r, r - algebraMap (OE E) (R i).R (y i r) ∈ 𝔭 i := fun i r => by
    show π (f i (r - algebraMap _ _ (y i r))) = 0
    rw [map_sub, map_sub, hf i, π.commutes]
    exact sub_eq_zero.2 (Subtype.ext rfl)
  have hfg : ∀ i, ∃ s : Finset (R i).R, Ideal.span (↑s : Set (R i).R) = 𝔭 i := fun i =>
    (𝔭 i).fg_of_isNoetherianRing
  choose s hs using hfg
  have hkill : ∀ i, ∀ r ∈ 𝔭 i ^ D, fA i r = 0 := fun i r hr => by
    have h1 : (𝔭 i).map (f i) ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.2 fun a ha =>
      FiniteCompleteLocalAlgebra.ker_pi π (by rw [show π (f i a) = 0 from ha]; rfl)
    have h2 := Ideal.mem_map_of_mem (f i) hr
    rw [Ideal.map_pow] at h2
    have h3 := Ideal.pow_right_mono h1 D h2
    rwa [hD', Ideal.mem_bot] at h3
  let oz : Fin N → OE E := fun k => ⟨((π (z k) : E) : Ql l), mem_coefficientRing_iff.2 ⟨(π (z k)).2, (hz π k).le⟩⟩
  let gz : Fin N → B := fun k => z k - algebraMap (OE E) B (oz k)
  let S : Set B := (⋃ i, f i '' (↑(s i) : Set (R i).R)) ∪ Set.range gz
  have hS0 : ∀ x ∈ S, ((π x : E) : Ql l) = 0 := by
    rintro x (hx | ⟨k, rfl⟩)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      obtain ⟨p, hp, rfl⟩ := hi
      have : p ∈ 𝔭 i := hs i ▸ Ideal.subset_span hp
      rw [show π (f i p) = 0 from this]; rfl
    · show ((π (z k - algebraMap (OE E) B (oz k)) : E) : Ql l) = 0
      rw [map_sub]
      push_cast
      rw [FiniteCompleteLocalAlgebra.pi_alg hOB π]
      exact sub_self _
  have hSfin : S.Finite :=
    (Set.finite_iUnion fun i => (s i).finite_toSet.image _).union (Set.finite_range _)
  have hSint : ∀ x ∈ S, IsIntegral (OE E) x := fun x hx =>
    ⟨Polynomial.X ^ D, Polynomial.monic_X_pow D, by
      rw [Polynomial.eval₂_X_pow, FiniteCompleteLocalAlgebra.nilp π hD' (hS0 x hx)]⟩
  let B₀ : Subalgebra (OE E) B := Algebra.adjoin (OE E) S
  have : Module.Finite (OE E) B₀ := Algebra.finite_adjoin_of_finite_of_isIntegral hSfin hSint
  have hπ : ∀ b ∈ B₀, ∃ o : OE E, ((π b : E) : Ql l) = o := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, by rw [hS0 x hx]; rfl⟩
    | algebraMap o => exact ⟨o, FiniteCompleteLocalAlgebra.pi_alg hOB π o⟩
    | add x w _ _ hx hw =>
      obtain ⟨o1, h1⟩ := hx
      obtain ⟨o2, h2⟩ := hw
      exact ⟨o1 + o2, by rw [map_add]; push_cast; rw [h1, h2]⟩
    | mul x w _ _ hx hw =>
      obtain ⟨o1, h1⟩ := hx
      obtain ⟨o2, h2⟩ := hw
      exact ⟨o1 * o2, by rw [map_mul]; push_cast; rw [h1, h2]⟩
  have hfB : ∀ i r, fA i r ∈ B₀ := fun i r =>
    FiniteCompleteLocalAlgebra.img_mem (hy i) (hs i) (fA i) (hkill i) B₀
      (fun p hp => Algebra.subset_adjoin (Or.inl (Set.mem_iUnion.2 ⟨i, p, hp, rfl⟩))) r
  have hzB : ∀ k, z k ∈ B₀ := fun k => by
    have e : z k = gz k + algebraMap (OE E) B (oz k) := by simp [gz]
    rw [e]
    exact add_mem (Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)) (Subalgebra.algebraMap_mem _ _)
  exact ⟨FiniteCompleteLocalAlgebra.finiteAlgebraCompleteLocal hOB π hD' B₀ hπ fd, B₀.val.toRingHom, fun i => (fA i).codRestrict B₀ (hfB i),
    fun k => ⟨z k, hzB k⟩, Subtype.val_injective, fun o => rfl, fun i => RingHom.ext fun r => rfl,
    fun k => rfl, fun k => (FiniteCompleteLocalAlgebra.mem_maximalIdeal_iff_norm_lt_one hOB π hD' B₀ hπ _).2 (hz π k)⟩

end FramedDeformation
end
end
section

theorem FramedDeformation.dil_holds : FramedDeformation.DilationGlobalStatements.Dil := FramedDeformation.AnalyticDilation.dil_of FramedDeformation.DilationRingStatements.dilCore_holds

end
section

theorem FramedDeformation.CrystallineJoinStatements.chainAt_holds : FramedDeformation.CrystallineJoinStatements.ChainAt := FramedDeformation.ChainOfDilation.chainAt_of_dil FramedDeformation.dil_holds

theorem FramedDeformation.CrystallineJoinStatements.chainAt_of (_hL : FramedDeformation.T.BoxLaw) (_hE : FramedDeformation.T.ElemPath) : FramedDeformation.CrystallineJoinStatements.ChainAt :=
  FramedDeformation.CrystallineJoinStatements.chainAt_holds

end
section

namespace FramedDeformation
namespace CrystallineFamilyGluing

theorem famCr_of_parts (hL : T.BoxLaw) (hG : CrystallineJoinStatements.Glue) (hC : CrystallineJoinStatements.ChainAt) : T.CrystallineFamilies :=
  CrystallineFamilyAssembly.famCr_of hG (JoinReflexivity.refl_holds hL) (TupleJoinProof.tup_of_boxLaw hL) hC

theorem famCr_of_glue (hL : T.BoxLaw) (hG : CrystallineJoinStatements.Glue) : T.CrystallineFamilies :=
  famCr_of_parts hL hG CrystallineJoinStatements.chainAt_holds

end CrystallineFamilyGluing
end FramedDeformation

end
section

theorem FramedDeformation.locHolds (_hL : FramedDeformation.T.BoxLaw) : FramedDeformation.LocalFamilyStatements.Loc :=
  FramedDeformation.LocalFamilyAssembly.loc_of FramedDeformation.boxFormallySmooth_holds
    (FramedDeformation.JointRingConstruction.joint_of FramedDeformation.artFin_holds FramedDeformation.jFin_holds FramedDeformation.yVec_holds)

end
