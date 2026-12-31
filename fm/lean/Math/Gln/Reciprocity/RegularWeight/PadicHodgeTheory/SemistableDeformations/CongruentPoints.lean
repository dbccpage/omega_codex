import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace SemistableCompatibility
namespace KernelSmallCongruentPoint
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E}

def closeSub (y z : R.R →ₐ[LocalLiftingRing.OE E] Ql p) (ε : ℝ) (hy : ∀ r, ‖y r‖ ≤ 1) (hz : ∀ r, ‖z r‖ ≤ 1)
    (hε : 0 ≤ ε) : Subalgebra (LocalLiftingRing.OE E) R.R where
  carrier := {r | ‖y r - z r‖ ≤ ε}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    have e : y a * y b - z a * z b = y a * (y b - z b) + (y a - z a) * z b := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖y a‖ * ‖y b - z b‖ ≤ 1 * ε := mul_le_mul (hy a) hb (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    · rw [norm_mul]
      calc ‖y a - z a‖ * ‖z b‖ ≤ ε * 1 := mul_le_mul ha (hz b) (norm_nonneg _) hε
        _ = ε := mul_one ε
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    have e : y a + y b - (z a + z b) = (y a - z a) + (y b - z b) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  algebraMap_mem' o := by
    simp only [Set.mem_ofPred_eq, AlgHom.commutes, sub_self, norm_zero]; exact hε

end KernelSmallCongruentPoint

open KernelSmallCongruentPoint in
theorem congruentPointSmallOnKernel_holds : T.CongruentPointSmallOnKernel := by
  intro p n _ E H ρb R ρ z y c fd hG hU hyz a ha
  set ε : ℝ := ‖(p : Ql p)‖ ^ (c + 1) with hεdef
  have hε : 0 ≤ ε := by positivity
  have hy1 := (LocalLiftingRing.ptInt p E R y fd).1
  have hz1 := (LocalLiftingRing.ptInt p E R z fd).1
  obtain ⟨cy, hcy, hy2⟩ := (LocalLiftingRing.ptInt p E R y fd).2.1
  obtain ⟨cz, hcz, hz2⟩ := (LocalLiftingRing.ptInt p E R z fd).2.1
  have cy0 : 0 ≤ cy := by simpa using hy2 1 0 (zero_mem _)
  have cz0 : 0 ≤ cz := by simpa using hz2 1 0 (zero_mem _)
  have hgen : Algebra.adjoin (LocalLiftingRing.OE E) {e : R.R | ∃ g ∈ H, ∃ i j, e = (ρ g).val i j} ≤
      closeSub y z ε hy1 hz1 hε := by
    refine Algebra.adjoin_le ?_
    rintro e ⟨g, hg, i, j, rfl⟩
    exact hyz g hg i j
  have key : ∀ N : ℕ, ‖y a‖ ≤ max ε (max cy cz ^ N) := by
    intro N
    obtain ⟨b, hb, hab⟩ := (LocalLiftingRing.A.alg.extendedUniversalProperty₂ p n E H ρb R ρ fd hG.1 hU).1 a N
    have e : y a = (y b - z b) + (y (a - b) - z (a - b)) := by
      simp only [map_sub, ha]; ring
    rw [e, sub_eq_add_neg (y (a - b))]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hgen hb) ?_)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (hy2 N _ hab).trans (pow_le_pow_left₀ cy0 (le_max_left _ _) N)
    · rw [norm_neg]; exact (hz2 N _ hab).trans (pow_le_pow_left₀ cz0 (le_max_right _ _) N)
  by_contra hlt
  push Not at hlt
  have hm : max cy cz < 1 := max_lt hcy hcz
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (hε.trans_lt hlt |> fun h => h) hm
  have := key N
  rcases le_max_iff.mp this with h | h
  · exact absurd h (not_le.mpr hlt)
  · exact absurd h (not_le.mpr hN)

end SemistableCompatibility
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B IsLocalRing

namespace SemistableCompatibility
namespace GeometricMaxBound

theorem le_of_max_pow {t d a : ℝ} (d0 : 0 ≤ d) (ha : a < 1) (h : ∀ N : ℕ, t ≤ max d (a ^ N)) :
    t ≤ d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (d0.trans_lt hlt) ha
  rcases le_max_iff.mp (h N) with h1 | h1 <;> linarith

end GeometricMaxBound

open GeometricMaxBound in
theorem ptFam : T.PtFam := by
  intro p n _ E k P ρb R ρ j Y 𝒜 r H fd S hj cl hle ent _ near lift
  choose σ hσ hσr using lift
  have hG : LocalLiftingRing.Good p (loc k P) := LocalLiftingRing.goodLoc p k P Fact.out S.at'.1 S.at'.2.1
  choose y hy using fun x => LocalLiftingRing.A.alg.pt_ex fd hG S.univ (hσ x)
  refine ⟨y, fun x => ⟨σ x, hσr x, hy x⟩, fun a => ?_⟩
  obtain hY | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty Y
  · convert 𝒜.zero_mem
  have en : ∀ x, ∀ g ∈ loc k P, ∀ s t, y x ((ρ g).val s t) = (gen (σ x) g).val s t :=
    fun x g hg s t => congrArg (fun M => M.val s t) (hy x g hg)
  have lifts : ∀ g ∈ loc k P, ∃ γ ∈ H, ∀ x, gen (σ x) g = r x γ := fun g hg => by
    obtain ⟨γ, hγ⟩ := LarsenPink.res_surj S.at'.2.1 hj hg.1
    have mem : γ ∈ PadicHodge.localGaloisComap j k P := by
      rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, hγ]; exact hg
    exact ⟨γ, hle mem, fun x => by rw [← hσr x γ mem, PadicHodge.localPullbackRep, hγ]⟩
  set b : ℝ := ‖(p : Ql p)‖ with hb
  have b1 : b < 1 := LocalLiftingRing.norm_l
  have b0 : 0 ≤ b := norm_nonneg _
  have i1 := fun x => (LocalLiftingRing.ptInt p E R (y x) fd).1
  choose c c1 hc using fun x => (LocalLiftingRing.ptInt p E R (y x) fd).2.1
  have c0 : ∀ x, 0 ≤ c x := fun x => by simpa using hc x 1 0 (zero_mem _)
  have gn := (LocalLiftingRing.A.alg.extendedUniversalProperty₂ p n E (loc k P) ρb R ρ fd hG.1 S.univ).1
  have adj : ∀ s ∈ Algebra.adjoin (OE E) {e : R.R | ∃ g ∈ loc k P, ∃ i j, e = (ρ g).val i j},
      (fun x => ((y x s : Ql p) : ℂ_[p])) ∈ 𝒜 ∧ ∀ x, ‖y x s - y x₀ s‖ ≤ b := fun s hs => by
    induction hs using Algebra.adjoin_induction with
    | mem e he =>
      obtain ⟨g, hg, i, i', rfl⟩ := he
      obtain ⟨γ, hγ, e⟩ := lifts g hg
      simp only [en _ g hg, e]
      exact ⟨ent γ hγ i i', fun x => by
        simpa [Matrix.sub_apply] using near x x₀ γ hγ i i'⟩
    | algebraMap o =>
      simp only [AlgHom.commutes]
      exact ⟨𝒜.algebraMap_mem (o : Ql p), fun _ => by simpa using b0⟩
    | add s t _ _ hs ht =>
      simp only [map_add, cC]
      exact ⟨𝒜.add_mem hs.1 ht.1, fun x => by
        rw [add_sub_add_comm]; exact add_le (hs.2 x) (ht.2 x)⟩
    | mul s t _ _ hs ht =>
      simp only [map_mul, cC]
      refine ⟨𝒜.mul_mem hs.1 ht.1, fun x => ?_⟩
      rw [show y x s * y x t - y x₀ s * y x₀ t =
        y x s * (y x t - y x₀ t) + (y x s - y x₀ s) * y x₀ t by ring]
      refine add_le ?_ ?_ <;> rw [norm_mul]
      · exact (mul_le_of_le_one_left (norm_nonneg _) (i1 _ _)).trans (ht.2 x)
      · exact (mul_le_of_le_one_right (norm_nonneg _) (i1 _ _)).trans (hs.2 x)
  set d := max b (c x₀) with hd
  have d0 : 0 ≤ d := b0.trans (le_max_left _ _)
  have d1 : d < 1 := max_lt b1 (c1 _)
  have m1 : ∀ x, ∀ s ∈ maximalIdeal R.R, ‖y x s‖ ≤ d := fun x s hs => by
    refine le_of_max_pow d0 (c1 x) fun N => ?_
    obtain ⟨t, t1, t2⟩ := gn s (N + 1)
    have e1 : ‖y x₀ s‖ ≤ d :=
      (by simpa using hc x₀ 1 s (by simpa using hs) : ‖y x₀ s‖ ≤ c x₀).trans (le_max_right _ _)
    have e2 : ‖y x₀ (s - t)‖ ≤ d :=
      (by simpa using hc x₀ 1 (s - t) (Ideal.pow_le_pow_right (by omega) t2) : ‖y x₀ (s - t)‖ ≤ c x₀).trans
        (le_max_right _ _)
    have e3 : ‖(y x t - y x₀ t) + (y x₀ s - y x₀ (s - t))‖ ≤ d :=
      add_le (((adj t t1).2 x).trans (le_max_left _ _)) (sub_le e1 e2)
    have e4 : ‖y x (s - t)‖ ≤ c x ^ N :=
      (hc x (N + 1) _ t2).trans (pow_le_pow_of_le_one (c0 x) (c1 x).le (by omega))
    have e : y x s = ((y x t - y x₀ t) + (y x₀ s - y x₀ (s - t))) + y x (s - t) := by
      simp only [map_sub]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max e3 e4)
  have mN : ∀ x (N : ℕ), ∀ s ∈ maximalIdeal R.R ^ N, ‖y x s‖ ≤ d ^ N := fun x N => by
    induction N with
    | zero => simpa using i1 x
    | succ N ih =>
      intro s hs
      rw [pow_succ] at hs
      refine Submodule.mul_induction_on hs (fun u hu v hv => ?_) fun u v hu hv => ?_
      · rw [map_mul, norm_mul, pow_succ]
        exact mul_le_mul (ih u hu) (m1 x v hv) (norm_nonneg _) (by positivity)
      · rw [map_add]; exact add_le hu hv
  refine cl _ fun ε he => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he d1
  obtain ⟨t, t1, t2⟩ := gn a N
  refine ⟨_, (adj t t1).1, fun x => ?_⟩
  rw [cC, cC, ← map_sub, nC, ← map_sub]
  exact (mN x N _ t2).trans hN.le

end SemistableCompatibility
end
section

namespace SemistableCompatibility
namespace SemistableLocalTheory

theorem all (hN : ∀ (p : ℕ) [Fact p.Prime], T.SemistableRepLaws p) : T.SemistableBoxAtEmbedding ∧ T.CongruentPointSmallOnKernel ∧ T.PtFam :=
  ⟨boxSj hN, congruentPointSmallOnKernel_holds, ptFam⟩

end SemistableLocalTheory
end SemistableCompatibility
end
