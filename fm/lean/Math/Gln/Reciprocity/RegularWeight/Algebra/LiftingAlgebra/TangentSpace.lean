import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.UltralimitOfQuotients
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.SaturatedIdeal
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.TangentSpaceFinite

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem inj_O : Function.Injective (algebraMap (OE E) (Ql l)) := Subtype.val_injective

theorem pt_apply {A : CompleteNoetherianLocalAlgebra E} (y : OPt A) (a : A.R) : y.pt a = algebraMap (OE E) (Ql l) (y a) := rfl

theorem der_eq_zero {T : CompleteNoetherianLocalAlgebra E} (z : OPt T) (D : T.R →ₗ[OE E] Ql l)
    (hD : ∀ a b, D (a * b) = z.pt a * D b + z.pt b * D a)
    (h : ∀ p ∈ RingHom.ker z, D p = 0) : D = 0 := by
  have h1 : D 1 = 0 := by
    have := hD 1 1
    simp only [mul_one, map_one] at this
    linear_combination -this
  ext r
  have e : r = (r - algebraMap _ T.R (z r)) + z r • (1 : T.R) := by
    rw [Algebra.smul_def]; ring
  rw [e, map_add, h _ (CotangentDerivationCount.sub_mem_ker z r), map_smul, h1]
  simp

theorem tan_finite {T : CompleteNoetherianLocalAlgebra E} (I : Ideal T.R) (z : OPt T) :
    Module.Finite (Ql l) (Tan T I z.pt) := by
  classical
  obtain ⟨S, hS⟩ : (RingHom.ker z).FG := IsNoetherian.noetherian _
  letI : AddCommGroup (Tan T I z.pt) := Module.addCommMonoidToAddCommGroup (Ql l)
  refine CotangentDerivationCount.finite_of_eval (S := S) (fun D s => D.1 s.1) (fun _ _ => rfl) (fun _ _ => rfl)
    fun D hD => ?_
  have hS0 : ∀ s ∈ S, D.1 s = 0 := fun s hs => congrFun hD ⟨s, hs⟩
  have hsp : ∀ p ∈ Ideal.span (S : Set T.R), D.1 p = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx => exact hS0 x hx
    | zero => exact map_zero D.1
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x hxm hx =>
      have hk : z x = 0 := by
        have : x ∈ RingHom.ker z := hS ▸ hxm
        exact RingHom.mem_ker.1 this
      rw [smul_eq_mul, D.2.1, hx, pt_apply z x, hk, map_zero, zero_mul, mul_zero, add_zero]
  have : D.1 = 0 := der_eq_zero z D.1 D.2.1 fun p hp => hsp p (by rw [hS]; exact hp)
  exact Subtype.ext this

theorem not_good {T : CompleteNoetherianLocalAlgebra E} (I : Ideal T.R) (z : OPt T) (d : ℕ) (hb : TanLe I d z) :
    ¬ CotangentDerivationCount.Good (Ql l) z I (d + 1) := by
  classical
  rintro ⟨D, b, hD, -, hdual⟩
  letI : AddCommGroup (Tan T I z.pt) := Module.addCommMonoidToAddCommGroup (Ql l)
  have hfin := tan_finite I z
  have h := CotangentDerivationCount.card_le_finrank (F := Ql l) (W := Tan T I z.pt) (m := d + 1)
    (fun i => ⟨D i, (hD i).1, (hD i).2⟩) (fun j w => w.1 (b j)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun i j => hdual i j)
  have hb' : Module.finrank (Ql l) (Tan T I z.pt) ≤ d := hb
  omega

end FramedDeformation.TangentSpaceFinite

namespace FramedDeformation.SmoothPointStatements

theorem cotangentGeneratorsOfTangentBound_holds : CotangentGeneratorsOfTangentBound := by
  intro l _ E T I z D _ hI hb
  obtain ⟨y, hy, hg⟩ := CotangentDerivationCount.exists_gens (Ω := Ql l) TangentSpaceFinite.inj_O z I hI D
    (TangentSpaceFinite.not_good I z D hb)
  exact ⟨y, hy, hg⟩

theorem cotangentMapLocallySurjective_holds : CotangentMapLocallySurjective := by
  intro l _ E T R g ξ 𝔞 _ h𝔞 htan p hp
  by_contra hcon
  push Not at hcon
  set N : Ideal R.R := (RingHom.ker (ξ.comp g)).map g ⊔ RingHom.ker ξ ^ 2 ⊔ 𝔞 with hN
  have hP2 : RingHom.ker ξ ^ 2 ≤ N := le_sup_of_le_left le_sup_right
  obtain ⟨D, hder, hvan, hne⟩ := CotangentDerivationCount.exists_der (Ω := Ql l) TangentSpaceFinite.inj_O ξ N hP2 p hp
    (fun o ho hmem => hcon (algebraMap _ R.R o) (by simpa [RingHom.mem_ker] using ho) hmem)
  have hmemT : D ∈ Tan R 𝔞 ξ.pt := ⟨hder, fun a ha => hvan a (by
    rw [RingHom.mem_ker.1 (h𝔞 ha), map_zero, sub_zero]
    exact (le_sup_right : 𝔞 ≤ N) ha)⟩
  have hzero := htan D hmemT (fun t => hvan _ (by
    have hk : t - algebraMap _ T.R (ξ (g t)) ∈ RingHom.ker (ξ.comp g) := by
      simp [RingHom.mem_ker]
    have h1 := Ideal.mem_map_of_mem (g : T.R →+* R.R) hk
    have h2 : g t - algebraMap _ R.R (ξ (g t)) ∈ (RingHom.ker (ξ.comp g)).map g := by
      have e : (g : T.R →+* R.R) (t - algebraMap _ T.R (ξ (g t))) =
          g t - algebraMap _ R.R (ξ (g t)) := by simp
      rw [e] at h1
      exact h1
    exact (le_sup_of_le_left le_sup_left : (RingHom.ker (ξ.comp g)).map g ≤ N) h2))
  exact hne (by rw [hzero]; rfl)

end FramedDeformation.SmoothPointStatements

end
end
section

namespace FramedDeformation.SmoothPointConclusion

theorem hi_holds : FramedDeformation.SmoothPointStatements.HighDegreeMemIdealPow := fun _ _ _ _ _ J _ _ y F hy hF => FramedDeformation.KeyAevalLemmas.aeval_mem_pow J y F hy hF

theorem alg_holds : FramedDeformation.SmoothPointStatements.Alg :=
  FramedDeformation.SaturatedIdeal₂.alg_of FramedDeformation.SmoothPointStatements.key_holds FramedDeformation.SmoothPointStatements.gen_holds hi_holds FramedDeformation.SmoothPointStatements.cotangentGeneratorsOfTangentBound_holds FramedDeformation.SmoothPointStatements.cotangentMapLocallySurjective_holds

end FramedDeformation.SmoothPointConclusion

theorem FramedDeformation.smoothPointLift_holds (h : FramedDeformation.T.HtPt) : FramedDeformation.T.SmoothPointLift := FramedDeformation.PointKernel.lift_of h FramedDeformation.SmoothPointConclusion.alg_holds

end
