import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.UnramifiedCharacters
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.SaturatedIdeal
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.TangentSpace
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.MultiplicityOneProduct
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Representability
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.PatchedRingApproximation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.SelmerCoordinates
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.SquareZeroExtension
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.Intertwiner
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight.ChartFixedPoint
open FramedDeformation FramedDeformation.UltralimitQuotients FramedDeformation.LinearPowerEstimate FramedDeformation.ChartFixedPoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem fix_lev (hT : FramedDeformation.UltralimitQuotients.TaylorFirstOrderComplete) (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} {b N G ρ : ℕ}
    {R₀ R A : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {Q : Pres f} {xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R}
    (K : Cht ϖ b N G Q A xb) (B : CompleteNoetherianLocalAlgebra E) (φ : R₀.R →ₐ[OE E] B.R) (e : A.R →ₐ[OE E] B.R)
    (X : Fin Q.n → B.R) (hU : Unif ϖ) (hρ : 2 * b + 1 ≤ ρ) (hN : ρ + b ≤ N) (dom : IsDomain B.R)
    (hl : (l : B.R) ≠ 0) (hφ : Near ϖ (ρ + b) N (xb.comp f) φ e) (hX : ∀ i, X i ∈ spanAlgebraMapPow ϖ (ρ + b) B.R)
    (ψ' : Q.S.P.R →ₐ[OE E] B.R) (h1 : ψ'.comp Q.S.ι = φ) (h3 : K.Eqn ψ' e X) :
    ∀ j, ψ' (Q.S.Y j) - e (K.Yu j) ∈ spanAlgebraMapPow ϖ ρ B.R := by
  have hwm : algebraMap (OE E) B.R ϖ ∈ maximalIdeal B.R := B.lam ϖ hU.1
  have hw0 : algebraMap (OE E) B.R ϖ ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := hU.2 (l : OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    apply hl
    have := congrArg (algebraMap (OE E) B.R) hc
    rwa [map_natCast, map_mul, h0, zero_mul] at this
  generalize hw : algebraMap (OE E) B.R ϖ = w at hwm hw0
  have hYm : ∀ j, e (K.Yu j) ∈ maximalIdeal B.R := fun j =>
    LocalLiftingRing.A.map_max e (mem_maximalIdeal_of_mk_eq hU (by omega) xb (LocalLiftingRing.A.map_max Q.g (Q.S.cop.mem j)) (K.hY j))
  have hcomp : (xb.comp Q.g).comp Q.S.ι = xb.comp f := by rw [AlgHom.comp_assoc, Q.comp]
  have hex : ∀ y : Fin Q.n → B.R, ∃ ψ : Q.S.P.R →ₐ[OE E] B.R, (∀ j, y j ∈ maximalIdeal B.R) →
      ψ.comp Q.S.ι = φ ∧ ∀ j, ψ (Q.S.Y j) = e (K.Yu j) + y j := fun y => by
    by_cases h : ∀ j, y j ∈ maximalIdeal B.R
    · obtain ⟨ψ, ⟨h1, h2⟩, -⟩ := Q.S.cop.up B (fun _ => φ) (fun j => e (K.Yu j) + y j)
        fun j => add_mem (hYm j) (h j)
      exact ⟨ψ, fun _ => ⟨h1 (), h2⟩⟩
    · obtain ⟨ψ, -, -⟩ := Q.S.cop.up B (fun _ => φ) (fun j => e (K.Yu j)) hYm
      exact ⟨ψ, fun h' => absurd h' h⟩
  choose Ψ hΨ using hex
  have ballm : ∀ (c : ℕ), 1 ≤ c → ∀ y : Fin Q.n → B.R, (∀ j, w ^ c ∣ y j) →
      ∀ j, y j ∈ maximalIdeal B.R := fun c hc y hy j => by
    obtain ⟨d, hd⟩ := hy j
    rw [hd]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hwm c (by omega))
  have hNr : ∀ (c : ℕ), 1 ≤ c → c ≤ ρ + b → ∀ y : Fin Q.n → B.R, (∀ j, w ^ c ∣ y j) →
      Near ϖ c N (xb.comp Q.g) (Ψ y) e := fun c h1 h2 y hy => by
    have hm := ballm c h1 y hy
    refine FramedDeformation.LinearPowerEstimate.nearY_all l E ϖ c N R₀ Q.n Q.S A B (xb.comp Q.g) (Ψ y) e K.Yu hU h1 (by omega)
      ?_ K.hY fun j => ?_
    · rw [(hΨ y hm).1, hcomp]; exact near_mono h2 hφ
    · rw [(hΨ y hm).2 j, add_sub_cancel_left]; exact mem_spanAlgebraMapPow_iff_dvd₂.2 (hw ▸ hy j)
  have est : ∀ k, 2 * b + 1 ≤ k → ∀ ψ ψ' : Q.S.P.R →ₐ[OE E] B.R,
      Near ϖ (2 * b + 1) N (xb.comp Q.g) ψ e → ψ.comp Q.S.ι = ψ'.comp Q.S.ι →
      (∀ j, w ^ k ∣ ψ' (Q.S.Y j) - ψ (Q.S.Y j)) → ∀ i, w ^ (k + b + 1) ∣
        (K.sg.map e *ᵥ fun q => ψ' (Q.F q)) i - (K.sg.map e *ᵥ fun q => ψ (Q.F q)) i +
        (K.Pj.map e *ᵥ fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) i -
        w ^ b * (ψ' (Q.S.Y i) - ψ (Q.S.Y i)) := fun k hk ψ ψ' hn hc hd i => by
    refine pow_dvd_mulVec_sub_add_sub w (K.sg.map e) (Matrix.of fun q j => ψ (Q.S.D j (Q.F q))) (K.Jm.map e) (K.Pj.map e)
      (fun q => ψ' (Q.F q)) (fun q => ψ (Q.F q)) (fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) b k hk hd
      (fun q => ?_) (fun q j => ?_) (fun i j => ?_) i
    · have := (hT l E R₀ Q.n Q.S B ψ ψ' (Ideal.span {w ^ k}) fd hc
        (fun j => Ideal.mem_span_singleton.2 (hd j)) (Q.F q)).2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul, mul_comm k 2] at this
      simpa [Matrix.mulVec, dotProduct] using this
    · have := mem_spanAlgebraMapPow_iff_dvd₂.1 (hn (Q.S.D j (Q.F q)) (K.Jm q j) (K.hJ q j))
      rw [hw] at this
      simpa using this
    · have := chart_map K e i j
      rwa [hw] at this
  let Φ : (Fin Q.n → B.R) → Fin Q.n → B.R := fun y =>
    (K.sg.map e *ᵥ fun q => Ψ y (Q.F q)) + K.Pj.map e *ᵥ y - X
  have hH : ∀ k, 2 * b + 1 ≤ k → ∀ y y' : Fin Q.n → B.R, (∀ i, w ^ (2 * b + 1) ∣ y i) →
      (∀ i, w ^ k ∣ y' i - y i) →
      ∀ i, w ^ (k + b + 1) ∣ Φ y' i - Φ y i - w ^ b * (y' i - y i) := by
    intro k hk y y' hy hd i
    have hy' : ∀ j, w ^ (2 * b + 1) ∣ y' j := fun j => by
      have e1 : y' j = (y' j - y j) + y j := by ring
      rw [e1]
      exact dvd_add ((pow_dvd_pow w hk).trans (hd j)) (hy j)
    have hm := ballm _ (by omega) y hy
    have hm' := ballm _ (by omega) y' hy'
    have hd' : ∀ j, Ψ y' (Q.S.Y j) - Ψ y (Q.S.Y j) = y' j - y j := fun j => by
      rw [(hΨ y hm).2 j, (hΨ y' hm').2 j]; ring
    have h1 := est k hk (Ψ y) (Ψ y') (hNr _ (by omega) (by omega) y hy)
      (by rw [(hΨ y hm).1, (hΨ y' hm').1]) (fun j => by rw [hd']; exact hd j) i
    simp only [hd'] at h1
    have e2 : (K.Pj.map e *ᵥ fun j => y' j - y j) = K.Pj.map e *ᵥ y' - K.Pj.map e *ᵥ y :=
      Matrix.mulVec_sub _ _ _
    rw [e2] at h1
    simp only [Pi.sub_apply] at h1
    have e3 : Φ y' i - Φ y i - w ^ b * (y' i - y i) =
        (K.sg.map e *ᵥ fun q => Ψ y' (Q.F q)) i - (K.sg.map e *ᵥ fun q => Ψ y (Q.F q)) i +
        ((K.Pj.map e *ᵥ y') i - (K.Pj.map e *ᵥ y) i) - w ^ b * (y' i - y i) := by
      simp only [Φ, Pi.add_apply, Pi.sub_apply]; ring
    rw [e3]
    exact h1
  have h0' : ∀ i, w ^ (ρ + b) ∣ Φ 0 i := fun i => by
    have hn := hNr (ρ + b) (by omega) le_rfl 0 (fun j => by simp)
    have hF : ∀ q, w ^ (ρ + b) ∣ Ψ 0 (Q.F q) := fun q => by
      have hg : Q.g (Q.F q) = 0 := by
        have : Q.F q ∈ RingHom.ker Q.g := by
          rw [Q.ker]; exact Ideal.subset_span ⟨q, rfl⟩
        exact this
      have := hn (Q.F q) 0 (by simp [hg])
      rw [map_zero, sub_zero] at this
      rw [← hw]
      exact mem_spanAlgebraMapPow_iff_dvd₂.1 this
    have hX' : w ^ (ρ + b) ∣ X i := by
      rw [← hw]
      exact mem_spanAlgebraMapPow_iff_dvd₂.1 (hX i)
    have t0 : ∀ i j, w ^ 0 ∣ (K.sg.map e) i j := fun i j => by simp
    have h1 := mv_dvd t0 hF i
    rw [zero_add] at h1
    simp only [Φ, Matrix.mulVec_zero, add_zero, Pi.sub_apply]
    exact dvd_sub h1 hX'
  have h0 : ∀ i, w ^ (2 * b + 1 + b) ∣ Φ 0 i := fun i =>
    (pow_dvd_pow w (by omega)).trans (h0' i)
  have hH' : ∀ k, ρ ≤ k → ∀ y y' : Fin Q.n → B.R, (∀ i, w ^ ρ ∣ y i) →
      (∀ i, w ^ k ∣ y' i - y i) →
      ∀ i, w ^ (k + b + 1) ∣ Φ y' i - Φ y i - w ^ b * (y' i - y i) := fun k hk y y' hy hd =>
    hH k (by omega) y y' (fun i => (pow_dvd_pow w hρ).trans (hy i)) hd
  obtain ⟨y, ⟨hy, hy0⟩, -⟩ := FramedDeformation.NewtonIdempotentLifting.newton_all l E B w (Fin Q.n) Φ ρ b dom hwm hw0 hH' h0'
  obtain ⟨y2, -, hyu⟩ := FramedDeformation.NewtonIdempotentLifting.newton_all l E B w (Fin Q.n) Φ (2 * b + 1) b dom hwm hw0 hH h0
  obtain ⟨h2, h3⟩ := h3
  have hy' : ∀ j, w ^ (2 * b + 1) ∣ ψ' (Q.S.Y j) - e (K.Yu j) := fun j => by
    rw [← hw]
    exact mem_spanAlgebraMapPow_iff_dvd₂.1 (h2 (Q.S.Y j) (K.Yu j) (K.hY j))
  have hm' := ballm _ (by omega) _ hy'
  have hΨ' : Ψ (fun j => ψ' (Q.S.Y j) - e (K.Yu j)) = ψ' :=
    (Q.S.cop.up B (fun _ => φ) (fun j => e (K.Yu j) + (ψ' (Q.S.Y j) - e (K.Yu j)))
      fun j => add_mem (hYm j) (hm' j)).unique
      ⟨fun _ => (hΨ _ hm').1, (hΨ _ hm').2⟩ ⟨fun _ => h1, fun j => by ring⟩
  have hz : Φ (fun j => ψ' (Q.S.Y j) - e (K.Yu j)) = 0 := by
    have hcr : K.projectedCoordinate ψ' e = K.Pj.map e *ᵥ fun j => ψ' (Q.S.Y j) - e (K.Yu j) := rfl
    simp only [Φ, hΨ']
    rw [← hcr]
    exact sub_eq_zero.2 h3
  have ea := hyu _ ⟨hy', hz⟩
  have eb := hyu y ⟨fun i => (pow_dvd_pow w hρ).trans (hy i), hy0⟩
  intro j
  have : ψ' (Q.S.Y j) - e (K.Yu j) = y j := by
    have := congrFun (ea.trans eb.symm) j
    exact this
  rw [this, mem_spanAlgebraMapPow_iff_dvd₂, hw]
  exact hy j

end ChangeOfWeight.ChartFixedPoint

end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight.ChartFixedPoint
open FramedDeformation FramedDeformation.UltralimitQuotients FramedDeformation.PointMovingEquations FramedDeformation.PropagationAssembly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem chain_near {ϖ : OE E} {c N d : ℕ} {R₀ A : CompleteNoetherianLocalAlgebra E} {J : Ideal R₀.R}
    {xb : R₀.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {y₀ y : OPt R₀ × OPt A}
    (h0 : ∀ r a, Ideal.Quotient.mk _ a = xb r → y₀.1 r - y₀.2 a ∈ spanAlgebraMapPow ϖ c (OE E))
    (h : Chain ϖ c N J d xb y₀ y) :
    ∀ r a, Ideal.Quotient.mk _ a = xb r → y.1 r - y.2 a ∈ spanAlgebraMapPow ϖ c (OE E) := by
  induction h with
  | refl => exact h0
  | tail _ h _ =>
    obtain ⟨-, B, φ, e, b₀, b₁, -, -, -, hφ, -, -, p3, p4⟩ := h
    intro r a ha
    have := map_mem_spanAlgebraMapPow b₁ (hφ r a ha)
    rw [map_sub] at this
    rw [← p3, ← p4]
    exact this

theorem engEx (hS : SerEx) (hC : ExistsChart) (hF : Fix) (hM : Family) (hT : TaylorFirstOrderComplete) : ChangeOfWeight.T.PathPropagationExists := by
  intro l _ E ϖ b c N d G R₀ R A u J f Λ _ _ _ x j ξ₀ y₁ a₀ a₁ 𝔮 fd hϖ hc hcN hN hu hQ hx ht hch hq
    hJ h0 hd
  obtain ⟨dom, hl, -⟩ := disc_holds l E A u fd hu
  obtain ⟨Q⟩ := (hS l E fd).2 R₀ R f
  obtain ⟨K⟩ := hC l E ϖ b N G R₀ R A f Q Λ x j fd hϖ hN dom hl hQ
  have n0 : Near ϖ c N (j.comp x) ξ₀ a₀ := fun r a h => hx r a h
  let z₀ : Fin Q.n → OE E := fun i => (ξ₀.comp Q.g) (Q.S.Y i) - a₀ (K.Yu i)
  have hz₀ : ∀ i, z₀ i ∈ spanAlgebraMapPow ϖ c (OE E) := fun i => n0 _ _ (K.hY i)
  let Inv : OPt R₀ × OPt A → Prop := fun y => ∃ ξ : OPt R, ξ.comp f = y.1 ∧
    K.Eqn (ξ.comp Q.g) y.2 (K.Pj.map y.2 *ᵥ z₀) ∧ 𝔮 ≤ RingHom.ker ξ
  have start : Inv (ξ₀.comp f, a₀) := ⟨ξ₀, rfl, eqn_self K (near_mono (by omega) n0), h0⟩
  have fin : ∀ y, Chain ϖ c N J d (j.comp (x.comp f)) (ξ₀.comp f, a₀) y → Inv y := fun y h => by
    induction h with
    | refl => exact start
    | tail _ h ih =>
      obtain ⟨h4, B, φ, e, b₀, b₁, domB, hlB, hJφ, hφ, p1, p2, p3, p4⟩ := h
      obtain ⟨ξ, e1, e2, e3⟩ := ih
      let o := Algebra.ofId (OE E) B.R
      have hm : ∀ y : OPt B, (fun i => y ((K.Pj.map e *ᵥ fun i => o (z₀ i)) i)) =
          K.Pj.map (y.comp e) *ᵥ z₀ := fun y => by
        rw [← mulVec_map y]
        congr 1
        exact funext fun i => y.commutes _
      obtain ⟨ξ', e1', e2', e3'⟩ := move K hF hM fd hϖ (by omega) hq hJ hd B domB hlB φ e
        (K.Pj.map e *ᵥ fun i => o (z₀ i)) hJφ (fun r a h => spanAlgebraMapPow_antitone₃ (by omega) (hφ r a h))
        (mulVec_mem_spanAlgebraMapPow _ fun i => map_mem_spanAlgebraMapPow o (spanAlgebraMapPow_antitone₃ (by omega) (hz₀ i))) (idem_vec K _ _) b₀ b₁ ξ
        (e1.trans p1.symm) (by rw [hm, p2]; exact e2) e3 (e1 ▸ h4)
      rw [hm, p4] at e2'
      exact ⟨ξ', e1'.trans p3, e2', e3'⟩
  obtain ⟨ξ, e1, e2, e3⟩ := fin _ hch
  have nc := chain_near (fun r a h => hx (f r) a h) hch
  have hcb : c - b + b = c := by omega
  have hY := fix_lev (ρ := c - b) hT fd K (integersCompleteLocal E fd) y₁ a₁ (K.Pj.map a₁ *ᵥ z₀) hϖ (by omega)
    (by omega) (inferInstanceAs (IsDomain (OE E))) natCast_prime_ne_zero_coeffIntegers
    (fun r a h => by rw [hcb]; exact nc r a h)
    (fun i => by rw [hcb]; exact mulVec_mem_spanAlgebraMapPow _ hz₀ i) (ξ.comp Q.g)
    (AlgHom.ext fun r => (congrArg ξ (AlgHom.congr_fun Q.comp r)).trans (AlgHom.congr_fun e1 r)) e2
  have nr := FramedDeformation.UltralimitQuotients.nearY_holds l E ϖ (c - b) N R₀ Q.n Q.S A (integersCompleteLocal E fd) ((j.comp x).comp Q.g)
    (ξ.comp Q.g) a₁ K.Yu hϖ (by omega) (by omega)
    (fun r a h => by
      have e := AlgHom.congr_fun Q.comp r
      have e' := AlgHom.congr_fun e1 r
      have key : ξ (Q.g (Q.S.ι r)) - a₁ a ∈ spanAlgebraMapPow ϖ (c - b) (OE E) := by
        rw [show Q.g (Q.S.ι r) = f r from e, show ξ (f r) = y₁ r from e']
        exact spanAlgebraMapPow_antitone₃ (by omega) (nc r a (h.trans (congrArg (fun t => j (x t)) e)))
      exact key) K.hY hY
  refine ⟨ξ, e1, e3, fun r a ha => ?_⟩
  obtain ⟨p, rfl⟩ := Q.surj r
  exact nr p a ha

end ChangeOfWeight.ChartFixedPoint

theorem ChangeOfWeight.pathPropagationExists_holds : ChangeOfWeight.T.PathPropagationExists :=
  ChangeOfWeight.ChartFixedPoint.engEx FramedDeformation.UltralimitQuotients.serEx_holds
    (FramedDeformation.UltralimitQuotients.existsChart_holds FramedDeformation.UltralimitQuotients.split_holds (FramedDeformation.UltralimitQuotients.proj_holds FramedDeformation.UltralimitQuotients.derF_holds) FramedDeformation.UltralimitQuotients.idem_holds)
    (FramedDeformation.UltralimitQuotients.fix_holds FramedDeformation.UltralimitQuotients.tayB_holds)
    (FramedDeformation.FamilyVanishing.family (FramedDeformation.smoothPointLift_holds FramedDeformation.htPt_holds) FramedDeformation.UltralimitQuotients.serEx_holds FramedDeformation.UltralimitQuotients.jets_holds
      (FramedDeformation.UltralimitQuotients.tanAdd_holds FramedDeformation.UltralimitQuotients.derF_holds)
      (FramedDeformation.UltralimitQuotients.relTan_holds FramedDeformation.UltralimitQuotients.lin_holds FramedDeformation.UltralimitQuotients.derF_holds)
      (FramedDeformation.UltralimitQuotients.rigid_holds FramedDeformation.UltralimitQuotients.lin_holds FramedDeformation.UltralimitQuotients.tayC_holds))
    FramedDeformation.UltralimitQuotients.tayB_holds

end

end
section

noncomputable section
namespace ChangeOfWeight
namespace DeltaFunctorRestrictScalars

def deltaFunctorRestrict {T T' : Type} [CommRing T] [CommRing T'] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (f : T' →+* T) :
    DeltaFunctor T' Ob where
  K j a := Rsc f (𝒦.K j a)
  D := 𝒦.D
  top j a h := (𝒦.top j a h : Subsingleton (𝒦.K j a))
  Ses := 𝒦.Ses
  existsLongExactSequence a b c h := by
    obtain ⟨L, hL⟩ := 𝒦.existsLongExactSequence a b c h
    refine ⟨longExactRestrictScalars f L, fun j => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨u⟩ := (hL j).1
      exact ⟨restrictScalarsLinearEquiv f (M := L.X _) u⟩
    · obtain ⟨u⟩ := (hL j).2.1
      exact ⟨restrictScalarsLinearEquiv f (M := L.X _) u⟩
    · obtain ⟨u⟩ := (hL j).2.2
      exact ⟨restrictScalarsLinearEquiv f (M := L.X _) u⟩
  SesX x a c := 𝒦.SesX (f x) a c
  longExact_of_sesMul x a c h := by
    obtain ⟨L, hL⟩ := 𝒦.longExact_of_sesMul (f x) a c h
    refine ⟨longExactRestrictScalars f L, fun j => ?_⟩
    obtain ⟨u, u', u'', hu⟩ := hL j
    exact ⟨restrictScalarsLinearEquiv f (M := L.X _) u, restrictScalarsLinearEquiv f (M := L.X _) u', restrictScalarsLinearEquiv f (M := L.X _) u'',
      fun v => hu (toOrig f _ v)⟩

end DeltaFunctorRestrictScalars

theorem dResHolds : ChangeOfWeight.T.DeltaFunctorRestrictScalars₂ := by
  intro T T' _ _ Ob 𝒦 f
  refine ⟨DeltaFunctorRestrictScalars.deltaFunctorRestrict 𝒦 f, rfl, fun a b c => Iff.rfl, fun x a c h => h, fun j a => ?_⟩
  refine ⟨AddEquiv.refl (𝒦.K j a), fun t v => ?_⟩
  rfl

end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Matrix FramedDeformation.PseudoRepRealisationStatements FramedDeformation.PseudoRepRealisationAssembly

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem matrix_eq_of_isZariskiDensePoints {B : CompleteNoetherianLocalAlgebra E} {Pr : Pt B → Prop} (hD : IsZariskiDensePoints B Pr) {m : ℕ} {P Q : Matrix (Fin m) (Fin m) B.R}
    (h : ∀ w : Pt B, Pr w → P.map (w : B.R →+* Ql l) = Q.map (w : B.R →+* Ql l)) : P = Q := by
  ext i j
  refine eq_of_isZariskiDensePoints hD fun w hw => ?_
  have := congrFun (congrFun (h w hw) i) j
  simp only [Matrix.map_apply] at this
  exact this

theorem eq_of_zariskiDense {B : CompleteNoetherianLocalAlgebra E} {Pr : Pt B → Prop} (hD : IsZariskiDensePoints B Pr) {a b : B.R}
    (h : ∀ w : Pt B, Pr w → (w : B.R →+* Ql l) a = (w : B.R →+* Ql l) b) : a = b :=
  eq_of_isZariskiDensePoints hD fun w hw => h w hw

def RepOneD : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ϖ : OE E) (Δ : Type) [Group Δ]
  (s : Δ → Matrix (Fin m) (Fin m) (OE E)), FiniteDimensional ℚ_[l] E → FramedDeformation.Unif ϖ → 0 < m → FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom s →
  FramedDeformation.GlobalPatchedRing.Spans s → FramedDeformation.GlobalPatchedRing.HasRegularElement s → ∃ c : ℕ, ∀ (B : CompleteNoetherianLocalAlgebra E) (z : FramedDeformation.OPt B) (X : Δ → B.R) (Pr : Pt B → Prop) (M : ℕ),
    c ≤ M → IsDomain B.R → IsZariskiDensePoints B Pr →
    (∀ γ, z (X γ) = (s γ).trace ∧ X γ - algebraMap _ _ (s γ).trace ∈ FramedDeformation.spanAlgebraMapPow ϖ M B.R) →
    (∀ w : Pt B, Pr w → ∃ t : Δ → Matrix (Fin m) (Fin m) (Ql l), FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom t ∧ ∀ γ, (t γ).trace = w (X γ)) →
    ∃ ρ : Δ → Matrix (Fin m) (Fin m) B.R, FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom ρ ∧ ∀ γ, (ρ γ).map z = s γ ∧ (ρ γ).trace = X γ ∧
      FramedDeformation.GlobalPatchedRing.Cng (algebraMap _ B.R ϖ ^ (M - c)) (ρ γ) ((s γ).map (algebraMap _ _))

theorem repOneD (hv : Val) (hR : EigenProductRankOne) (hQ : HankelHenselCharpolyQuotient) (hC : InvertiblePairingChoice) (hP : PtId) (hG : Glue) : RepOneD := by
  intro l _ E m ϖ Δ _ s fd hϖ hm hs hsp hreg
  obtain ⟨h, μ, hμ, hch⟩ := hreg
  let i₀ : Fin m := ⟨0, hm⟩
  set qs : (OE E)[X] := ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (μ i)) with hqs
  obtain ⟨γ, γ', V, hV3, hVd⟩ := seed hR hC hP hs hsp h μ hμ hch i₀ qs hqs
  obtain ⟨hϖ0, hval⟩ := hv l E ϖ fd hϖ
  obtain ⟨f, v, hvu, hfv⟩ := hval _ hVd
  obtain ⟨c₁, hc₁⟩ := hQ l E m ϖ (s h) μ i₀ fd hϖ hm hμ hch
  refine ⟨c₁ + f + 1, fun B z Xf Pr M hM hd hD hX hpts => ?_⟩
  obtain ⟨q, hqd, hqz, hqc, hqp⟩ := hc₁ B z (fun k => Xf (h ^ k)) M (by omega) hd (fun k => by
    rw [← mHom_map_pow hs h k]; exact hX _)
  rw [← hqs] at hqz hqc
  let G : Δ → Matrix (Fin m) (Fin m) B.R := fun δ => gx Xf h q γ γ' δ
  have hGw : ∀ (w : Pt B) (t : Δ → Matrix (Fin m) (Fin m) (Ql l)), (∀ γ, (t γ).trace = w (Xf γ)) →
      ∀ δ, (G δ).map (w : B.R →+* Ql l) = gt t h (q.map (w : B.R →+* Ql l)) γ γ' δ := by
    intro w t htr δ
    have e : (fun δ => (t δ).trace) = fun δ => (w : B.R →+* Ql l) (Xf δ) := funext fun δ => htr δ
    show (gx Xf h q γ γ' δ).map (w : B.R →+* Ql l) = gx (fun δ => (t δ).trace) h _ γ γ' δ
    rw [gx_map_ringHom, e]
  have hpt : ∀ w : Pt B, Pr w → ∃ t : Δ → Matrix (Fin m) (Fin m) (Ql l), FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom t ∧
      (∀ γ, (t γ).trace = w (Xf γ)) ∧ ∃ x u : Fin m → Ql l,
        aeval (t h) (q.map (w : B.R →+* Ql l)) = vecMulVec ((1 : Ql l) • x) u := by
    intro w hw
    obtain ⟨t, ht, htr⟩ := hpts w hw
    obtain ⟨x, u, hxu⟩ := hqp w (t h) (fun k => by rw [← mHom_map_pow ht h k]; exact htr _)
    exact ⟨t, ht, htr, x, u, by rw [one_smul]; exact hxu⟩
  have hdeg : ∀ w : Pt B, (q.map (w : B.R →+* Ql l)).natDegree < m := fun w =>
    lt_of_le_of_lt Polynomial.natDegree_map_le hqd
  have I1 : ∀ a b, G a * adjugate (G 1) * G b = (G 1).det • G (a * b) := by
    intro a b
    refine matrix_eq_of_isZariskiDensePoints hD fun w hw => ?_
    obtain ⟨t, ht, htr, x, u, hxu⟩ := hpt w hw
    have := (hP (Ql l) m Δ t h _ γ γ' x u 1 ht (hdeg w) hxu).1 a b
    simp only [Matrix.map_mul, map_adj, matrix_map_smul_ringHom₈, ringHom_det_eq_det_map, hGw w t htr]
    exact this
  have I2 : ∀ a, (adjugate (G 1) * G a).trace = (G 1).det * Xf a := by
    intro a
    refine eq_of_zariskiDense hD fun w hw => ?_
    obtain ⟨t, ht, htr, x, u, hxu⟩ := hpt w hw
    have := (hP (Ql l) m Δ t h _ γ γ' x u 1 ht (hdeg w) hxu).2.1 a
    rw [← tr_map, map_mul, ringHom_det_eq_det_map, Matrix.map_mul, map_adj]
    simp only [hGw w t htr]
    rw [this, htr]; rfl
  have Iz : ∀ δ, (G δ).map z = gt s h qs γ γ' δ := by
    intro δ
    have e : (fun δ => (z : B.R →+* OE E) (Xf δ)) = fun δ => (s δ).trace := funext fun δ => (hX δ).1
    show (G δ).map (z : B.R →+* OE E) = _
    simp only [G, gt]
    rw [gx_map_ringHom, e, hqz]
  have Ic : ∀ δ, FramedDeformation.GlobalPatchedRing.Cng (algebraMap _ B.R ϖ ^ (M - c₁)) (G δ)
      ((gt s h qs γ γ' δ).map (algebraMap _ _)) := by
    intro δ j i
    have e1 : ∀ k, Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R) (q.coeff k) =
        Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R) (algebraMap _ _ (qs.coeff k)) := fun k =>
      Ideal.Quotient.eq.2 (hqc k)
    have e2 : ∀ δ, Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R) (Xf δ) =
        Ideal.Quotient.mk (FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R) (algebraMap _ _ (s δ).trace) := fun δ =>
      Ideal.Quotient.eq.2 (spanAlgebraMapPow_anti₃ ϖ B.R (Nat.sub_le M c₁) (hX δ).2)
    have : G δ j i - (gt s h qs γ γ' δ).map (algebraMap _ _) j i ∈ FramedDeformation.spanAlgebraMapPow ϖ (M - c₁) B.R := by
      rw [← Ideal.Quotient.eq]
      simp only [G, gt, gx, Matrix.of_apply, Matrix.map_apply, map_sum, map_mul, e1, e2]
    exact Ideal.mem_span_singleton.1 this
  obtain ⟨ρ, hρ, hρ'⟩ := hG l E m ϖ Δ s B z Xf G (gt s h qs γ γ') V (M - c₁) f v fd hϖ hϖ0 hd hs
    (by omega) hvu I1 I2 Iz Ic hV3 hfv
  exact ⟨ρ, hρ, fun δ => ⟨(hρ' δ).1, (hρ' δ).2.1, fun i j =>
    dvd_trans (pow_dvd_pow _ (by omega)) ((hρ' δ).2.2 i j)⟩⟩

end ChangeOfWeight.ZariskiDensePoints
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
open FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.BlockMatrixCongruence FramedDeformation.BlockRepresentationConstruction FramedDeformation.BlockRepresentationConclusion FramedDeformation.PolarizationScalarRelation FramedDeformation.PolarizationSymmetry FramedDeformation.PolarizedTraceRelation

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem polCaseT {m : ℕ} {ϖ : OE E} {pol : Prop} {Δ : Type} [Group Δ] {θ : Δ →* Δ} {a : Δ → OE E}
    {s : Δ → BlockMatrix₃ m (OE E)} {sc : BlockMatrix₃ m (OE E)} (fd : FiniteDimensional ℚ_[l] E) (hϖ : Unif ϖ) (hm : 0 < m)
    (hθ : ∀ γ, θ (θ γ) = γ) (hs : GRep pol θ a s sc) (hp : pol) {c1 c2 : ℕ}
    (hc2 : ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (o : OE E →+* A), o ϖ ≠ 0 →
      o ϖ ∈ maximalIdeal A → ∀ M : ℕ, c2 ≤ M → ∀ t t' : Δ → Matrix (Fin m) (Fin m) A, IsMatrixMonoidHom t → IsMatrixMonoidHom t' →
      (∀ γ, Cng (o ϖ ^ M) (t γ) (((s (θ γ)).toBlocks₁₁).map o)) →
      (∀ γ, Cng (o ϖ ^ M) (t' γ) (((s (θ γ)).toBlocks₁₁).map o)) →
      (∀ Y : Matrix (Fin m) (Fin m) A, (∀ γ, Y * t γ = t γ * Y) → ∃ z : A, Y = z • 1) ∧
      ((∀ γ, (t γ).trace = (t' γ).trace) → ∃ g, Cng (o ϖ ^ (M - c2)) g 1 ∧ ∀ γ, t' γ * g = g * t γ))
    (B : CompleteNoetherianLocalAlgebra E) (z : OPt B) (X : Δ → B.R) (M : ℕ) (hM : c1 + c2 + 1 ≤ M) (hB : IsDomain B.R)
    (htr : ∀ γ, X (θ γ) = algebraMap (OE E) B.R (a γ) * X γ⁻¹)
    (ρ1 : Δ → Matrix (Fin m) (Fin m) B.R) (hρ1 : IsMatrixMonoidHom ρ1)
    (hρ1' : ∀ γ, (ρ1 γ).map z = (s γ).toBlocks₁₁ ∧ (ρ1 γ).trace = X γ ∧
      Cng (algebraMap (OE E) B.R ϖ ^ (M - c1)) (ρ1 γ) (((s γ).toBlocks₁₁).map (algebraMap (OE E) B.R))) :
    ∃ (ρ : Δ → BlockMatrix₃ m B.R) (ρc : BlockMatrix₃ m B.R), GRep pol θ (fun γ => algebraMap (OE E) B.R (a γ)) ρ ρc ∧
      ρc.map z = sc ∧ Cng (algebraMap (OE E) B.R ϖ ^ (M - (c1 + c2 + 1))) ρc (sc.map (algebraMap (OE E) B.R)) ∧
      ∀ γ, (ρ γ).map z = s γ ∧ (ρ γ).toBlocks₁₁.trace = X γ ∧
        Cng (algebraMap (OE E) B.R ϖ ^ (M - (c1 + c2 + 1))) (ρ γ) ((s γ).map (algebraMap (OE E) B.R)) := by
  obtain ⟨hS1, hS2, hK, hK', cj1, cj2, ho⟩ := blockRep_toBlocks hs
  let alg : OE E →+* B.R := algebraMap (OE E) B.R
  have zc : ∀ N : Matrix (Fin m) (Fin m) (OE E), (N.map alg).map z = N := fun N => by ext i j; simp [alg]
  have za : ∀ r, z (alg r) = r := fun r => z.commutes r
  have ha1 := a_one hm hs hp
  have hamul := a_mul hm hs hp
  have haθ := a_theta hm hs hp
  have hpi := alg_pi_max hϖ z
  have hpi0 := alg_pi_ne hϖ z
  let P2 : Δ → Matrix (Fin m) (Fin m) B.R := fun γ => alg (a γ) • (ρ1 γ⁻¹)ᵀ
  have hinv : ∀ γ, ρ1 γ * ρ1 γ⁻¹ = 1 := fun γ => by rw [← hρ1.1, mul_inv_cancel, hρ1.2]
  have hP2 : IsMatrixMonoidHom P2 := ⟨fun γ γ' => by
      simp only [P2, mul_inv_rev, hρ1.1, Matrix.transpose_mul, hamul, map_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mul_comm (alg (a γ))], by simp [P2, ha1, hρ1.2]⟩
  have hP12 : ∀ γ, ρ1 γ * (P2 γ)ᵀ = alg (a γ) • 1 := fun γ => by
    simp only [P2, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_smul, hinv]
  have hzP2 : ∀ γ, (P2 γ).map z = (s γ).toBlocks₂₂ := fun γ => by
    rw [toBlocks22_eq_smul_contragredient hs hp γ, ← (hρ1' γ⁻¹).1]; ext i j; simp [P2, za]
  have hcP2 : ∀ γ, Cng (alg ϖ ^ (M - c1)) (P2 γ) (((s γ).toBlocks₂₂).map alg) := fun γ => by
    rw [toBlocks22_eq_smul_contragredient hs hp γ]
    have := matrixCongr_smul (alg (a γ)) (matrixCongr_transpose (hρ1' γ⁻¹).2.2)
    convert this using 1
    ext i j; simp [alg]
  let zr : B.R →+* OE E := z
  have zcr : ∀ N : Matrix (Fin m) (Fin m) (OE E), (N.map alg).map zr = N := zc
  have zar : ∀ r, zr (alg r) = r := za
  let K := sc.toBlocks₁₂.map alg
  let K' := sc.toBlocks₂₁.map alg
  have hKK' : K * K' = 1 := by
    simp only [K, K', ← Matrix.map_mul, hK]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hK'K : K' * K = 1 := by
    simp only [K, K', ← Matrix.map_mul, hK']; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hS1θ : ∀ γ, (s (θ γ)).toBlocks₁₁ = sc.toBlocks₁₂ * (s γ).toBlocks₂₂ * sc.toBlocks₂₁ := fun γ => by
    rw [cj1, Matrix.mul_assoc, hK, Matrix.mul_one]
  have mθ : IsMatrixMonoidHom (fun γ => ρ1 (θ γ)) :=
    ⟨fun γ γ' => by simp only [map_mul]; exact hρ1.1 _ _, by simp only [map_one]; exact hρ1.2⟩
  have mc : IsMatrixMonoidHom (fun γ => K * P2 γ * K') := ⟨fun γ γ' => by
      show K * P2 (γ * γ') * K' = K * P2 γ * K' * (K * P2 γ' * K')
      rw [hP2.1]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc K' K, hK'K, Matrix.one_mul],
    by show K * P2 1 * K' = 1; rw [hP2.2, Matrix.mul_one, hKK']⟩
  obtain ⟨hcent, hconj⟩ := hc2 B.R alg hpi0 hpi (M - c1) (by omega) (fun γ => ρ1 (θ γ))
    (fun γ => K * P2 γ * K') mθ mc (fun γ => (hρ1' (θ γ)).2.2) (fun γ => by
      rw [hS1θ, Matrix.map_mul, Matrix.map_mul]
      exact matrixCongr_mul (matrixCongr_mul (matrixCongr_refl _ _) (hcP2 γ)) (matrixCongr_refl _ _))
  obtain ⟨g0, hg0c, hg0⟩ := hconj fun γ => by
    show (ρ1 (θ γ)).trace = (K * P2 γ * K').trace
    rw [Matrix.trace_mul_cycle, hK'K, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_transpose, (hρ1' _).2.1,
      (hρ1' _).2.1, htr, smul_eq_mul]
  have hzg : ∀ γ, (s (θ γ)).toBlocks₁₁ * g0.map zr = g0.map zr * (s (θ γ)).toBlocks₁₁ := fun γ => by
    have e := congrArg (fun Y => Y.map zr) (hg0 γ)
    simp only [Matrix.map_mul] at e
    rw [zcr, zcr, show (P2 γ).map zr = (s γ).toBlocks₂₂ from hzP2 γ,
      show (ρ1 (θ γ)).map zr = (s (θ γ)).toBlocks₁₁ from (hρ1' (θ γ)).1, ← hS1θ] at e
    exact e
  have mS : IsMatrixMonoidHom (fun γ => ((s (θ γ)).toBlocks₁₁).map alg) := ⟨fun γ γ' => by
      show ((s (θ (γ * γ'))).toBlocks₁₁).map alg = _
      rw [map_mul, show (s (θ γ * θ γ')).toBlocks₁₁ = (s (θ γ)).toBlocks₁₁ * (s (θ γ')).toBlocks₁₁ from
        hS1.1 _ _, Matrix.map_mul],
    by
      show ((s (θ 1)).toBlocks₁₁).map alg = 1
      rw [map_one, show (s 1).toBlocks₁₁ = 1 from hS1.2]; exact Matrix.map_one _ (map_zero _) (map_one _)⟩
  obtain ⟨μ, hμ⟩ := (hc2 B.R alg hpi0 hpi (M - c1) (by omega) _ _ mS mS (fun γ => matrixCongr_refl _ _)
    (fun γ => matrixCongr_refl _ _)).1 ((g0.map zr).map alg) fun γ => by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hzg]
  let x := alg ϖ ^ (M - c1 - c2)
  have hx : x ∈ maximalIdeal B.R := Ideal.pow_mem_of_mem _ hpi _ (by omega)
  have c2' : Cng x ((g0.map zr).map alg) 1 := by
    have c1' := matrixCongr_map zr hg0c
    rw [map_pow, zar, Matrix.map_one _ (map_zero _) (map_one _)] at c1'
    have := matrixCongr_map alg c1'
    rwa [map_pow, Matrix.map_one _ (map_zero _) (map_one _)] at this
  have hμ1 : x ∣ μ - 1 := by
    have := c2' ⟨0, hm⟩ ⟨0, hm⟩
    rw [hμ] at this; simpa using this
  have hμu : IsUnit μ := by
    by_contra hn
    have a1 : μ ∈ maximalIdeal B.R := (mem_maximalIdeal _).2 hn
    have a2 : μ - 1 ∈ maximalIdeal B.R := by
      obtain ⟨k, hk⟩ := hμ1; rw [hk]; exact Ideal.mul_mem_right _ _ hx
    exact (maximalIdeal.isMaximal B.R).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using Ideal.sub_mem _ a1 a2))
  let μi : B.R := ↑hμu.unit⁻¹
  have hμμi : μ * μi = 1 := hμu.mul_val_inv
  let g1 := μi • g0
  have hg1c : Cng x g1 1 := by
    have d : x ∣ μi - 1 := by
      have : μi - 1 = -(μi * (μ - 1)) := by linear_combination hμμi
      rw [this]; exact (dvd_neg).2 (dvd_mul_of_dvd_right hμ1 _)
    refine matrixCongr_trans (matrixCongr_smul μi hg0c) fun i j => ?_
    by_cases hij : i = j
    · subst hij; simpa using d
    · simp [Matrix.one_apply, hij]
  have e0 : g0.map zr = zr μ • 1 := by
    rw [← zcr (g0.map zr), hμ]; ext i j; simp [Matrix.one_apply, apply_ite zr]
  have hzg1 : g1.map zr = 1 := by
    have : zr μi * zr μ = 1 := by rw [← map_mul, mul_comm, hμμi, map_one]
    have e1 : g1.map zr = zr μi • g0.map zr := Matrix.ext fun i j => by simp [g1]
    rw [e1, e0, smul_smul, this, one_smul]
  have hdet : IsUnit g1.det := det_unit' g1 fun i j => by
    obtain ⟨k, hk⟩ := hg1c i j; rw [Matrix.sub_apply, hk]; exact Ideal.mul_mem_right _ _ hx
  let gi := g1⁻¹
  have hgi1 : g1 * gi = 1 := Matrix.mul_nonsing_inv _ hdet
  have hgi2 : gi * g1 = 1 := Matrix.nonsing_inv_mul _ hdet
  have hg1 : ∀ γ, K * P2 γ * K' * g1 = g1 * ρ1 (θ γ) := fun γ => by
    simp only [g1, Matrix.mul_smul, Matrix.smul_mul]; rw [hg0]
  have hzgi : gi.map zr = 1 := by
    have := congrArg (fun Y => Y.map zr) hgi2
    simp only [Matrix.map_mul, hzg1, Matrix.mul_one] at this
    rwa [Matrix.map_one _ (map_zero _) (map_one _)] at this
  let C := gi * K
  let C' := K' * g1
  have hCC' : C * C' = 1 := by
    show gi * K * (K' * g1) = 1
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc K K', hKK', Matrix.one_mul, hgi2]
  have hC'C : C' * C = 1 := by
    show K' * g1 * (gi * K) = 1
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g1 gi, hgi1, Matrix.one_mul, hK'K]
  have cjC : ∀ γ, C * P2 γ = ρ1 (θ γ) * C := fun γ => by
    show gi * K * P2 γ = ρ1 (θ γ) * (gi * K)
    calc gi * K * P2 γ = gi * (K * P2 γ * K' * g1) * (gi * K) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc g1 gi, hgi1, Matrix.one_mul, hK'K, Matrix.mul_one]
      _ = ρ1 (θ γ) * (gi * K) := by rw [hg1, ← Matrix.mul_assoc gi g1, hgi2, Matrix.one_mul]
  obtain ⟨ν, hν⟩ := sym_mult hθ ρ1 hρ1 (fun γ => alg (a γ))
    (fun γ => by rw [← map_mul, haθ, ← hamul, mul_inv_cancel, ha1, map_one]) hCC' hC'C cjC hcent
  have hzC : C.map zr = sc.toBlocks₁₂ := by
    show (gi * K).map zr = _
    rw [Matrix.map_mul, hzgi, zcr, Matrix.one_mul]
  have hzC' : C'.map zr = sc.toBlocks₂₁ := by
    show (K' * g1).map zr = _
    rw [Matrix.map_mul, hzg1, zcr, Matrix.mul_one]
  have hsym0 : sc.toBlocks₁₂ᵀ = sc.toBlocks₁₂ := by
    have k1 : sc.toBlocks₂₁ᵀ = sc.toBlocks₂₁ := by
      calc sc.toBlocks₂₁ᵀ = sc.toBlocks₂₁ * sc.toBlocks₁₂ * sc.toBlocks₂₁ᵀ := by rw [hK', Matrix.one_mul]
        _ = sc.toBlocks₂₁ := by rw [Matrix.mul_assoc, (ho hp).2, Matrix.mul_one]
    have k2 : sc.toBlocks₂₁ * sc.toBlocks₁₂ᵀ = 1 := by
      have := congrArg Matrix.transpose hK
      rwa [Matrix.transpose_mul, k1, Matrix.transpose_one] at this
    calc sc.toBlocks₁₂ᵀ = sc.toBlocks₁₂ * sc.toBlocks₂₁ * sc.toBlocks₁₂ᵀ := by rw [hK, Matrix.one_mul]
      _ = sc.toBlocks₁₂ := by rw [Matrix.mul_assoc, k2, Matrix.mul_one]
  have hzν : zr ν = 1 := by
    have e := congrArg (fun Y => Y.map zr) hν
    rw [Matrix.transpose_map, hzC, hsym0] at e
    have e2 : (ν • C).map zr = zr ν • sc.toBlocks₁₂ := by
      rw [← hzC]; exact Matrix.ext fun i j => by simp
    rw [e2] at e
    have e3 := congrArg (fun Y => Y * sc.toBlocks₂₁) e
    simp only [Matrix.smul_mul, hK] at e3
    exact (scal_eq hm (by rw [one_smul]; exact e3)).symm
  have hνν : ν * ν = 1 := by
    have e : C = (ν * ν) • C := by
      calc C = Cᵀᵀ := (Matrix.transpose_transpose C).symm
        _ = (ν * ν) • C := by rw [hν, Matrix.transpose_smul, hν, smul_smul]
    have e3 := congrArg (fun Y => Y * C') e
    simp only [Matrix.smul_mul, hCC'] at e3
    exact (scal_eq hm (by rw [one_smul]; exact e3)).symm
  have hν1 : ν = 1 := by
    have : (ν - 1) * (ν + 1) = 0 := by linear_combination hνν
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have hn : ν = -1 := eq_neg_of_add_eq_zero_left h
      rw [hn, map_neg, map_one] at hzν
      have := congrArg (fun o : OE E => (o : Ql l)) hzν
      simp only [NegMemClass.coe_neg, OneMemClass.coe_one] at this
      have h2 : (2 : Ql l) = 0 := by linear_combination -this
      exact two_ne_zero h2
  have hsymC : Cᵀ = C := by rw [hν, hν1, one_smul]
  have hdv : alg ϖ ^ (M - (c1 + c2 + 1)) ∣ alg ϖ ^ (M - c1) := pow_dvd_pow _ (by omega)
  have hdv2 : alg ϖ ^ (M - (c1 + c2 + 1)) ∣ x := pow_dvd_pow _ (by omega)
  have hcC : Cng (alg ϖ ^ (M - (c1 + c2 + 1))) C (sc.toBlocks₁₂.map alg) := by
    have := matrixCongr_mul (matrixCongr_one_of_mul_eq_one hg1c hgi2) (matrixCongr_refl x K)
    rw [Matrix.one_mul] at this
    exact matrixCongr_of_dvd hdv2 this
  have hcC' : Cng (alg ϖ ^ (M - (c1 + c2 + 1))) C' (sc.toBlocks₂₁.map alg) := by
    have := matrixCongr_mul (matrixCongr_refl x K') hg1c
    rw [Matrix.mul_one] at this
    exact matrixCongr_of_dvd hdv2 this
  exact finish zr alg X _ hs ρ1 P2 C C' hρ1 hP2 hCC' hC'C cjC (intertwining_swap_of_inverse hθ hCC' hC'C cjC)
    (fun _ => ⟨hP12, orth_of hC'C hsymC⟩) (fun γ => (hρ1' γ).1) hzP2 hzC hzC' (fun γ => (hρ1' γ).2.1)
    (fun γ => matrixCongr_of_dvd hdv (hρ1' γ).2.2) (fun γ => matrixCongr_of_dvd hdv (hcP2 γ)) hcC hcC'

end ChangeOfWeight.ZariskiDensePoints
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
open FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.BlockMatrixCongruence FramedDeformation.BlockRepresentationConstruction FramedDeformation.BlockRepresentationConclusion

def RepresentationFromDensePoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ϖ : OE E) (pol : Prop) (Δ : Type) [Group Δ]
  (θ : Δ →* Δ) (a : Δ → OE E) (s : Δ → BlockMatrix₃ m (OE E)) (sc : BlockMatrix₃ m (OE E)), FiniteDimensional ℚ_[l] E → Unif ϖ →
  0 < m → (∀ γ, θ (θ γ) = γ) → GRep pol θ a s sc → Spans (fun γ => (s γ).toBlocks₁₁) →
  HasRegularElement (fun γ => (s γ).toBlocks₁₁) → ∃ c : ℕ, ∀ (B : CompleteNoetherianLocalAlgebra E) (z : OPt B) (X : Δ → B.R) (Pr : Pt B → Prop) (M : ℕ),
    c ≤ M → IsDomain B.R → IsZariskiDensePoints B Pr →
    (∀ γ, z (X γ) = (s γ).toBlocks₁₁.trace ∧ X γ - algebraMap _ _ (s γ).toBlocks₁₁.trace ∈ spanAlgebraMapPow ϖ M B.R) →
    (∀ w : Pt B, Pr w → ∃ (t : Δ → BlockMatrix₃ m (Ql l)) (tc : BlockMatrix₃ m (Ql l)), GRep pol θ (fun γ => (a γ : Ql l)) t tc ∧
      ∀ γ, (t γ).toBlocks₁₁.trace = w (X γ)) →
    ∃ (ρ : Δ → BlockMatrix₃ m B.R) (ρc : BlockMatrix₃ m B.R), GRep pol θ (fun γ => algebraMap _ _ (a γ)) ρ ρc ∧ ρc.map z = sc ∧
      Cng (algebraMap _ B.R ϖ ^ (M - c)) ρc (sc.map (algebraMap _ _)) ∧ ∀ γ, (ρ γ).map z = s γ ∧
      (ρ γ).toBlocks₁₁.trace = X γ ∧ Cng (algebraMap _ B.R ϖ ^ (M - c)) (ρ γ) ((s γ).map (algebraMap _ _))

theorem representationFromDensePoints_of_repOneD_rigL (hR : RepOneD) (hRig : FramedDeformation.LinearRigidityStatement.GeneralLinearRigidity) : RepresentationFromDensePoints := by
  intro l _ E m ϖ pol Δ _ θ a s sc fd hϖ hm hθ hs hsp hreg
  obtain ⟨hS1, hS2, hC, hC', cj1, cj2, ho⟩ := blockRep_toBlocks hs
  obtain ⟨c1, hc1⟩ := hR l E m ϖ Δ (fun γ => (s γ).toBlocks₁₁) fd hϖ hm hS1 hsp hreg
  have hS1θ : IsMatrixMonoidHom (fun γ => (s (θ γ)).toBlocks₁₁) :=
    ⟨fun γ γ' => by simp only [map_mul]; exact hS1.1 _ _, by simp only [map_one]; exact hS1.2⟩
  have hspθ : Spans (fun γ => (s (θ γ)).toBlocks₁₁) := by
    unfold Spans at hsp ⊢
    rw [← hsp]; congr 1
    ext Y; constructor
    · rintro ⟨γ, rfl⟩; exact ⟨θ γ, rfl⟩
    · rintro ⟨γ, rfl⟩; exact ⟨θ γ, by simp only [hθ]⟩
  obtain ⟨c2, hc2⟩ := hRig l E m ϖ Δ _ fd hϖ hm hS1θ hspθ
  refine ⟨c1 + c2 + 1, fun B z X Pr M hM hB hD hX hpts => ?_⟩
  obtain ⟨ρ1, hρ1, hρ1'⟩ := hc1 B z X Pr M (by omega) hB hD hX fun w hw => by
    obtain ⟨t, tc, hgr, htr⟩ := hpts w hw
    exact ⟨_, (blockRep_toBlocks hgr).1, htr⟩
  have hdv : (algebraMap (OE E) B.R ϖ) ^ (M - (c1 + c2 + 1)) ∣ (algebraMap (OE E) B.R ϖ) ^ (M - c1) :=
    pow_dvd_pow _ (by omega)
  have zc : ∀ N : Matrix (Fin m) (Fin m) (OE E), (N.map (algebraMap (OE E) B.R)).map z = N := fun N => by
    ext i j; simp
  by_cases hp : pol
  · refine polCaseT fd hϖ hm hθ hs hp hc2 B z X M hM hB (fun γ => ?_) ρ1 hρ1 hρ1'
    rw [← sub_eq_zero]
    refine eq_zero_of_isZariskiDensePoints hD fun w hw => ?_
    obtain ⟨t, tc, hgr, htr⟩ := hpts w hw
    rw [map_sub, map_mul, ← htr, ← htr, AlgHom.commutes, FramedDeformation.PolarizationScalarRelation.tr_rel hgr hp γ]
    exact sub_self _
  · let alg : OE E →+* B.R := algebraMap (OE E) B.R
    let C0 := sc.toBlocks₁₂.map alg
    let C0' := sc.toBlocks₂₁.map alg
    have e1 : C0 * C0' = 1 := by
      simp only [C0, C0', ← Matrix.map_mul, hC]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have e2 : C0' * C0 = 1 := by
      simp only [C0, C0', ← Matrix.map_mul, hC']; exact Matrix.map_one _ (map_zero _) (map_one _)
    have hS2e : ∀ γ, (s γ).toBlocks₂₂ = sc.toBlocks₂₁ * (s (θ γ)).toBlocks₁₁ * sc.toBlocks₁₂ := fun γ => by
      rw [Matrix.mul_assoc, ← cj1 γ, ← Matrix.mul_assoc, hC', Matrix.one_mul]
    refine finish (z : B.R →+* OE E) alg X _ hs ρ1 (fun γ => C0' * ρ1 (θ γ) * C0) C0 C0' hρ1 ⟨fun γ γ' => ?_, ?_⟩
      e1 e2 (fun γ => ?_) (fun γ => ?_) (fun h => absurd h hp) (fun γ => (hρ1' γ).1) (fun γ => ?_) (zc _) (zc _)
      (fun γ => (hρ1' γ).2.1) (fun γ => matrixCongr_of_dvd hdv (hρ1' γ).2.2) (fun γ => ?_) (matrixCongr_refl _ _) (matrixCongr_refl _ _)
    · simp only [map_mul, hρ1.1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc C0 C0', e1, Matrix.one_mul]
    · simp only [map_one, hρ1.2, Matrix.mul_one, e2]
    · simp only [← Matrix.mul_assoc, e1, Matrix.one_mul]
    · simp only [hθ, Matrix.mul_assoc, e1, Matrix.mul_one]
    · show ((C0' * ρ1 (θ γ) * C0).map z) = _
      rw [Matrix.map_mul, Matrix.map_mul, zc, zc, (hρ1' (θ γ)).1, hS2e]
    · show Cng _ (C0' * ρ1 (θ γ) * C0) _
      rw [hS2e, Matrix.map_mul, Matrix.map_mul]
      exact matrixCongr_mul (matrixCongr_mul (matrixCongr_refl _ _) (matrixCongr_of_dvd hdv (hρ1' (θ γ)).2.2)) (matrixCongr_refl _ _)

end ChangeOfWeight.ZariskiDensePoints
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

variable {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}

theorem kerPt {Ω : CompleteNoetherianLocalAlgebra E} (y₀ : OPt Ω) (x : Ω.R) : (OPt.pt y₀) x = 0 ↔ y₀ x = 0 := by
  constructor
  · intro h
    exact Subtype.ext (by simpa [OPt.pt] using h)
  · intro h
    simp [OPt.pt, h]

theorem le_krullDim_quotient_ker_point (hH : W.Hyp δ c₀ hc a ε₀) {ξ : OPt W.𝓔} {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {z₀ : OPt B}
    {D₀ : ℕ} (hK : W.HeckeComponentThrough ξ B cB z₀ D₀) {Ω : CompleteNoetherianLocalAlgebra E} [IsDomain Ω.R] {ψ : W.Z.R.R →ₐ[OE E] Ω.R}
    {ι : B.R →ₐ[OE E] Ω.R} (y₀ : OPt Ω) (w : W.𝓔.R →ₐ[OE E] Ω.R)
    (hdim : ∀ D₁ : ℕ, D₁ + (if D.pol then 0 else 1) ≤ D₀ + Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1) →
      (D₁ + 1 : ℕ) ≤ quotientKrullDim Ω ⊥)
    (exists_place_above₆ : ∀ 𝔓 : Ideal Ω.R, 𝔓.IsPrime → 𝔓 ≤ RingHom.ker y₀ → (RingHom.ker (ξ.comp W.g')).map ψ ≤ 𝔓 →
      (RingHom.ker z₀).map ι ≤ 𝔓 → 𝔓 = RingHom.ker y₀)
    (hwg : w.comp W.g' = ψ) (hyw : y₀.comp w = ξ) (hβ : ∀ p, w (W.β p) = ι (cB p)) :
    (D₀ + W.fr + 1 : ℕ) ≤ quotientKrullDim W.𝓔 (RingHom.ker w) := by
  have hk : ∀ x, x ∈ RingHom.ker ((OPt.pt y₀).comp w) ↔ ξ x = 0 := fun x => by
    rw [RingHom.mem_ker, AlgHom.comp_apply, kerPt, ← AlgHom.comp_apply y₀ w, hyw]
  refine FramedDeformation.fibDim_holds l E W.𝓔 Ω w (OPt.pt y₀) (D₀ + W.fr) hH.ok.fd inferInstance (hdim _ ?_) ?_
  · rw [add_assoc, hH.auxCountIdentity]
  · intro P hP hPy hPw
    have hPy' : P ≤ RingHom.ker y₀ := fun x hx => (kerPt y₀ x).1 (hPy hx)
    have e := exists_place_above₆ P hP hPy' ?_ ?_
    · rw [e]; ext x; rw [RingHom.mem_ker, RingHom.mem_ker, kerPt]
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      apply hPw
      rw [← hwg, AlgHom.comp_apply]
      exact Ideal.mem_map_of_mem _ ((hk _).2 (by simpa [RingHom.mem_ker] using hx))
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      obtain ⟨p, rfl⟩ := hK.2.1 b
      apply hPw
      rw [← hβ]
      refine Ideal.mem_map_of_mem _ ((hk _).2 ?_)
      rw [RingHom.mem_ker, hK.2.2.2.1] at hb
      exact hb
end
end TraceFromCharpoly
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly

theorem map_mul_intertwiner_of_conj {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R]
    (ρ α r : Matrix n n R) (φ₁ φ₂ : R →+* Ql l) (g : Matrix n n (Ql l)) (hcl : ρ * α = α * r)
    (hα : α.map φ₂ = 1) (hcj : r.map φ₁ * g = g * r.map φ₂) :
    ρ.map φ₁ * (α.map φ₁ * g) = (α.map φ₁ * g) * ρ.map φ₂ := by
  have h1 : ρ.map φ₁ * α.map φ₁ = α.map φ₁ * r.map φ₁ := by rw [← Matrix.map_mul, hcl, Matrix.map_mul]
  have h2 : ρ.map φ₂ = r.map φ₂ := by
    have := congrArg (fun M => M.map φ₂) hcl
    simp only [Matrix.map_mul, hα, mul_one, one_mul] at this
    exact this
  rw [← mul_assoc, h1, mul_assoc, hcj, ← mul_assoc, h2]

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

variable {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}

theorem chartIdeal_le_ker_comp (hH : W.Hyp δ c₀ hc a ε₀) {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {Ω : CompleteNoetherianLocalAlgebra E} [IsDomain Ω.R]
    {ψ : W.Z.R.R →ₐ[OE E] Ω.R} {ι : B.R →ₐ[OE E] Ω.R}
    (hD : ∀ x : Ω.R, x ≠ 0 → ∃ y : Pt Ω, y x ≠ 0 ∧ IsDensePoint W cB ψ ι y) (v : W.Rt.R →ₐ[OE E] Ω.R)
    (w : W.𝓔.R →ₐ[OE E] Ω.R) (hv1 : v.comp W.ιR = ψ.comp W.Z.f)
    (hv2 : ∀ i, v (W.σR i) = ι (cB (MvPolynomial.C (W.L.σ i)))) (hwf : w.comp W.f' = v)
    (hβ : ∀ p, w (W.β p) = ι (cB p)) : W.J₁ ≤ RingHom.ker (w.comp W.f') := by
  rw [hwf]
  refine hH.ok.k1 Ω v inferInstance fun x hx => ?_
  obtain ⟨y, hyx, ψw, g, ⟨z, e, y', hz, he, hσ, -, hf, hyV, hRef, -⟩, hα, hgz, hg1, hcj⟩ := hD x hx
  refine ⟨y, hyx, hH.ok.refX e he y' (y.comp v) (fun u => (W.Z.α u).map (y.comp ψ) * g) hyV ?_ ?_ ?_ ?_⟩
  · have : (fun t => (y.comp v) (W.bR t)) = fun t => z (W.𝒜.𝔇.utT l t) := funext fun t => by
      rw [AlgHom.comp_apply, ← hwf, AlgHom.comp_apply, ← hH.ok.operatorEqImage, ← beta_X_inr, hβ, ← AlgHom.comp_apply y ι, hz,
        alphaR]
    rw [this]; exact hRef
  · intro u
    refine ⟨FramedDeformation.NearPointGluing.identityComponent_mul (FramedDeformation.NearPointGluing.identityComponent_map_block (y.comp ψ : W.Z.R.R →+* Ql l) (hH.za.gz u).1) hgz, ?_⟩
    exact (FramedDeformation.NearPointGluing.unit_near (FramedDeformation.NearPointGluing.near_pt hH.ok.fd (y.comp ψ) (hH.za.gz u).2)).mul
      (FramedDeformation.NearPointGluing.unit_near hg1)
  · intro u g₁ hg₁
    have hγ : IsSequenceInSubgroup (Gal D.F) (fun _ => g₁) := fun _ => decompGroup_le_gal _ _ _ u hg₁
    have e1 : ((D.ρ u g₁).map W.Z.f).map (y.comp ψ : W.Z.R.R →+* Ql l) =
        (D.ρ u g₁).map ((y.comp v).comp W.ιR) := by
      rw [Matrix.map_map]
      congr 1
      funext b
      show y (ψ (W.Z.f b)) = y (v (W.ιR b))
      rw [← AlgHom.comp_apply v W.ιR, hv1, AlgHom.comp_apply]
    have e2 : ((D.ρ u g₁).map W.Z.f).map (ψw : W.Z.R.R →+* Ql l) = (D.ρ u g₁).map y' := by
      rw [Matrix.map_map, ← hf]; rfl
    have := map_mul_intertwiner_of_conj _ _ _ (y.comp ψ : W.Z.R.R →+* Ql l) (ψw : W.Z.R.R →+* Ql l) g (hH.za.cls u g₁ hg₁)
      (hα u) (hcj _ hγ)
    rw [e1, e2] at this
    exact this
  · intro i
    obtain ⟨o, ho, hz'⟩ := hσ i
    refine ⟨o, ho, ?_⟩
    rw [AlgHom.comp_apply, hv2, ← AlgHom.comp_apply y ι, hz, alphaC, hz']
end
end TraceFromCharpoly
end ChangeOfWeight
end
end
