import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.PointGluing
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.UltralimitOfQuotients
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter

noncomputable section
namespace FramedDeformation.TangentBoundAssembly
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

theorem identityComponent_one (pol : Prop) {A : Type} [CommRing A] : FramedDeformation.IsIdentityComponentMultiplierOne pol (1 : FramedDeformation.BlockMatrix₃ m A) :=
  ⟨by ext i j; simp [Matrix.toBlocks₁₂, Matrix.one_apply], by ext i j; simp [Matrix.toBlocks₂₁, Matrix.one_apply],
    fun _ => by simp⟩

theorem isFramedLift_of_unramified (D : FramedDeformation.GlobalLiftingData l E m) (ex : Fin k → ℕ) (Q : FramedDeformation.TaylorWilesPrimes q) (N : ℕ) (hQ : Q.Ok l N D.F D.L D.T)
    (A : CompleteNoetherianLocalAlgebra E) (rt : G → FramedDeformation.BlockMatrix₃ m A.R) (h : FramedDeformation.IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A rt)
    (hu : FramedDeformation.UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) rt) :
    FramedDeformation.GlobalPatchedRing.IsFramedLift D ex Q A rt (fun _ => 1) (fun _ _ => 0) := by
  have hτ : ∀ i, rt (Q.τ i) = 1 := fun i =>
    hu (Q.P i) (hQ.max i) (hQ.out i) (fun j => j.elim0) _ (hQ.tame i).1
  refine ⟨h, fun P hP ho _ g hg => hu P hP ho (fun j => j.elim0) g hg,
    fun _ => ⟨identityComponent_one _, fun i j => by simp⟩, fun _ _ => zero_mem _, fun i => ?_⟩
  rw [hτ i]
  refine ⟨?_, fun _ => ?_⟩ <;> ext a b <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.one_apply]

theorem fin_nil (Λ : CompleteNoetherianLocalAlgebra E) (hf : Finite Λ.R) : ∃ K : ℕ, maximalIdeal Λ.R ^ K = ⊥ := by
  have : IsArtinianRing Λ.R := inferInstance
  obtain ⟨K, hK⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := Λ.R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hK
  exact ⟨K, hK⟩


theorem patchedRingTangent_of_parts (h1 : FramedDeformation.GlobalPatchedRing.DerivationsEqSelmer) (h2 : FramedDeformation.GreenbergWiles₄.QTr) (hL : FramedDeformation.TangentBoundStatements.FiniteMapsPassToUltralimit) (hO : FramedDeformation.TangentBoundStatements.IntegralPointsPassToUltralimit)
    (hT : FramedDeformation.TangentBoundStatements.DerivationQuasiProjectorTransfer) (hC : FramedDeformation.TangentBoundStatements.IntegralLiftIsCNLLift) : FramedDeformation.GlobalPatchedRing.PatchedRingTangent := by
  intro l _ E m q k D U ex Q N W hD hQ
  have fd := hD.fd
  have surj0 : Function.Surjective W.π₀ := fun r => by
    obtain ⟨p, hp⟩ := W.lim.surj r
    exact ⟨p, (W.hπ p).trans hp⟩
  refine ⟨?_, ?_⟩
  · intro R hR hu
    have hl := hC l E m fd D.pol D.L D.a D.R' (Gal D.F) R hR
    have hx : ∀ n, ∃ f : (W.Rn n).R →ₐ[OE E] OE E, (∀ g ∈ Gal D.F, (W.r n g).map f = R g) ∧
        (∀ v, (W.α n v).map f = 1) ∧ ∀ i b, f (W.η n i b) = 0 := fun n => by
      obtain ⟨f, hf, -⟩ := (W.glb n).2 (integersCompleteLocal E fd) R (fun _ => 1) (fun _ _ => 0)
        (isFramedLift_of_unramified D ex (Q n) (N n) (hQ n) (integersCompleteLocal E fd) R hl hu)
      exact ⟨f, hf⟩
    choose ξn hξ using hx
    obtain ⟨ξ, hξl⟩ := hO l E U W.P W.Rn W.π W.R W.L ξn fd W.lim
    refine ⟨ξ, fun γ hγ i j => ?_, fun v => ?_, fun i b => ?_⟩
    · refine Tendsto.congr (fun n => ?_) (hξl fun n => W.r n (γ n) i j)
      dsimp only; rw [← (hξ n).1 (γ n) (hγ n)]; rfl
    · refine Matrix.ext fun i j => ?_
      change ξ (W.L fun n => W.α n v i j) = (1 : FramedDeformation.BlockMatrix₃ m (OE E)) i j
      have hc : ∀ n, ((ξn n (W.α n v i j) : OE E) : Ql l) = (((1 : FramedDeformation.BlockMatrix₃ m (OE E)) i j : OE E) : Ql l) :=
        fun n => by rw [← (hξ n).2.1 v]; rfl
      have := hξl fun n => W.α n v i j
      simp only [hc] at this
      exact Subtype.val_injective (tendsto_nhds_unique this tendsto_const_nhds)
    · have hc : ∀ n, ((ξn n (W.η n i b) : OE E) : Ql l) = ((0 : OE E) : Ql l) :=
        fun n => by rw [(hξ n).2.2 i b]
      have := hξl fun n => W.η n i b
      simp only [hc] at this
      exact Subtype.val_injective (tendsto_nhds_unique this tendsto_const_nhds)
  · intro Λ rt hfin hlift hunr
    have hx : ∀ n, ∃ f : (W.Rn n).R →ₐ[OE E] Λ.R, (∀ g ∈ Gal D.F, (W.r n g).map f = rt g) ∧
        (∀ v, (W.α n v).map f = 1) ∧ ∀ i b, f (W.η n i b) = 0 := fun n => by
      obtain ⟨f, hf, -⟩ := (W.glb n).2 Λ rt (fun _ => 1) (fun _ _ => 0)
        (isFramedLift_of_unramified D ex (Q n) (N n) (hQ n) _ rt hlift hunr)
      exact ⟨f, hf⟩
    choose xn hxn using hx
    obtain ⟨x, hx1, hx2⟩ := hL l E U W.P W.Rn W.π W.R W.L W.π₀ Λ xn fd W.lim W.hπ hfin
    obtain ⟨K, hK⟩ := fin_nil Λ hfin
    have hcomp := ((FramedDeformation.uLimEx_holds l E U W.P W.Rn W.π fd W.lim.surjn).2 W.R W.L W.lim).1 (K + 1)
    refine ⟨x, fun γ hγ => ?_, fun v => ?_, fun i b => ?_, ?_⟩
    · have : ∀ i j, ∀ᶠ n in (U : Filter ℕ), x (W.L fun n => W.r n (γ n) i j) = rt (γ n) i j :=
        fun i j => (hx1 _).mono fun n hn => by rw [hn, ← (hxn n).1 (γ n) (hγ n)]; rfl
      have h' := Filter.eventually_all.2 fun i => Filter.eventually_all.2 (this i)
      exact h'.mono fun n hn => by ext i j; exact hn i j
    · ext i j
      obtain ⟨n, hn⟩ := (hx1 fun n => W.α n v i j).exists
      change x (W.L _) = _
      rw [hn, ← (hxn n).2.1 v]; rfl
    · obtain ⟨n, hn⟩ := (hx1 fun n => W.η n i b).exists
      change x (W.L _) = _
      rw [hn, (hxn n).2.2 i b]
    · filter_upwards [hx2, hcomp] with n hn hc
      intro β G₀ hS
      have hd := h1 l E m q k (N n) D ex (Q n) (W.Rn n) Λ (W.r n) (W.α n) (W.η n) ((W.π n).comp W.f₀)
        (xn n) rt β G₀ hD (hQ n) (W.glb n) (W.cls n) (W.gen n) hfin (hxn n).1 (hxn n).2.1 (hxn n).2.2 hunr hS
      exact hT h2 l E D.R₀ W.P W.R (W.Rn n) Λ W.f₀ W.π₀ (W.π n) x (xn n) K β G₀ fd surj0
        (W.lim.surjn n) hfin hK hn (fun p => by rw [W.hπ p]; exact hc p) hd

end FramedDeformation.TangentBoundAssembly
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter

noncomputable section
namespace FramedDeformation.TangentBoundStatements
open FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃ FramedDeformation.GlobalPatchedRing.NilpotentCoefficientSetting

theorem integralLiftIsCNLLift_holds : IntegralLiftIsCNLLift := fun l _ E m fd pol L a r₀ H r h => by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  refine ⟨h.gh, fun K => ?_, fun g hg i j => mem_lam.2 (h.red g hg i j)⟩
  have hp : 0 < ‖(ϖ : Ql l) ^ K‖ := norm_pos_iff.2 (pow_ne_zero _ h0)
  obtain ⟨N, hN, H1⟩ := h.cont _ hp
  refine ⟨N, hN, fun g hg hgN i j => ?_⟩
  have h3 : ϖ ^ K ∣ (r g - 1) i j := dvd_of_norm (pow_ne_zero _ h0) (H1 g hg hgN i j)
  have h4 : (r g - 1) i j ∈ maximalIdeal (OE E) ^ K :=
    Ideal.mem_of_dvd _ h3 (Ideal.pow_mem_pow (mem_lam.2 h1) K)
  exact h4

theorem limC {l : ℕ} [Fact l.Prime] {E : Cf l} {U : Ultrafilter ℕ} {P : CompleteNoetherianLocalAlgebra E} {Rn : ℕ → CompleteNoetherianLocalAlgebra E}
    {π : ∀ n, P.R →ₐ[OE E] (Rn n).R} {R : CompleteNoetherianLocalAlgebra E} {L : (∀ n, (Rn n).R) →ₐ[OE E] R.R} (B : CompleteNoetherianLocalAlgebra E)
    (xn : ∀ n, (Rn n).R →ₐ[OE E] B.R) (fd : FiniteDimensional ℚ_[l] E) (h : IsULim U P Rn π R L) :
    ∃ x : R.R →ₐ[OE E] B.R, ∀ y K, ∀ᶠ n in (U : Filter ℕ), x (L y) - xn n (y n) ∈ maximalIdeal B.R ^ K := by
  choose v hv using fun y : ∀ n, (Rn n).R => FramedDeformation.UltrafilterLimit.exists_ultrafilter_adic_limit fd B U fun n => xn n (y n)
  obtain ⟨x, hx⟩ := ((FramedDeformation.uLimEx_holds l E U P Rn π fd h.surjn).2 R L h).2 B Set.univ v fun K =>
    ⟨Set.univ, univ_mem, fun n _ => (Ideal.Quotient.mkₐ (OE E) _).comp (xn n), fun y _ => by
      filter_upwards [hv y (K + 1)] with n hn _
      exact (Ideal.Quotient.eq.2 hn).symm⟩
  exact ⟨x, fun y K => by rw [hx y trivial]; exact hv y K⟩

theorem integralPointsPassToUltralimit_holds : IntegralPointsPassToUltralimit := fun l _ E U P Rn π R L ξn fd h => by
  have H : ∃ x : R.R →ₐ[OE E] OE E, ∀ y K, ∀ᶠ n in (U : Filter ℕ),
      x (L y) - ξn n (y n) ∈ maximalIdeal (OE E) ^ K := limC (integersCompleteLocal E fd) ξn fd h
  obtain ⟨x, hx⟩ := H
  obtain ⟨c, hc, hb⟩ := FramedDeformation.PatchedFullnessStatements.nrm fd
  refine ⟨x, fun y => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc
  filter_upwards [hx y N] with i hi
  rw [dist_comm, dist_eq_norm]
  have h1 := hb N _ hi
  rw [AddSubgroupClass.coe_sub] at h1
  exact lt_of_le_of_lt h1 hN

theorem finiteMapsPassToUltralimit_holds : FiniteMapsPassToUltralimit := fun l _ E U P Rn π R L π₀ Λ xn fd h hπ hΛ => by
  obtain ⟨x, hx⟩ := limC Λ xn fd h
  obtain ⟨K, hK⟩ := nil_max Λ
  have e : ∀ y, ∀ᶠ n in (U : Filter ℕ), x (L y) = xn n (y n) := fun y => by
    filter_upwards [hx y K] with n hn
    rwa [hK, Ideal.mem_bot, sub_eq_zero] at hn
  refine ⟨x, e, ?_⟩
  have := PolarisedDeformation.ca2.fin_pow fd P K
  have kill : ∀ f : P.R →ₐ[OE E] Λ.R, ∀ p ∈ maximalIdeal P.R ^ K, f p = 0 := fun f p hp => by
    have := Ideal.le_comap_pow f K (Ideal.pow_right_mono (J := (maximalIdeal Λ.R).comap f)
      (fun _ => LocalLiftingRing.A.map_max f) K hp)
    rwa [hK, Ideal.mem_comap, Ideal.mem_bot] at this
  have all : ∀ᶠ n in (U : Filter ℕ), ∀ c : P.R ⧸ maximalIdeal P.R ^ K, x (π₀ c.out) = xn n (π n c.out) :=
    eventually_all.2 fun c => by rw [hπ]; exact e _
  filter_upwards [all] with n hn p
  have hp : p - (Ideal.Quotient.mk (maximalIdeal P.R ^ K) p).out ∈ maximalIdeal P.R ^ K :=
    Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _).symm
  have k1 := kill (x.comp π₀) _ hp
  have k2 := kill ((xn n).comp (π n)) _ hp
  rw [map_sub, sub_eq_zero] at k1 k2
  exact k1.trans ((hn _).trans k2.symm)

theorem der_kill {l : ℕ} [Fact l.Prime] {E : Cf l} {R₀ R Λ : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R}
    {x : R.R →ₐ[OE E] Λ.R} {K : ℕ} (hK : maximalIdeal Λ.R ^ K = ⊥) {D : Type} [AddCommGroup D] [Module Λ.R D]
    {δ : R.R → D} (h : δ ∈ DerivationsAlong (f : R₀.R →+* R.R) (x : R.R →+* Λ.R) D) :
    (∀ a b, δ (a - b) = δ a - δ b) ∧ ∀ a ∈ maximalIdeal R.R ^ (K + 1), δ a = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  let d : R.R →+ D := AddMonoidHom.mk' δ h1
  refine ⟨d.map_sub, ?_⟩
  have key : ∀ n, ∀ a ∈ maximalIdeal R.R ^ (n + 1),
      δ a ∈ (maximalIdeal Λ.R ^ n • ⊤ : Submodule Λ.R D) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) fun b c hb hc => by rw [h1]; exact add_mem hb hc
      rw [h2]
      refine add_mem (Submodule.smul_mem_smul ?_ trivial) ?_
      · exact Ideal.le_comap_pow x _ (Ideal.pow_right_mono (J := (maximalIdeal Λ.R).comap x)
          (fun _ => LocalLiftingRing.A.map_max x) _ hb)
      · rw [pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul (LocalLiftingRing.A.map_max x hc) (ih b hb)
  intro a ha
  simpa [hK] using key K a ha

theorem der_move {l : ℕ} [Fact l.Prime] {E : Cf l} {R₀ P R R' Λ : CompleteNoetherianLocalAlgebra E} {f₀ : R₀.R →ₐ[OE E] P.R}
    {π₀ : P.R →ₐ[OE E] R.R} {π' : P.R →ₐ[OE E] R'.R} {x : R.R →ₐ[OE E] Λ.R} {x' : R'.R →ₐ[OE E] Λ.R} {K : ℕ}
    (hK : maximalIdeal Λ.R ^ K = ⊥) (s : R'.R → P.R) (hs : ∀ b, π' (s b) = b) (e : ∀ p, x (π₀ p) = x' (π' p))
    (i : ∀ p, π' p ∈ maximalIdeal R'.R ^ (K + 1) → π₀ p ∈ maximalIdeal R.R ^ (K + 1))
    {D : Type} [AddCommGroup D] [Module Λ.R D] {δ : R.R → D}
    (h : δ ∈ DerivationsAlong ((π₀.comp f₀ : R₀.R →ₐ[OE E] R.R) : R₀.R →+* R.R) (x : R.R →+* Λ.R) D) :
    (∀ p, δ (π₀ (s (π' p))) = δ (π₀ p)) ∧
    (fun b => δ (π₀ (s b))) ∈ DerivationsAlong ((π'.comp f₀ : R₀.R →ₐ[OE E] R'.R) : R₀.R →+* R'.R) (x' : R'.R →+* Λ.R) D := by
  have k : ∀ p, δ (π₀ (s (π' p))) = δ (π₀ p) := fun p => by
    rw [← sub_eq_zero, ← (der_kill hK h).1, ← map_sub]
    exact (der_kill hK h).2 _ (i _ (by rw [map_sub, hs, sub_self]; exact zero_mem _))
  refine ⟨k, fun a b => ?_, fun a b => ?_, fun r => (k _).trans (h.2.2 r)⟩
  · have := k (s a + s b)
    rw [map_add, hs, hs, map_add, h.1] at this
    exact this
  · have := k (s a * s b)
    rw [map_mul, hs, hs, map_mul, h.2.1] at this
    refine this.trans ?_
    change x (π₀ _) • _ + x (π₀ _) • _ = x' a • _ + x' b • _
    rw [e, e, hs, hs]

theorem derivationQuasiProjectorTransfer_holds : DerivationQuasiProjectorTransfer := fun hT l _ E R₀ P R R' Λ f₀ π₀ π' x x' K β G₀ fd h0 h1 hΛ hK e i H => by
  choose s hs using h0
  choose s' hs' using h1
  refine hT Λ.R R.R R'.R _ _ β G₀ (fun a => Finsupp.single (π' (s a)) 1) (fun b => Finsupp.single (π₀ (s' b)) 1)
    (fun σ hσ => ?_) (fun D _ _ _ σ hσ => ⟨?_, fun a => ?_⟩) H
  · simpa [GreenbergWiles₄.evalFinsupp] using (der_move hK s hs (fun p => (e p).symm) (fun p => (i p).1) hσ).2
  · simpa [GreenbergWiles₄.evalFinsupp] using (der_move hK s' hs' e (fun p => (i p).2) hσ).2
  · have := (der_move hK s' hs' e (fun p => (i p).2) hσ).1 (s a)
    rw [hs] at this
    simpa [GreenbergWiles₄.evalFinsupp] using this.symm
end FramedDeformation.TangentBoundStatements
end
end
section

theorem FramedDeformation.GlobalPatchedRing.chart_holds : FramedDeformation.GlobalPatchedRing.Chart := FramedDeformation.BlockMatrixChart.chart
theorem FramedDeformation.GlobalPatchedRing.copDom_holds : FramedDeformation.GlobalPatchedRing.CopDom := FramedDeformation.PowerSeriesExtension.copDom

theorem FramedDeformation.GlobalPatchedRing.ptGlue_holds : FramedDeformation.GlobalPatchedRing.PtGlue := FramedDeformation.PointGluingProof.ptGlue
theorem FramedDeformation.GlobalPatchedRing.patchedRingTangent_of_derivationsEqSelmer_qTr (h1 : FramedDeformation.GlobalPatchedRing.DerivationsEqSelmer) (h2 : FramedDeformation.GreenbergWiles₄.QTr) : FramedDeformation.GlobalPatchedRing.PatchedRingTangent :=
  FramedDeformation.TangentBoundAssembly.patchedRingTangent_of_parts h1 h2 FramedDeformation.TangentBoundStatements.finiteMapsPassToUltralimit_holds FramedDeformation.TangentBoundStatements.integralPointsPassToUltralimit_holds FramedDeformation.TangentBoundStatements.derivationQuasiProjectorTransfer_holds FramedDeformation.TangentBoundStatements.integralLiftIsCNLLift_holds

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.AuxiliaryRingExistence

theorem bEx_holds : FramingLevelStatements.BEx := by
  intro l _ E E' fd fd' h
  let : Algebra (OE E) (OE E') :=
    (Subring.inclusion (S := OE E) (T := OE E') fun o ho => ⟨h ho.1, ho.2⟩).toAlgebra
  have : IsScalarTower (OE E) (OE E') (Ql l) := .of_algebraMap_eq fun _ => rfl
  have := complO fd (a := l) (by simpa using l_ne) norm_natCast_coefficientRing_lt_one
  have := complO fd' (a := algebraMap (OE E) (OE E') l) (by simpa using l_ne) (by simpa using norm_l)
  obtain ⟨s, hs⟩ := net fd' (norm_pos_iff.2 (l_ne (l := l)))
  have : Module.Finite (OE E) (OE E') := fin_of (l : OE E) (Submodule.span _ s) ⟨s, rfl⟩ fun b =>
    (hs b).imp fun t h => ⟨Submodule.subset_span h.1, Ideal.mem_span_singleton.2
      (dvd_of_norm (by simpa using l_ne) (by simpa using h.2.le))⟩
  have := noethO fd
  have : IsNoetherian (OE E) (OE E') := isNoetherian_of_isNoetherianRing_of_finite _ _
  let S : Set (OE E') := {t | ‖(t : Ql l)‖ < 1}
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Submodule.span (OE E) S)
  have hT' : ∀ t ∈ T, ∃ T' : Finset (OE E'), ↑T' ⊆ S ∧ t ∈ Submodule.span (OE E) (T' : Set (OE E')) :=
    fun t ht => Submodule.mem_span_finite_of_mem_span (hT ▸ Submodule.subset_span ht)
  choose! F hF1 hF2 using hT'
  let A := T.biUnion F
  have hA : (A : Set (OE E')) ⊆ S := fun t ht => by
    obtain ⟨u, hu, htu⟩ := Finset.mem_biUnion.1 ht
    exact hF1 u hu htu
  have hspan : Submodule.span (OE E) S ≤ Submodule.span (OE E) (A : Set (OE E')) := by
    rw [← hT, Submodule.span_le]
    intro t ht
    exact Submodule.span_mono (fun u hu => Finset.mem_biUnion.2 ⟨t, ht, hu⟩) (hF2 t ht)
  obtain ⟨B, j, hj, -, hb⟩ := PolarisedDeformation.ca1.exists_injective_point_cnl fd (ι := Empty) (κ := A) (fun v => v.elim) (fun v => v.elim)
    (fun i => ((i : OE E') : Ql l)) (fun i => hA i.2)
  let ι := (IsScalarTower.toAlgHom (OE E) (OE E') (Ql l)).toLinearMap
  let N : Submodule (OE E) (OE E') := (Subalgebra.toSubmodule j.range).comap ι
  have hAN : Submodule.span (OE E) (A : Set (OE E')) ≤ N := Submodule.span_le.2 fun t ht => by
    obtain ⟨b, -, hb'⟩ := hb ⟨t, ht⟩
    exact ⟨b, hb'⟩
  refine ⟨B, j, hj, fun o ⟨o₀, ho⟩ => ?_⟩
  let d : OE E' := o - algebraMap (OE E) (OE E') o₀
  have hd : ((d : OE E') : Ql l) = (o : Ql l) - o₀ := rfl
  have hdS : d ∈ S := by show ‖((d : OE E') : Ql l)‖ < 1; rw [hd]; exact ho
  obtain ⟨b, hb'⟩ := hAN (hspan (Submodule.subset_span hdS))
  have hb2 : j b = ((d : OE E') : Ql l) := hb'
  refine ⟨b + algebraMap _ _ o₀, ?_⟩
  rw [map_add, AlgHom.commutes, hb2, hd]; exact sub_add_cancel _ _
end FramedDeformation.AuxiliaryRingExistence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.GlobalPointConstruction
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements

theorem ptG_of (hB : FramingLevelStatements.BEx) (hL : FramingLevelStatements.PtGLvl) : FramingLevelStatements.PtG := by
  intro l _ E m q k D U ex Q W hD Dn ε η x hε hη hx
  have fd := hD.fd
  obtain ⟨E', hE, y, fd', hyV, hK⟩ := hx
  obtain ⟨B, j, hj, hsurj⟩ := hB l E E' fd fd' hE
  have hε0 : 0 ≤ ε := by
    obtain ⟨r, η', -, hev, -⟩ := hK 0
    obtain ⟨n, hn⟩ := hev.exists
    have i₀ : Fin m ⊕ Fin m := Sum.inl ⟨0, hD.pos⟩
    obtain ⟨o, -, ho⟩ := hn.2.2.2.2.1 1 (Subgroup.one_mem _) i₀ i₀
    exact (norm_nonneg _).trans ho
  choose ψK h1 h2 h3 h4 h5 using hL l E m q k D U ex Q W Dn ε η x E' hE y B j hD fd' hε hη hj hsurj hyV hK
  obtain ⟨F, hF⟩ := FramedDeformation.UltrafilterLimit.limAlgW fd B (T := W.R.R) (hyperfilter ℕ) (fun K => K)
    (fun J => Filter.Eventually.filter_mono hyperfilter_le_cofinite
      (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop J))
    (fun _ => True) (Eventually.of_forall fun _ => trivial) (fun K _ => ψK K)
  have := B.complete
  have fix : ∀ t c₀, (∀ K, ψK K t = Ideal.Quotient.mk _ c₀) → F t = c₀ := fun t c₀ h =>
    haus_eq (I := maximalIdeal B.R) fun J => by
      obtain ⟨K, hK'⟩ := (hF t J).exists
      exact hK' trivial c₀ (h K)
  have fix2 : ∀ t z, (∀ K, ∃ c, j c = z ∧ ψK K t = Ideal.Quotient.mk _ c) → j (F t) = z := fun t z h => by
    obtain ⟨c₀, hc₀, -⟩ := h 0
    rw [fix t c₀ fun K => by obtain ⟨c, hc, e⟩ := h K; rw [e, hj (hc.trans hc₀.symm)], hc₀]
  refine ⟨j.comp F, fun v => ?_, fun i b => fix2 _ _ fun K => h2 K i b, ?_, ?_,
    fun γ hγ hL' => fix2 _ _ fun K => h5 K γ hγ hL'⟩
  · ext i i'
    show j (F (W.L fun n => W.α n v i i')) = (1 : BlockMatrix₃ m (Ql l)) i i'
    rw [fix _ ((1 : BlockMatrix₃ m B.R) i i') fun K => ?_]
    · rw [Matrix.one_apply, Matrix.one_apply, apply_ite j, map_one, map_zero]
    · have : ψK K (W.L fun n => W.α n v i i') = (1 : BlockMatrix₃ m (B.R ⧸ maximalIdeal B.R ^ K)) i i' :=
        congrFun (congrFun (h1 K v) i) i'
      rw [this, Matrix.one_apply, Matrix.one_apply, apply_ite (Ideal.Quotient.mk _), map_one, map_zero]
  · have e : (j.comp F).comp (W.π₀.comp W.f₀) = y := by
      obtain ⟨B2, j2, hj2, hy2, -⟩ := PolarisedDeformation.ca1.exists_injective_point_cnl fd (ι := Bool) (κ := Empty) (fun _ => D.R₀)
        (fun b => if b then (j.comp F).comp (W.π₀.comp W.f₀) else y) Empty.elim (fun i => i.elim)
      obtain ⟨u, hu⟩ := hy2 true
      obtain ⟨u', hu'⟩ := hy2 false
      simp only [if_true, Bool.false_eq_true, if_false] at hu hu'
      have := FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.loc_ext hD.locR u u' fun v g hg => by
        ext i i'
        apply hj2
        show (j2.comp u) _ = (j2.comp u') _
        rw [hu, hu']
        exact fix2 _ _ fun K => h3 K v g hg i i'
      rw [← hu, ← hu', this]
    show (j.comp F).comp (W.π₀.comp W.f₀) ∈ V D.R₀ D.J
    rw [e]; exact hyV
  · intro γ hγ i i' s hs
    obtain ⟨c, hc1, hc0, hc⟩ := LocalLiftingRing.pt_pow B j
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (half_pos hδ) hc1
    obtain ⟨K, hK'⟩ := (hF (W.L fun n => W.r n (γ n) i i') J).exists
    obtain ⟨b, hb, hbs⟩ := h4 K γ hγ i i' s hs (δ / 2) (half_pos hδ)
    have hm := hK' trivial b hb
    have n1 := hc J _ hm
    rw [map_sub] at n1
    show ‖j (F (W.L fun n => W.r n (γ n) i i')) - s‖ ≤ ε + δ
    calc _ = ‖(j (F (W.L fun n => W.r n (γ n) i i')) - j b) + (j b - s)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖j (F (W.L fun n => W.r n (γ n) i i')) - j b‖ + ‖j b - s‖ := norm_add_le _ _
      _ ≤ δ / 2 + (ε + δ / 2) := add_le_add (n1.trans hJ.le) (hbs.trans (max_le (by linarith) (by linarith)))
      _ = ε + δ := by ring
end FramedDeformation.GlobalPointConstruction
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramingAtPlaces
open FramedDeformation.GlobalPatchedRing FramedDeformation.FramingLevelStatements
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem finite_framedPlace (D : GlobalLiftingData l E m) (hD : D.Ok) : Finite (FramedPlace D.F D.T) := by
  have h1 : FiniteDimensional ℚ D.L := hD.cm.fd
  have h2 : FiniteDimensional ℚ D.F :=
    Submodule.finiteDimensional_of_le (K := ℚ) (S₁ := D.F.toSubalgebra.toSubmodule)
      (S₂ := D.L.toSubalgebra.toSubmodule) hD.cm.le
  have : NumberField D.F := ⟨⟩
  infer_instance

theorem splitSymmetricForm_map₇ {A C : Type} [CommRing A] [CommRing C] (f : A →+* C) : (SplitSymmetricForm m A).map f = SplitSymmetricForm m C := by
  ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite f]

theorem identityComponent_of_map_injective {A C : Type} [CommRing A] [CommRing C] (f : A →+* C) (hf : Function.Injective f) {pol : Prop}
    {X : BlockMatrix₃ m A} (h : IsIdentityComponentMultiplierOne pol (X.map f)) : IsIdentityComponentMultiplierOne pol X := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun hp => ?_⟩
  · ext i i'; apply hf; simpa [Matrix.toBlocks₁₂] using congrFun (congrFun h1 i) i'
  · ext i i'; apply hf; simpa [Matrix.toBlocks₂₁] using congrFun (congrFun h2 i) i'
  · apply Matrix.map_injective hf
    change (X * SplitSymmetricForm m A * Xᵀ).map f = (SplitSymmetricForm m A).map f
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, splitSymmetricForm_map₇ f]
    exact h3 hp

theorem det_u {A : Type} [CommRing A] [IsLocalRing A] {n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix n n A) (h : ∀ i j, (X - 1) i j ∈ maximalIdeal A) : IsUnit X.det := by
  have e : X.map (residue A) = 1 := by
    ext i j
    have := (residue_eq_zero_iff _).2 (h i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply, apply_ite (residue A), map_one, map_zero]
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
  change (X.map (residue A)).det ≠ 0
  rw [e, Matrix.det_one]
  exact one_ne_zero

theorem inv_ex {A : Type} [CommRing A] [IsLocalRing A] {pol : Prop} (g : BlockMatrix₃ m A) (hg : IsIdentityComponentMultiplierOne pol g)
    (h1 : ∀ i j, (g - 1) i j ∈ maximalIdeal A) : ∃ g' : BlockMatrix₃ m A, IsIdentityComponentMultiplierOne pol g' ∧ g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨b1, b2, b3⟩ := hg
  obtain ⟨A₁, A₂, rfl⟩ : ∃ A₁ A₂, g = Matrix.fromBlocks A₁ 0 0 A₂ :=
    ⟨_, _, by conv_lhs => rw [← Matrix.fromBlocks_toBlocks g, b1, b2]⟩
  have u1 : IsUnit A₁.det := det_u _ fun i j => by
    simpa [Matrix.one_apply] using h1 (.inl i) (.inl j)
  have u2 : IsUnit A₂.det := det_u _ fun i j => by
    simpa [Matrix.one_apply] using h1 (.inr i) (.inr j)
  have e1 : Matrix.fromBlocks A₁ 0 0 A₂ * Matrix.fromBlocks A₁⁻¹ 0 0 A₂⁻¹ = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.mul_nonsing_inv _ u1, Matrix.mul_nonsing_inv _ u2]
  have e2 : Matrix.fromBlocks A₁⁻¹ 0 0 A₂⁻¹ * Matrix.fromBlocks A₁ 0 0 A₂ = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.nonsing_inv_mul _ u1, Matrix.nonsing_inv_mul _ u2]
  refine ⟨Matrix.fromBlocks A₁⁻¹ 0 0 A₂⁻¹, ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _,
    Matrix.toBlocks_fromBlocks₂₁ _ _ _ _, fun hp => ?_⟩, e1, e2⟩
  set g' := Matrix.fromBlocks A₁⁻¹ 0 0 A₂⁻¹
  set g := Matrix.fromBlocks A₁ 0 0 A₂
  calc g' * SplitSymmetricForm m A * g'ᵀ = g' * (g * SplitSymmetricForm m A * gᵀ) * g'ᵀ := by rw [b3 hp]
    _ = (g' * g) * SplitSymmetricForm m A * (g' * g)ᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = SplitSymmetricForm m A := by rw [e2]; simp

theorem frm_of (hL : FramingLevelStatements.FrmLvl) : FramingLevelStatements.Frm := by
  intro l _ E m q k D U ex Q W hD ψ g α hg hg1 hα
  have fd := hD.fd
  have := finite_framedPlace D hD
  obtain ⟨B, j, hj, hy, hb⟩ := PolarisedDeformation.ca1.exists_injective_point_cnl fd (fun _ : Unit => W.pat.R) (fun _ => ψ)
    (Sum.elim (fun p : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) => (g - 1) p.1 p.2)
      (fun p : FramedPlace D.F D.T × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) => (α p.1 - 1) p.2.1 p.2.2))
    (by rintro (p | p); exacts [hg1 _ _, (hα _).2 _ _])
  obtain ⟨ψ₀, hψ₀⟩ := hy ()
  choose c hcm hcj using hb
  set gB : BlockMatrix₃ m B.R := 1 + Matrix.of fun i i' => c (Sum.inl (i, i')) with hgB
  set αB : FramedPlace D.F D.T → BlockMatrix₃ m B.R := fun v => 1 + Matrix.of fun i i' => c (Sum.inr (v, i, i')) with hαB
  have gj : gB.map j = g := by
    ext i i'
    have := hcj (Sum.inl (i, i'))
    simp only [Sum.elim_inl, Matrix.sub_apply] at this
    simp only [gB, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add, this]
    rw [Matrix.one_apply, Matrix.one_apply, apply_ite j, map_one, map_zero]; ring
  have αj : ∀ v, (αB v).map j = α v := fun v => by
    ext i i'
    have := hcj (Sum.inr (v, i, i'))
    simp only [Sum.elim_inr, Matrix.sub_apply] at this
    simp only [αB, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add, this]
    rw [Matrix.one_apply, Matrix.one_apply, apply_ite j, map_one, map_zero]; ring
  have hgz : IsIdentityComponentMultiplierOne D.pol gB := identityComponent_of_map_injective (j : B.R →+* Ql l) hj (by
    change IsIdentityComponentMultiplierOne D.pol (gB.map j); rw [gj]; exact hg)
  have hαz : ∀ v, IsIdentityComponentMultiplierOne D.pol (αB v) := fun v => identityComponent_of_map_injective (j : B.R →+* Ql l) hj (by
    change IsIdentityComponentMultiplierOne D.pol ((αB v).map j); rw [αj]; exact (hα v).1)
  have hgm : ∀ i i', (gB - 1) i i' ∈ maximalIdeal B.R := fun i i' => by
    simpa [gB] using hcm (Sum.inl (i, i'))
  have hαm : ∀ v i i', (αB v - 1) i i' ∈ maximalIdeal B.R := fun v i i' => by
    simpa [αB] using hcm (Sum.inr (v, i, i'))
  obtain ⟨g', hg'z, hgg', hg'g⟩ := inv_ex gB hgz hgm
  choose S hS φ hφ using fun K => hL l E m q k D U ex Q W B ψ₀ gB g' αB hD hgz hg'z hgg' hg'g hgm
    (fun v => ⟨hαz v, hαm v⟩) K
  let Y : Set (∀ n, (W.Rn n).R) := {y | ∃ c, ∀ K, ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S K,
    φ K n h (y n) = Ideal.Quotient.mk _ c}
  let v : (∀ n, (W.Rn n).R) → B.R := fun y => if h : y ∈ Y then h.choose else 0
  have hv : ∀ y (hy : y ∈ Y), ∀ K, ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S K,
      φ K n h (y n) = Ideal.Quotient.mk _ (v y) := fun y hy => by
    simp only [v, dif_pos hy]; exact hy.choose_spec
  obtain ⟨ψB, hψB⟩ := ((uLimEx_holds l E U W.P W.Rn W.π fd W.lim.surjn).2 W.R W.L W.lim).2 B Y v
    fun K => ⟨S K, hS K, φ K, fun y hy => hv y hy K⟩
  have key : ∀ y c₀, (∀ K, ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S K,
      φ K n h (y n) = Ideal.Quotient.mk _ c₀) → ψB (W.L y) = c₀ := by
    intro y c₀ h
    have hy : y ∈ Y := ⟨c₀, h⟩
    rw [hψB y hy]
    have := B.complete
    refine haus_eq (I := maximalIdeal B.R) fun K => ?_
    obtain ⟨n, h1, h2, h3⟩ := ((hv y hy K).and ((h K).and (hS K : S K ∈ (U : Filter ℕ)))).exists
    exact Ideal.pow_le_pow_right (Nat.le_succ K) (Ideal.Quotient.eq.1 ((h1 h3).symm.trans (h2 h3)))
  refine ⟨j.comp ψB, fun γ hγ => ?_, fun v' => ?_, fun i b => ?_⟩
  · have e : (W.pat.r γ).map ψB = gB * (W.pat.r γ).map ψ₀ * g' := by
      ext i i'; exact key _ _ fun K => (hφ K).1 γ hγ i i'
    have e3 : ((W.pat.r γ).map ψ₀).map j = (W.pat.r γ).map ψ := by
      rw [← hψ₀]; ext i i'; rfl
    have e4 : g'.map j * g = 1 := by
      rw [← gj, ← Matrix.map_mul, hg'g, Matrix.map_one _ (map_zero j) (map_one j)]
    show ((W.pat.r γ).map ψB).map j * g = g * (W.pat.r γ).map ψ
    rw [e, Matrix.map_mul, Matrix.map_mul, gj, e3, Matrix.mul_assoc, e4, Matrix.mul_one]
  · ext i i'
    show j (ψB (W.L fun n => W.α n v' i i')) = α v' i i'
    rw [key _ _ fun K => (hφ K).2.1 v' i i']
    exact congrFun (congrFun (αj v') i) i'
  · show j (ψB (W.L fun n => W.η n i b)) = ψ (W.pat.η i b)
    rw [key _ _ fun K => (hφ K).2.2 i b, ← hψ₀]; rfl
end FramedDeformation.FramingAtPlaces
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.BlockLiftConjugation
open FramedDeformation.GlobalPatchedRing

variable {m : ℕ} {A : Type} [CommRing A]

theorem blk (g X g' : BlockMatrix₃ m A) (a1 : g.toBlocks₁₂ = 0) (a2 : g.toBlocks₂₁ = 0) (b1 : g'.toBlocks₁₂ = 0)
    (b2 : g'.toBlocks₂₁ = 0) : g * X * g' = Matrix.fromBlocks (g.toBlocks₁₁ * X.toBlocks₁₁ * g'.toBlocks₁₁)
      (g.toBlocks₁₁ * X.toBlocks₁₂ * g'.toBlocks₂₂) (g.toBlocks₂₂ * X.toBlocks₂₁ * g'.toBlocks₁₁)
      (g.toBlocks₂₂ * X.toBlocks₂₂ * g'.toBlocks₂₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks g, ← Matrix.fromBlocks_toBlocks X,
    ← Matrix.fromBlocks_toBlocks g', a1, a2, b1, b2]
  simp [Matrix.fromBlocks_multiply]

theorem toBlocks_mul_eq_one_of_mul_eq_one (g g' : BlockMatrix₃ m A) (a1 : g.toBlocks₁₂ = 0) (a2 : g.toBlocks₂₁ = 0) (b1 : g'.toBlocks₁₂ = 0)
    (b2 : g'.toBlocks₂₁ = 0) (e : g * g' = 1) :
    g.toBlocks₁₁ * g'.toBlocks₁₁ = 1 ∧ g.toBlocks₂₂ * g'.toBlocks₂₂ = 1 := by
  have := blk g 1 g' a1 a2 b1 b2
  rw [Matrix.mul_one, e] at this
  have h1 := congrArg Matrix.toBlocks₁₁ this
  have h2 := congrArg Matrix.toBlocks₂₂ this
  have o11 : (1 : BlockMatrix₃ m A).toBlocks₁₁ = 1 := by ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have o22 : (1 : BlockMatrix₃ m A).toBlocks₂₂ = 1 := by ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, o11, o22, Matrix.mul_one] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem conj_pow (P Y P' : Matrix (Fin m) (Fin m) A) (e : P' * P = 1) (e' : P * P' = 1) (n : ℕ) :
    (P * Y * P') ^ n = P * Y ^ n * P' := by
  induction n with
  | zero => simp [e']
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P' P, e, Matrix.one_mul]

theorem mem_mul_l (I : Ideal A) {Y : BlockMatrix₃ m A} (Z : BlockMatrix₃ m A) (h : ∀ i j, Y i j ∈ I) (i j) : (Y * Z) i j ∈ I := by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun x _ => I.mul_mem_right _ (h i x)
theorem mem_mul_r (I : Ideal A) {Y : BlockMatrix₃ m A} (Z : BlockMatrix₃ m A) (h : ∀ i j, Y i j ∈ I) (i j) : (Z * Y) i j ∈ I := by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun x _ => I.mul_mem_left _ (h x j)

theorem blockHom_conj {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}
    (h : IsBlockInducedHom pol L H a r) (g g' : BlockMatrix₃ m A) (hg : IsIdentityComponentMultiplierOne pol g) (hg' : IsIdentityComponentMultiplierOne pol g') (e1 : g * g' = 1)
    (e2 : g' * g = 1) : IsBlockInducedHom pol L H a (fun x => g * r x * g') := by
  obtain ⟨a1, a2, a3⟩ := hg
  obtain ⟨b1, b2, b3⟩ := hg'
  refine ⟨fun x hx y hy => ?_, ?_, fun x hx hL => ?_, fun x hx hL => ?_, fun hp x hx => ?_⟩
  · show g * r (x * y) * g' = g * r x * g' * (g * r y * g')
    rw [h.hom x hx y hy]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g' g, e2, Matrix.one_mul]
  · simp [h.one, e1]
  · obtain ⟨h1, h2⟩ := h.ev x hx hL
    rw [blk g (r x) g' a1 a2 b1 b2, h1, h2]; simp
  · obtain ⟨h1, h2⟩ := h.od x hx hL
    rw [blk g (r x) g' a1 a2 b1 b2, h1, h2]; simp
  · calc (g * r x * g') * SplitSymmetricForm m A * (g * r x * g')ᵀ = g * r x * (g' * SplitSymmetricForm m A * g'ᵀ) * (r x)ᵀ * gᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = g * (r x * SplitSymmetricForm m A * (r x)ᵀ) * gᵀ := by rw [b3 hp]; simp only [Matrix.mul_assoc]
      _ = a x • SplitSymmetricForm m A := by rw [h.orth hp x hx, Matrix.mul_smul, Matrix.smul_mul, a3 hp]

theorem sub_conj (g X g' : BlockMatrix₃ m A) (e1 : g * g' = 1) : g * X * g' - 1 = g * (X - 1) * g' := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e1]

end FramedDeformation.BlockLiftConjugation

namespace FramedDeformation.BlockLiftConjugation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

theorem g'_mem {B : Type} [CommRing B] [IsLocalRing B] (g g' : BlockMatrix₃ m B) (e2 : g' * g = 1)
    (hm : ∀ i j, (g - 1) i j ∈ maximalIdeal B) (i j) : (g' - 1) i j ∈ maximalIdeal B := by
  have : g' - 1 = -(g' * (g - 1)) := by rw [Matrix.mul_sub, e2, Matrix.mul_one]; abel
  rw [this, Matrix.neg_apply]
  exact neg_mem (mem_mul_r _ g' hm i j)

theorem isContinuousLift_conj {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} {B : CompleteNoetherianLocalAlgebra E}
    {r : G → BlockMatrix₃ m B.R} (h : IsContinuousLift pol L a r₀ H B r) (g g' : BlockMatrix₃ m B.R) (hg : IsIdentityComponentMultiplierOne pol g) (hg' : IsIdentityComponentMultiplierOne pol g')
    (e1 : g * g' = 1) (e2 : g' * g = 1) (hm : ∀ i j, (g - 1) i j ∈ maximalIdeal B.R) :
    IsContinuousLift pol L a r₀ H B (fun x => g * r x * g') := by
  refine ⟨blockHom_conj h.gh g g' hg hg' e1 e2, fun K => ?_, fun x hx i j => ?_⟩
  · obtain ⟨N, hN, H1⟩ := h.cont K
    refine ⟨N, hN, fun x hx hxN i j => ?_⟩
    rw [sub_conj _ _ _ e1]
    exact mem_mul_l _ g' (mem_mul_r _ g (H1 x hx hxN)) i j
  · have E : g * r x * g' - r x = (g - 1) * r x * g' + r x * (g' - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    have e : (g * r x * g') i j - r x i j = ((g - 1) * r x * g') i j + (r x * (g' - 1)) i j := by
      rw [← Matrix.add_apply, ← Matrix.sub_apply, E]
    have := add_mem (add_mem (mem_mul_l _ g' (mem_mul_l _ (r x) hm) i j)
      (mem_mul_r _ (r x) (g'_mem g g' e2 hm) i j)) (h.red x hx i j)
    rw [← e] at this
    simpa using this
end FramedDeformation.BlockLiftConjugation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramedLiftConjugation
open FramedDeformation.GlobalPatchedRing FramedDeformation.BlockLiftConjugation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

theorem isFramedLift_conj {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q} {A : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m A.R}
    {α : FramedPlace D.F D.T → BlockMatrix₃ m A.R} {η : Fin q → Fin k → A.R} (h : IsFramedLift D ex Q A r α η) (g g' : BlockMatrix₃ m A.R)
    (hg : IsIdentityComponentMultiplierOne D.pol g) (hg' : IsIdentityComponentMultiplierOne D.pol g') (e1 : g * g' = 1) (e2 : g' * g = 1)
    (hm : ∀ i j, (g - 1) i j ∈ maximalIdeal A.R) (α' : FramedPlace D.F D.T → BlockMatrix₃ m A.R)
    (hα' : ∀ v, IsIdentityComponentMultiplierOne D.pol (α' v) ∧ ∀ i j, (α' v - 1) i j ∈ maximalIdeal A.R) :
    IsFramedLift D ex Q A (fun x => g * r x * g') α' η := by
  obtain ⟨a1, a2, a3⟩ := hg
  obtain ⟨b1, b2, b3⟩ := hg'
  have bl := toBlocks_mul_eq_one_of_mul_eq_one g g' a1 a2 b1 b2 e1
  have bl' := toBlocks_mul_eq_one_of_mul_eq_one g' g b1 b2 a1 a2 e2
  refine ⟨isContinuousLift_conj h.lift g g' ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ e1 e2 hm, fun P hP hO hQ x hx => ?_, hα', h.eta,
    fun i => ?_⟩
  · show g * r x * g' = 1
    rw [h.unr P hP hO hQ x hx, Matrix.mul_one, e1]
  · obtain ⟨t1, t2⟩ := h.tw i
    refine ⟨?_, fun hp => ?_⟩
    · show (g * r (Q.τ i) * g').toBlocks₁₁ = 1 + ∑ b, η i b • (g * r (Q.φ i) * g').toBlocks₁₁ ^ ex b
      rw [blk g _ g' a1 a2 b1 b2, blk g _ g' a1 a2 b1 b2]
      simp only [Matrix.toBlocks_fromBlocks₁₁]
      simp_rw [conj_pow _ _ _ bl'.1 bl.1]
      rw [t1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, bl.1, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    · show (g * r (Q.τ i) * g').toBlocks₂₂ = 1
      rw [blk g _ g' a1 a2 b1 b2]
      simp only [Matrix.toBlocks_fromBlocks₂₂]
      rw [t2 hp, Matrix.mul_one, bl.2]

theorem isFramedLift_map {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q} {A A' : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m A.R}
    {α : FramedPlace D.F D.T → BlockMatrix₃ m A.R} {η : Fin q → Fin k → A.R} (h : IsFramedLift D ex Q A r α η)
    (f : A.R →ₐ[OE E] A'.R) :
    IsFramedLift D ex Q A' (fun x => (r x).map f) (fun v => (α v).map f) (fun i b => f (η i b)) := by
  have J : (SplitSymmetricForm m A.R).map f = SplitSymmetricForm m A'.R := by
    ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite f]
  have hmm : ∀ Y : Matrix (Fin m) (Fin m) A.R, Y.map f = (f : A.R →+* A'.R).mapMatrix Y := fun _ => rfl
  refine ⟨FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃.isContinuousLift_map h.lift f, fun P hP hO hQ x hx => ?_, fun v => ?_, fun i b => LocalLiftingRing.A.map_max f (h.eta i b),
    fun i => ?_⟩
  · show (r x).map f = 1
    rw [h.unr P hP hO hQ x hx]; exact Matrix.map_one _ (map_zero f) (map_one f)
  · obtain ⟨⟨c1, c2, c3⟩, c4⟩ := h.gz v
    refine ⟨⟨?_, ?_, fun hp => ?_⟩, fun i j => ?_⟩
    · ext i j; have := congrFun (congrFun c1 i) j
      simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply, Matrix.map_apply] at this ⊢
      rw [this, map_zero]
    · ext i j; have := congrFun (congrFun c2 i) j
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply, Matrix.map_apply] at this ⊢
      rw [this, map_zero]
    · rw [← J, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, c3 hp]
    · have := LocalLiftingRing.A.map_max f (c4 i j)
      simpa [Matrix.one_apply, apply_ite f] using this
  · obtain ⟨t1, t2⟩ := h.tw i
    refine ⟨?_, fun hp => ?_⟩
    · show ((r (Q.τ i)).toBlocks₁₁).map f = 1 + ∑ b, f (η i b) • ((r (Q.φ i)).toBlocks₁₁).map f ^ ex b
      rw [hmm, hmm, t1, map_add, map_one, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← map_pow]
      ext p p'
      simp [RingHom.mapMatrix_apply, Matrix.smul_apply]
    · show ((r (Q.τ i)).toBlocks₂₂).map f = 1
      rw [t2 hp]; exact Matrix.map_one _ (map_zero f) (map_one f)
end FramedDeformation.FramedLiftConjugation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.FramingAtLevel
open FramedDeformation.GlobalPatchedRing FramedDeformation.BlockLiftConjugation FramedDeformation.FramedLiftConjugation
variable {m : ℕ}

theorem identityComponent_map_ringHom {A C : Type} [CommRing A] [CommRing C] (f : A →+* C) {pol : Prop} {X : BlockMatrix₃ m A}
    (h : IsIdentityComponentMultiplierOne pol X) : IsIdentityComponentMultiplierOne pol (X.map f) := by
  have J : (SplitSymmetricForm m A).map f = SplitSymmetricForm m C := by
    ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite f]
  obtain ⟨c1, c2, c3⟩ := h
  refine ⟨?_, ?_, fun hp => ?_⟩
  · ext i j; have := congrFun (congrFun c1 i) j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply, Matrix.map_apply] at this ⊢
    rw [this, map_zero]
  · ext i j; have := congrFun (congrFun c2 i) j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply, Matrix.map_apply] at this ⊢
    rw [this, map_zero]
  · rw [← J, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, c3 hp]

theorem frmLvl : FramedDeformation.FramingLevelStatements.FrmLvl := by
  intro l _ E m q k D U ex Q W B ψ₀ g g' α hD hg hg' e1 e2 hgm hα K
  have fd := hD.fd
  let A : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal B (maximalIdeal B.R ^ (K + 1)) (Ideal.pow_le_self (Nat.succ_ne_zero K))
  let mk : B.R →+* B.R ⧸ maximalIdeal B.R ^ (K + 1) := Ideal.Quotient.mk _
  let ψK : W.R.R →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ (K + 1) :=
    (Ideal.Quotient.mkₐ (OE E) (maximalIdeal B.R ^ (K + 1))).comp ψ₀
  have lev := ((uLimEx_holds l E U W.P W.Rn W.π fd W.lim.surjn).2 W.R W.L W.lim).1 (K + 1)
  let S : Set ℕ := {n | ∀ p : W.P.R, W.L (fun n => W.π n p) ∈ maximalIdeal W.R.R ^ (K + 1) ↔
    W.π n p ∈ maximalIdeal (W.Rn n).R ^ (K + 1)}
  have hS : S ∈ U := lev
  have hdes : ∀ n ∈ S, ∃ χ : (W.Rn n).R →ₐ[OE E] B.R ⧸ maximalIdeal B.R ^ (K + 1),
      ∀ p, χ (W.π n p) = ψK (W.π₀ p) := fun n hn =>
    FramedDeformation.UltrafilterLimit.descend (W.π n) (ψK.comp W.π₀) (W.lim.surjn n) fun p hp => by
      have h1 : W.π n p ∈ maximalIdeal (W.Rn n).R ^ (K + 1) := by rw [hp]; exact zero_mem _
      have h2 := (hn p).2 h1
      rw [← W.hπ p] at h2
      show mk (ψ₀ (W.π₀ p)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_comap_pow ψ₀ (K + 1)
        (Ideal.pow_right_mono (J := (maximalIdeal B.R).comap ψ₀) (fun _ => LocalLiftingRing.A.map_max ψ₀) (K + 1) h2))
  choose χ hχ using hdes
  have rel : ∀ y : ∀ n, (W.Rn n).R, ∀ᶠ n in (U : Filter ℕ), ∀ h : n ∈ S, χ n h (y n) = ψK (W.L y) := by
    intro y
    obtain ⟨p, hp⟩ := W.lim.surj (W.L y)
    have h0 : W.L (y - fun n => W.π n p) ∈ maximalIdeal W.R.R ^ (K + 1) := by
      rw [map_sub, hp, sub_self]; exact zero_mem _
    refine ((W.lim.iff (K + 1) _).1 h0).mono fun n hn h => ?_
    have := FramedDeformation.UltrafilterLimit.phi_pow B K (χ n h) hn
    rw [Pi.sub_apply, map_sub, sub_eq_zero, hχ n h p, W.hπ p, hp] at this
    exact this
  let mkA : B.R →ₐ[OE E] A.R := Ideal.Quotient.mkₐ (OE E) (maximalIdeal B.R ^ (K + 1))
  let mk' : B.R →+* A.R := mkA
  let gK : BlockMatrix₃ m A.R := g.map mk'
  let g'K : BlockMatrix₃ m A.R := g'.map mk'
  let αK : FramedPlace D.F D.T → BlockMatrix₃ m A.R := fun v => (α v).map mk'
  have mk1 : ∀ X : BlockMatrix₃ m B.R, (∀ i j, (X - 1) i j ∈ maximalIdeal B.R) →
      ∀ i j, (X.map mk' - 1) i j ∈ maximalIdeal A.R := fun X hX i j => by
    have e : (X.map mk' - 1) i j = mkA ((X - 1) i j) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp only [map_one, map_zero] <;> rfl
    rw [e]; exact LocalLiftingRing.A.map_max mkA (hX i j)
  have ge1 : gK * g'K = 1 := by
    simp only [gK, g'K]; rw [← Matrix.map_mul, e1, Matrix.map_one _ (map_zero mk') (map_one mk')]
  have ge2 : g'K * gK = 1 := by
    simp only [gK, g'K]; rw [← Matrix.map_mul, e2, Matrix.map_one _ (map_zero mk') (map_one mk')]
  let χA : ∀ n, n ∈ S → (W.Rn n).R →ₐ[OE E] A.R := χ
  have GP : ∀ n (h : n ∈ S), IsFramedLift D ex (Q n) A (fun x => gK * (W.r n x).map (χA n h) * g'K) αK
      (fun i b => χA n h (W.η n i b)) := fun n h =>
    isFramedLift_conj (isFramedLift_map (W.glb n).1 (χA n h)) gK g'K (identityComponent_map_ringHom mk' hg) (identityComponent_map_ringHom mk' hg') ge1 ge2
      (mk1 g hgm) αK fun v => ⟨identityComponent_map_ringHom mk' (hα v).1, mk1 (α v) (hα v).2⟩
  choose φ hφ1 hφ2 hφ3 using fun n (h : n ∈ S) => ((W.glb n).2 A _ _ _ (GP n h)).exists
  refine ⟨S, hS, φ, fun γ hγ i j => ?_, fun v i j => Eventually.of_forall fun n h => ?_, fun i b => ?_⟩
  · have hall : ∀ᶠ n in (U : Filter ℕ), ∀ i' j', ∀ h : n ∈ S,
        χ n h (W.r n (γ n) i' j') = ψK (W.L fun n => W.r n (γ n) i' j') := by
      rw [Filter.eventually_all]; intro i'; rw [Filter.eventually_all]; intro j'
      exact rel (fun n => W.r n (γ n) i' j')
    refine hall.mono fun n hn h => ?_
    have e := congrFun (congrFun (hφ1 n h (γ n) (hγ n)) i) j
    have e' : (W.r n (γ n)).map (χA n h) = ((W.pat.r γ).map ψ₀).map mk' := by
      ext i' j'; exact hn i' j' h
    refine e.trans ?_
    show (gK * (W.r n (γ n)).map (χA n h) * g'K) i j = mk' ((g * (W.pat.r γ).map ψ₀ * g') i j)
    rw [e']
    simp only [gK, g'K]
    rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · exact congrFun (congrFun (hφ2 n h v) i) j
  · refine (rel (fun n => W.η n i b)).mono fun n hn h => ?_
    exact (hφ3 n h i b).trans (hn h)
end FramedDeformation.FramingAtLevel
end
end
section

theorem FramedDeformation.FramingLevelStatements.frmLvl_holds : FramedDeformation.FramingLevelStatements.FrmLvl := FramedDeformation.FramingAtLevel.frmLvl

end
section

namespace FramedDeformation.GlobalPatchedRing

theorem patchedRingPoints_of_lvl (h1 : FramedDeformation.FramingLevelStatements.PtGLvl) (h2 : FramedDeformation.FramingLevelStatements.FrmLvl) : PatchedRingPoints :=
  FramedDeformation.FramingLevelStatements.patchedRingPoints_of (FramedDeformation.GlobalPointConstruction.ptG_of FramedDeformation.AuxiliaryRingExistence.bEx_holds h1) (FramedDeformation.FramingAtPlaces.frm_of h2)

theorem patchedRingPoints_of_ptGLvl (h1 : FramedDeformation.FramingLevelStatements.PtGLvl) : PatchedRingPoints := patchedRingPoints_of_lvl h1 FramedDeformation.FramingLevelStatements.frmLvl_holds

end FramedDeformation.GlobalPatchedRing

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.DerivationSelmerStatements
open FramedDeformation.GlobalPatchedRing FramedDeformation.GreenbergWiles₄
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

structure Hyp (n : ℕ) (D : GlobalLiftingData l E m) (ex : Fin k → ℕ) (Q : TaylorWilesPrimes q) (R Λ : CompleteNoetherianLocalAlgebra E) (r : G → BlockMatrix₃ m R.R)
    (α : FramedPlace D.F D.T → BlockMatrix₃ m R.R) (η : Fin q → Fin k → R.R) (f : D.R₀.R →ₐ[OE E] R.R)
    (x : R.R →ₐ[OE E] Λ.R) (rt : G → BlockMatrix₃ m Λ.R) : Prop where
  ok : D.Ok
  primesAdmissible : Q.Ok l n D.F D.L D.T
  glb : IsUniversalFramedLift D ex Q R r α η
  cls : ClassifiesLocalLifts D r α f
  gen : ∀ (y : R.R) (K : ℕ), ∃ z ∈ Algebra.adjoin (OE E) (FramedLiftCoords D r α η), y - z ∈ maximalIdeal R.R ^ K
  fin : Finite Λ.R
  hr : ∀ g ∈ Gal D.F, (r g).map x = rt g
  hα : ∀ v, (α v).map x = 1
  hη : ∀ i b, x (η i b) = 0
  unr : UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) rt

abbrev SelmerCoordinateIndex (D : GlobalLiftingData l E m) (q k : ℕ) : Type := SelmerCoordinate D.F D.T (Omg m D.pol) q k

def cf (D : GlobalLiftingData l E m) {R Λ : Type} [CommRing R] [CommRing Λ] (r : G → BlockMatrix₃ m R)
    (α : FramedPlace D.F D.T → BlockMatrix₃ m R) (η : Fin q → Fin k → R) (rt : G → BlockMatrix₃ m Λ) : SelmerCoordinateIndex D q k → R →₀ Λ
  | Sum.inl (g, i) => blockCoordinate₂ D.pol (Matrix.of fun a b => ∑ s, Finsupp.single (r (g : G) a s) (rt (g : G)⁻¹ s b)) i
  | Sum.inr (Sum.inl (v, i)) => blockCoordinate₂ D.pol (Matrix.of fun a b => Finsupp.single (α v a b) (1 : Λ)) i
  | Sum.inr (Sum.inr (i, b)) => Finsupp.single (η i b) 1

def selmerCoordinates (D : GlobalLiftingData l E m) {R Λ Dm : Type} [CommRing R] [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm]
    (r : G → BlockMatrix₃ m R) (α : FramedPlace D.F D.T → BlockMatrix₃ m R) (η : Fin q → Fin k → R) (rt : G → BlockMatrix₃ m Λ)
    (σ : R → Dm) : SelmerCoordinateIndex D q k → Dm := fun b => evalFinsupp (cf D r α η rt b) σ

def InAdjointTensorModule (pol : Prop) {Dm : Type} (Y : BlockMatrix₃ m Dm) [AddCommGroup Dm] : Prop :=
  Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 ∧ (pol → ∀ i j, Y (Sum.inr i) (Sum.inr j) = - Y (Sum.inl j) (Sum.inl i))
def lieMatrixOfCoords (pol : Prop) (Λ : Type) {Dm : Type} [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm]
    (v : Omg m pol → Dm) : BlockMatrix₃ m Dm :=
  Matrix.of fun a b => ∑ y, bas pol Λ y a b • v y
def LieAlgebraBasisCoordinates : Prop := ∀ (m : ℕ) (pol : Prop) (Λ Dm : Type) [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm],
  (∀ Y : BlockMatrix₃ m Dm, InAdjointTensorModule pol Y → lieMatrixOfCoords pol Λ (blockCoordinate₂ pol Y) = Y) ∧
  ∀ v : Omg m pol → Dm, InAdjointTensorModule pol (lieMatrixOfCoords pol Λ v) ∧ blockCoordinate₂ pol (lieMatrixOfCoords pol Λ v) = v

structure Dual (Λ A : CompleteNoetherianLocalAlgebra E) (j : Λ.R →ₐ[OE E] A.R) (p : A.R →ₐ[OE E] Λ.R) (ε : A.R) : Prop where
  pj : ∀ c, p (j c) = c
  pe : p ε = 0
  sq : ε * ε = 0
  inj : ∀ c, j c * ε = 0 → c = 0
  span : ∀ a, ∃ c c', a = j c + j c' * ε
def ExistsDualNumberCNL : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (Λ : CompleteNoetherianLocalAlgebra E), FiniteDimensional ℚ_[l] E →
  Finite Λ.R → ∃ (A : CompleteNoetherianLocalAlgebra E) (j : Λ.R →ₐ[OE E] A.R) (p : A.R →ₐ[OE E] Λ.R) (ε : A.R), Dual Λ A j p ε

def dualNumberPoint₂ (D : GlobalLiftingData l E m) {Λ A : Type} [CommRing Λ] [CommRing A] (j : Λ →+* A) (ε : A) (rt : G → BlockMatrix₃ m Λ)
    (σ' : SelmerCoordinateIndex D q k → Λ) (g : G) : BlockMatrix₃ m A :=
  if h : g ∈ Gal D.F then
    (1 + ε • (lieMatrixOfCoords D.pol Λ fun y => σ' (Sum.inl (⟨g, h⟩, y))).map j) * (rt g).map j
  else (rt g).map j
def aD (D : GlobalLiftingData l E m) {Λ A : Type} [CommRing Λ] [CommRing A] (j : Λ →+* A) (ε : A)
    (σ' : SelmerCoordinateIndex D q k → Λ) (v : FramedPlace D.F D.T) : BlockMatrix₃ m A :=
  1 + ε • (lieMatrixOfCoords D.pol Λ fun y => σ' (Sum.inr (Sum.inl (v, y)))).map j
def eD (D : GlobalLiftingData l E m) {Λ A : Type} [CommRing Λ] [CommRing A] (j : Λ →+* A) (ε : A)
    (σ' : SelmerCoordinateIndex D q k → Λ) (i : Fin q) (b : Fin k) : A := ε * j (σ' (Sum.inr (Sum.inr (i, b))))

def SelOf : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ}
  {Q : TaylorWilesPrimes q} {R Λ : CompleteNoetherianLocalAlgebra E} {r α η f x rt}, Hyp n D ex Q R Λ r α η f x rt →
  ∀ (Dm : Type) [AddCommGroup Dm] [Module Λ.R Dm] (σ : R.R → Dm),
    σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm →
    selmerCoordinates D r α η rt σ ∈ SelmerFunctor D.F (adW D.pol rt) D.T D.c Q (fun i => eW D.pol ex rt (Q.φ i)) Dm
def Rec : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ}
  {Q : TaylorWilesPrimes q} {R Λ : CompleteNoetherianLocalAlgebra E} {r α η f x rt}, Hyp n D ex Q R Λ r α η f x rt →
  ∃ u : R.R → SelmerCoordinateIndex D q k →₀ Λ.R, ∀ (Dm : Type) [AddCommGroup Dm] [Module Λ.R Dm] (σ : R.R → Dm),
    σ ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Dm → ∀ a, σ a = evalFinsupp (u a) (selmerCoordinates D r α η rt σ)
def SelmerClassGivesDualLift : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ}
  {Q : TaylorWilesPrimes q} {R Λ : CompleteNoetherianLocalAlgebra E} {r α η f x rt}, Hyp n D ex Q R Λ r α η f x rt →
  ∀ (A : CompleteNoetherianLocalAlgebra E) (j : Λ.R →ₐ[OE E] A.R) (p : A.R →ₐ[OE E] Λ.R) (ε : A.R), Dual Λ A j p ε →
  ∀ σ' ∈ SelmerFunctor D.F (adW D.pol rt) D.T D.c Q (fun i => eW D.pol ex rt (Q.φ i)) Λ.R,
    IsFramedLift D ex Q A (dualNumberPoint₂ D (j : Λ.R →+* A.R) ε rt σ') (aD D (j : Λ.R →+* A.R) ε σ') (eD D (j : Λ.R →+* A.R) ε σ')
def DerFrom : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k n : ℕ} {D : GlobalLiftingData l E m} {ex : Fin k → ℕ}
  {Q : TaylorWilesPrimes q} {R Λ : CompleteNoetherianLocalAlgebra E} {r α η f x rt}, Hyp n D ex Q R Λ r α η f x rt →
  ∀ (A : CompleteNoetherianLocalAlgebra E) (j : Λ.R →ₐ[OE E] A.R) (p : A.R →ₐ[OE E] Λ.R) (ε : A.R), Dual Λ A j p ε →
  ∀ σ' ∈ SelmerFunctor D.F (adW D.pol rt) D.T D.c Q (fun i => eW D.pol ex rt (Q.φ i)) Λ.R,
    IsFramedLift D ex Q A (dualNumberPoint₂ D (j : Λ.R →+* A.R) ε rt σ') (aD D (j : Λ.R →+* A.R) ε σ') (eD D (j : Λ.R →+* A.R) ε σ') →
    ∃ d ∈ DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R) Λ.R, selmerCoordinates D r α η rt d = σ'

theorem asm (hT : QTr) (h1 : SelOf) (h2 : Rec) (h3 : ExistsDualNumberCNL) (h4 : SelmerClassGivesDualLift) (h5 : DerFrom) :
    FramedDeformation.GlobalPatchedRing.DerivationsEqSelmer := by
  intro l _ E m q k n D ex Q R Λ r α η f x rt β G₀ hok hq hg hc hgen hfin hr hα hη hu hS
  have H : Hyp n D ex Q R Λ r α η f x rt := ⟨hok, hq, hg, hc, hgen, hfin, hr, hα, hη, hu⟩
  obtain ⟨u, hu'⟩ := h2 H
  obtain ⟨A, j, p, ε, hd⟩ := h3 l E Λ hok.fd hfin
  refine hT Λ.R R.R (SelmerCoordinateIndex D q k) (DerivationsAlong (f : D.R₀.R →+* R.R) (x : R.R →+* Λ.R))
    (SelmerFunctor D.F (adW D.pol rt) D.T D.c Q fun i => eW D.pol ex rt (Q.φ i)) β G₀ u (cf D r α η rt) ?_ ?_ hS
  · intro σ' hσ'
    obtain ⟨d, hd1, hd2⟩ := h5 H A j p ε hd σ' hσ' (h4 H A j p ε hd σ' hσ')
    have e : (fun a => evalFinsupp (u a) σ') = d := funext fun a => by
      rw [← hd2]; exact (hu' Λ.R d hd1 a).symm
    rw [e]; exact hd1
  · intro Dm _ _ _ σ hσ
    exact ⟨h1 H Dm σ hσ, fun a => hu' Dm σ hσ a⟩

end FramedDeformation.DerivationSelmerStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.SelmerCoordinateBasis
open FramedDeformation.DerivationSelmerStatements
variable {m : ℕ} {pol : Prop} {Λ Dm : Type} [CommRing Λ] [AddCommGroup Dm] [Module Λ Dm]

theorem lieBasis_inl_inl (y : Omg m pol) (i j : Fin m) :
    bas pol Λ y (Sum.inl i) (Sum.inl j) = if y = ⟨(true, i, j), fun _ => rfl⟩ then 1 else 0 := by
  obtain ⟨⟨b, a, c⟩, hy⟩ := y
  cases b <;> simp [bas, lie, Matrix.single_apply, Subtype.ext_iff]

theorem bas_lr (y : Omg m pol) (i j : Fin m) : bas pol Λ y (Sum.inl i) (Sum.inr j) = 0 := by
  obtain ⟨⟨b, a, c⟩, hy⟩ := y
  cases b <;> simp [bas, lie]

theorem lieBasis_inr_inl (y : Omg m pol) (i j : Fin m) : bas pol Λ y (Sum.inr i) (Sum.inl j) = 0 := by
  obtain ⟨⟨b, a, c⟩, hy⟩ := y
  cases b <;> simp [bas, lie]

theorem lieBasis_inr_inr_of_polarised (hp : pol) (y : Omg m pol) (i j : Fin m) :
    bas pol Λ y (Sum.inr i) (Sum.inr j) = if y = ⟨(true, j, i), fun _ => rfl⟩ then -1 else 0 := by
  obtain ⟨⟨b, a, c⟩, hy⟩ := y
  cases b
  · exact absurd (hy hp) (by simp)
  · simp only [bas, lie, hp, if_true, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.single_apply, Subtype.ext_iff, Prod.mk.injEq, true_and]
    by_cases h1 : a = j <;> by_cases h2 : c = i <;> simp [h1, h2]

theorem bas_inr_inr_of_not_pol (hp : ¬ pol) (y : Omg m pol) (i j : Fin m) :
    bas pol Λ y (Sum.inr i) (Sum.inr j) = if y = ⟨(false, i, j), fun h => absurd h hp⟩ then 1 else 0 := by
  obtain ⟨⟨b, a, c⟩, hy⟩ := y
  cases b <;> simp [bas, lie, hp, Matrix.single_apply, Subtype.ext_iff]

theorem lieMatrixOfCoords_inl_inl (v : Omg m pol → Dm) (i j : Fin m) :
    lieMatrixOfCoords pol Λ v (Sum.inl i) (Sum.inl j) = v ⟨(true, i, j), fun _ => rfl⟩ := by
  simp [lieMatrixOfCoords, lieBasis_inl_inl, ite_smul]
theorem lieMatrixOfCoords_inl_inr (v : Omg m pol → Dm) (i j : Fin m) : lieMatrixOfCoords pol Λ v (Sum.inl i) (Sum.inr j) = 0 := by
  simp [lieMatrixOfCoords, bas_lr]
theorem lieMatrixOfCoords_inr_inl (v : Omg m pol → Dm) (i j : Fin m) : lieMatrixOfCoords pol Λ v (Sum.inr i) (Sum.inl j) = 0 := by
  simp [lieMatrixOfCoords, lieBasis_inr_inl]
theorem lieMatrixOfCoords_inr_inr_of_polarised (hp : pol) (v : Omg m pol → Dm) (i j : Fin m) :
    lieMatrixOfCoords pol Λ v (Sum.inr i) (Sum.inr j) = - v ⟨(true, j, i), fun _ => rfl⟩ := by
  simp [lieMatrixOfCoords, lieBasis_inr_inr_of_polarised (Λ := Λ) hp, ite_smul]
theorem matW_inr_inr_of_not_pol (hp : ¬ pol) (v : Omg m pol → Dm) (i j : Fin m) :
    lieMatrixOfCoords pol Λ v (Sum.inr i) (Sum.inr j) = v ⟨(false, i, j), fun h => absurd h hp⟩ := by
  simp [lieMatrixOfCoords, bas_inr_inr_of_not_pol (Λ := Λ) hp, ite_smul]

theorem lieMatrixOfCoords_mem_lieAlgebra (v : Omg m pol → Dm) : InAdjointTensorModule pol (lieMatrixOfCoords pol Λ v) := by
  refine ⟨?_, ?_, fun hp i j => ?_⟩
  · ext i j; simp [Matrix.toBlocks₁₂, lieMatrixOfCoords_inl_inr]
  · ext i j; simp [Matrix.toBlocks₂₁, lieMatrixOfCoords_inr_inl]
  · rw [lieMatrixOfCoords_inr_inr_of_polarised hp, lieMatrixOfCoords_inl_inl]

theorem lieCoord_lieMatrixOfCoords (v : Omg m pol → Dm) : blockCoordinate₂ pol (lieMatrixOfCoords pol Λ v) = v := by
  funext y
  obtain ⟨⟨b, a, c⟩, hy⟩ := y
  cases b
  · have hp : ¬ pol := fun h => absurd (hy h) (by simp)
    simp only [blockCoordinate₂]
    rw [if_neg (by simp), matW_inr_inr_of_not_pol hp]
  · simp only [blockCoordinate₂]
    rw [if_pos trivial, lieMatrixOfCoords_inl_inl]

theorem lieMatrixOfCoords_lieCoord (Y : BlockMatrix₃ m Dm) (hY : InAdjointTensorModule pol Y) : lieMatrixOfCoords pol Λ (blockCoordinate₂ pol Y) = Y := by
  obtain ⟨h12, h21, hp3⟩ := hY
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · rw [lieMatrixOfCoords_inl_inl]; simp [blockCoordinate₂]
  · rw [lieMatrixOfCoords_inl_inr]; exact (congrFun (congrFun h12 i) j).symm
  · rw [lieMatrixOfCoords_inr_inl]; exact (congrFun (congrFun h21 i) j).symm
  · by_cases hp : pol
    · rw [lieMatrixOfCoords_inr_inr_of_polarised hp, hp3 hp]; simp [blockCoordinate₂]
    · rw [matW_inr_inr_of_not_pol hp]; simp [blockCoordinate₂]

theorem wBas : LieAlgebraBasisCoordinates := fun _ _ _ _ _ _ _ =>
  ⟨fun Y hY => lieMatrixOfCoords_lieCoord Y hY, fun v => ⟨lieMatrixOfCoords_mem_lieAlgebra v, lieCoord_lieMatrixOfCoords v⟩⟩

end FramedDeformation.SelmerCoordinateBasis
end
end
