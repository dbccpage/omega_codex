import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FibreVanishing
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.CoefficientRing
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriULDecomposition
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeFiniteness
section

noncomputable section
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm PhiModuleTheory.D IsLocalRing

namespace ChangeOfWeight.ClassicalEvaluationDivisibility

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}
  (hL : LocalHypotheses₂ L s ϖ) {S : Finset L.Emb} {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A]
  {u : A} {p h e : ℕ} (hC : IsCoefficientRingSlope ϖ A u p h e) (I : Ideal A) [I.IsPrime]
  (hI : Function.Injective (algebraMap O (A ⧸ I)))

theorem sc_eq : algebraMap A (A ⧸ I) (algebraMap O A ϖ) = algebraMap O (A ⧸ I) ϖ :=
  (IsScalarTower.algebraMap_apply O A (A ⧸ I) ϖ).symm

include hL hI in
theorem ne_zero' : algebraMap A (A ⧸ I) (algebraMap O A ϖ) ≠ 0 := by
  rw [sc_eq]
  intro h0
  exact hL.ne (hI (h0.trans (map_zero _).symm))

include hL in
theorem tau_dvd : ∀ e, ϖ ∣ L.τ e L.ϖp := fun e => Ideal.mem_span_singleton.mp (hL.loc.inSpan e)

include hL hC hI in
theorem badEx_app (h8 : PhiModuleTheory.O.BadEx) {ν₀ lam : L.Emb → Fin L.m → ℤ} {hν : ∀ e, Antitone (ν₀ e)} {d : ℕ}
    {b : Module.Basis (Fin d) O (classicalSpace ν₀ s Sᶜ)} {K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × Fin d → CosetMonomialIndex L s S × Fin d → A ⧸ I}
    {M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} {ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × Fin d → A ⧸ I)} (hA : hL.IsAlg ν₀ hν S b I lam K M ε)
    (w : L.Emb → Fin L.m → ℤ) (hw : ∀ e, PhiModuleTheory.O.DomLe (w e) (lam e)) :
    ∃ M' : ProfiniteCoefficientModule A L.IwahoriTorusMonoid, PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) lam w M' :=
  h8 F O L s A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) lam w ϖ hL.hyp claimMatHolds (sc_eq I).symm
    (tau_dvd hL) hC.mem hA.1.cpl hA.1.fin (ne_zero' hL I hI) hI (hL.low _) hw

include hL hC hI in
theorem clEnd_app (h7 : PhiModuleTheory.O.ClEnd) (hp : p.Prime) (hunit : ∀ n : ℕ, ¬ p ∣ n → IsUnit ((n : ℕ) : O))
    {ν₀ lam : L.Emb → Fin L.m → ℤ} (hν : ∀ e, Antitone (ν₀ e)) (hlam : ∀ e, Antitone (lam e))
    (hoff : ∀ e ∉ S, lam e = ν₀ e) {d : ℕ}
    (b : Module.Basis (Fin d) O (classicalSpace ν₀ s Sᶜ)) {K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × Fin d → CosetMonomialIndex L s S × Fin d → A ⧸ I}
    {M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} {ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × Fin d → A ⧸ I)} (hA : hL.IsAlg ν₀ hν S b I lam K M ε)
    {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp)
    (hD : DcH 𝔇 t ⟨L.t0, L.t0_mem⟩) (hcls : ∀ k : L.IwahoriTorusMonoid, 𝔇.cls k = 1 ↔ k.1 ∈ L.IwahoriSet₂)
    (Bad : (L.Emb → Fin L.m → ℤ) → ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (hBad : ∀ i, PhiModuleTheory.O.BadWeights L S lam i → PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) lam i (Bad i)) :
    ∃ (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N),
      (N : Set M.X) = AnnihilatorDistributions (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ I)) M ε
        (clV (s := s) (S := S) (A ⧸ I) (Fin d) (fun e : S => lam e) 0) ∧
      Gen (fun M' => SmallSl 𝔇 t u p M' ∨ ∃ i, PhiModuleTheory.O.BadWeights L S lam i ∧ M' = Bad i) (stableSubmoduleFiltered M N hN) ∧
      ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered M N hN) M (stableQuotientFiltered M N hN) := by
  have := hC.noe
  obtain ⟨bs, hbs⟩ := basis_tr hL.hyp.hJ hL.hyp.hϖ hL.hyp.hτ hL.hyp.hτu (S := Sᶜ)
    (fun e he => hoff e (Finset.mem_compl.mp he)) hlam hν (hL.low Sᶜ) b
  have hR : ∀ γ : L.IwahoriTorusMonoid, ∀ b' b0, hL.rho ν₀ hν Sᶜ b (A ⧸ I) γ.1 b' b0 = algebraMap O (A ⧸ I)
      (bs.repr (clAct hL.hyp.hJ hL.hyp.hϖ hL.hyp.hτ hL.hyp.hτu lam hlam s Sᶜ (hL.low Sᶜ) γ (bs b0)) b') := by
    intro γ b' b0
    simp only [LocalHypotheses₂.rho, dif_pos γ.2, Matrix.map_apply, LinearMap.toMatrix_apply]
    rw [hbs]
    rfl
  have hfin : Module.Finite A (A ⧸ I) :=
    Module.Finite.of_surjective (Algebra.linearMap A (A ⧸ I)) Ideal.Quotient.mk_surjective
  have htf : ∀ x : A ⧸ I, algebraMap A (A ⧸ I) (algebraMap O A ϖ) * x = 0 → x = 0 := by
    rw [sc_eq]; exact eq_zero_of_algebraMap_mul_eq_zero₂ hL.ne hI
  have hpo : ∃ c : ℕ, ∀ n : ℕ, ∃ a : A ⧸ I, ((n : A ⧸ I) + 1) * a =
      algebraMap A (A ⧸ I) (algebraMap O A ϖ) ^ (n + 1) * ((p : ℕ) : A ⧸ I) ^ c := by
    rw [sc_eq]; exact exists_poincare_denominator_bound hp hC.ram hunit (A ⧸ I)
  exact h7 F O L s S A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) (Fin d) lam (hL.rho ν₀ hν Sᶜ b (A ⧸ I)) K M ε
    Tp U 𝔇 t u p Bad hL.hyp hlam (hL.low Sᶜ) bs ϖ claimMatHolds hI hC.noe inferInstance hfin hL.pid (hL.low _)
    (dvd_p_pow hC.ram hL.dvr hC.pos) (sc_eq I).symm (tau_dvd hL) hR hA.1 hA.2.1 hA.2.2.1 hD hcls htf (isUniformizerNormalization_of hC)
    hpo hBad
end

end ChangeOfWeight.ClassicalEvaluationDivisibility
end
end
section

noncomputable section
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm PhiModuleTheory.D IsLocalRing

namespace ChangeOfWeight.ClassicalEvaluationDivisibility

theorem gen_mono {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {P Q : ProfiniteCoefficientModule A Δ → Prop}
    (hPQ : ∀ M, P M → Q M) {M : ProfiniteCoefficientModule A Δ} (hM : Gen P M) : Gen Q M := by
  induction hM with
  | base h => exact Gen.base (hPQ _ h)
  | mid hs _ _ ih1 ih2 => exact Gen.mid hs ih1 ih2
  | left hs _ _ ih1 ih2 => exact Gen.left hs ih1 ih2
  | right hs _ _ ih1 ih2 => exact Gen.right hs ih1 ih2

theorem conv_mem {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {ϖ : O} {p e c₁ : ℕ}
    (hram : ∃ w : Oˣ, ((p : ℕ) : O) = ϖ ^ e * w) (he : 0 < e) (m0 a k : ℕ) (hk : k ≤ a) :
    algebraMap O A (ϖ ^ c₁ * (((m0 + p ^ a : ℕ) : ℕ) : O)) - algebraMap O A (ϖ ^ c₁ * ((m0 : ℕ) : O)) ∈
      Ideal.span {algebraMap O A ϖ} ^ k := by
  obtain ⟨w, hw⟩ := hram
  have h1 : algebraMap O A (ϖ ^ c₁ * (((m0 + p ^ a : ℕ) : ℕ) : O)) - algebraMap O A (ϖ ^ c₁ * ((m0 : ℕ) : O)) =
      algebraMap O A (ϖ ^ c₁) * (algebraMap O A ((p : ℕ) : O)) ^ a := by
    simp only [Nat.cast_add, Nat.cast_pow, map_mul, map_add, map_pow, map_natCast]
    ring
  rw [h1]
  refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow ?_ a))
  rw [hw, map_mul, map_pow]
  refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) e he)

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O}
  (hL : LocalHypotheses₂ L s ϖ) {S : Finset L.Emb} {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A]
  {u : A} {p h e : ℕ} (hC : IsCoefficientRingSlope ϖ A u p h e) (I : Ideal A) [I.IsPrime]
  (hI : Function.Injective (algebraMap O (A ⧸ I)))

include hL hC hI in
theorem classical_end_of_stable_annihilator (h6 : PhiModuleTheory.D.ClassicalQuotientSmallSlope) {ν₀ lam : L.Emb → Fin L.m → ℤ} (hν : ∀ e, Antitone (ν₀ e)) {h' : ℕ} (hh : h ≤ h') (hB : IsDominantWithGaps S h' lam)
    {d : ℕ} (b : Module.Basis (Fin d) O (classicalSpace ν₀ s Sᶜ)) {K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × Fin d → CosetMonomialIndex L s S × Fin d → A ⧸ I}
    {M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} {ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × Fin d → A ⧸ I)} (hA : hL.IsAlg ν₀ hν S b I lam K M ε)
    {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp)
    (hD : DcH 𝔇 t ⟨L.t0, L.t0_mem⟩) (hcls : ∀ k : L.IwahoriTorusMonoid, 𝔇.cls k = 1 ↔ k.1 ∈ L.IwahoriSet₂)
    (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N)
    (hcar : (N : Set M.X) = AnnihilatorDistributions (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ I)) M ε
        (clV (s := s) (S := S) (A ⧸ I) (Fin d) (fun e : S => lam e) 0)) :
    Gen (SmallSl 𝔇 t u p) (stableSubmoduleFiltered M N hN) := by
  have htf : ∀ x : A ⧸ I, algebraMap A (A ⧸ I) (algebraMap O A ϖ) * x = 0 → x = 0 := by
    rw [sc_eq]; exact eq_zero_of_algebraMap_mul_eq_zero₂ hL.ne hI
  obtain ⟨N', hN', heq, hG, -⟩ := h6 F O L s S A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) (Fin d)
    (fun e : S => lam e) (hL.rho ν₀ hν Sᶜ b (A ⧸ I)) K M ε Tp U 𝔇 t u p (h' + 1) h e hL.hyp (fun e => hB.1 e) hI ϖ
    (sc_eq I).symm (tau_dvd hL) hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hD hcls (fun e k hk => hB.2 e e.2 k hk) htf
    (Nat.lt_succ_of_le hh) hC.slope hC.pos (exists_natCast_eq_algebraMap_pow_mul_unit hC.ram)
  have h' : N' = N := SetLike.coe_injective (heq.trans hcar.symm)
  subst h'
  exact hG
end

end ChangeOfWeight.ClassicalEvaluationDivisibility
end
end
section

noncomputable section
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm PhiModuleTheory.D IsLocalRing

namespace ChangeOfWeight

theorem locExHolds (h1 : T.FamEx) (h2 : T.ClCmp) (h3 : T.ClassicalIndexAccumulation) (h4 : T.BadFin) (h5 : T.StdEx)
    (h6 : PhiModuleTheory.D.ClassicalQuotientSmallSlope) (h7 : PhiModuleTheory.O.ClEnd) (h8 : PhiModuleTheory.O.BadEx) : T.LocEx := by
  classical
  intro F _ _ O _ L s ϖ hL S A _ _ _ r σ p h h' e c₁ c u ν₀ δ n₀ n₁ H κ Tp _ U 𝔇 t hp hhh hC hR hK hcs hD hcls hunit hν
    hn₀ hn₁ hδ hlast
  have hinjA : Function.Injective (algebraMap O A) := ClassicalEvaluationDivisibility.inj_A _ (hR 0 (fun i => i.elim0)).2.1
  obtain ⟨d, ⟨b⟩⟩ := (h5 F O L s ϖ hL ν₀ hν).1 Sᶜ
  obtain ⟨Dp, exists_place_above₆, hfin, halg⟩ := h1 F O L s ϖ hL S A r σ p h e c₁ c u ν₀ hν δ H κ (Fin d) b Tp U 𝔇 t hC hR hK hcs hD
  choose Kf εf hAf using halg
  have hoff : ∀ n : Fin r → ℕ, ∀ e' ∉ S, wtN ν₀ δ n e' = ν₀ e' := fun n e' he' => by
    funext j; simp [wtN, hδ _ e' he']
  have hbadEx : ∀ (n : Fin r → ℕ) (w : L.Emb → Fin L.m → ℤ), (∀ e', PhiModuleTheory.O.DomLe (w e') (wtN ν₀ δ n e')) →
      ∃ M' : ProfiniteCoefficientModule A L.IwahoriTorusMonoid, PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A)
        (A ⧸ parI σ r (parameterValues A ϖ c₁ n)) (wtN ν₀ δ n) w M' := by
    intro n w hw
    have := (hR r n).1
    exact ClassicalEvaluationDivisibility.badEx_app hL hC _ (hR r n).2.1 h8 (hAf n) w hw
  choose BadE hBadE using hbadEx
  let z0 : Fin 0 → ℕ := fun i => i.elim0
  let BadG : (Fin r → ℕ) → (L.Emb → Fin L.m → ℤ) → ProfiniteCoefficientModule A L.IwahoriTorusMonoid := fun n w =>
    if hw : ∀ e', PhiModuleTheory.O.DomLe (w e') (wtN ν₀ δ n e') then BadE n w hw else Dp 0 (parameterValues A ϖ c₁ z0)
  have hBadG : ∀ n w, PhiModuleTheory.O.BadWeights L S (wtN ν₀ δ n) w → PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A)
      (A ⧸ parI σ r (parameterValues A ϖ c₁ n)) (wtN ν₀ δ n) w (BadG n w) := by
    intro n w hw
    simp only [BadG, dif_pos (fun e' => (hw.2 e').1)]
    exact hBadE n w (fun e' => (hw.2 e').1)
  have hfinB : ∀ n w, FinDat 𝔇 t u p (BadG n w) := by
    intro n w
    simp only [BadG]
    split_ifs with hw
    · have := (hR r n).1
      exact h4 F O L s ϖ A (parI σ r (parameterValues A ϖ c₁ n)) p h e u (wtN ν₀ δ n) w Tp U 𝔇 t _ hL hC (hR r n).1
        (hR r n).2.1 hD (hBadE n w hw)
    · exact hfin 0 z0
  have hNex : ∀ n : Fin r → ℕ, (∀ e', Antitone (wtN ν₀ δ n e')) →
      ∃ (N : Submodule A (Dp r (parameterValues A ϖ c₁ n)).X) (hN : IsStableSubmodule₅ (Dp r (parameterValues A ϖ c₁ n)) N),
      (N : Set (Dp r (parameterValues A ϖ c₁ n)).X) = AnnihilatorDistributions (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ parI σ r (parameterValues A ϖ c₁ n)))
        (Dp r (parameterValues A ϖ c₁ n)) (εf n)
        (clV (s := s) (S := S) (A ⧸ parI σ r (parameterValues A ϖ c₁ n)) (Fin d) (fun e' : S => wtN ν₀ δ n e') 0) ∧
      Gen (fun M' => SmallSl 𝔇 t u p M' ∨ ∃ i, PhiModuleTheory.O.BadWeights L S (wtN ν₀ δ n) i ∧ M' = BadG n i) (stableSubmoduleFiltered _ N hN) ∧
      ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered _ N hN) (Dp r (parameterValues A ϖ c₁ n)) (stableQuotientFiltered _ N hN) := by
    intro n hn
    have := (hR r n).1
    exact ClassicalEvaluationDivisibility.clEnd_app hL hC _ (hR r n).2.1 h7 hp hunit hν hn (hoff n) b (hAf n) 𝔇 t hD hcls (BadG n) (hBadG n)
  choose Nn hNn hcar hgen hses using hNex
  let Vi : (Fin r → ℕ) → ProfiniteCoefficientModule A L.IwahoriTorusMonoid := fun n =>
    if hn : ∀ e', Antitone (wtN ν₀ δ n e') then stableQuotientFiltered _ (Nn n hn) (hNn n hn) else Dp 0 (parameterValues A ϖ c₁ z0)
  have hVi : ∀ n hn, Vi n = stableQuotientFiltered _ (Nn n hn) (hNn n hn) := fun n hn => dif_pos hn
  have hpinj := ClassicalEvaluationDivisibility.parV_injective (A := A) hL.ne hinjA c₁ (k := r)
  let Vc : (Fin r → A) → ProfiniteCoefficientModule A L.IwahoriTorusMonoid := fun a =>
    if hx : ∃ n, a = parameterValues A ϖ c₁ n then Vi hx.choose else Dp 0 (parameterValues A ϖ c₁ z0)
  have hVc : ∀ n, Vc (parameterValues A ϖ c₁ n) = Vi n := by
    intro n
    have hx : ∃ n', parameterValues A ϖ c₁ n = parameterValues A ϖ c₁ n' := ⟨n, rfl⟩
    simp only [Vc, dif_pos hx]
    rw [← hpinj hx.choose_spec]
  let nb : Bool → Fin r → ℕ := fun bb => bif bb then n₁ else n₀
  refine ⟨{
      σ := σ
      Adm := Set.range (fun j : ℕ => algebraMap O A (ϖ ^ c₁ * (j : O)))
      Dp := Dp
      fibR := ?fibR
      finD := ?finD
      e₀ := parameterValues A ϖ c₁ n₀
      e₁ := parameterValues A ϖ c₁ n₁
      adm₀ := fun i => ⟨n₀ i, rfl⟩
      adm₁ := fun i => ⟨n₁ i, rfl⟩
      V₀ := Vi n₀
      V₁ := Vi n₁
      ι := Bool × (L.Emb → Fin L.m → ℤ)
      Bad := fun i => BadG (nb i.1) i.2
      bad₀ := fun i => i.1 = false ∧ PhiModuleTheory.O.BadWeights L S (wtN ν₀ δ n₀) i.2
      bad₁ := fun i => i.1 = true ∧ PhiModuleTheory.O.BadWeights L S (wtN ν₀ δ n₁) i.2
      finB := fun i => hfinB _ _
      cl₀ := ?cl0
      cl₁ := ?cl1
      Cls := {a | ∃ n, IsDominantWithGaps S h' (wtN ν₀ δ n) ∧ a = parameterValues A ϖ c₁ n}
      admC := ?admC
      Vc := Vc
      classicality₃ := ?classicality₃
      Itop := Ideal.span {algebraMap O A ϖ}
      mix := ?mix }, Vi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun n _ => hVc n, ?lat, ?alg, ?bad0, ?bad1⟩
  case fibR =>
    intro k hk a ha
    obtain ⟨n, rfl⟩ := ClassicalEvaluationDivisibility.exists_eq_parV_of_mem_range ha
    exact exists_place_above₆ k hk n
  case finD =>
    intro k a ha
    obtain ⟨n, rfl⟩ := ClassicalEvaluationDivisibility.exists_eq_parV_of_mem_range ha
    exact hfin k n
  case cl0 =>
    refine ⟨stableSubmoduleFiltered _ (Nn n₀ hn₀) (hNn n₀ hn₀), ?_, ClassicalEvaluationDivisibility.gen_mono ?_ (hgen n₀ hn₀)⟩
    · show ProfiniteCoefficientModule.ShortExactExists _ _ (Vi n₀)
      rw [hVi n₀ hn₀]
      exact hses n₀ hn₀
    · rintro M' (hM | ⟨w, hw, rfl⟩)
      · exact Or.inl hM
      · exact Or.inr ⟨(false, w), ⟨rfl, hw⟩, rfl⟩
  case cl1 =>
    refine ⟨stableSubmoduleFiltered _ (Nn n₁ hn₁) (hNn n₁ hn₁), ?_, ClassicalEvaluationDivisibility.gen_mono ?_ (hgen n₁ hn₁)⟩
    · show ProfiniteCoefficientModule.ShortExactExists _ _ (Vi n₁)
      rw [hVi n₁ hn₁]
      exact hses n₁ hn₁
    · rintro M' (hM | ⟨w, hw, rfl⟩)
      · exact Or.inl hM
      · exact Or.inr ⟨(true, w), ⟨rfl, hw⟩, rfl⟩
  case admC =>
    rintro a ⟨n, -, rfl⟩ i
    exact ⟨n i, rfl⟩
  case classicality₃ =>
    rintro a ⟨n, hB, rfl⟩
    refine ⟨stableSubmoduleFiltered _ (Nn n hB.1) (hNn n hB.1), ?_, ?_⟩
    · show ProfiniteCoefficientModule.ShortExactExists _ _ (Vc (parameterValues A ϖ c₁ n))
      rw [hVc, hVi n hB.1]
      exact hses n hB.1
    · have := (hR r n).1
      exact ClassicalEvaluationDivisibility.classical_end_of_stable_annihilator hL hC _ (hR r n).2.1 h6 hν hhh hB b (hAf n) 𝔇 t hD hcls _ _ (hcar n hB.1)
  case mix =>
    intro bb t' ht'
    obtain ⟨Nf, hNf1, hNf2⟩ := h3 L.Emb L.m r p h' S ν₀ δ (nb bb) hp hν hδ hlast
    have hE : (bif bb then parameterValues A ϖ c₁ n₁ else parameterValues A ϖ c₁ n₀) = parameterValues A ϖ c₁ (nb bb) := by cases bb <;> rfl
    refine ⟨fun k => parameterValues A ϖ c₁ (fun i => if (i : ℕ) < t' then nb bb i else Nf i (fun _ => k)),
      fun k => ⟨_, hNf2 t' _ ht', rfl⟩, ?_, ?_⟩
    · intro k i hi
      show _ = (bif bb then parameterValues A ϖ c₁ n₁ else parameterValues A ϖ c₁ n₀) i
      rw [hE]
      simp only [parameterValues, if_pos hi]
    · intro i k
      refine Filter.eventually_atTop.2 ⟨k, fun k' hk' => ?_⟩
      show _ - (bif bb then parameterValues A ϖ c₁ n₁ else parameterValues A ϖ c₁ n₀) i ∈ _
      rw [hE]
      by_cases hi : (i : ℕ) < t'
      · simp only [parameterValues, if_pos hi, sub_self]
        exact Submodule.zero_mem _
      · obtain ⟨a, ha, haN⟩ := hNf1 i (fun _ => k')
        simp only [parameterValues, if_neg hi, haN]
        exact ClassicalEvaluationDivisibility.conv_mem hC.ram hC.pos _ a k (hk'.trans ha)
  case lat =>
    intro n hn V hV
    rw [hVi n hn]
    have := (hR r n).1
    exact h2 F O L s ϖ hL S A (parI σ r (parameterValues A ϖ c₁ n)) p h e u ν₀ hν (wtN ν₀ δ n) hn (Fin d) b (Kf n)
      (Dp r (parameterValues A ϖ c₁ n)) (εf n) (Nn n hn) (hNn n hn) V hC (hR r n).1 (hR r n).2.1 (hoff n) (hAf n) (hcar n hn) hV
  case alg =>
    intro _
    exact ⟨d, b, fun n => ⟨Kf n, εf n, hAf n⟩⟩
  case bad0 =>
    rintro ⟨bb, w⟩ ⟨hb, hw⟩
    cases hb
    exact ⟨w, hw, hBadG n₀ w hw⟩
  case bad1 =>
    rintro ⟨bb, w⟩ ⟨hb, hw⟩
    cases hb
    exact ⟨w, hw, hBadG n₁ w hw⟩

end ChangeOfWeight
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem Dl_le_Mi_monoid : L.IwahoriTorusMonoid ≤ L.UniformiserPowerDetMonoid := by
  refine Submonoid.closure_le.2 fun g hg => ?_
  rcases hg with hg | ⟨d, k, hd, hk, rfl⟩
  · exact ⟨0, by rw [pow_zero]; exact isUnit_iff_dvd_one.1 hg.1⟩
  · refine ⟨k * L.m, ?_⟩
    rw [det_diagonal, pow_mul]
    have h1 : (L.ϖp ^ k) ^ L.m = ∏ _i : Fin L.m, L.ϖp ^ k := by
      rw [prod_const, card_univ, Fintype.card_fin]
    rw [h1]
    exact prod_dvd_prod_of_dvd _ _ fun i _ => hk i

theorem upForm_det (htd : ∀ (e : L.Emb) (x : L.Op) (k : ℕ), x ∣ L.ϖp ^ k →
      ∃ u : Oˣ, ∃ j : ℕ, L.τ e x = u * L.τ e L.ϖp ^ j) (g : L.UniformiserPowerDetMonoid) (e : L.Emb) :
    UpForm (L.τ e L.ϖp) ((L.τ e g.1.det : O) : F) := by
  obtain ⟨k, hk⟩ := g.2
  obtain ⟨u, j, hj⟩ := htd e _ k hk
  exact ⟨u, j, by rw [hj]; push_cast; ring⟩

theorem charM_scalar_dvd_pow (a : Fin L.m → ℕ) (t : O) :
    minorMonomialLowerChar a (diagonal fun _ : Fin L.m => t) ∣ (t ^ L.m) ^ (∑ k, a k) := by
  rw [← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun k _ => pow_dvd_pow_of_dvd ?_ _
  simp only [diagonal_apply_eq, prod_const, card_univ, Fintype.card_fin]
  exact pow_dvd_pow t (by omega)

theorem isUnit_detUnitPartPower (lam : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb) (g : L.IntegralMatrix₂) : IsUnit (detUnitPartPower lam S g) := by
  rw [detUnitPartPower, ← Units.coe_prod]; exact Units.isUnit _

theorem scalarMatrixEigenvalue_dvd_pow (lam : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb) (z : L.Op) (P : O)
    (hz : ∀ e : S, ∃ N : ℕ, L.τ e z ^ L.m ∣ P ^ N) : ∃ N : ℕ, scalarMatrixEigenvalue lam S z ∣ P ^ N := by
  choose N hN using hz
  refine ⟨∑ e : S, N e * ∑ k, wMult (lam e) k, ?_⟩
  rw [scalarMatrixEigenvalue, (isUnit_detUnitPartPower lam S _).mul_left_dvd, ← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun e _ => (charM_scalar_dvd_pow _ _).trans ?_
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (hN e) _

theorem tau_dvd_p (ϖ : O) (hne : ∀ x : O, x ≠ 0 → ∃ c : ℕ, x ∣ ϖ ^ c) (p e : ℕ) (he : 0 < e)
    (hp : ∃ w : Oˣ, ((p : ℕ) : O) = ϖ ^ e * w) (x : O) (hx : x ≠ 0) : ∃ N : ℕ, x ∣ ((p : ℕ) : O) ^ N := by
  obtain ⟨c, hc⟩ := hne x hx
  obtain ⟨w, hw⟩ := hp
  refine ⟨c, hc.trans (pow_dvd_pow_of_dvd ?_ c)⟩
  rw [hw]
  exact Dvd.dvd.mul_right (dvd_pow_self ϖ (by omega)) _

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset IsLocalRing

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {A : Type} [CommRing A] [Algebra O A]
  (I : Ideal A) (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
  (ε : V.X ≃+ (ChangeOfWeight.LoCm.classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I))
  (hεs : ∀ (a : A) x f, ε (a • x) f = Ideal.Quotient.mk I a * ε x f)
  (R : L.IntegralMatrix₂ → ChangeOfWeight.LoCm.classicalSpace lam s Finset.univ →ₗ[O] ChangeOfWeight.LoCm.classicalSpace lam s Finset.univ)

def dAct (g : L.IntegralMatrix₂) : Module.End A V.X where
  toFun x := ε.symm ((ε x).comp (R g))
  map_add' x y := by rw [map_add, LinearMap.add_comp, map_add]
  map_smul' a x := ε.injective (LinearMap.ext fun f => by
    simp only [AddEquiv.apply_symm_apply, LinearMap.comp_apply, hεs, RingHom.id_apply])

theorem dAct_apply (g : L.IntegralMatrix₂) (x : V.X) : ε (dAct I lam s V ε hεs R g x) = (ε x).comp (R g) := by
  simp [dAct]

def dHom (hR1 : R 1 = LinearMap.id) (hRm : ∀ g h : L.UniformiserPowerDetMonoid, R (g.1 * h.1) = (R h.1).comp (R g.1)) :
    L.UniformiserPowerDetMonoid →* Module.End A V.X where
  toFun g := dAct I lam s V ε hεs R g.1
  map_one' := LinearMap.ext fun x => ε.injective (by
    rw [dAct_apply, OneMemClass.coe_one, hR1, LinearMap.comp_id]; rfl)
  map_mul' g h := LinearMap.ext fun x => ε.injective (by
    rw [Module.End.mul_apply, dAct_apply, dAct_apply, dAct_apply, Submonoid.coe_mul, hRm]
    rfl)

def extendedMonoidModule [IsLocalRing A] (hR1 : R 1 = LinearMap.id)
    (hRm : ∀ g h : L.UniformiserPowerDetMonoid, R (g.1 * h.1) = (R h.1).comp (R g.1))
    (hF : ∀ i, V.F i = maximalIdeal A ^ i • ⊤) : ProfiniteCoefficientModule A L.UniformiserPowerDetMonoid where
  X := V.X
  act := dHom I lam s V ε hεs R hR1 hRm
  F := V.F
  anti := V.anti
  stab i g v hv := by
    rw [hF i] at hv ⊢
    refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) (fun x y hx hy => ?_)
    · rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
    · rw [map_add]; exact Submodule.add_mem _ hx hy
  fin := V.fin

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

noncomputable section
open Matrix Finset IsLocalRing ChangeOfWeight.LoCm

namespace ChangeOfWeight

theorem stdExtHolds : T.StdExt := by
  intro F _ _ O _ L s ϖ hL lam hlam A _ _ _ I V p e hnoe hfin he hp hstd
  obtain ⟨ε, hεs, hεa, hεF⟩ := hstd
  have hJ := hL.hyp.hJ
  have hϖ := hL.hyp.hϖ
  have hτ := hL.hyp.hτ
  have hτu := hL.hyp.hτu
  have htd := hL.loc.tauDiv
  let R : L.IntegralMatrix₂ → classicalSpace lam s Finset.univ →ₗ[O] classicalSpace lam s Finset.univ :=
    fun g => PolynomialRepresentationEntries.rhoL lam s Finset.univ hτ g
  have hR1 : R 1 = LinearMap.id := PolynomialRepresentationEntries.classicalTranslate_one lam s Finset.univ hτ hτu
  have hRm : ∀ g h : L.UniformiserPowerDetMonoid, R (g.1 * h.1) = (R h.1).comp (R g.1) := fun g h =>
    PolynomialRepresentationEntries.classicalTranslate_mul lam s Finset.univ hτ hτu g.1 h.1 (fun e' => PolynomialRepresentationEntries.upForm_det htd g e')
      (fun e' => PolynomialRepresentationEntries.upForm_det htd h e')
  let V' := PolynomialRepresentationEntries.extendedMonoidModule I lam s V ε hεs R hR1 hRm hεF
  have hact : ∀ (g : L.UniformiserPowerDetMonoid) x, ε (V'.act g x) = (ε x).comp (R g.1) := fun g x =>
    PolynomialRepresentationEntries.dAct_apply I lam s V ε hεs R g.1 x
  have hP : ∀ e', ∃ N : ℕ, L.τ e' L.ϖp ∣ ((p : ℕ) : O) ^ N := fun e' =>
    PolynomialRepresentationEntries.tau_dvd_p ϖ hL.dvr p e he hp _ (hτ e')
  refine ⟨V', LinearEquiv.refl A V.X, fun δ => PolynomialRepresentationEntries.uniformizerNormalizationFactor lam s δ.1, ?_, fun i x => Iff.rfl,
    fun δ => PolynomialRepresentationEntries.Dl_le_Mi_monoid δ.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨ε, fun g => R g.1, hεs, fun g x f => ?_, hεF, ?_⟩
    · exact LinearMap.congr_fun (PolynomialRepresentationEntries.dAct_apply I lam s V ε hεs R g.1 x) f
    intro g c f hf q
    have hf' : f = ⟨clFn lam s Finset.univ c, Submodule.subset_span ⟨c, rfl⟩⟩ := Subtype.ext hf
    subst hf'
    show (PolynomialRepresentationEntries.rhoL lam s Finset.univ hτ g.1 _).1 q = _
    rw [PolynomialRepresentationEntries.classicalTranslate_clFn, PolynomialRepresentationEntries.detUnitPartPower, ← prod_mul_distrib]
  · intro δ h x
    change PolynomialRepresentationEntries.dAct I lam s V ε hεs R δ.1 x = algebraMap O A (PolynomialRepresentationEntries.uniformizerNormalizationFactor lam s δ.1) • V.act δ x
    refine ε.injective (LinearMap.ext fun f => ?_)
    rw [PolynomialRepresentationEntries.dAct_apply, LinearMap.comp_apply, hεs, hεa]
    rw [show R δ.1 f = _ from PolynomialRepresentationEntries.classicalTranslate_eq_smul_clAct hJ hϖ hτ hτu htd lam hlam s (hL.low Finset.univ) δ.2 f,
      map_smul, Algebra.smul_def, Ideal.Quotient.mk_algebraMap]
    rfl
  · intro k δ k' hk hk'
    exact PolynomialRepresentationEntries.uniformizerNormalizationFactor_iwahori_biinvariant hτ hτu hJ hϖ htd lam s hk δ.2 hk'
  · exact PolynomialRepresentationEntries.uniformizerNormalizationFactor_one hτ hτu hJ hϖ htd lam s
  · intro δ
    exact PolynomialRepresentationEntries.uniformizerNormalizationFactor_dvd_pow lam s δ.1 _ hP
  · intro δ d k hδd hk
    show PolynomialRepresentationEntries.uniformizerNormalizationFactor lam s δ.1 = _
    rw [hδd]
    exact PolynomialRepresentationEntries.uniformizerNormalizationFactor_diagonal hτ hτu lam s d k hk
  · intro z h
    have hz : ∀ e' : (Finset.univ : Finset L.Emb), ∃ N : ℕ, L.τ e' z ^ L.m ∣ ((p : ℕ) : O) ^ N := by
      intro e'
      obtain ⟨k, hk⟩ := h
      obtain ⟨N, hN⟩ := hP e'
      refine ⟨N * k, ?_⟩
      have h1 : L.τ e' z ^ L.m ∣ L.τ e' L.ϖp ^ k := by
        have := map_dvd (L.τ e') hk
        rwa [det_diagonal, prod_const, card_univ, Fintype.card_fin, map_pow, map_pow] at this
      rw [pow_mul]
      exact h1.trans (pow_dvd_pow_of_dvd hN k)
    obtain ⟨N, hN⟩ := PolynomialRepresentationEntries.scalarMatrixEigenvalue_dvd_pow lam Finset.univ z ((p : ℕ) : O) hz
    refine ⟨PolynomialRepresentationEntries.scalarMatrixEigenvalue lam Finset.univ z, N, hN, fun x => ε.injective (LinearMap.ext fun f => ?_)⟩
    refine (LinearMap.congr_fun (PolynomialRepresentationEntries.dAct_apply I lam s V ε hεs R (diagonal fun _ => z) x) f).trans ?_
    refine Eq.trans ?_ (hεs _ x f).symm
    rw [LinearMap.comp_apply, show R (diagonal fun _ => z) f = _ from PolynomialRepresentationEntries.classicalTranslate_scalar lam s Finset.univ hτ z f, map_smul,
      Algebra.smul_def, Ideal.Quotient.mk_algebraMap]

end ChangeOfWeight
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.PolynomialMatrixFunction ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.LoSl
variable {F : Type} [Field F] [CharZero F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O}
variable (lam : L.Emb → Fin L.m → ℤ) (s : ℕ)

theorem upart_unit_pow (j : F →+* ℂ) (ϖ : O) (hϖ : (ϖ : F) ≠ 0) (hu : ¬ IsUnit ϖ) (x : O) (hx : IsUnit x)
    (n : ℤ) : j (((upart ϖ (x : F) ^ n : Oˣ) : O) : F) = j (x : F) ^ n := by
  obtain ⟨w, rfl⟩ := hx
  have h1 : upart ϖ ((w : O) : F) = w := by
    have := upart_eq hϖ hu w 0
    simpa using this
  rw [h1]
  have h2 : (((w ^ n : Oˣ) : O) : F) = ((Units.map (O.subtype : O →+* F).toMonoidHom w ^ n : Fˣ) : F) := by
    rw [← map_zpow]; rfl
  rw [h2, Units.val_zpow_eq_zpow_val, map_zpow₀]
  rfl

theorem tens_B (hCl : T.ClRelC) (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp)) (j : F →+* ℂ)
    (ρ : L.UniformiserPowerDetMonoid → classicalSpace lam s Finset.univ →ₗ[O] classicalSpace lam s Finset.univ)
    (hρ : ∀ (g : L.UniformiserPowerDetMonoid) (c : ∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) (f : classicalSpace lam s Finset.univ),
      f.1 = clFn lam s Finset.univ c → ∀ q : Pt L s Finset.univ, (ρ g f).1 q =
        ∏ e : (Finset.univ : Finset L.Emb), ((upart (L.τ e L.ϖp) ((L.τ e g.1.det : O) : F) ^ wDet (lam e) : Oˣ) : O) *
          minorMonomial (wMult (lam e)) (c e) ((L.τ e).mapMatrix g.1 * pointMatrixIntegral q e))
    (g : L.UniformiserPowerDetMonoid) (hg : IsUnit g.1.det) (hh : ↥(Finset.univ : Finset L.Emb) → GL (Fin L.m) ℂ)
    (hhg : ∀ e : (Finset.univ : Finset L.Emb), (j.comp O.subtype).mapMatrix ((L.τ e).mapMatrix g.1) = (hh e).val)
    {d : ℕ} (b : Module.Basis (Fin d) O (classicalSpace lam s Finset.univ)) (i : Fin d) :
    (fun X => (∏ e : (Finset.univ : Finset L.Emb), (hh e).val.det ^ wDet (lam e)) *
        extC lam s Finset.univ j (b i) (fun e => (hh e).val * X e)) =
      ∑ k, j (LinearMap.toMatrix b b (ρ g) k i : F) • extC lam s Finset.univ j (b k) := by
  set u : O := ∏ e : (Finset.univ : Finset L.Emb),
    ((upart (L.τ e L.ϖp) ((L.τ e g.1.det : O) : F) ^ wDet (lam e) : Oˣ) : O) with hu
  have hρ' : ∀ (c : ∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) (f : classicalSpace lam s Finset.univ),
      f.1 = clFn lam s Finset.univ c → ∀ q, (ρ g f).1 q =
        u * ∏ e : (Finset.univ : Finset L.Emb), minorMonomial (wMult (lam e)) (c e) ((L.τ e).mapMatrix g.1 * pointMatrixIntegral q e) := by
    intro c f hf q
    rw [hρ g c f hf q, Finset.prod_mul_distrib]
  have hju : j (u : F) = ∏ e : (Finset.univ : Finset L.Emb), (hh e).val.det ^ wDet (lam e) := by
    rw [hu]
    push_cast
    rw [map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hϖ : ((L.τ e L.ϖp : O) : F) ≠ 0 := fun h0 => hτ e (Subtype.ext h0)
    rw [upart_unit_pow j _ hϖ (hτu e) _ (hg.map (L.τ e)) (wDet (lam e)), ← hhg e]
    congr 1
    rw [← RingHom.map_det, ← RingHom.map_det]
    rfl
  funext X
  rw [Finset.sum_apply]
  have e1 := extC_act lam s Finset.univ hCl hτ j g.1 u (ρ g) hρ' (b i) X
  simp only [hhg] at e1
  rw [← hju, ← e1]
  have e2 : ρ g (b i) = ∑ k, LinearMap.toMatrix b b (ρ g) k i • b k := by
    simp only [LinearMap.toMatrix_apply]
    exact (b.sum_repr (ρ g (b i))).symm
  rw [e2, extC_sum lam s Finset.univ hCl hτ j]
  simp only [Pi.smul_apply, smul_eq_mul]
end ChangeOfWeight.LoSl
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.PolynomialMatrixFunction ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoCm ChangeOfWeight.LoFn

namespace ChangeOfWeight.LoSl

theorem core (hCl : T.ClRelC) (hPr : T.ProductIndependence) (hCx : T.IndependenceBaseChange)
    {E : Type} [Field E] [CharZero E] {O : Subring E} [IsLocalRing O] (LB : LocalDataAtP O) (s : ℕ) (ϖ : O)
    (hL : LocalHypotheses₂ LB s ϖ) (lam : LB.Emb → Fin LB.m → ℤ) {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A]
    (I : Ideal A) (V' : ProfiniteCoefficientModule A LB.UniformiserPowerDetMonoid) (hV : IsStdH LB s lam I V') (j : E →+* ℂ) {G : Type} [Group G]
    (Γ : Subgroup G) (h : ↥(Finset.univ : Finset LB.Emb) → G →* GL (Fin LB.m) ℂ) (gs : Γ → LB.UniformiserPowerDetMonoid)
    (hgs : ∀ γ (e : ↥(Finset.univ : Finset LB.Emb)) a b, j (LB.τ e ((gs γ).1 a b) : E) = (h e γ).val a b)
    (hdet : ∀ γ, IsUnit (gs γ).1.det) :
    ∃ (d : ℕ) (Wm : Γ →* Matrix (Fin d) (Fin d) O) (eV : V'.X ≃ₗ[A] (Fin d → A ⧸ I))
      (C : Matrix (Fin d) (∀ e, Fin (minorSpaceFinrank (fun e : ↥(Finset.univ : Finset LB.Emb) => lam e) e)) ℂ)
      (C' : Matrix (∀ e, Fin (minorSpaceFinrank (fun e : ↥(Finset.univ : Finset LB.Emb) => lam e) e)) (Fin d) ℂ),
      C * C' = 1 ∧ C' * C = 1 ∧
      (∀ γ : Γ, (j.comp O.subtype).mapMatrix (Wm γ) =
        C * tensorMinorMatrix (fun e : ↥(Finset.univ : Finset LB.Emb) => lam e) (fun e => h e γ) * C') ∧
      ∀ γ x, eV (V'.act (gs γ) x) = (Wm γ).map (algebraMap O (A ⧸ I)) *ᵥ eV x := by
  obtain ⟨ε, ρ, hεa, hεact, -, hρ⟩ := hV
  haveI := hL.pid
  obtain ⟨d, ⟨b⟩⟩ := ChangeOfWeight.StandardClassicalModule.basis_ex LB s lam Finset.univ
  set lamC : ↥(Finset.univ : Finset LB.Emb) → Fin LB.m → ℤ := fun e => lam e with hlamC
  have hτ := hL.hyp.hτ
  have hτu := hL.hyp.hτu
  set φ : Fin d → (↥(Finset.univ : Finset LB.Emb) → Matrix (Fin LB.m) (Fin LB.m) ℂ) → ℂ :=
    fun i => extC lam s Finset.univ j (b i) with hφd
  have hθ : LinearIndependent ℂ (theta lamC) :=
    hPr ℂ _ (fun _ => Matrix (Fin LB.m) (Fin LB.m) ℂ) (minorSpaceFinrank lamC)
      (fun e p => ((minorSpaceBasis (wMult (lamC e)) p : Wsp (wMult (lamC e))) : Matrix (Fin LB.m) (Fin LB.m) ℂ → ℂ))
      (fun e => (minorSpaceBasis _).linearIndependent.map' (Wsp _).subtype (Submodule.ker_subtype _))
  have hφ : LinearIndependent ℂ φ := by
    have hv : LinearIndependent O (fun i => ((b i : classicalSpace lam s Finset.univ) : PointFunctionSpace LB s Finset.univ O)) :=
      b.linearIndependent.map' (classicalSpace lam s Finset.univ).subtype (Submodule.ker_subtype _)
    have h1 := hCx E O ℂ j (Pt LB s Finset.univ) d _ hv
    refine LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ
      (fun q : Pt LB s Finset.univ => fun e => (j.comp O.subtype).mapMatrix (pointMatrixIntegral q e))) ?_
    have e : (⇑(LinearMap.funLeft ℂ ℂ
        (fun q : Pt LB s Finset.univ => fun e => (j.comp O.subtype).mapMatrix (pointMatrixIntegral q e))) ∘ φ) =
        fun i x => j (((b i : classicalSpace lam s Finset.univ) : PointFunctionSpace LB s Finset.univ O) x : E) := by
      funext i q
      exact extC_pt lam s Finset.univ j (b i) q
    rw [e]
    exact h1
  have h1 : ∀ i, φ i ∈ Submodule.span ℂ (Set.range (theta lamC)) := by
    intro i
    have e1 : φ i = ∑ c, j (ChangeOfWeight.PolynomialRepresentationEntries.classicalCoefficients lam s Finset.univ (b i) c : E) • minorMonomialProduct lamC c := by
      funext X
      simp only [hφd, extC, minorMonomialProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [e1]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (minorMonomialProduct_mem_span lamC c)
  have h2 : ∀ p, theta lamC p ∈ Submodule.span ℂ (Set.range φ) := by
    intro p
    refine (Submodule.span_le.2 ?_) (theta_mem lamC p)
    rintro _ ⟨c, rfl⟩
    set f0 : classicalSpace lam s Finset.univ := ⟨clFn lam s Finset.univ c, Submodule.subset_span ⟨c, rfl⟩⟩
    have e1 : minorMonomialProduct lamC c = extC lam s Finset.univ j f0 := by
      funext X
      rw [extC_clFn lam s Finset.univ hCl hτ j f0 c rfl]
      rfl
    have e2 : extC lam s Finset.univ j f0 = ∑ i, j (b.repr f0 i : E) • φ i := by
      funext X
      conv_lhs => rw [← b.sum_repr f0]
      rw [extC_sum lam s Finset.univ hCl hτ j]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφd]
    show minorMonomialProduct lamC c ∈ _
    rw [e1, e2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨C, C', hCC, hC'C, hint⟩ := chg_basis (theta lamC) φ hθ hφ h1 h2
  set jO : O →+* ℂ := j.comp O.subtype with hjO
  set Mt : Γ → Matrix (Fin d) (Fin d) O := fun γ => (LinearMap.toMatrix b b (ρ (gs γ)))ᵀ with hMt
  have hhg : ∀ γ (e : ↥(Finset.univ : Finset LB.Emb)),
      jO.mapMatrix ((LB.τ e).mapMatrix (gs γ).1) = (h e γ).val := by
    intro γ e
    ext a b'
    simp only [hjO, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply, Subring.coe_subtype]
    exact hgs γ e a b'
  have key : ∀ γ, jO.mapMatrix (Mt γ) = C * tensorMinorMatrix lamC (fun e => h e γ) * C' := by
    intro γ
    let T : ((↥(Finset.univ : Finset LB.Emb) → Matrix (Fin LB.m) (Fin LB.m) ℂ) → ℂ) →ₗ[ℂ]
        ((↥(Finset.univ : Finset LB.Emb) → Matrix (Fin LB.m) (Fin LB.m) ℂ) → ℂ) :=
      { toFun := fun F X => (∏ e : ↥(Finset.univ : Finset LB.Emb), (h e γ).val.det ^ wDet (lamC e)) *
          F (fun e => (h e γ).val * X e)
        map_add' := fun F F' => by funext X; simp only [Pi.add_apply, mul_add]
        map_smul' := fun c F => by funext X; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hA : ∀ p, T (theta lamC p) = ∑ q, tensorMinorMatrix lamC (fun e => h e γ) p q • theta lamC q := by
      intro p
      funext X
      show (∏ e : ↥(Finset.univ : Finset LB.Emb), (h e γ).val.det ^ wDet (lamC e)) *
        theta lamC p (fun e => (h e γ).val * X e) = _
      rw [theta_act]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hB : ∀ i, T (φ i) = ∑ k, (jO.mapMatrix (LinearMap.toMatrix b b (ρ (gs γ)))) k i • φ k := by
      intro i
      exact tens_B lam s hCl hτ hτu j ρ hρ (gs γ) (hdet γ) (fun e => h e γ) (hhg γ) b i
    have := hint T _ _ hA hB
    rw [← this, hMt]
    rfl
  have hinj : ∀ M M' : Matrix (Fin d) (Fin d) O, jO.mapMatrix M = jO.mapMatrix M' → M = M' := by
    intro M M' hM
    ext a b'
    have := congrFun (congrFun hM a) b'
    simp only [hjO, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply, Subring.coe_subtype] at this
    exact j.injective this
  have hent1 : (fun e => h e ((1 : Γ) : G)) = (1 : ↥(Finset.univ : Finset LB.Emb) → GL (Fin LB.m) ℂ) := by
    funext e; simp
  have hentm : ∀ γ γ' : Γ, (fun e => h e ((γ * γ' : Γ) : G)) = (fun e => h e γ) * (fun e => h e γ') := by
    intro γ γ'; funext e; simp
  let Wm : Γ →* Matrix (Fin d) (Fin d) O :=
    { toFun := Mt
      map_one' := hinj _ _ (by rw [key, hent1, tensorMinorMatrix_one, Matrix.mul_one, hCC, map_one])
      map_mul' := fun γ γ' => hinj _ _ (by
        rw [map_mul, key, key, key, hentm, tensorMinorMatrix_mul]
        calc C * (tensorMinorMatrix lamC (fun e => h e γ) * tensorMinorMatrix lamC (fun e => h e γ')) * C' =
            C * tensorMinorMatrix lamC (fun e => h e γ) * (C' * C) * tensorMinorMatrix lamC (fun e => h e γ') * C' := by
              rw [hC'C, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]) }
  let eV : V'.X ≃ₗ[A] (Fin d → A ⧸ I) :=
    { toFun := fun x i => ε x (b i)
      invFun := fun v => ε.symm (b.constr ℕ v)
      left_inv := fun x => by
        apply ε.injective
        rw [AddEquiv.apply_symm_apply]
        exact b.ext fun i => by rw [Module.Basis.constr_basis]
      right_inv := fun v => by
        funext i
        simp only [AddEquiv.apply_symm_apply, Module.Basis.constr_basis]
      map_add' := fun x y => by funext i; simp only [map_add, LinearMap.add_apply, Pi.add_apply]
      map_smul' := fun a x => by
        funext i
        simp only [hεa, Pi.smul_apply, RingHom.id_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq] }
  refine ⟨d, Wm, eV, C, C', hCC, hC'C, key, fun γ x => ?_⟩
  funext i
  show ε (V'.act (gs γ) x) (b i) = _
  rw [hεact]
  have e2 : ρ (gs γ) (b i) = ∑ k, LinearMap.toMatrix b b (ρ (gs γ)) k i • b k := by
    simp only [LinearMap.toMatrix_apply]
    exact (b.sum_repr (ρ (gs γ) (b i))).symm
  rw [e2, map_sum]
  simp only [map_smul, Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]
  rfl
end ChangeOfWeight.LoSl
end
end
