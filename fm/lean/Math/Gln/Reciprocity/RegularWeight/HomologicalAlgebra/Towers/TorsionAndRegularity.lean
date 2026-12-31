import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
section

open ChangeOfWeight Filter
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarTowerMapTorsion

def HomScal : Prop := ∀ (A Γ 𝒢 σ Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ)
  (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (c : A)
  (hf : ∀ δ v, LinearMap.lsmul A M.X c (M.act δ v) = M.act δ (LinearMap.lsmul A M.X c v))
  (h : ∀ i, M.F (id i) ≤ (M.F i).comap (LinearMap.lsmul A M.X c)) (j : ℕ) (x : (𝒳.cy P 𝒜 ℬ M).L U j),
  (𝒳.hom P 𝒜 ℬ (M := M) (N := M) (LinearMap.lsmul A M.X c) hf id monotone_id h).lm U j x = 𝒳.al σ c • x

theorem homScal (hLaw : T.TwLaw) : HomScal := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ M c hf h j x
  refine (hLaw (fun n => MvPolynomial σ (R n)) U).2.1 (𝒳.cy P 𝒜 ℬ M) _ (𝒳.al σ c) ?_ j x
  intro i
  refine ⟨le_refl i, Filter.Eventually.of_forall fun n q v => ?_⟩
  induction v using Submodule.Quotient.induction_on with
  | H v =>
    refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_smul _ _ _)
    show _ = 𝒳.al σ c n • ((𝒳.cy P 𝒜 ℬ M).tr n (le_refl i)).f q v.1
    rw [(𝒳.cy P 𝒜 ℬ M).tr_id n i q v.1]
    refine Subtype.ext (funext fun y => ?_)
    by_cases hy : 𝒜.fr.mem (Set.range y)
    · refine (if_pos hy).trans ?_
      refine Subtype.ext (funext fun g => ?_)
      have e : Submodule.mapQ (M.F (id i)) (M.F i) (LinearMap.lsmul A M.X c) (h i) = c • LinearMap.id := by
        ext w; simp
      show fm (𝒳.F n) (Submodule.mapQ (M.F (id i)) (M.F i) (LinearMap.lsmul A M.X c) (h i)) ((v.1.1 y).1 g) = _
      have key : ∀ f : IndS P (𝒳.F n) (M.q i), indA P (𝒳.F n) (M.q i) (MvPolynomial.C (𝒳.s n c)) f = 𝒳.s n c • f := by
        intro f
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
      rw [e]
      refine (𝒳.smul n _ c _).trans ?_
      exact (congrArg (fun f : IndS P (𝒳.F n) (M.q i) => f.1 g) (key _)).symm
    · refine (if_neg hy).trans ?_
      show 0 = 𝒳.al σ c n • v.1.1 y
      rw [v.1.2.2 y (Or.inl hy), smul_zero]

theorem nilQuo {A Δ : Type} [CommRing A] [Monoid Δ] (I : Ideal A) (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X)
    (h : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S) (hn : IsTopologicallyNilpotentOn I M) : IsTopologicallyNilpotentOn I (filteredQuotient₂ M S h) := by
  intro i
  obtain ⟨k, hk⟩ := hn i
  refine ⟨k, ?_⟩
  refine Submodule.smul_le.mpr fun r hr v _ => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨r • w, hk (Submodule.smul_mem_smul hr Submodule.mem_top), rfl⟩

theorem nilMod {A Δ : Type} [CommRing A] [Monoid Δ] (I : Ideal A) (M : ProfiniteCoefficientModule A Δ) (x : A) (hn : IsTopologicallyNilpotentOn I M) :
    IsTopologicallyNilpotentOn I (filteredQuotientSMul M x) := nilQuo I M _ _ hn

theorem nilMono {A Δ : Type} [CommRing A] [Monoid Δ] {I J : Ideal A} (M : ProfiniteCoefficientModule A Δ) (hJ : J ≤ I) (hn : IsTopologicallyNilpotentOn I M) :
    IsTopologicallyNilpotentOn J M := by
  intro i
  obtain ⟨k, hk⟩ := hn i
  exact ⟨k, le_trans (Submodule.smul_mono_left (Ideal.pow_right_mono hJ k)) hk⟩

theorem regPow {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (x : A) (hr : IsContinuouslyRegular M x) :
    ∀ k : ℕ, IsContinuouslyRegular M (x ^ k) := by
  intro k
  induction k with
  | zero => intro i; exact ⟨i, fun v hv => by simpa using hv⟩
  | succ k ih =>
    intro i
    obtain ⟨k1, hk1⟩ := ih i
    obtain ⟨k2, hk2⟩ := hr k1
    refine ⟨k2, fun v hv => hk1 v (hk2 _ ?_)⟩
    rw [smul_smul, ← pow_succ']
    exact hv

theorem tors (hOf : T.TwOf) (hLes : T.TowerLongExactSequence) (hLaw : T.TwLaw) (hS : HomScal)
    {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type)
    [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) (hB : 𝒳.HasBoundedCohomology P 𝒜 ℬ D)
    (M0 : ProfiniteCoefficientModule A P.Δ) (ϖ : A) (g : ∀ n, MvPolynomial σ (R n)) (D₀ : ℕ) (hN : IsTopologicallyNilpotentOn 𝒳.I M0)
    (hr : IsContinuouslyRegular M0 ϖ) (hvan : ∀ j < D₀, 𝒳.Van P 𝒜 ℬ j g) (x : (𝒳.cy P 𝒜 ℬ M0).L U D₀) (k : ℕ)
    (hx : 𝒳.al σ ϖ ^ k • x = 0) : g • x = 0 := by
  have h1 := hOf A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB
  have hN2 : IsTopologicallyNilpotentOn 𝒳.I (filteredQuotientSMul M0 (ϖ ^ k)) := nilMod _ _ _ hN
  obtain ⟨hBd0, -, hOn0, -, -, -⟩ := h1.1 M0 hN
  obtain ⟨hBd2, -, hOn2, -, -, hK2⟩ := h1.1 (filteredQuotientSMul M0 (ϖ ^ k)) hN2
  have hf : ∀ δ v, LinearMap.lsmul A M0.X (ϖ ^ k) (M0.act δ v) = M0.act δ (LinearMap.lsmul A M0.X (ϖ ^ k) v) :=
    fun δ v => by simp
  have hh : ∀ i, M0.F (id i) ≤ (M0.F i).comap (LinearMap.lsmul A M0.X (ϖ ^ k)) :=
    fun i v hv => (M0.F i).smul_mem (ϖ ^ k) hv
  have hh' : ∀ i, M0.F (id i) ≤ ((filteredQuotientSMul M0 (ϖ ^ k)).F i).comap
      (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A M0.X (ϖ ^ k)))) := fun i => Submodule.le_comap_map _ _
  have hses := h1.2.1 M0 M0 (filteredQuotientSMul M0 (ϖ ^ k)) (LinearMap.lsmul A M0.X (ϖ ^ k)) hf id monotone_id hh
    (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A M0.X (ϖ ^ k)))) (fun _ _ => rfl) id monotone_id hh' hN hN
    tendsto_id tendsto_id ?_ ?_
    (fun i => by
      obtain ⟨k', hk'⟩ := regPow M0 ϖ hr k i
      exact ⟨k', fun v hv => hk' v hv⟩)
    (fun i => ⟨i, le_rfl⟩)
  rotate_left
  · intro y
    exact Submodule.Quotient.mk_surjective _ y
  · intro y
    exact (Submodule.Quotient.mk_eq_zero _).trans LinearMap.mem_range
  obtain ⟨δ, hinj0, hex⟩ := hLes (fun n => MvPolynomial σ (R n)) U _ _ _ _ _ hses hBd0 hBd0 hBd2 hOn0 hOn0 hOn2
  have hfx0 := hS A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ M0 (ϖ ^ k) hf hh D₀ x
  have hfx : (𝒳.hom P 𝒜 ℬ (M := M0) (N := M0) (LinearMap.lsmul A M0.X (ϖ ^ k)) hf id monotone_id hh).lm U D₀ x = 0 := by
    rw [hfx0, map_pow, hx]
  cases D₀ with
  | zero =>
    have hx0 : x = 0 := hinj0 (by rw [hfx, map_zero])
    rw [hx0, smul_zero]
  | succ q =>
    have hmem : x ∈ LinearMap.ker ((𝒳.hom P 𝒜 ℬ (M := M0) (N := M0) (LinearMap.lsmul A M0.X (ϖ ^ k)) hf id
        monotone_id hh).lm U (q + 1)) := hfx
    rw [← (hex q).2.2] at hmem
    obtain ⟨y, rfl⟩ := hmem
    have hy : g • y = 0 := (hLaw (fun n => MvPolynomial σ (R n)) U).2.2.2.1 _ q g (hK2 q g (hvan q (Nat.lt_succ_self q))) y
    rw [← map_smul, hy, map_zero]

theorem regularityInDegreeSucc_of_homScalar (hS : T.TwLaw → HomScal) : T.RegularityInDegreeSucc := by
  intro hOf hLes hLaw hFin hReg hJ hDep hTF hNak A Γ 𝒢 σ Y' _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hB _ _ _ O _ _ _ _ _ M a ϖ v
    s Y k h e p D₀ w g R₀ hϖ hhk hp he hϖm hY hIm hNm hRs hFil hPow hmem hvan x hx
  have h1 := hOf A Γ 𝒢 σ Y' U R 𝒳 P 𝒜 ℬ D hB
  have hNI : IsTopologicallyNilpotentOn 𝒳.I M := nilMono M hIm hNm
  have hN1 : IsTopologicallyNilpotentOn 𝒳.I (filteredQuotientSMul M s) := nilMod _ _ _ hNI
  have hNm0 : IsTopologicallyNilpotentOn (IsLocalRing.maximalIdeal A) (filteredQuotientSMul (filteredQuotientSMul M s) Y) :=
    nilMod _ _ _ (nilMod _ _ _ hNm)
  have hN0 : IsTopologicallyNilpotentOn 𝒳.I (filteredQuotientSMul (filteredQuotientSMul M s) Y) := nilMono _ hIm hNm0
  obtain ⟨hBd1, -, -, -, -, hK1⟩ := h1.1 (filteredQuotientSMul M s) hN1
  obtain ⟨hBd0, -, -, -, hNil0, -⟩ := h1.1 (filteredQuotientSMul (filteredQuotientSMul M s) Y) hN0
  obtain ⟨δ, hδ⟩ := h1.2.2 M s (𝒳.th a (algebraMap O A (ϖ ^ h * v) * (1 + Y))) hNI hRs
    (fun i => Submodule.le_comap_map _ _)
  obtain ⟨x', rfl⟩ := ((hδ D₀).2.2 x).mpr hx
  obtain ⟨aW, dW, hinj, hW⟩ := (((hLaw (fun n => MvPolynomial σ (R n)) U).2.2.2.2.1 (𝒳.cy P 𝒜 ℬ (filteredQuotientSMul M s))
    (𝒳.th a (algebraMap O A (ϖ ^ h * v) * (1 + Y)))).2.2.2.2.2.2.2 hBd1).ex
  have hθa : 𝒳.th a (algebraMap O A (ϖ ^ h * v) * (1 + Y)) • aW D₀ x' = 0 := ((hW D₀).1 (aW D₀ x')).mp ⟨x', rfl⟩
  have hpA : (p : A) = algebraMap O A ϖ ^ e * ((Units.map (algebraMap O A).toMonoidHom w : Aˣ) : A) := by
    have := congrArg (algebraMap O A) hp
    rw [map_natCast, map_mul, map_pow] at this
    exact this
  obtain ⟨r, y, hy⟩ := (hFin hOf hLes hLaw hTF hNak hDep A Γ 𝒢 σ Y' U R 𝒳 P 𝒜 ℬ D hB (filteredQuotientSMul (filteredQuotientSMul M s) Y) a
    (algebraMap O A ϖ) 1 (Units.map (algebraMap O A).toMonoidHom w) k h e p [] hhk hpA he hϖm (by simp) hIm hNm0
    hFil).2 rfl D₀
  have hga : g • aW D₀ x' = 0 := by
    refine hReg hJ hLaw hDep (fun n => MvPolynomial σ (R n)) U O ((𝒳.al σ).comp (algebraMap O A)) R₀
      (𝒳.cy P 𝒜 ℬ (filteredQuotientSMul M s)) (𝒳.cy P 𝒜 ℬ (filteredQuotientSMul (filteredQuotientSMul M s) Y)) (𝒳.al σ Y) (fun _ => MvPolynomial.X a) g ϖ v k h D₀
      hPow hϖ hhk hBd1 hBd0 (hNil0 _ ?_) (fun n => hmem n) ?_ ?_ (aW D₀ x') ?_
    · exact nilMono _ ((Ideal.span_singleton_le_iff_mem _).mpr hϖm) hNm0
    · intro z k' hz
      exact tors hOf hLes hLaw (hS hLaw) U R 𝒳 P 𝒜 ℬ D hB _ (algebraMap O A ϖ) g D₀ hN0 hFil.2.1 hvan z k' hz
    · refine ⟨r, y, fun z => ?_⟩
      obtain ⟨c, z', hz⟩ := hy z
      refine ⟨fun b => (c b : O), z', ?_⟩
      rw [hz]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_natCast, Nat.cast_smul_eq_nsmul]
    · have hth : (fun _ => MvPolynomial.X a) - ((𝒳.al σ).comp (algebraMap O A)) (ϖ ^ h * v) * (1 + 𝒳.al σ Y) =
          𝒳.th a (algebraMap O A (ϖ ^ h * v) * (1 + Y)) := by
        simp only [PrimeToPFunctor.th, RingHom.comp_apply, map_mul, map_add, map_one]
      rw [hth]
      exact hθa
  have hgx : g • g • x' = 0 := by
    have hker : g • x' ∈ LinearMap.ker (aW D₀) := by rw [LinearMap.mem_ker, map_smul, hga]
    cases D₀ with
    | zero =>
      have h0 : g • x' = 0 := hinj (by rw [LinearMap.mem_ker.mp hker, map_zero])
      rw [h0, smul_zero]
    | succ q =>
      rw [← (hW q).2.2] at hker
      obtain ⟨z, hz⟩ := hker
      rw [← hz, ← map_smul, (hLaw (fun n => MvPolynomial σ (R n)) U).2.2.2.1 _ q g (hK1 q g (hvan q (Nat.lt_succ_self q))) z,
        map_zero]
  rw [pow_two, mul_smul, ← map_smul, ← map_smul, hgx, map_zero]

end ScalarTowerMapTorsion
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace WangSequenceScaling

theorem ptSurjAux (T T' H H' K : Type) [CommRing T] [CommRing T'] [AddCommGroup H] [Module T H] [AddCommGroup H']
    [Module T' H'] [Field K] (ψ : T →+* T') (ε : H ≃+ H') (ζ : T →+* K) (hψ : Function.Surjective ψ)
    (hε : ∀ t x, ε (t • x) = ψ t • ε x) (hH : ¬ ZeroAt (RingHom.ker ζ) H) :
    ∃ ζ' : T' →+* K, ζ'.comp ψ = ζ ∧ ¬ ZeroAt (RingHom.ker ζ') H' := by
  unfold ZeroAt at hH
  push Not at hH
  obtain ⟨x, hx⟩ := hH
  have hk : RingHom.ker ψ ≤ RingHom.ker ζ := by
    intro t ht
    rw [RingHom.mem_ker] at ht
    by_contra hne
    apply hx t hne
    apply ε.injective
    rw [hε, ht, zero_smul, map_zero]
  refine ⟨RingHom.liftOfSurjective ψ hψ ⟨ζ, hk⟩, ?_, ?_⟩
  · ext t
    exact RingHom.liftOfRightInverse_comp_apply ψ _ (Function.rightInverse_surjInv hψ) _ t
  · intro hZ
    obtain ⟨b', hb', hb'x⟩ := hZ (ε x)
    obtain ⟨b, rfl⟩ := hψ b'
    have hcomp : (RingHom.liftOfSurjective ψ hψ ⟨ζ, hk⟩) (ψ b) = ζ b :=
      RingHom.liftOfRightInverse_comp_apply ψ _ (Function.rightInverse_surjInv hψ) _ b
    apply hx b
    · intro hb
      apply hb'
      rw [RingHom.mem_ker, hcomp]
      exact hb
    · apply ε.injective
      rw [hε, hb'x, map_zero]

theorem wangScale {A : Type} [CommRing A] (z : Ideal A) [hz : z.IsPrime] (N N1 N2 : ℕ → Type) [∀ q, AddCommGroup (N q)]
    [∀ q, Module A (N q)] [∀ q, AddCommGroup (N1 q)] [∀ q, Module A (N1 q)] [∀ q, AddCommGroup (N2 q)]
    [∀ q, Module A (N2 q)] (θ c : A) (hc : c ∉ z) (h1 : Wang N N1 θ) (h2 : Wang N N2 (c * θ))
    (hZ : ∀ q, ZeroAt z (N1 q)) : ∀ q, ZeroAt z (N2 q) := by
  obtain ⟨a, d, ha0, hq⟩ := h1.ex
  obtain ⟨a', d', ha0', hq'⟩ := h2.ex
  have hker : ∀ q (v : N q), θ • v = 0 → ∃ b ∉ z, b • v = 0 := by
    intro q v hv
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp (((hq q).1 v).2 hv)
    obtain ⟨b, hb, hby⟩ := hZ q y
    exact ⟨b, hb, by rw [← map_smul, hby, map_zero]⟩
  have hcok : ∀ q (v : N q), ∃ b ∉ z, ∃ w : N q, b • v = θ • w := by
    intro q v
    obtain ⟨b, hb, hbv⟩ := hZ (q + 1) (d q v)
    exact ⟨b, hb, ((hq q).2.1 (b • v)).1 (by rw [map_smul, hbv])⟩
  have hmul : ∀ b b', b ∉ z → b' ∉ z → b * b' ∉ z := fun b b' hb hb' h => (hz.mem_or_mem h).elim hb hb'
  intro q y
  obtain ⟨b1, hb1, hb1y⟩ : ∃ b ∉ z, b • a' q y = 0 := by
    have h0 : (c * θ) • a' q y = 0 := ((hq' q).1 _).1 (LinearMap.mem_range.mpr ⟨y, rfl⟩)
    obtain ⟨b, hb, hbv⟩ := hker q (c • a' q y) (by rw [← mul_smul, mul_comm θ c]; exact h0)
    exact ⟨b * c, hmul _ _ hb hc, by rw [mul_smul]; exact hbv⟩
  have hy : a' q (b1 • y) = 0 := by rw [map_smul]; exact hb1y
  cases q with
  | zero => exact ⟨b1, hb1, ha0' (by rw [hy, map_zero])⟩
  | succ p =>
    have hmem : b1 • y ∈ LinearMap.range (d' p) := by rw [(hq' p).2.2]; exact LinearMap.mem_ker.mpr hy
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hmem
    obtain ⟨b2, hb2, w, hw⟩ := hcok p v
    refine ⟨c * b2 * b1, hmul _ _ (hmul _ _ hc hb2) hb1, ?_⟩
    have h3 : d' p ((c * b2) • v) = 0 := ((hq' p).2.1 _).2 ⟨w, by rw [mul_smul, hw, mul_smul]⟩
    rw [mul_smul, ← hv, ← map_smul]
    exact h3

end WangSequenceScaling
end Classicality
end
end
section

open ChangeOfWeight

noncomputable section
namespace Classicality
namespace ConeAnnihilationLevelZero

theorem smul_cohomology_eq_zero {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j : ℕ) (s : S) (h : ∀ v : C.X j, s • v = 0) (y : ComplexCohomology C j) :
    s • y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    have hv : s • v = 0 := Subtype.ext (h v.1)
    show s • (Submodule.Quotient.mk v : C.H j) = 0
    rw [← Submodule.Quotient.mk_smul, hv, Submodule.Quotient.mk_zero]

theorem killCone {S : Type} [CommRing S] (C : NonnegCochainComplex S) (φ : NonnegCochainMap C C) (j : ℕ) (s : S) (h : ∀ v : C.X j, s • v = 0)
    (h' : ∀ v : C.X (j - 1), s • v = 0) (v : (C.cone φ).X j) : s • v = 0 := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext (h a) ?_
  cases j with
  | zero => rfl
  | succ k => exact h' b

theorem levelZero {S M : Type} [CommRing S] [AddCommGroup M] [Module S M] (c c' X u w : S) (k : ℕ) (hc : c = w * c')
    (hu : IsUnit u) (y : M) (hθ : (c * X - u) • y = 0) (hw : w ^ k • y = 0) : y = 0 := by
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow u (c * X) k
  have h1 : (c * X) ^ k • y = 0 := by
    rw [show (c * X) ^ k = (c' * X) ^ k * w ^ k by rw [hc]; ring, mul_smul, hw, smul_zero]
  have h0 : (u - c * X) • y = 0 := by
    rw [show u - c * X = -1 * (c * X - u) by ring, mul_smul, hθ, smul_zero]
  have h2 : (u ^ k - (c * X) ^ k) • y = 0 := by
    rw [hq, mul_comm, mul_smul, h0, smul_zero]
  have h3 : u ^ k • y = 0 := by
    rw [show u ^ k = (u ^ k - (c * X) ^ k) + (c * X) ^ k by ring, add_smul, h2, h1, add_zero]
  exact (hu.pow k).smul_eq_zero.mp h3

end ConeAnnihilationLevelZero
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace PowerSeriesTowerLimit
def Lim : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (R₀ : ∀ n, Subring (R n)) (T T₀ : ComplexTower₂ R) (Y : ∀ n, R n) (P : ComplexTower₂.Pow U R₀ T T₀ Y) (q : ℕ),
  ∃ E : ℕ → T.L U q → T₀.L U q, (∀ l (c : ∀ n, R n) x, (∀ n, c n ∈ R₀ n) → E l (c • x) = c • E l x) ∧
    (∀ l x, E (l + 1) (Y • x) = E l x) ∧ (∀ x, (∀ l, E l x = 0) → x = 0) ∧ (∀ x, E 0 x = P.e0.lm U q x) ∧
    ∀ y, ∃ x, P.e0.lm U q x = y
end PowerSeriesTowerLimit
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace VariableChangeKernelCokernel
section
variable {S M M₀ : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup M₀] [Module S M₀]
  (z : Ideal S) (Y ν : S) (K : Set S) (E : ℕ → M → M₀) (e0 : M →ₗ[S] M₀)

theorem kerPart (hlin : ∀ l c x, c ∈ K → E l (c • x) = c • E l x) (hsh : ∀ l x, E (l + 1) (Y • x) = E l x)
    (hinj : ∀ x, (∀ l, E l x = 0) → x = 0) (hE0 : ∀ x, E 0 x = e0 x) (hY : ∀ y : M₀, Y • y = 0)
    (hν : ν ∈ K) (hYz : Y ∈ z) (hdec : ∀ b : S, ∃ b₀ b₁ : S, b₀ ∈ K ∧ b = b₀ + Y * b₁)
    (hnak : ∀ h : ℕ → M₀, ν • h 0 = 0 → (∀ l, ν • h (l + 1) = h l) → ∃ b ∉ z, ∀ l, b • h l = 0)
    (w : M) (hw : (Y - ν) • w = 0) : ∃ b ∉ z, b • w = 0 := by
  have hYw : Y • w = ν • w := by rw [sub_smul, sub_eq_zero] at hw; exact hw
  obtain ⟨b, hb, hk⟩ := hnak (fun l => E l w) (by
      show ν • E 0 w = 0
      rw [hE0, ← map_smul, ← hYw, map_smul, hY]) (fun l => by
      show ν • E (l + 1) w = E l w
      rw [← hlin _ _ _ hν, ← hYw, hsh])
  obtain ⟨b₀, b₁, hb₀, rfl⟩ := hdec b
  refine ⟨b₀, fun h => hb (z.add_mem h (z.mul_mem_right _ hYz)), hinj _ fun l => ?_⟩
  have := hk l
  rw [add_smul, mul_smul, hY, add_zero] at this
  rw [hlin _ _ _ hb₀]
  exact this

theorem killPart (hlin : ∀ l c x, c ∈ K → E l (c • x) = c • E l x) (hinj : ∀ x, (∀ l, E l x = 0) → x = 0)
    (hY : ∀ y : M₀, Y • y = 0) (hYz : Y ∈ z) (hdec : ∀ b : S, ∃ b₀ b₁ : S, b₀ ∈ K ∧ b = b₀ + Y * b₁)
    (b : S) (hb : b ∉ z) (hk : ∀ y : M₀, b • y = 0) : ∃ b ∉ z, ∀ x : M, b • x = 0 := by
  obtain ⟨b₀, b₁, hb₀, rfl⟩ := hdec b
  refine ⟨b₀, fun h => hb (z.add_mem h (z.mul_mem_right _ hYz)), fun x => hinj _ fun l => ?_⟩
  have := hk (E l x)
  rw [add_smul, mul_smul, hY, add_zero] at this
  rw [hlin _ _ _ hb₀]
  exact this

theorem zeroAt_quotient_of_surjective (hY : ∀ y : M₀, Y • y = 0) (hs : ∀ y, ∃ x, e0 x = y)
    (h : ∀ x : M, ∃ b ∉ z, ∃ w, b • x = (Y - ν) • w) :
    ZeroAt z (M₀ ⧸ (Ideal.span {ν} • ⊤ : Submodule S M₀)) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨b, hb, w, hw⟩ := h x
    refine ⟨b, hb, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← map_smul, hw, map_smul, sub_smul, hY, zero_sub,
      ← neg_smul, neg_smul, ← smul_neg]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ν) Submodule.mem_top
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}
theorem smul_cohomology_eq_zero_of_smul_eq_zero {S : Type} [CommRing S] (C : NonnegCochainComplex S) (b : S) (j : ℕ) (h : ∀ v : C.X j, b • v = 0) (x : C.H j) : b • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    rw [← Submodule.Quotient.mk_smul]
    have : b • a = 0 := Subtype.ext (h a.1)
    rw [this, Submodule.Quotient.mk_zero]
theorem kil_of_pow {R₀ : ∀ n, Subring (R n)} {T T₀ : ComplexTower₂ R} {Y : ∀ n, R n} (P : ComplexTower₂.Pow U R₀ T T₀ Y) (j : ℕ) : T₀.KillsCohomology₂ U j Y :=
  fun i => (P.zero i).mono fun n hn x => smul_cohomology_eq_zero_of_smul_eq_zero _ _ j (hn j) x
end

theorem powerSeriesConeNonvanishing_of_limit (hLim : PowerSeriesTowerLimit.Lim) : Classicality.T.PowerSeriesConeNonvanishing := by
  intro hLaw hDep hNak R _ U A _ _ α R₀ T T₀ Y ν u u' θ p e q z hz hP hTB hT0B hν hpz hYz hνz huu hdec hKil hFin
  obtain ⟨P⟩ := hP
  obtain ⟨a, d, ha0, hW⟩ := (((hLaw R U).2.2.2.2.1 T θ).2.2.2.2.2.2.2 hTB).ex
  have hk := (hLaw R U).2.2.2.1
  have hθ : ∀ j (x : T.L U j), θ • x = (u * (Y - ν)) • x := fun j x => by
    have := hk T j _ (hKil j) x
    rwa [sub_smul, sub_eq_zero] at this
  have hY0 : ∀ j (y : T₀.L U j), Y • y = 0 := fun j y => hk T₀ j Y (kil_of_pow P j) y
  have hpe : ((p : ∀ n, R n) ^ e) ∉ z := fun h => hpz (hz.mem_of_pow_mem _ h)
  have hker : ∀ j (v : T.L U j), θ • v = 0 → ∃ b ∉ z, b • v = 0 := by
    intro j v hv
    obtain ⟨E, hlin, hsh, hinj, hE0, hs⟩ := hLim R U R₀ T T₀ Y P j
    obtain ⟨b, hb, hbv⟩ := kerPart z Y ν {c | ∀ n, c n ∈ R₀ n} E (P.e0.lm U j) hlin hsh hinj hE0 (hY0 j) hν hYz hdec
      (fun h h0 hl => (hNak A _ α p z hpz (T₀.L U j) (hFin j)).2.2.2 ν hνz h h0 hl) ((p : ∀ n, R n) ^ e • v) (by
        rw [← huu, smul_smul, show (Y - ν) * (u * u') = u' * (u * (Y - ν)) by ring, mul_smul, ← hθ, hv, smul_zero])
    exact ⟨b * (p : ∀ n, R n) ^ e, fun h => (hz.mem_or_mem h).elim hb hpe, by rw [mul_smul]; exact hbv⟩
  obtain ⟨E, hlin, hsh, hinj, hE0, hs⟩ := hLim R U R₀ T T₀ Y P q
  have hN := hNak A _ α p z hpz (T₀.L U q) (hFin q)
  refine ⟨fun x => ?_, ⟨fun hC => hN.2.1 ν hνz (zeroAt_quotient_of_surjective z Y ν (P.e0.lm U q) (hY0 q) hs fun x => ?_), fun h0 x => ?_⟩⟩
  · obtain ⟨b, hb, hbx⟩ := hker 0 (a 0 x) (((hW 0).1 _).1 ⟨x, rfl⟩)
    exact ⟨b, hb, ha0 (by rw [map_smul, hbx, map_zero])⟩
  · obtain ⟨b, hb, hbx⟩ := hC (d q x)
    obtain ⟨w, hw⟩ := ((hW q).2.1 _).1 (show d q (b • x) = 0 by rw [map_smul, hbx])
    exact ⟨b, hb, u • w, by rw [hw, hθ, smul_smul, mul_comm u]⟩
  · obtain ⟨b, hb, hbk⟩ := hN.1 h0
    obtain ⟨b₀, hb₀, hk0⟩ := killPart z Y {c | ∀ n, c n ∈ R₀ n} E hlin hinj (hY0 q) hYz hdec b hb hbk
    obtain ⟨b', hb', hb'x⟩ := hker (q + 1) (a (q + 1) x) (((hW (q + 1)).1 _).1 ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ : b' • x ∈ LinearMap.range (d q) := by
      rw [(hW q).2.2, LinearMap.mem_ker, map_smul, hb'x]
    exact ⟨b₀ * b', fun h => (hz.mem_or_mem h).elim hb₀ hb', by rw [mul_smul, ← hy, ← map_smul, hk0, map_zero]⟩
end VariableChangeKernelCokernel
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PermutationSumKernel
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
theorem perm_sum {W : Type} [AddCommMonoid W] (a : σ) (k : 𝒢) (hk : k ∈ P.K) (G : P.Δ → W)
    (hG : ∀ x ∈ P.rep a, ∀ y : P.Δ, (x : 𝒢)⁻¹ * y ∈ P.K → G y = G x) :
    ∑ x ∈ P.rep a, G (⟨k, P.le k hk⟩ * x) = ∑ x ∈ P.rep a, G x := by
  have key : ∀ x ∈ P.rep a, ∃! y, y ∈ P.rep a ∧ (y : 𝒢)⁻¹ * (k * x) ∈ P.K := fun x hx => by
    obtain ⟨k₁, h₁, k₂, h₂, e⟩ := P.dc a x hx
    have := P.uniq a (k * k₁) (mul_mem hk h₁)
    refine (existsUnique_congr fun y => and_congr_right fun _ => ?_).1 this
    rw [e, show (y : 𝒢)⁻¹ * (k * (k₁ * P.t a * k₂)) = (y : 𝒢)⁻¹ * (k * k₁ * P.t a) * k₂ by group]
    exact (Subgroup.mul_mem_cancel_right _ h₂).symm
  choose! s hs using fun x hx => (key x hx).exists
  have inj : ∀ x ∈ P.rep a, ∀ x' ∈ P.rep a, s x = s x' → x = x' := fun x hx x' hx' e => by
    obtain ⟨k₁, h₁, k₂, h₂, e₁⟩ := P.dc a x hx
    refine (P.uniq a k₁ h₁).unique ⟨hx, ?_⟩ ⟨hx', ?_⟩
    · rw [e₁, show (k₁ * P.t a * k₂ : 𝒢)⁻¹ * (k₁ * P.t a) = k₂⁻¹ by group]; exact inv_mem h₂
    · have h := mul_mem (inv_mem (hs x' hx').2) (hs x hx).2
      rw [e, show ((s x' : 𝒢)⁻¹ * (k * x'))⁻¹ * ((s x' : 𝒢)⁻¹ * (k * x)) = (x' : 𝒢)⁻¹ * x by group, e₁] at h
      rw [show (x' : 𝒢)⁻¹ * (k₁ * P.t a) = (x' : 𝒢)⁻¹ * (k₁ * P.t a * k₂) * k₂⁻¹ by group]
      exact mul_mem h (inv_mem h₂)
  exact Finset.sum_bij (fun x _ => s x) (fun x hx => (hs x hx).1) inj
    (fun y hy => Finset.surj_on_of_inj_on_of_card_le (fun x _ => s x) (fun x hx => (hs x hx).1)
      (fun x x' hx hx' e => inj x hx x' hx' e) le_rfl y hy |>.imp fun x ⟨hx, e⟩ => ⟨hx, e.symm⟩) fun x hx =>
    hG (s x) (hs x hx).1 _ (hs x hx).2
structure Kern (a : σ) (M' M : FiniteCoefficientModule A P.Δ) (J : Set P.Δ) (φ : P.Δ → M'.X →ₗ[A] M.X) : Prop where
  rep : ∀ x ∈ P.rep a, x ∈ J
  jr : ∀ x ∈ J, ∀ δ, x * δ ∈ J
  l : ∀ x ∈ J, ∀ δ, M.act δ ∘ₗ φ x = φ (δ * x)
  r : ∀ x ∈ J, ∀ δ, φ x ∘ₗ M'.act δ = φ (x * δ)
variable {P} {a : σ} {M' M : FiniteCoefficientModule A P.Δ} {J : Set P.Δ} {φ : P.Δ → M'.X →ₗ[A] M.X}
theorem Kern.coset (h : Kern P a M' M J φ) (f : IndS P F M') (g : 𝒢) (x y : P.Δ) (hx : x ∈ J) (hxy : (x : 𝒢)⁻¹ * y ∈ P.K) :
    fm F (φ y) (f.1 (g * y)) = fm F (φ x) (f.1 (g * x)) := by
  have e : y = x * ⟨_, P.le _ hxy⟩ := Subtype.ext (by simp)
  rw [← f.2 _ hxy (g * x), functorMap_comp₂, h.r x hx, ← e]; congr 2; group
def Kern.op (h : Kern P a M' M J φ) : IndS P F M' →ₗ[R] IndS P F M where
  toFun f := ⟨fun g => ∑ x ∈ P.rep a, fm F (φ x) (f.1 (g * x)), fun k hk g => by
    beta_reduce
    rw [map_sum, ← perm_sum P a k hk (fun x => fm F (φ x) (f.1 (g * x))) fun x hx y hy => h.coset F f g x y (h.rep x hx) hy]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [functorMap_comp₂, h.l x (h.rep x hx), mul_assoc]; rfl⟩
  map_add' f f' := Subtype.ext (funext fun g => by simp [Finset.sum_add_distrib])
  map_smul' c f := Subtype.ext (funext fun g => by simp [Finset.smul_sum])
theorem Kern.op_comm (h : Kern P a M' M J φ) (b : σ) (f : IndS P F M') :
    h.op F (indU P F M' b f) = indU P F M b (h.op F f) := by
  refine Subtype.ext (funext fun g => ?_)
  have h1 : (h.op F (indU P F M' b f)).1 g =
      ∑ z : P.rep a × P.rep b, fm F (φ ((z.1 : P.Δ) * z.2)) (f.1 (g * ((z.1 : P.Δ) * z.2 : P.Δ))) := by
    show ∑ x ∈ P.rep a, fm F (φ x) (∑ y ∈ P.rep b, fm F (M'.act y) (f.1 (g * x * y))) = _
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [functorMap_comp₂, h.r x (h.rep x x.2), mul_assoc]; rfl
  have h2 : (indU P F M b (h.op F f)).1 g =
      ∑ z : P.rep b × P.rep a, fm F (φ ((z.1 : P.Δ) * z.2)) (f.1 (g * ((z.1 : P.Δ) * z.2 : P.Δ))) := by
    show ∑ x ∈ P.rep b, fm F (M.act x) (∑ y ∈ P.rep a, fm F (φ y) (f.1 (g * x * y))) = _
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [functorMap_comp₂, h.l y (h.rep y y.2), mul_assoc]; rfl
  obtain ⟨e, he⟩ := P.comm a b
  rw [h1, h2]
  exact Fintype.sum_equiv e _ _ fun z => (h.coset F f g _ _ (h.jr _ (h.rep _ z.1.2) _) (he z)).symm
def Kern.hom (h : Kern P a M' M J φ) : indRep P F M' ⟶ indRep P F M := Rep.ofHom
  ⟨indLin (h.op F) (h.op_comm F), fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show ∑ x ∈ P.rep a, fm F (φ x) ((F.obj _).ρ γ (f.1 (P.ι γ⁻¹ * (g * x)))) =
      (F.obj _).ρ γ (∑ x ∈ P.rep a, fm F (φ x) (f.1 (P.ι γ⁻¹ * g * x)))
    rw [map_sum]; exact Finset.sum_congr rfl fun x _ => by rw [functorMap_rho, mul_assoc])⟩
theorem X_smul (b : σ) (f : Ind P F M) (g : 𝒢) :
    ((MvPolynomial.X b : MvPolynomial σ R) • f).1 g = ∑ x ∈ P.rep b, fm F (M.act x) (f.1 (g * x)) := by
  show (indA P F M (MvPolynomial.X b) f).1 g = _
  rw [indA_X]; rfl
theorem C_smul (r : R) (f : Ind P F M) (g : 𝒢) :
    ((MvPolynomial.C r : MvPolynomial σ R) • f).1 g = r • f.1 g := by
  show (indA P F M (MvPolynomial.C r) f).1 g = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
end
end PermutationSumKernel
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UniformiserDivisibility₂
section
variable {A Δ : Type} [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (ϖ : A) (k : ℕ)
def DivisibleElements : Set Δ := {x | ∀ v ∈ S, ∃ w, M.act x v = ϖ ^ k • w}
theorem eq_of_pow_smul_eq_of_torsionFree (tf : ∀ v : M.X, ϖ • v = 0 → v = 0) (k : ℕ) (v w : M.X) (h : ϖ ^ k • v = ϖ ^ k • w) : v = w := by
  rw [← sub_eq_zero, ← smul_sub] at h
  rw [← sub_eq_zero]
  generalize v - w = u at h
  induction k generalizing u with
  | zero => simpa using h
  | succ k ih => rw [pow_succ, mul_smul] at h; exact tf _ (ih _ h)
theorem reg_pow (h : IsContinuouslyRegular M ϖ) (k : ℕ) : IsContinuouslyRegular M (ϖ ^ k) := by
  induction k with
  | zero => exact fun i => ⟨i, fun v hv => by simpa using hv⟩
  | succ k ih =>
    intro i
    obtain ⟨j, hj⟩ := h i
    obtain ⟨j', hj'⟩ := ih j
    exact ⟨j', fun v hv => hj v (hj' _ (by rwa [← mul_smul, ← pow_succ]))⟩
theorem exists_psi (tf : ∀ v : M.X, ϖ • v = 0 → v = 0) (h : IsContinuouslyRegular M ϖ) : ∃ τ : ℕ → ℕ, Monotone τ ∧ ∃ ψ : Δ → S →ₗ[A] M.X,
    (∀ x i (v : S), v.1 ∈ M.F (τ i) → ψ x v ∈ M.F i) ∧ ∀ x ∈ DivisibleElements M S ϖ k, ∀ v : S, ϖ ^ k • ψ x v = M.act x v := by
  have hr := reg_pow M ϖ h k
  have : ∀ x, ∃ ψ : S →ₗ[A] M.X, (x ∉ DivisibleElements M S ϖ k → ψ = 0) ∧ (x ∈ DivisibleElements M S ϖ k → ∀ v : S, ϖ ^ k • ψ v = M.act x v) := fun x => by
    by_cases hx : x ∈ DivisibleElements M S ϖ k
    · choose w hw using fun v : S => hx v.1 v.2
      refine ⟨{ toFun := w, map_add' := fun u v => ?_, map_smul' := fun c v => ?_ }, fun h => absurd hx h, fun _ v => (hw v).symm⟩
      · apply eq_of_pow_smul_eq_of_torsionFree M ϖ tf k
        rw [smul_add, ← hw, ← hw, ← hw]; simp
      · apply eq_of_pow_smul_eq_of_torsionFree M ϖ tf k
        rw [smul_comm, ← hw, ← hw]; simp
    · exact ⟨0, fun _ => rfl, fun h => absurd h hx⟩
  choose ψ h0 hψ using this
  refine ⟨fun i => Nat.find (hr i), fun i i' hi => Nat.find_min' _ fun v hv => M.anti hi (Nat.find_spec (hr i') v hv), ψ, ?_, hψ⟩
  intro x i v hv
  by_cases hx : x ∈ DivisibleElements M S ϖ k
  · refine Nat.find_spec (hr i) _ ?_
    rw [hψ x hx]; exact M.stab _ _ _ hv
  · rw [h0 x hx]; exact zero_mem _
end
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (S : Submodule A M.X) (hS : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S)
  (ϖ : A) (k : ℕ) (a : σ)
theorem kern (tf : ∀ v : M.X, ϖ • v = 0 → v = 0) (ha : ∀ v ∈ S, ∃ w, M.act (P.t a) v = ϖ ^ k • w) (ψ : P.Δ → S →ₗ[A] M.X)
    (hψ : ∀ x ∈ DivisibleElements M S ϖ k, ∀ v : S, ϖ ^ k • ψ x v = M.act x v) (i i' : ℕ)
    (h : ∀ x, (filteredSubmodule₂ M S hS).F i' ≤ (M.F i).comap (ψ x)) :
    PermutationSumKernel.Kern P a ((filteredSubmodule₂ M S hS).q i') (M.q i) (DivisibleElements M S ϖ k) fun x => Submodule.mapQ _ _ (ψ x) (h x) := by
  have jr : ∀ x ∈ DivisibleElements M S ϖ k, ∀ δ, x * δ ∈ DivisibleElements M S ϖ k := fun x hx δ v hv => by
    rw [map_mul]; exact hx _ (hS δ v hv)
  have jl : ∀ x ∈ DivisibleElements M S ϖ k, ∀ δ, δ * x ∈ DivisibleElements M S ϖ k := fun x hx δ v hv => by
    obtain ⟨w, hw⟩ := hx v hv
    exact ⟨M.act δ w, by rw [map_mul, Module.End.mul_apply, hw, map_smul]⟩
  refine ⟨fun x hx => ?_, jr, fun x hx δ => ?_, fun x hx δ => ?_⟩
  · obtain ⟨k₁, h₁, k₂, h₂, e⟩ := P.dc a x hx
    have : x = ⟨k₁, P.le _ h₁⟩ * P.t a * ⟨k₂, P.le _ h₂⟩ := Subtype.ext e
    rw [this]
    exact jr _ (jl _ ha _) _
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun (v : S) => congrArg Submodule.Quotient.mk ?_)
    show M.act δ (ψ x v) = ψ (δ * x) v
    apply eq_of_pow_smul_eq_of_torsionFree M ϖ tf k
    rw [← map_smul, hψ x hx, hψ _ (jl x hx δ), map_mul]; rfl
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun (v : S) => congrArg Submodule.Quotient.mk ?_)
    show ψ x ⟨M.act δ v.1, hS δ _ v.2⟩ = ψ (x * δ) v
    apply eq_of_pow_smul_eq_of_torsionFree M ϖ tf k
    rw [hψ x hx, hψ _ (jr x hx δ), map_mul]; rfl
theorem smul_coefficientChangeMap_comp_eq {T : Type} [CommRing T] {N N₁ N₂ N' : Rep.{0} T Γ} (v : N ⟶ N₁) (u : N₁ ⟶ N') (v' : N ⟶ N₂) (u' : N₂ ⟶ N') (t c : T)
    (h : ∀ f, t • u.hom (v.hom f) = c • u'.hom (v'.hom f)) (j x) :
    t • (coefficientChangeMap 𝒜 ℬ u).f j ((coefficientChangeMap 𝒜 ℬ v).f j x) = c • (coefficientChangeMap 𝒜 ℬ u').f j ((coefficientChangeMap 𝒜 ℬ v').f j x) := by
  refine Subtype.ext (funext fun y => ?_)
  show t • (if 𝒜.fr.mem (Set.range y) then u.hom (if 𝒜.fr.mem (Set.range y) then v.hom (x.1 y) else 0) else 0) =
    c • (if 𝒜.fr.mem (Set.range y) then u'.hom (if 𝒜.fr.mem (Set.range y) then v'.hom (x.1 y) else 0) else 0)
  split_ifs
  · exact h _
  · rw [smul_zero, smul_zero]
theorem exists_hom (tf : ∀ v : M.X, ϖ • v = 0 → v = 0) (hr : IsContinuouslyRegular M ϖ) (ha : ∀ v ∈ S, ∃ w, M.act (P.t a) v = ϖ ^ k • w) (hF) :
    ∃ Ψ : (𝒳.cy P 𝒜 ℬ (filteredSubmodule₂ M S hS)).Hom (𝒳.cy P 𝒜 ℬ M), ∀ i, ∃ (i' : ℕ) (h₁ : i ≤ i') (h₂ : Ψ.σ i ≤ i'), ∀ n j x,
      (MvPolynomial.X a : MvPolynomial σ (R n)) •
        ((𝒳.hom P 𝒜 ℬ (M := filteredSubmodule₂ M S hS) (N := M) S.subtype (fun _ _ => rfl) id monotone_id hF).f n i).f j
          (((𝒳.cy P 𝒜 ℬ (filteredSubmodule₂ M S hS)).tr n h₁).f j x) =
        𝒳.al σ ϖ n ^ k • (Ψ.f n i).f j (((𝒳.cy P 𝒜 ℬ (filteredSubmodule₂ M S hS)).tr n h₂).f j x) := by
  obtain ⟨τ, hτ, ψ, hc, hψ⟩ := exists_psi M S ϖ k tf hr
  have K := fun i => kern P M S hS ϖ k a tf ha ψ hψ i (τ i) fun x v hv => hc x i v hv
  refine ⟨⟨τ, hτ, fun n i => coefficientChangeMap 𝒜 ℬ ((K i).hom (𝒳.F n)), fun n i i' hi j v => Subtype.ext (funext fun y => ?_)⟩,
    fun i => ⟨max i (τ i), le_max_left _ _, le_max_right _ _, fun n j x => smul_coefficientChangeMap_comp_eq 𝒜 ℬ _ _ _ _ _ _ (fun f => ?_) j x⟩⟩
  · by_cases hy : 𝒜.fr.mem (Set.range y)
    · refine (if_pos hy).trans (Eq.trans ?_ (if_pos hy).symm)
      refine (congrArg _ (if_pos hy)).trans (Eq.trans ?_ (congrArg _ (if_pos hy)).symm)
      refine Subtype.ext (funext fun g => ?_)
      refine Eq.trans ?_ (map_sum (fm (𝒳.F n) (quotientTransition M hi).1) _ (P.rep a)).symm
      refine Finset.sum_congr rfl fun x _ => (functorMap_comp₂ _ _ _ _).trans (Eq.trans ?_ (functorMap_comp₂ _ _ _ _).symm)
      congr 2
      exact Submodule.linearMap_qext _ rfl
    · exact (if_neg hy).trans (if_neg hy).symm
  · have e : 𝒳.al σ ϖ n ^ k = MvPolynomial.C (𝒳.s n (ϖ ^ k)) := by rw [map_pow, map_pow]; rfl
    rw [e]
    refine Subtype.ext (funext fun g => ?_)
    refine (PermutationSumKernel.X_smul _ _ _ _).trans (Eq.trans ?_ (PermutationSumKernel.C_smul _ _ _ _).symm)
    refine Eq.trans ?_ (𝒳.smul n (M.q i).X _ _)
    refine Eq.trans ?_ (map_sum (fm (𝒳.F n) _) _ (P.rep a)).symm
    refine Finset.sum_congr rfl fun z hz => ?_
    refine ((congrArg _ (functorMap_comp₂ _ _ _ _)).trans (functorMap_comp₂ _ _ _ _)).trans
      (Eq.trans ?_ ((congrArg _ (functorMap_comp₂ _ _ _ _)).trans (functorMap_comp₂ _ _ _ _)).symm)
    congr 2
    refine Submodule.linearMap_qext _ (LinearMap.ext fun (v : S) => ?_)
    exact congrArg Submodule.Quotient.mk (hψ z ((K i).rep z hz) v).symm
end
end UniformiserDivisibility₂
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace NonTorsionGenerization

theorem isNoeth {T : Type} [CommRing T] (I : Ideal T) (N : Type) [AddCommGroup N] [Module T N]
    (hI : IsNoetherianRing (T ⧸ I)) (hN : Module.Finite T N) (hk : ∀ a ∈ I, ∀ v : N, a • v = 0) :
    IsNoetherian T N := by
  have ht : Module.IsTorsionBySet T N I := fun v a => hk a a.2 v
  letI : Module (T ⧸ I) N := ht.module
  have : IsScalarTower T (T ⧸ I) N := ht.isScalarTower
  have : Module.Finite (T ⧸ I) N := Module.Finite.of_restrictScalars_finite T (T ⧸ I) N
  have hQ : IsNoetherian (T ⧸ I) N := isNoetherian_of_isNoetherianRing_of_finite _ _
  let lift : Submodule T N → Submodule (T ⧸ I) N := fun p =>
    { carrier := p
      add_mem' := p.add_mem
      zero_mem' := p.zero_mem
      smul_mem' := by
        intro c x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        have e : (Ideal.Quotient.mk I a) • x = a • x := Module.IsTorsionBySet.mk_smul ht a x
        rw [e]
        exact p.smul_mem a hx }
  rw [← monotone_stabilizes_iff_noetherian] at hQ ⊢
  intro f
  obtain ⟨n, hn⟩ := hQ ⟨fun k => lift (f k), fun a b hab x hx => f.monotone hab hx⟩
  refine ⟨n, fun m hm => ?_⟩
  have h : lift (f n) = lift (f m) := hn m hm
  ext x
  exact Iff.of_eq (congrArg (fun p : Submodule (T ⧸ I) N => x ∈ p) h)

theorem oneNot {T : Type} [CommRing T] (z : Ideal T) [hz : z.IsPrime] : (1 : T) ∉ z :=
  (Ideal.ne_top_iff_one z).mp hz.ne_top

theorem mulNot {T : Type} [CommRing T] (z : Ideal T) [hz : z.IsPrime] {a b : T} (ha : a ∉ z) (hb : b ∉ z) :
    a * b ∉ z := fun h => (hz.mem_or_mem h).elim ha hb

theorem regPow {T : Type} [CommRing T] (z : Ideal T) [z.IsPrime] (s : T) (M : Type) [AddCommGroup M] [Module T M]
    (h : RegAt z s M) : ∀ (n : ℕ) (u : M), s ^ n • u = 0 → ∃ c ∉ z, c • u = 0 := by
  intro n
  induction n with
  | zero => intro u hu; exact ⟨1, oneNot z, by simpa using hu⟩
  | succ n ih =>
    intro u hu
    obtain ⟨c, hc, hcu⟩ := h (s ^ n • u) (by rw [smul_smul, ← pow_succ']; exact hu)
    obtain ⟨c', hc', hcu'⟩ := ih (c • u) (by rw [smul_comm]; exact hcu)
    exact ⟨c' * c, mulNot z hc' hc, by rw [mul_smul]; exact hcu'⟩

def tS {T : Type} [CommRing T] (z : Ideal T) [z.IsPrime] (s : T) : Submonoid T where
  carrier := {c | ∃ b ∉ z, ∃ e : ℕ, c = b * s ^ e}
  one_mem' := ⟨1, oneNot z, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨b, hb, e, rfl⟩ ⟨b', hb', e', rfl⟩
    exact ⟨b * b', mulNot z hb hb', e + e', by ring⟩

theorem notTorsGen {T : Type} [CommRing T] (z : Ideal T) [z.IsPrime] (s : T) (M : Type) [AddCommGroup M]
    [Module T M] (h : ¬ TorsAt z s M) : ∃ q : Ideal T, q.IsPrime ∧ q ≤ z ∧ s ∉ q ∧ ¬ ZeroAt q M := by
  simp only [TorsAt] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  let J : Ideal T := LinearMap.ker (LinearMap.toSpanSingleton T M x)
  have hJ : ∀ a, a ∈ J ↔ a • x = 0 := fun a => by simp [J]
  have hd : Disjoint (J : Set T) (tS z s) := by
    rw [Set.disjoint_left]
    rintro c hc ⟨b, hb, e, rfl⟩
    exact hx b hb e ((hJ _).mp hc)
  obtain ⟨q, hq, hJq, hqd⟩ := Ideal.exists_le_prime_disjoint J (tS z s) hd
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · intro a ha
    by_contra haz
    exact Set.disjoint_left.mp hqd ha ⟨a, haz, 0, by simp⟩
  · intro hsq
    exact Set.disjoint_left.mp hqd hsq ⟨1, oneNot z, 1, by simp⟩
  · intro hz
    obtain ⟨b, hb, hbx⟩ := hz x
    exact hb (hJq ((hJ b).mpr hbx))

end NonTorsionGenerization
end Classicality
end
end
