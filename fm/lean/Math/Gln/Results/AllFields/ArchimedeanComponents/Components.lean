import Gln.Results.AllFields.ArchimedeanComponents.LocalTheory
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.TemperedInfinitePlace

set_option autoImplicit false

open NumberField Matrix MeasureTheory NumberField.InfinitePlace.Completion
open scoped InnerProductSpace ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open AutomorphicRepresentation (Rep HasExponentRealPart)
open RamanujanSelberg (infinitePlaceEmbedding RationalTimesCentre)
variable {F : Type} [Field F] [NumberField F] {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {τ : F →+* ℂ}
  {rc : (Set (GL (Fin n) 𝕜 → ℂ) → Prop) → Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ) → Prop}

theorem component (s : Steps) (c : St_component) (pos : 0 < n) (k : Standard rc) {π : Rep F n} (W : π.W = ⊥) {j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n}
    (one : ∃! μ : Measure (RamanujanSelberg.G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (RamanujanSelberg.G F n) _ μ)
    (g : (∃ σ, Spans σ j π.V) ∧ ∃ R i, Unitarised j π.V R i ∧
      ∀ μ : Measure (RamanujanSelberg.G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ → SMulInvariantMeasure (RamanujanSelberg.G F n) _ μ → ∃ κ : ℂ, κ ≠ 0 ∧
        ∀ φ ∈ π.V, ∀ ψ ∈ π.V, ∀ g, ∫ y, φ (y.out⁻¹ * j g) * star (ψ y.out⁻¹) ∂μ = κ * ⟪i ψ, R.ρ g (i φ)⟫_ℂ)
    (at' : ∀ a, π.RecAt τ a ↔ rc (π.Receives j) a) (ram : ∃ a, π.RecAt τ a ∧ HasExponentRealPart a 0) : ∃ σ, Component rc π j σ ∧ WeaklyRegular σ := by
  obtain ⟨⟨σ, sp⟩, R, i, u, pet⟩ := g
  obtain ⟨uq, co, rv⟩ := c 𝕜 n pos _ j π.V R i σ u sp
  have rv (M) : π.Receives j M ↔ Receives σ M := by
    refine Iff.trans ?_ (rv M)
    simp only [Rep.Receives, W, Submodule.mem_bot, sub_eq_zero, ne_eq]
  have par (a) : π.RecAt τ a ↔ rc (Receives σ) a := by rw [at', funext fun M => propext (rv M)]
  obtain ⟨a₀, r₀, p₀⟩ := ram
  have w : WeaklyRegular σ := ((agree s pos k σ a₀ ((par _).1 r₀)).out 1 8).1 p₀
  refine ⟨σ, ⟨uq, ⟨one, fun μ p iv T T' t t' => ?_⟩, rv, par, fun a r p hp => (agree s pos k σ a ((par _).1 r) _ (List.mem_of_getElem? (i := 7) rfl) _ hp).1 w⟩, w⟩
  obtain ⟨κ, κ0, e⟩ := pet μ p iv
  obtain ⟨x, hx⟩ := co T T' t t'
  refine ⟨κ * x, ?_, fun u hu v hv g => by rw [e _ (t u hu).1 _ (t' v hv).1, hx u hu v hv, mul_assoc]⟩
  rintro rfl z v hv
  have := hx v hv v hv 1
  rw [(mul_eq_zero.1 z).resolve_left κ0, zero_mul, R.one] at this
  exact u.inj _ (t v hv).1 (inner_self_eq_zero.1 this)

theorem exists_iso (h : ¬ ComplexEmbedding.IsReal τ) : ∃! e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : F, e (algebraMap F _ y) = τ y := by
  have hw : (InfinitePlace.mk τ).IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 (mt InfinitePlace.isReal_mk_iff.1 h)
  have c := AutomorphicRepComparison.TemperedInfinitePlace.cont_r hw
  have v (y : F) : ringEquivComplexOfIsComplex hw (algebraMap F _ y) = (InfinitePlace.mk τ).embedding y := extensionEmbedding_coe _ _
  refine existsUnique_of_exists_of_unique ?_ fun e e' a b => ?_
  · rcases InfinitePlace.embedding_mk_eq τ with q | q
    · exact ⟨_, c, fun y => by rw [v, q]⟩
    · exact ⟨(ringEquivComplexOfIsComplex hw).trans starRingAut, Complex.continuous_conj.comp c, fun y => by
        rw [RingEquiv.trans_apply, v, q]
        exact Complex.conj_conj _⟩
  · have no {e e' : (InfinitePlace.mk τ).Completion ≃+* ℂ} (a : ∀ y : F, e (algebraMap F _ y) = τ y) (b : ∀ y : F, e' (algebraMap F _ y) = τ y)
        (q : ∀ x, e'.symm x = e.symm (conj x)) : False := h (RingHom.ext fun y => by
      have := congrArg e (q (τ y))
      rw [e.apply_symm_apply, (e'.symm_apply_eq).2 (b y).symm, a] at this
      exact this.symm)
    rcases AutomorphicRepComparison.TemperedInfinitePlace.cplx hw e a.1 with rfl | p <;> rcases AutomorphicRepComparison.TemperedInfinitePlace.cplx hw e' b.1 with rfl | q
    · rfl
    · exact (no a.2 b.2 q).elim
    · exact (no b.2 a.2 p).elim
    · exact RingEquiv.symm_bijective.1 (RingEquiv.ext fun x => (p x).trans (q x).symm)

theorem join (s : Steps) (c : St_component) (g : St_global) (k : St_standard)
    (ram : ∀ n (π : Rep F n) τ, π.Cuspidal → π.Unitary → ∃ a, π.RecAt τ a ∧ HasExponentRealPart a 0) (ex : ∀ n, 0 < n → ∃ π : Rep F n, π.Cuspidal ∧ π.Unitary) : Result F := by
  intro n τ pos
  obtain ⟨π₀, c₀, u₀⟩ := ex n pos
  refine ⟨ex n pos, fun h => ?_, fun h => ?_⟩
  · have hw : (InfinitePlace.mk τ).IsReal := InfinitePlace.isReal_mk_iff.2 h
    have k := (k F n τ pos).1 h
    have a (e) (π : Rep F n) (x : π.Cuspidal) (y : π.Unitary) := component s c pos k x.2.1 (g F n π x y).1 (((g F n π x y).2 _).1 e)
      (fun a => ⟨fun r => r.1 e, fun r => ⟨fun e' => by rwa [(AutomorphicRepComparison.TemperedInfinitePlace.real_unique hw e').trans (AutomorphicRepComparison.TemperedInfinitePlace.real_unique hw e).symm], fun e' => (AutomorphicRepComparison.TemperedInfinitePlace.no_C hw e').elim⟩⟩) (ram n π τ x y)
    exact ⟨localTheory s pos k ((a (ringEquivRealOfIsReal hw) π₀ c₀ u₀).imp fun _ => And.right), ⟨ringEquivRealOfIsReal hw⟩, fun e π x y => (a e π x y).imp fun _ => And.left⟩
  · have hw : (InfinitePlace.mk τ).IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 (mt InfinitePlace.isReal_mk_iff.1 h)
    have k := (k F n τ pos).2 h
    have u := exists_iso h
    have a (e : (InfinitePlace.mk τ).Completion ≃+* ℂ) (π : Rep F n) (p : Continuous e) (q) (x : π.Cuspidal) (y : π.Unitary) :=
      component s c pos k x.2.1 (g F n π x y).1 (((g F n π x y).2 _).2 e p)
      (fun a => ⟨fun r => r.2 e p q, fun r => ⟨fun e' => (AutomorphicRepComparison.TemperedInfinitePlace.no_R hw e').elim, fun e' p' q' => by rwa [u.unique ⟨p', q'⟩ ⟨p, q⟩]⟩⟩) (ram n π τ x y)
    obtain ⟨e, p, q⟩ := u.exists
    exact ⟨localTheory s pos k ((a e π₀ p q c₀ u₀).imp fun _ => And.right), ⟨e, p, q⟩, fun e π p q x y => (a e π p q x y).imp fun _ => And.left⟩

end MainClauses.ArithmeticGeometry.Infinity
