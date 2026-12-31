import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BandProperties

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open FormsAsCovers.Period FormsAsCovers.Close Filter NumberField
open FormsAsCovers.Tests (Cox RegularFrom)
open Grand (HasField Fld frank Arith thetaCode Chain)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair IsGauss IsChains)
open FormsAsCovers.Infinity.True (IsFamily)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)
open GaussianFoundations.Integers (Realisation)
open RamanujanBound (Axes BigLength)

variable {n N : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero N] {Y Z : Flow}

theorem isFactor_plain {P ι : Type} [Divisors P] {pr : P → Pair n} {B : Boxes (Fld n) Y ι} {𝒯} {D : Base B (total P) 𝒯} {S : Finset (Place (Fld n))} (h : IsFamily pr) (rank : 2 ≤ frank n)
    (level : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal) (e : D.z = leg pr ∧ D.z' = leg' pr) (plain : ∀ ψ ∈ 𝒯, IsPlain (pr · |>.det) (Plain.trace ψ) (D.band ψ)) : IsFactor N D S pr := by
  refine ⟨h, ⟨places h rank, fun 𝔭 m => exists_good (level 𝔭 m), fun G => ?_, fun {ψ} m => ?_⟩, fun 𝔭 => congr($(e.1) 𝔭 ⊓ $(e.2) 𝔭)⟩
  · rw [e.1, e.2]; exact (on_legs h rank G).imp_right And.left
  obtain ⟨C, pos, le⟩ := Plain.exists_bandOrder_le (m := Graph.base n) (plain ψ m).1 (plain ψ m).2
  refine ⟨2 * C, by positivity, fun p (q : 0 < D.band ψ p) => by_contra fun no => ?_⟩
  have := ((plain ψ m).eq p ((Graph.z_eq_of_fieldAnomaly (pr p).first).trans p.2)).trans_le <| le _ (pr p).det_fixed (D.band ψ p / (2 * C)) (by positivity) fun σ ne =>
    (le_div_iff₀' (by positivity)).2 <| le_of_not_ge fun l => no ⟨_, subset_closure ne, by rwa [Y.pos_real, neg_neg]⟩
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
  linarith [mul_pos pos q]

variable {L : Lin} [World L] [Arith L] {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ}
  {α : Place (Fld n) → Fin (frank n) → ℂ} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

theorem exists_density (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n) (tame : Tests.Cusp.IsTame N φ)
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) : ∀ᶠ bad : Finset (Place (Fld n)) in atTop,
    ∀ ⦃Y⦄ ⦃M : GaussianFoundations.Integers.Cover (thetaCode L) Y⦄ ⦃Γ : LanglandsGroupTheory.Labels M (Fld n)⦄ ⦃q : flow Λ →ₜ* flow Γ⦄, Fast.IsRestriction q → Y.Lie →
    ∀ ⦃L' : Lin⦄ [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] ⦃ρ : Realisation M L'⦄ ⦃P' : Type⦄ [Divisors P'] ⦃Fr' c'⦄
      (X' : Summit.Cover.Bands (P := P') (n := Graph.base n) ρ Γ bad Fr' c') ⦃U : _ → ℝ → ℝ⦄, (∀ ψ ∈ X'.profiles, IsPlateau ψ (U ψ)) → IsChains c' →
    ∀ ⦃P₀ P : Type⦄ [Divisors P₀] [Divisors P] ⦃Y₀ : Flow⦄ ⦃c₀ : P₀ → _⦄ ⦃c : P → Grand.Chain (Graph.base n)⦄ [HasPlainBands c] ⦃τ₀ : P₀ → (Y₀ → ℝ) →ₗ[ℝ] ℝ⦄ ⦃ℓ ℓ'⦄, IsChains c → IsChains c' →
      (∀ 𝔭, InClass c₀ (Summit.Cover.leg c₀ 𝔭) (Graph.step 𝔭, 0)) → IsAbove c₀ c ℓ →
      IsAbove c₀ c' ℓ' → Summit.Cover.Lies c₀ τ₀ → Summit.Cover.HasThetaClasses c₀ τ₀ →
    ∀ ⦃l : List ((P → Pair n) × ℂ)⦄ ⦃m⦄, (∀ x ∈ l, IsFamily x.1 ∧ ∀ p, (x.1 p).det = c p) → l.length ≤ m → ∀ (d d' : ℕ) [NeZero d], ∃ 𝓤 ⊆ polar c₀, 𝓤.Countable ∧ ∀ᶠ T in theories P d,
    ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 d} {R : Type} [Ring R] [Algebra ℚ R]
      [BigLength R] [Module ℝ G] {K : Cox 𝔸 P} (reg : RegularFrom 𝔸 0) {A' : Type} [Ring A'] {F : Tests.Filtration (convex P') d' A'} {O : Over 𝒜} {z z' : G}
      {β : Acts F (fast c') (slow c') O K z z'} {𝓡} (A : Language.Rich (O.axes 𝔸)), K.sheaves reg R = T → A.nef = K.nef → Both c c' c₀ 𝓤 ℓ ℓ' β 𝓡 →
    ∃ X : Finer.Cover R β A 𝓡 ((FormsAsCovers.Cover.boxes (n := Graph.base n) ρ Γ).only X'.legs) X'.profiles, X.Uses c X'.order X'.base.fibre U ∧
      ∀ V tied ⦃a χ⦄, (K.sheaves reg R).IsTest (fun _ => True) a χ → X'.legs.Nonempty ∧ ∃ g, Continuous g ∧ IsSolution (recurrence ramanujan m) Fr bad (g ∘ q) ∧
        ∀ J, ∀ ψ ∈ X'.profiles, ∀ s, Window (1 / 32) s ψ →
          (X.system (V := V) tied).Has reg J ψ (factorTestProduct N φ l (Summit.Cover.special c J.1.prime) s (K.sheaves reg R) χ) (∫ y, ψ y * g y) := by
  have few := Ideal.finite_factors (I := .span {(N : 𝓞 (Fld n))}) (by simp [NeZero.ne])
  filter_upwards [FormsAsCovers.Cover.exists_solution (n := Graph.base n) (Fast.isOrdinary (n := Graph.base n) abs (FormsAsCovers.Cover.isTrue_base true)) frob, eventually_ge_atTop few.toFinset]
    with bad sol big Y M Γ q res lie L' _ _ _ ρ P' _ Fr' c' X' U plateau chains P₀ P _ _ Y₀ c₀ c _ τ₀ ℓ ℓ' k k' k₀ above above' lies thetas l m h le d d' _
  have level : ∀ 𝔭 ∉ bad, ↑N ∉ 𝔭.asIdeal := fun 𝔭 => mt fun m => big (by simpa using m)
  have := X'.countable.2
  obtain ⟨_, D, _, plain, 𝓤, sub, countable, cover⟩ := exists_cover k k₀ above above' lies thetas (X'.toGraphs.lies k'.fixed) X'.thetas X'.supply X'.obeys X'.flat (fun {J φ ψ} a b div => by
    rw [← Fast.integral_band_eq φ, ← Fast.integral_band_eq ψ]
    exact Fast.Divides.mass_le div J.1.stable.regular (J.1.pos.trans_le <| MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ => sub_nonneg.2 inf_le_left) J.1.stable.regular.integrable <|
      (J.1.stable.regular.nonneg.and (FormsAsCovers.Cover.exists_crossings ρ).choose_spec.1.regular.nonneg).mono fun v l => sub_le_self _ (le_inf l.1 (mul_nonneg J.1.depth_pos.le l.2)))
      (Fast.within_band_of_profile a).profile (Fast.within_band_of_profile b).profile) d' plateau chains
  refine ⟨𝓤, sub, countable, ?_⟩
  filter_upwards [eventually_theories_of_rich cover, eventually_obeys (n := n) (D := D) tame satake (fun x m => by
    obtain rfl := funext (h x m).2
    exact isFactor_plain (h x m).1 rank level (plain.imp_right And.left) plain.2.2) le d] with T cover obeys G B S _ _ _ _ _ 𝒜 _ 𝔸 R _ _ _ _ K reg A' _ F O z z' β 𝓡 A eq nef both
  subst eq
  obtain ⟨X, e, on⟩ := cover (R := R) A rfl nef both
  refine ⟨X, e, fun V tied a χ test => ?_⟩
  obtain ⟨t, rules, recurs, has⟩ := (on V tied).rules (obeys test) fun J => X'.good J J.2
  obtain ⟨u, loc, extend, density⟩ := FormsAsCovers.Cover.exists_extend rules X'.enough
  refine (sol res lie (FormsAsCovers.Cover.group_eq_fixing (n := Graph.base n) abs (FormsAsCovers.Cover.isTrue_base true) res).1 ρ (recurrence ramanujan m) loc <|
    (Subtype.val_injective.tendsto_cofinite.eventually recurs).mono fun _ => extend _ _).imp_right (.imp fun g k => ⟨k.1.1, k.2, fun J ψ m s w => ?_⟩)
  simpa only [(density g k.1).2 J trivial ψ m s w, Base.special, plain.1, plain.2.1] using! has s J ψ m

end FormsAsCovers.Summit.Fibres.Finer
