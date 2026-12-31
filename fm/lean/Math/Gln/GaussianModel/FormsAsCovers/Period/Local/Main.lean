import Gln.GaussianModel.FormsAsCovers.Period.Local.Saturation
import Gln.GaussianModel.FormsAsCovers.Period.Main

namespace FormsAsCovers.Period.Local
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp FormsAsCovers.Close NumberField Filter Space
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph Meets)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)

theorem localises {F P P' ι : Type} [Field F] [NumberField F] {Z : Flow} {B : Boxes F Z ι} {Y : Space P} {𝒯} (D : Base B Y 𝒯) {i : P' → P} {T T' ρ χ χ₀ a b}
    (h : ∀ 𝔭, Embeds i T T' (D.z 𝔭) ρ χ χ₀) (t : T'.IsTest (fun _ => True) a χ) (t₀ : T.IsTest (fun _ => True) b χ₀) : D.Localises i T T' ρ χ χ₀ :=
  have k {𝔭 M} (l : T.LiesOn (D.special 𝔭) M) : T.LiesOn (D.z 𝔭) M := l.mono fun _ _ => min_le_left ..
  { restricts 𝔭 := let r := (h 𝔭).restricts; ⟨r.div, fun e a c => r.ext e (k a) (k c), fun l => r.liesOn (k l), fun d l => r.twist d (k l)⟩
    kills 𝔭 _ _ l := (h 𝔭).kills (k l)
    cone 𝔭 _ _ e l := (h 𝔭).cone e (k l)
    mass 𝔭 := ⟨1, zero_le_one, fun _ l => by rw [(h 𝔭).mass (k l), one_mul]⟩
    isTest := ⟨a, t⟩
    total := ⟨b, t₀⟩
    euler l := (h _).euler (k l) }

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] [Graph.IsGauss (Fld n)] (𝕂 : Type) [GaussianFoundations.Laurent.OpField 𝕂] [Algebra ℚ 𝕂]

section
variable {P ι : Type} {d : ℕ} [Meets d P] {Ω : Set P} {x : P → Pair n} {Z : Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} {S : Finset (Place (Fld n))}
  {D : Base B (total P) 𝒯} (h : D.LiesOver N Ω S x) (primes : AreFibres Ω D.z) (big : ∃ U : P → ℝ, IsConvex U ∧ 0 < volume (U ⊔ 0))
include h primes big

theorem forLarge {Q : Sheaves P × Sheaves Ω → Prop} (q : ∀ᶠ T in (total P).rich ×ˢ (space Ω).rich, Q T) : ForLarge 𝕂 P fun T H =>
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R], ∃ T' ρ χ, Q (T.whole.sheaves H R, T') ∧ D.Localises Subtype.val (T.whole.sheaves H R) T' ρ χ euler ∧
      (∃ b, HasSummands (T.whole.sheaves H R) b) ∧ ∀ 𝔭 ∉ S, T'.HasAngles (D.special 𝔭 ∘ Subtype.val) := by
  have legs (𝔭) : ∀ᶠ T in (space Ω).rich, 𝔭 ∉ S → ∃ u v, D.special 𝔭 ∘ Subtype.val = (u ⊔ 0) ⊓ (v ⊔ 0) ∧
      (-u ∈ T.Nef ∧ -u ⊔ 0 ∈ T.Nef ∧ u ∈ T.Nef) ∧ (-v ∈ T.Nef ∧ -v ⊔ 0 ∈ T.Nef ∧ v ∈ T.Nef) ∧ (u ⊔ 0) ⊓ (v ⊔ 0) ∈ T.Div := eventually_imp_distrib_left.2 fun o => by
    obtain ⟨G, rfl⟩ := h.good 𝔭 o
    obtain ⟨⟨a, b⟩, u, e, c, f⟩ := G.flat h.places
    have k {u} (a : u ∈ (space Ω).Convex) (b : -u ∈ (space Ω).Convex) :=
      (eventually_nef b).and ((eventually_nef ((space Ω).sup_mem b (zero_mem _))).and (eventually_nef a))
    exact ((k a b).and ((k c f).and (eventually_div (inf_div (sup_div (mem_div a) (zero_mem _)) (sup_div (mem_div c) (zero_mem _)))))).mono fun _ k =>
      ⟨_, _, by rw [h.special G, sup_eq_left.2 (G.nonneg h.places).1, ← e], k⟩
  refine (primes.forLarge big.choose_spec.1 big.choose_spec.2 (q.and ((eventually_countable_forall.2 legs).prod_inr _))).mono fun T H ⟨F, k⟩ R _ _ _ => ?_
  obtain ⟨⟨q, legs⟩, ρ, e⟩ := k R
  refine ⟨_, ρ, _, q, localises D e (Cox.isTest_chi ..) (Cox.isTest_chi ..), exists_hasSummands .., fun 𝔭 o => ?_⟩
  obtain ⟨u, v, e, a, b, c⟩ := legs 𝔭 o
  rw [e]; exact Cox.IsLeg.hasAngles a b c

theorem frequently (ex : Stage.Exist 𝕂 P) (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] : ∃ᶠ T in (total P).rich ×ˢ (space Ω).rich,
    ∃ (X : ℕ → Stage 𝕂 P) (big : _) (H : _), T.1 = (Stage.tower X big).whole.sheaves H R ∧
      (∃ ρ χ, D.Localises Subtype.val ((Stage.tower X big).whole.sheaves H R) T.2 ρ χ euler) ∧ (∃ b, HasSummands T.1 b) ∧
        ∀ 𝔭 ∉ S, T.2.HasAngles (D.special 𝔭 ∘ Subtype.val) := fun q =>
  let ⟨X, b, H, k⟩ := (forLarge 𝕂 h primes big q).exists ex
  let ⟨_, ρ, χ, q, l, s⟩ := k R
  q ⟨X, b, H, rfl, ⟨ρ, χ, l⟩, s⟩

end

variable {L L' : Lin} [World L] [GaussianFoundations.Sheaves L] [GaussianFoundations.Places L] [GaussianFoundations.Integers.Large L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L']
  {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} {W : GaussianFoundations.Integers.Cover Θ Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {div : Place (Fld n) → L.Div}
  {Fr : DegOne (Fld n) → flow Λ} {α : Place (Fld n) → Fin (frank n) → ℂ} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

theorem main (tame : IsTame N φ) (ord : Fast.IsOrdinary Λ div) (frob : AreFrobenius Λ Fr) (C : GaussianFoundations.Integers.Realisation W L')
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) : ∀ᶠ S : Finset (Place (Fld n)) in atTop,
    ∀ ⦃Y : Flow⦄ (q : (flow Λ).Hom Y) ⦃A 𝒯⦄, Y.Lie → IsDenseProfileMonoid 𝒯 → Countable 𝒯 → ((Fast.boxes Λ C div).map q).Enough S A 𝒯 → A.Countable → (∀ J ∈ A, J.prime ∉ S) →
    ∀ ⦃P : Type⦄ ⦃d : ℕ⦄ [Meets d P] ⦃Ω : Set P⦄ ⦃x : P → Pair n⦄ (D : Base ((Fast.boxes Λ C div).map q) (total P) 𝒯), D.LiesOver N Ω S x → AreFibres Ω D.z →
    (∃ U : P → ℝ, IsConvex U ∧ 0 < volume (U ⊔ 0)) → ∀ K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N,
    ForLarge 𝕂 P fun T H => ∀ (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R], ∃ (T' : Sheaves Ω) (ρ : (T.whole.sheaves H R).Ob → T'.Ob) (χ : _),
      D.Localises Subtype.val (T.whole.sheaves H R) T' ρ χ euler ∧
        ∀ M, (∀ J ∈ A, D.IsThick _ M J) → ∃ f, HasDensity A 𝒯 (1 / 16) (D.test φ K ρ χ M) f ∧ IsSolution (recurrence α ramanujan) Fr S (f ∘ q) := by
  filter_upwards [Period.main tame ord frob C satake ramanujan] with S k Y q A 𝒯 lie supply few enough count good P d _ Ω x D h primes big K
  refine (forLarge 𝕂 h primes big (k q lie supply few enough count good D h K)).mono fun T H k R _ _ _ => ?_
  obtain ⟨T', ρ, χ, k, l, ⟨b, sum⟩, angles⟩ := k R
  exact ⟨T', ρ, χ, l, k l sum angles⟩

end FormsAsCovers.Period.Local
