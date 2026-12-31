import Gln.GaussianModel.FormsAsCovers.Period.Satake
import Gln.GaussianModel.FormsAsCovers.Period.Summands
import Gln.GaussianModel.FormsAsCovers.Period.CountableProfiles
import Gln.GaussianModel.FormsAsCovers.Period.Uniform
import Gln.GaussianModel.FormsAsCovers.Period.Places.OrdinaryPrimes

namespace FormsAsCovers.Period

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp FormsAsCovers.Close NumberField Filter
open FormsAsCovers.Tests.Hecke (Good)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)

variable {n N : ℕ} [HasField n]

noncomputable def recurrence (α : Place (Fld n) → Fin (frank n) → ℂ) (h : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) : Recurrence (Fld n) :=
  ⟨fun v => heckePoly (α v), _, (Subtype.val_injective.tendsto_cofinite.eventually h).mono fun _ h => ⟨natDegree_heckePoly _, fun _ => norm_root h⟩⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N]

theorem exists_good {𝔭 : Place (Fld n)} (h : ↑N ∉ 𝔭.asIdeal) : ∃ G : Good n N, G.v = 𝔭 := by
  obtain ⟨ϖ, e⟩ := IsPrincipalIdealRing.principal 𝔭.asIdeal
  have := 𝔭.asIdeal.finiteQuotientOfFreeOfNeBot 𝔭.ne_bot
  have m : ↑(ringChar (𝓞 (Fld n) ⧸ 𝔭.asIdeal)) ∈ 𝔭.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 (by simp)
  exact ⟨⟨𝔭, ϖ, .mk0 ϖ.1 fun z => 𝔭.ne_bot (by simp [e, show ϖ = 0 from Subtype.ext z]), _, e, rfl, CharP.prime_ringChar _, m,
    fun d => h (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast d) m)⟩, rfl⟩

variable [NeZero n] [Graph.IsGauss (Fld n)] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} (tame : IsTame N φ)

namespace Base

variable {P ι : Type} [Divisors P] {Ω : Set P} {x : P → Pair n} {Z : Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} {S : Finset (Place (Fld n))} {A : Set ι}
  (D : Base B (total P) 𝒯) (K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N)

variable (φ) in
noncomputable def test {T : Sheaves P} {T' : Sheaves Ω} (ρ : T.Ob → T'.Ob) (χ : T'.Ob → ℝ) (M : T.Ob) (s : ℝ) (J : ι) (ψ : Z → ℝ) : ℝ :=
  K.net.test T' (weightAt N φ 1 s) (D.special (B.prime J) ∘ Subtype.val) χ (ρ (D.box T M J ψ))

variable {D} (h : D.LiesOver N Ω S x) (supply : IsDenseProfileMonoid 𝒯)
include tame h supply

theorem LiesOver.rules [Countable 𝒯] (count : A.Countable) (good : ∀ J ∈ A, B.prime J ∉ S) (enough : B.Enough S A 𝒯) (α : Place (Fld n) → _) :
    ∀ᶠ T in (total P).rich ×ˢ (space Ω).rich, ∀ ⦃ρ χ χ₀ b⦄, D.Localises Subtype.val T.1 T.2 ρ χ χ₀ → HasSummands T.1 b → ∀ M, (∀ J ∈ A, D.IsThick T.1 M J) →
      B.IsLocal S A 𝒯 (1 / 16) (D.test φ K ρ χ M) ∧ ∀ 𝔭 ∉ S, T.2.HasAngles (D.special 𝔭 ∘ Subtype.val) →
        RamanujanBound.Statement.HasSatake 𝔭 φ (α 𝔭) → B.SatisfiesHeckeRecurrence A 𝒯 (1 / 16) (D.test φ K ρ χ M) 𝔭 (heckePoly (α 𝔭)) := by
  obtain ⟨_, _, bdd⟩ := K.net_bounded
  have dec (𝔭) (o : 𝔭 ∉ S) := (h.good 𝔭 o).choose_spec ▸ eventually_imp_distrib_left.2 fun s => h.decomposes (α := α 𝔭) tame (h.good 𝔭 o).choose s K
  have : Countable (Set.range snap) := exists_countable_rounding.choose_spec.1.to_subtype
  choose rep same using fun s : Set.range snap => s.2
  have bound (s 𝔭) := eventually_imp_distrib_left.2 fun o : 𝔭 ∉ S => D.isTest_special K.net bdd (h.hasTest K tame o 1 (rep s))
  replace dec (𝔭) := eventually_imp_distrib_left.2 (dec 𝔭)
  simp only [← eventually_countable_forall] at dec bound
  filter_upwards [h.primeTests_cuspForm K tame supply count good, ((D.isLocal (r := 1 / 16) supply count enough (by simp)).and
    (D.relates (i := (Subtype.val : Ω → P)) (r := 1 / 16) supply count)).prod_mk (dec.and bound)]
  rintro T tests ⟨⟨loc, rel⟩, dec, bound⟩ ρ χ χ₀ b l sum M thick
  refine ⟨loc sum (tests l) M thick, fun 𝔭 o angles satake => ⟨_, Polynomial.supp_subset_range (Nat.lt_succ_of_le (natDegree_heckePoly _)), fun L => ?_⟩⟩
  exact rel (t := fun 𝔭 s => K.net.test T.2 (weightAt N φ 1 s) (D.special 𝔭 ∘ Subtype.val) χ) l sum
    (fun s => by simpa only [weightAt, same] using bound ⟨_, s, rfl⟩ 𝔭 o l) (dec 𝔭 o satake angles (l.isTest.choose_spec.mono fun _ _ => trivial) L) M thick

theorem LiesOver.any_fibre {J ψ s U c} (j : J ∈ A) (good : B.prime J ∉ S) (m : ψ ∈ 𝒯) (w : Window (1 / 16) s ψ) (u : U ∈ (total P).Div)
    (adm : K.atlas.Admits (weightAt N φ 1 s).support (U ∘ Subtype.val) c) (le : ∀ p : Ω, 0 < D.fibre J p → D.band ψ p ≤ U p) :
    ∀ᶠ T in (total P).rich ×ˢ (space Ω).rich, ∀ ⦃ρ χ χ₀ M f d τ⦄, D.Localises Subtype.val T.1 T.2 ρ χ χ₀ → HasDensity A 𝒯 (1 / 16) (D.test φ K ρ χ M) f →
      D.IsFibreTest Subtype.val K.net (weightAt N φ 1 s) ψ U T.1 χ₀ d τ → τ (T.1.cone (D.band ψ) M) = d * ∫ σ, ψ σ * f σ := by
  obtain ⟨_, _, b⟩ := K.net_bounded
  filter_upwards [D.isFibreTest_cone K.net total_comp supply b (h.hasTest K tame good 1 s) m u adm le,
    ((D.fibre_eq (f := weightAt N φ 1 s) K.net total_lift total_comp m u).and (Space.eventually_div (D.band_mem_div m))).prod_inl _,
    (Space.eventually_div (D.fibre_div J)).prod_inl _] with T one e div ρ χ χ₀ M f d τ l k t
  have eff : T.1.Eff _ := ⟨e.2, D.band_nonneg supply m⟩
  rw [e.1 t (one l) (Sheaves.liesOn_cone eff M), ← k.eq J j ψ m s w, test, box, T.1.cone_comm eff ⟨div, D.fibre_nonneg J⟩]

end Base

variable {L L' : Lin} [World L] [GaussianFoundations.Sheaves L] [GaussianFoundations.Places L] [GaussianFoundations.Integers.Large L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L']
  {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} {W : GaussianFoundations.Integers.Cover Θ Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {div : Place (Fld n) → L.Div}
  {Fr : DegOne (Fld n) → flow Λ} {α : Place (Fld n) → Fin (frank n) → ℂ}

include tame in
theorem main (ord : Fast.IsOrdinary Λ div) (frob : AreFrobenius Λ Fr) (C : GaussianFoundations.Integers.Realisation W L')
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) : ∀ᶠ S : Finset (Place (Fld n)) in atTop,
    ∀ ⦃Y : Flow⦄ (q : (flow Λ).Hom Y) ⦃A 𝒯⦄, Y.Lie → IsDenseProfileMonoid 𝒯 → Countable 𝒯 → ((Fast.boxes Λ C div).map q).Enough S A 𝒯 → A.Countable → (∀ J ∈ A, J.prime ∉ S) →
    ∀ ⦃P : Type⦄ [Divisors P] ⦃Ω : Set P⦄ ⦃x : P → Pair n⦄ (D : Base ((Fast.boxes Λ C div).map q) (total P) 𝒯), D.LiesOver N Ω S x →
    ∀ K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N,
    ∀ᶠ T in (total P).rich ×ˢ (space Ω).rich, ∀ ⦃ρ χ χ₀ b⦄, D.Localises Subtype.val T.1 T.2 ρ χ χ₀ → HasSummands T.1 b →
    (∀ 𝔭 ∉ S, T.2.HasAngles (D.special 𝔭 ∘ Subtype.val)) →
      ∀ M, (∀ J ∈ A, D.IsThick T.1 M J) → ∃ f, HasDensity A 𝒯 (1 / 16) (D.test φ K ρ χ M) f ∧ IsSolution (recurrence α ramanujan) Fr S (f ∘ q) := by
  filter_upwards [exists_solution ord frob C] with S sol Y q A 𝒯 lie supply _ enough count good P _ Ω x D h K
  filter_upwards [h.rules tame K supply count good enough α] with T rules ρ χ χ₀ b l sum angles M thick
  exact sol q _ lie (rules l sum M thick).1 <| (Subtype.val_injective.tendsto_cofinite.eventually (S.eventually_cofinite_notMem.and satake)).mono
    fun v k => (rules l sum M thick).2 v k.1 (angles _ k.1) k.2

end FormsAsCovers.Period
