import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.CompositumStageLattice
import Gln.Motives.AbelianVarieties.Covers.Curve.WildInertia
import Gln.Motives.AbelianVarieties.Covers.Compositum
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Stage.Energy.Main
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter ShtukaTheory.ModelOverPrimes
open AbelianMotives (Z kappa logPrime QGroup)
open AbelianMotives.Cloth (IsRed CurveSquareRulesPrice Realised Almost)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto IsPart)
open GaussianFoundations.Crossings (IsFrob)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open ShtukaTheory.Scaling (Indep)
open scoped ENNReal
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} {𝒵 : Flow}
  {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

section
open GaussianFoundations.Crossings (Unramified Arith ae_over unramified_iff exists_frob)
open GaussianFoundations.Motives (inertia genus)
variable {X : Colours 𝒲} {I : 𝒲.In S} {p q : Nat.Primes} {N : OpenNormalSubgroup GalQ}

theorem five_le {S : Finset ℕ} (h₂ : 2 ∈ S) (h₃ : 3 ∈ S) (hp : p.val ∉ S) : 5 ≤ p.val :=
  p.2.five_le_of_ne_two_of_ne_three (fun e => hp (e ▸ h₂)) fun e => hp (e ▸ h₃)

theorem unramified_of_isFrob [Arith c] {𝒵' : Flow} {π : Onto 𝒵 𝒵'} {θ} (h : IsFrob c π q θ) : Unramified c π q := by
  rw [unramified_iff]
  filter_upwards [h.eq, ae_over c q] with v e o pos u m z
  obtain ⟨x, mx, ex⟩ := (o pos).length.mem
  have := (e pos _ (mul_mem mx m) (by simp [ex, z])).trans (e pos x mx ex).symm
  rwa [map_mul, mul_eq_left] at this

theorem exists_field {T : Finset ℕ} (un : ∀ p ∉ T, p.Prime → inertia p ≤ N.toSubgroup) :
    ∃ (E : IntermediateField ℚ Qbar) (_ : NumberField E) (_ : IsGalois ℚ E), E.fixingSubgroup = N.toSubgroup ∧
      genus E ≤ 1 + ∑ p ∈ T, Real.log p + Real.log N.toSubgroup.index := by
  have e : (IntermediateField.fixedField N.toSubgroup).fixingSubgroup = N.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, N.toSubgroup.isClosed_of_isOpen N.isOpen⟩
  have f : FiniteDimensional ℚ (IntermediateField.fixedField N.toSubgroup) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact N.isOpen)
  have n : NumberField (IntermediateField.fixedField N.toSubgroup) := {}
  have g : IsGalois ℚ (IntermediateField.fixedField N.toSubgroup) :=
    (InfiniteGalois.normal_iff_isGalois _).1 (by rw [e]; infer_instance)
  have := GaussianFoundations.Motives.genus_le (IntermediateField.fixedField N.toSubgroup) T (by rwa [e])
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, e] at this
  exact ⟨_, n, g, e, this⟩

variable (t : Tied Zn c γ) (I)
include t

theorem Tied.ae_site (hq : 5 ≤ q.val) {P : L.Place → Prop} (h : ∀ᵐ v, 0 < c.ord q v → P v) : ∀ᵐ ω ∂𝒲.above q.val, P (I.site ω).v :=
  (Tied.law t I hq).quasiMeasurePreserving.ae (AbelianMotives.Cloth.ae_above_iff.2 h)

theorem Tied.ae_galois (hq : 5 ≤ q.val) (un : inertia q.val ≤ N.toSubgroup) : ∀ᵐ ω ∂𝒲.above q.val, ∀ (j : ℕ),
    ∀ u ∈ c.stab (I.site ω).v, 𝒵.pos u = j * Real.log q.val → (γ u : GalQ ⧸ N.toSubgroup) = ↑(𝒲.frob ω ^ j) :=
  (Tied.ae_frob t I hq).mono fun _ h j u m e => QuotientGroup.eq.2 (un (h.2 j u m e))

variable {I}

theorem exists_floor {π₀} (h : Carries X I c π₀) (real : ∀ x, π₀ (𝒵.real x) = Z.tau x) {r : URep X.G} (emb : Embeds r)
    (h₂ : 2 ∈ X.S) (h₃ : 3 ∈ X.S) : ∃ k₀, ∀ k ≥ k₀, ∀ p : Nat.Primes, p.val ∉ X.S → ∃ C : ℝ, ∀ N : OpenNormalSubgroup GalQ,
      (∀ p ∉ X.S, p.Prime → inertia p ≤ N.toSubgroup) → ∃ F : Floor c X I k p N, F.Λ.E ≤ C * (1 + Real.log N.toSubgroup.index) ∧
        (∀ z, F.Λ.φ (F.π z).g = (π₀ z).g) ∧ (∀ z, F.Λ.κ (F.π z).g = γ z) ∧ ∀ θ, IsFrob c π₀ p θ → p ∈ F.Good ∧
          ∀ᵐ ω ∂𝒲.above p.val, F.Λ.φ (F.g p (I.site ω).v) = (θ (I.site ω).v).g ∧ F.Λ.κ (F.g p (I.site ω).v) = 𝒲.frob ω := by
  have := Tied.arith t
  obtain ⟨m, poly⟩ := AbelianMotives.Cloth.exists_poly t.isMatch emb real
  refine ⟨4 * m + 3, fun k hk p hp => ?_⟩
  obtain ⟨C, C0, poly⟩ := poly p
  refine ⟨C * (1 + ∑ p ∈ X.S, Real.log p) + 2, fun N un => ?_⟩
  obtain ⟨E, _, _, fix, gen⟩ := exists_field un
  have s0 : 0 ≤ ∑ p ∈ X.S, Real.log p := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have l0 := Real.log_natCast_nonneg N.toSubgroup.index
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨Λ, π, hE, φ, κ, inj⟩ := AbelianMotives.exists_level π₀ real ((QuotientGroup.mk' N.toSubgroup).comp γ.toMonoidHom)
    (by convert N.isOpen.preimage γ.continuous using 1; ext z; exact QuotientGroup.eq_one_iff _)
    (fun x => congrArg (QuotientGroup.mk' N.toSubgroup) (Tied.real t x))
    (E := (C * (1 + ∑ p ∈ X.S, Real.log p) + 2) * (1 + Real.log N.toSubgroup.index))
    (by nlinarith [mul_nonneg C0 s0, mul_nonneg C0 l0, mul_nonneg (mul_nonneg C0 s0) l0])
  replace κ (z) : Λ.κ (π z).g = γ z := κ z
  have P := poly E Λ π ⟨φ, fun z => by rw [κ, fix]; exact QuotientGroup.eq_one_iff _⟩
    (by rw [hE]; nlinarith [mul_le_mul_of_nonneg_left gen C0, mul_nonneg (mul_nonneg C0 s0) l0])
  choose f mf pos frob using exists_frob c π
  have key (q : Nat.Primes) (n : q.val ∉ X.S) (θ) (hθ : IsFrob c π₀ q θ) : (5 ≤ q.val ∧ Unramified c π q) ∧
      ∀ᵐ ω ∂𝒲.above q.val, Λ.φ (f q (I.site ω).v).g = (θ (I.site ω).v).g ∧ Λ.κ (f q (I.site ω).v).g = 𝒲.frob ω := by
    have five := five_le h₂ h₃ n
    have := 𝒲.isProbability_above (.inr q.2)
    have gal := Tied.ae_galois I t five (un _ n q.2)
    have ov := Tied.ae_site I t five (ae_over c q)
    have u : Unramified c π q := by
      obtain ⟨ω, a, b, d⟩ := (gal.and (ov.and (Tied.ae_site I t five ((unramified_iff c π₀).1 (unramified_of_isFrob hθ))))).exists
      exact ⟨_, b.length, fun u m e => inj u (d u m e) ((a 0 u m (by simpa using e)).trans (by simp))⟩
    refine ⟨⟨five, u⟩, ?_⟩
    filter_upwards [gal, ov, Tied.ae_site I t five hθ.eq, Tied.ae_site I t five (frob q u).eq] with ω a b d e
    obtain ⟨x, mx, ex⟩ := b.length.mem
    rw [← e x mx ex, ← d x mx ex, κ, a 1 x mx (by simpa using ex), pow_one]
    exact ⟨φ x, rfl⟩
  have out (q : Nat.Primes) (l : X.q₀ ≤ q.val) : q.val ∉ X.S := fun m => (X.lt _ m).not_ge l
  refine ⟨⟨Λ, π, {q | 5 ≤ q.val ∧ Unramified c π q}, fun q v => (f q v).g, fun q => Z.measurable_g.comp (mf q), five_le h₂ h₃ hp,
    fun m => m.1, fun {q} m => ?_, P.price_level_energy_bounds (Tied.drawn t (five_le h₂ h₃ hp)) hk, fun q l => ?_, fun q l => ?_⟩,
    hE.le, φ, κ, key p hp⟩
  · convert frob q m.2 using 2 with v
    exact Z.ext (pos q v).symm rfl
  · obtain ⟨θ, a, -⟩ := h.frob q l
    exact (key q (out q l) θ a).1
  · obtain ⟨θ, a, b⟩ := h.frob q l
    filter_upwards [(key q (out q l) θ a).2, 𝒲.ae_above q.val] with ω d e
    exact ⟨d.1.trans (b ω e).symm, d.2⟩

end

theorem hasStages [Layers S] {X : Colours 𝒲} {I : 𝒲.In S} (t : Tied Zn c γ) {π₀} (h : Carries X I c π₀)
    (real : ∀ x, π₀ (𝒵.real x) = Z.tau x) {r : URep X.G} (emb : Embeds r) (coords : HasCoords X.G) (h₂ : 2 ∈ X.S) (h₃ : 3 ∈ X.S) :
    ∃ k, HasStages X k := by
  have := Tied.arith t
  obtain ⟨k, floors⟩ := exists_floor t h real emb h₂ h₃
  obtain ⟨k', wild⟩ := AbelianMotives.Cloth.wild (c := c) coords π₀
  refine ⟨max k k', fun p hp => ?_⟩
  have five := five_le h₂ h₃ hp
  have law := Tied.law t I five
  obtain ⟨C, floors⟩ := floors _ (le_max_left k k') p hp
  have inert {N : OpenNormalSubgroup GalQ} (un : ∀ (v : AlgebraicPrime) σ, v.p ∉ X.S → v.IsInertia σ → σ ∈ N.toSubgroup) :
      ∀ p ∉ X.S, p.Prime → GaussianFoundations.Motives.inertia p ≤ N.toSubgroup := fun p n pr =>
    inertia_le pr N.isOpen fun v σ e => un v σ (e ▸ n)
  by_cases u : GaussianFoundations.Crossings.Unramified c π₀ p
  · obtain ⟨θ, m, -, fr⟩ := GaussianFoundations.Crossings.exists_frob c π₀ p
    refine .inl ⟨fun ω => (θ (I.site ω).v).g, Z.measurable_g.comp (m.comp law.measurable), C, fun N un => ?_⟩
    obtain ⟨F, le, -, -, good⟩ := floors N (inert un)
    obtain ⟨T, looms⟩ := F.hasLooms t h
    exact ⟨F.stage t T, looms, le, (good θ (fr u)).1, (T.law p).quasiMeasurePreserving.ae (good θ (fr u)).2⟩
  obtain ⟨ε, ε0, wild⟩ := wild p (Tied.drawn t five) u
  refine .inr ⟨ε, ε0, fun j hj => ?_⟩
  obtain ⟨δ, δ0, A, mA, mass, wild⟩ := wild j hj
  refine ⟨δ, δ0, C, fun N un => ?_⟩
  obtain ⟨F, le, φ, κ, -⟩ := floors N (inert un)
  obtain ⟨T, looms⟩ := F.hasLooms t h
  refine ⟨F.stage t T, looms, le, fun s hs a ha => ?_⟩
  rw [← (law.comp (T.law p)).measure_preimage mA.nullMeasurableSet] at mass
  refine mass.trans (measure_mono_ae ?_)
  filter_upwards [(T.law p).quasiMeasurePreserving.ae
    ((law.quasiMeasurePreserving.ae wild).and (Tied.ae_galois I t five (inert un _ hp p.2)))] with x ⟨w, gal⟩ mem
  obtain ⟨y, my, ey, far, meets⟩ := w mem s hs
  refine ⟨(F.π y).g, (φ y).symm ▸ far, (κ y).trans (gal j y my ey), ?_⟩
  have := meets _ F.Λ F.π φ (fun z mz ez => (κ z).trans ((gal 0 z mz (by simpa using ez)).trans (by simp))) _ (le_max_right k k') a ha
  rwa [show F.π y = (⟨j * logPrime p, (F.π y).g⟩ : Z F.Λ.G) from Z.ext ((F.π.pos_hom y).trans ey) rfl] at this

end ShtukaTheory.Positive.Cover
