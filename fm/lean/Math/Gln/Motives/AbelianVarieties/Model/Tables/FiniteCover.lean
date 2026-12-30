import Gln.Motives.AbelianVarieties.Model.Tables.Defs
import Gln.Motives.AbelianVarieties.Model.Tables.FrobeniusDeterminesPrime
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Scaling Set
open AbelianMotives.Cloth (IsRed Drawn InPeriod above fil kf lift)
open GaussianFoundations (Lin Sheaves Places Flow Bdl)
open GaussianFoundations.Rules (IsOpenProfile)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto RegularPlace redAt)
open GaussianFoundations.Crossings (IsFrob Arith)
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {𝒵 : Flow} {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}
  {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A : Finset ℕ}

theorem Tied.exists_deck (t : Tied Zn c γ) (K : Level) (good : ∀ q ∈ A, K.Good q) (onto : Function.Surjective r)
    (ker : ∀ g, r g = 1 ↔ g ∈ K.H) : Nonempty (Deck Zn c γ r A) := by
  have hA q (m : q ∈ A) : q.Prime ∧ 5 ≤ q := ⟨(good q m).1, (good q m).2.1⟩
  obtain ⟨N, le, un, det⟩ := Galois.exists_fine K.H hA fun v σ m => K.unram v σ (good _ m).2.2
  have : N.toSubgroup.Normal := N.isNormal'
  have o : IsOpen (N.toSubgroup : Set GalQ) := N.isOpen
  have : Finite (GalQ ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen o
  have : DiscreteTopology (GalQ ⧸ N.toSubgroup) := QuotientGroup.discreteTopology o
  let s := QuotientGroup.mk' N.toSubgroup
  let f : 𝒵 →* GalQ ⧸ N.toSubgroup := s.comp γ.toMonoidHom
  have cf : Continuous f := QuotientGroup.continuous_mk.comp γ.continuous
  have closed : IsClosed ((𝒵.ker ⊓ f.ker : Subgroup 𝒵) : Set 𝒵) :=
    𝒵.isCompact_ker.isClosed.inter ((isClosed_discrete {1}).preimage cf)
  let pr : Onto 𝒵 (𝒵.quotient (𝒵.ker ⊓ f.ker) closed inf_le_left) := .ofHom (𝒵.toQuotient (𝒵.ker ⊓ f.ker) closed inf_le_left)
  let κ : 𝒵.quotient (𝒵.ker ⊓ f.ker) closed inf_le_left →* GalQ ⧸ N.toSubgroup := QuotientGroup.lift (𝒵.ker ⊓ f.ker) f inf_le_right
  have cκ : Continuous κ := (QuotientGroup.isQuotientMap_mk (𝒵.ker ⊓ f.ker)).continuous_iff.2 cf
  have := t.arith
  choose θ _ pos frob using GaussianFoundations.Crossings.exists_frob c pr
  refine ⟨{
    tied := t
    good := hA _
    onto := onto
    G' := GalQ ⧸ N.toSubgroup
    s := s
    isOpen_ker := by rw [QuotientGroup.ker_mk']; exact o
    down := QuotientGroup.lift N.toSubgroup r fun g m => (ker g).2 (le g m)
    down_s _ := rfl
    unram m i := (QuotientGroup.eq_one_iff _).2 (un _ _ m i)
    det m e a b k := (det _ _ _ _ m e a b (QuotientGroup.eq.1 k)).imp fun g h => ⟨(ker g).2 h.1, h.2⟩
    Z' := _
    pr := pr
    κ := κ
    locConst := (IsLocallyConstant.iff_continuous _).2 cκ
    kappa_projection _ := rfl
    θ := θ
    pos_θ := pos
    isFrob {q} m := frob q ((GaussianFoundations.Crossings.unramified_iff c pr).2 ?_) }⟩
  filter_upwards [GaussianFoundations.Crossings.ae_over c q, GaussianFoundations.Motives.Conductors.AllPrimes.out t.isMatch] with v ov all p u mu z
  exact GaussianFoundations.Flow.toQuotient_eq_one.2 ⟨z, (QuotientGroup.eq_one_iff _).2
    (inertia_le q.2 o (fun w σ e => un w σ (e ▸ m)) ((all q q.2 (ov p).length).inertia (ov p).length mu z))⟩

theorem Deck.ae_colour (D : Deck Zn c γ r A) : ∀ᵐ ω ∂allPlaces Zn.D, ∀ (q : Nat.Primes) φ, q.val ∈ A → (Zn.pri ω).p = q →
    (Zn.pri ω).IsFrob φ → D.κ (D.θ q ω.2) = D.s φ := by
  have := D.tied.arith
  have key := D.ae_good (P := fun q v => ∀ u : AlgebraicPrime, Zn.Selects v u → ∃ σ, u.IsFrob σ ∧ D.κ (D.θ q v) = D.s σ) fun q m => by
    have fr := D.tied.frob q (D.good m).2
    rw [← D.tied.above_eq (D.good m).2] at fr
    filter_upwards [fr, AbelianMotives.Cloth.ae_above_iff.2 (GaussianFoundations.Crossings.ae_over c q), AbelianMotives.Cloth.ae_above_iff.2 (D.isFrob m).eq]
      with v fr ov eq u sel
    obtain ⟨z, mz, e⟩ := ov.length.mem
    obtain ⟨σ, a, i⟩ := fr u sel z mz e
    have k : D.s (σ⁻¹ * γ z) = 1 := inertia_le q.2 D.isOpen_ker (fun w τ e => D.unram (e ▸ m)) i
    rw [map_mul, map_inv, inv_mul_eq_one] at k
    exact ⟨σ, a, by rw [← eq z mz e, D.kappa_projection, k]⟩
  filter_upwards [key, (ae_allPlaces Zn.D (P := fun ω => GaussianFoundations.Motives.LiesOver Zn.D ω.1 ω.2)).2 (GaussianFoundations.Motives.ae_liesOver Zn.D)]
    with ω key l q φ m e b
  obtain ⟨σ, a, k⟩ := key q m e _ (Zn.selects_prime_of_liesOver l)
  have := D.unram (e ▸ m) (a.isInertia b)
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact k.trans this

end ShtukaTheory.ModelOverPrimes
