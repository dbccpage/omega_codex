import Gln.Motives.AbelianVarieties.Shtukas.Model.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Scaling.LatticeTensorConditions
import Gln.Motives.AbelianVarieties.Model.Average.SmallHeightSections
import Gln.Motives.AbelianVarieties.Model.Pushforward
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory ModelOverPrimes
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight eht_eq_ofReal_of_finiteHeight eheight_ne_top)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd left right left_embed embed_right isEmb_left isEmb_right isProd)
open scoped ENNReal

namespace TensorSquare₂

def hom {L M : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {f : GaussianFoundations.Flag.Map L M} (h : GaussianFoundations.Flag.Map.IsEmb f) : BoundedLatticeHom L M :=
  ⟨⟨⟨f, h.sup⟩, h.inf⟩, f.top, f.bot⟩

@[simp] theorem hom_apply {L M : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {f : GaussianFoundations.Flag.Map L M} (h : GaussianFoundations.Flag.Map.IsEmb f) (X) : hom h X = f X := rfl

variable {L : Lin} [GaussianFoundations.World L] {T T' X Y : L.Sub Unit}

def Left (T : L.Sub Unit) : Prop := ∃ k, Bdl k ∧ left k = T

theorem left_top : Left (⊤ : L.Sub Unit) := ⟨⊤, GaussianFoundations.Bdl.top, GaussianFoundations.Flag.Map.top _⟩

theorem Left.inf : Left T → Left T' → Left (T ⊓ T') := by
  rintro ⟨k, r, rfl⟩ ⟨k', r', rfl⟩; exact ⟨k ⊓ k', GaussianFoundations.Bdl.inf r r', left_embed.inf ..⟩

theorem len_left (X : L.Sub Unit) : GaussianFoundations.rk (left X) = GaussianFoundations.rk X := left_embed.rk_eq X

theorem bdl_of_eht_eq_zero (h : extendedHeight X = 0) : Bdl X := eheight_ne_top.1 (h.trans_ne ENNReal.zero_ne_top)

theorem ht_cond (x : Bdl X) (y : extendedHeight Y ≠ ∞) : extendedHeight (left X ⊔ right Y) ≤ extendedHeight (left X) + .ofReal (1 - GaussianFoundations.rk X) * extendedHeight Y := by
  have e := FiniteCoverTheory.DivisibilityMarkings.Av.eht_sup_inf_eq (lo := X) (hi := ⊤) (Z := Y) isProd le_top (eheight_ne_top.2 x) (by simp) y
  have one : GaussianFoundations.rk (⊤ : L.Sub Unit) = 1 := FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.total_eq
  rw [GaussianFoundations.Flag.Map.top, top_inf_eq, GaussianFoundations.Flag.eheight_top, mul_zero, add_zero, one] at e
  rw [e, FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.ht_left]
  exact add_le_add_left (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (sub_le_self _ (GaussianFoundations.rk_nonneg Y)))) _

end TensorSquare₂

namespace ModelOverPrimes
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

theorem redTo_left (x : PrimePlace L) (Δ : ℝ) (X : L.Sub Unit) : redTo D x Δ (left X) = left (redTo D x Δ X) :=
  (FiniteCoverTheory.DivisibilityMarkings.Host.deepAt x.2 (Δ * D.ord x.1 x.2)).red_left X

namespace Site
variable {S : Sites D} (ω : Site S) {Δ : ℝ} {X Y : L.Sub Unit}

theorem len_red (Δ : ℝ) (X : L.Sub Unit) : GaussianFoundations.rk (ω.red Δ X) = GaussianFoundations.rk X := (ω.grade_red Δ).rk_eq X

theorem len_red_inf (Δ : ℝ) (X Y : L.Sub Unit) : GaussianFoundations.rk (ω.red Δ X ⊓ ω.red Δ Y) = ω.share Δ (.inf (.var X) (.var Y)) :=
  ω.len_eval_red Δ (.inf (.var X) (.var Y))

theorem red_le_iff (h : 0 < Δ) : ω.red Δ X ≤ ω.red Δ Y ↔ redTo D ω.x Δ X ≤ redTo D ω.x Δ Y := by
  obtain ⟨e, he, k⟩ := ω.exists_toLoc h
  rw [← he.le_iff, k, k]

theorem red_left_le (h : 0 < Δ) (l : redTo D ω.x Δ X ≤ redTo D ω.x Δ Y) : ω.red Δ (left X) ≤ ω.red Δ (left Y) := by
  rw [ω.red_le_iff h, redTo_left, redTo_left]; exact GaussianFoundations.Flag.Map.mono _ l

theorem red_left_sup (h : 0 < Δ) (l : redTo D ω.x Δ X ⊔ redTo D ω.x Δ Y = ⊤) : ω.red Δ (left X) ⊔ ω.red Δ (left Y) = ⊤ := by
  obtain ⟨e, he, k⟩ := ω.exists_toLoc h
  refine he.injective ?_
  rw [he.sup, k, k, e.top, redTo_left, redTo_left, ← left_embed.sup, l, GaussianFoundations.Flag.Map.top]

theorem gap_red_left (h : 0 < Δ) {ι : Type*} (s : Finset ι) (X : L.Sub Unit) (Y : ι → L.Sub Unit) :
    GaussianFoundations.exc (ω.red Δ (left X)) (s.inf fun i => ω.red Δ (left (Y i))) = GaussianFoundations.exc (redTo D ω.x Δ X) (s.inf fun i => redTo D ω.x Δ (Y i)) := by
  obtain ⟨e, he, k⟩ := ω.exists_toLoc h
  have l := left_embed (V := Loc ω.v (Δ * ω.ord))
  have a : e (s.inf fun i => ω.red Δ (left (Y i))) = left (s.inf fun i => redTo D ω.x Δ (Y i)) :=
    (map_finset_inf (TensorSquare₂.hom he) s _).trans (.trans (congrArg s.inf (funext fun i => (k _).trans (redTo_left ..)))
      (map_finset_inf (TensorSquare₂.hom l) s _).symm)
  rw [← he.excess_map₃, a, k, redTo_left, l.excess_map₃]

variable [Layers S]

theorem measurable_red_inf (Δ : ℝ) (X Y : L.Sub Unit) : Measurable fun ω : Site S => GaussianFoundations.rk (ω.red Δ X ⊓ ω.red Δ Y) := by
  simp only [len_red_inf]
  exact (Layers.measurable (S := S) (.inf (.var X) (.var Y))).of_uncurry_right (f := fun s Δ => Site.share s Δ (.inf (.var X) (.var Y)))

theorem len_red_inf_neutral (Δ : ℝ) (x : extendedHeight X = 0) (y : extendedHeight Y = 0) : GaussianFoundations.rk (ω.red Δ X ⊓ ω.red Δ Y) = GaussianFoundations.rk (X ⊓ Y) :=
  (ω.len_red_inf ..).trans (Layers.neutral ω Δ x y)

theorem len_red_inf_emb {φ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (h : IsEmb φ) (Δ : ℝ) (X Y : L.Sub Unit) :
    GaussianFoundations.rk (ω.red Δ (φ X) ⊓ ω.red Δ (φ Y)) = GaussianFoundations.rk (ω.red Δ X ⊓ ω.red Δ Y) := by
  rw [len_red_inf, len_red_inf]
  exact Layers.emb ω Δ (.inf (.var X) (.var Y)) h

theorem exists_factor {φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (p : IsProd φ ψ) (Δ : ℝ) : ∃ f : GaussianFoundations.Flag.Map (ω.Red Δ) (ω.Red Δ), GaussianFoundations.Flag.Map.IsEmb f ∧
    (∀ X, f (ω.red Δ X) = ω.red Δ (ψ X)) ∧ ∀ k Y, GaussianFoundations.rk (ω.red Δ (φ k) ⊓ f Y) = GaussianFoundations.rk k * GaussianFoundations.rk Y := by
  have ρ := p.right
  obtain ⟨f, hf, fq⟩ := (ω.shares Δ).exists_lift (g := fun X => ω.red Δ (ψ X))
    ((ω.red Δ).monotone.comp ψ.monotone) (by rw [ψ.top, (ω.red Δ).top]) fun q => by
      rw [← Model.eval_rename, len_eval_red, Layers.emb _ _ _ ρ]; rfl
  refine ⟨f, hf, fq, fun k Y => ?_⟩
  refine (ω.shares Δ).dense.induction_on (p := fun Y => GaussianFoundations.rk (ω.red Δ (φ k) ⊓ f Y) = GaussianFoundations.rk k * GaussianFoundations.rk Y) Y
    (isClosed_eq (GaussianFoundations.continuous_rk.comp (continuous_const.inf (GaussianFoundations.Flag.Map.continuous _)))
      (continuous_const.mul GaussianFoundations.continuous_rk)) fun q => ?_
  rw [Model.map_eval f hf.inf hf.sup, ω.len_eval_red, ← Layers.indep _ _ _ _ p, ← len_eval_red]
  simp only [fq, Formula.eval, Model.eval_rename]

end Site

theorem Site.det_sum {Z : Zones L} {S : Sites Z.D} (A : Finset Nat.Primes) {Δ : ℝ} (h : 0 < Δ) (X Y : L.Sub Unit) : extendedHeight (X ⊓ Y) +
    ∑ p ∈ A, ∫⁻ ω : Site S in {ω : Site S | ω.pri.p = p.val}, .ofReal (Δ * (GaussianFoundations.rk (ω.red Δ X ⊓ ω.red Δ Y) - GaussianFoundations.rk (X ⊓ Y))) ≤ extendedHeight X + extendedHeight Y := by
  by_cases hx : extendedHeight X = ∞
  · simp [hx]
  by_cases hy : extendedHeight Y = ∞
  · simp [hy]
  have x := eheight_ne_top.1 hx
  have y := eheight_ne_top.1 hy
  obtain ⟨δ, i, z, b, l⟩ := (GaussianFoundations.Motives.cost_lengthBound_inf x y).exists_loss Z.primes
  have key (p : Nat.Primes) : ∫⁻ ω : Site S in {ω : Site S | ω.pri.p = p.val}, .ofReal (Δ * (GaussianFoundations.rk (ω.red Δ X ⊓ ω.red Δ Y) - GaussianFoundations.rk (X ⊓ Y))) ≤
      .ofReal (∫ v, δ p v ∂placesOver Z.primes p) := by
    have m := Site.measurePreserving_v (S := S) p
    rw [ofReal_integral_eq_lintegral_ofReal (i p) (z p), ← m.map_eq,
      lintegral_map' (by rw [m.map_eq]; exact (i p).aemeasurable.ennreal_ofReal) m.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [m.quasiMeasurePreserving.ae (l p),
      ae_restrict_mem (Site.measurePreserving_underlyingPrime.measurable (AlgebraicPrime.measurableSet_p (· = p.val)))] with ω l e
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (l Δ h))
    rw [← ω.ord_eq e, Site.len_red_inf, ω.share_of_pos h]
    rfl
  have n (p) (_ : p ∈ A) := integral_nonneg_of_ae (z p)
  have xy := GaussianFoundations.Bdl.inf x y
  refine (add_le_add_right (Finset.sum_le_sum fun p _ => key p) _).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg n, eht_eq_ofReal_of_finiteHeight x, eht_eq_ofReal_of_finiteHeight y, eht_eq_ofReal_of_finiteHeight xy, ← ENNReal.ofReal_add (GaussianFoundations.ht_nonneg x) (GaussianFoundations.ht_nonneg y),
    ← ENNReal.ofReal_add (GaussianFoundations.ht_nonneg xy) (Finset.sum_nonneg n)]
  exact ENNReal.ofReal_le_ofReal (by linarith [GaussianFoundations.ht_nonneg (GaussianFoundations.Bdl.sup x y), b A])

end ModelOverPrimes

namespace HeightedPlaceSystem.In
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Z : Zones L} {S : Sites Z.D} {𝒲 : HeightedPlaceSystem} (I : 𝒲.In S) {Ω : Type}
  {T : L.Sub Unit} {Δ : ℝ}

theorem site_surjective : Function.Surjective I.site := fun s => ⟨_, I.site_place (s, 1)⟩

theorem law_above (p : ℕ) : MeasurePreserving I.site (𝒲.above p) (volume.restrict {ω | ω.pri.p = p}) := by
  have := I.law_site.restrict_preimage (Site.measurePreserving_underlyingPrime.measurable (AlgebraicPrime.measurableSet_p (· = p)))
  have e : {ω | 𝒲.char ω = p} = I.site ⁻¹' {ω | ω.pri.p = p} := Set.ext fun ω => by rw [Set.mem_ofPred_eq, I.char_site]; rfl
  rw [Preworld.above, e]
  exact this

variable (Ω) in
def right : BoundedLatticeHom (𝒲.L Ω) (L.Sub Unit) := TensorSquare₂.hom (GaussianFoundations.Flag.Map.IsEmb.comp embed_right (I.embed Ω))

theorem right_apply (X : 𝒲.L Ω) : I.right Ω X = FiniteCoverTheory.DivisibilityMarkings.Host.right (I.sub X) := rfl

theorem indep (h : TensorSquare₂.Left T) : Scaling.Indep (I.right Ω) T := by
  obtain ⟨k, -, rfl⟩ := h
  exact fun Y => (FiniteCoverTheory.DivisibilityMarkings.Host.len_left_inf_right k (I.sub Y)).trans (by rw [TensorSquare₂.len_left, (I.embed Ω).rk_eq])

theorem ht_cond {X : 𝒲.L Ω} (h : TensorSquare₂.Left T) (x : 𝒲.ht X ≠ ∞) : extendedHeight (T ⊔ I.right Ω X) ≤ extendedHeight T + .ofReal (1 - GaussianFoundations.rk T) * 𝒲.ht X := by
  obtain ⟨k, r, rfl⟩ := h
  rw [I.ht_eq] at x ⊢
  rw [TensorSquare₂.len_left]
  exact TensorSquare₂.ht_cond r x

theorem upper {k T N : L.Sub Unit} {C : AlgebraicPrime → 𝒲.Flag Ω} {a τ ε : ℝ} (hk : Bdl k) (hT : Bdl T) (le : k ≤ T) (g : Gentle k T a τ)
    (hε : 0 < ε) (nT : N ≤ left T) (hC : AlgebraicPrime.Simple C) (cap : ∀ v, Capped (C v))
    (reg : ∀ v a b, a < b → ∃ t ∈ Set.Ioo a b, 𝒲.ht (Ω := Ω) ((C v) t) ≠ ∞)
    (h : ∀ ω, ∀ Δ > 0, (I.site ω).red Δ N ≤ (I.site ω).red Δ (left k ⊔ I.right Ω ((C (𝒲.pri ω)) (-Δ)))) :
    ∃ N' ≤ N, N' ≤ left k ⊔ I.right Ω ((𝒲.hn C) (-(a + 2 * ε))) ∧ extendedHeight N' + .ofReal (ε * GaussianFoundations.exc N N') ≤ extendedHeight N + .ofReal τ := by
  have e := I.embed Ω
  have cp (y : 𝒲.Flag Ω) (t) : (GaussianFoundations.Flag.map y I.sub) t = I.sub (y t) := rfl
  rw [right_apply, ← cp, I.hn_eq hC]
  refine exists_le_sup_av_eht_le isProd hk hT le g hε nT (Z.marks (Model.simple_flagMap e hC))
    (fun ω => (cap _).imp fun _ h => h.imp fun _ => inCap_map _)
    (fun ω s t l => (reg _ s t l).imp fun u h => ⟨h.1, by rw [cp]; exact eheight_ne_top.1 (I.ht_eq _ ▸ h.2)⟩) fun Δ d => S.conull.mono fun x m => ?_
  obtain ⟨ω, s⟩ := I.site_surjective ⟨x, m⟩
  have := h ω Δ d
  rw [I.prime_site, s, Site.red_le_iff _ d, right_apply, ← cp] at this
  exact this

variable [Layers S]

theorem exists_rightAt (Ω ω Δ) : ∃ e : BoundedLatticeHom ((𝒲.R ω Δ).L Ω) ((I.site ω).Red Δ), (∀ X, GaussianFoundations.rk (e X) = GaussianFoundations.rk X) ∧
    (∀ X, (I.site ω).red Δ (I.right Ω X) = e ((𝒲.red ω Δ).sub X)) ∧ ∀ T, TensorSquare₂.Left T → Scaling.Indep e ((I.site ω).red Δ T) := by
  obtain ⟨e, he, eq⟩ := I.red_eq ω Δ Ω
  obtain ⟨f, hf, fq, ind⟩ := (I.site ω).exists_factor isProd Δ
  have c := GaussianFoundations.Flag.Map.IsEmb.comp hf he
  refine ⟨TensorSquare₂.hom c, c.rk_eq, fun X => (fq _).symm.trans (congrArg f (eq X).symm), ?_⟩
  rintro _ ⟨k, -, rfl⟩ X
  rw [Site.len_red, TensorSquare₂.len_left, ← he.rk_eq X]
  exact ind k (e X)

variable (Ω) in
def rightAt (ω Δ) : BoundedLatticeHom ((𝒲.R ω Δ).L Ω) ((I.site ω).Red Δ) := (I.exists_rightAt Ω ω Δ).choose

theorem embed_rightAt (Ω ω Δ) : ∀ X, GaussianFoundations.rk (I.rightAt Ω ω Δ X) = GaussianFoundations.rk X := (I.exists_rightAt Ω ω Δ).choose_spec.1

theorem red_right (ω Δ) (X : 𝒲.L Ω) : (I.site ω).red Δ (I.right Ω X) = I.rightAt Ω ω Δ ((𝒲.red ω Δ).sub X) :=
  (I.exists_rightAt Ω ω Δ).choose_spec.2.1 X

theorem indepAt (ω Δ) (h : TensorSquare₂.Left T) : Scaling.Indep (I.rightAt Ω ω Δ) ((I.site ω).red Δ T) :=
  (I.exists_rightAt Ω ω Δ).choose_spec.2.2 T h

theorem measurable_red_inf (Δ : ℝ) (X Y : L.Sub Unit) : Measurable fun ω => GaussianFoundations.rk ((I.site ω).red Δ X ⊓ (I.site ω).red Δ Y) :=
  (Site.measurable_red_inf Δ X Y).comp I.law_site.measurable

theorem det_sum (A : Finset Nat.Primes) (h : 0 < Δ) (X Y : L.Sub Unit) : extendedHeight (X ⊓ Y) +
    ∑ p ∈ A, ∫⁻ ω, .ofReal (Δ * (GaussianFoundations.rk ((I.site ω).red Δ X ⊓ (I.site ω).red Δ Y) - GaussianFoundations.rk (X ⊓ Y))) ∂𝒲.above p.val ≤ extendedHeight X + extendedHeight Y := by
  rw [Finset.sum_congr rfl fun (p : Nat.Primes) _ =>
    (I.law_above p).lintegral_comp (((Site.measurable_red_inf Δ X Y).sub_const _).const_mul Δ).ennreal_ofReal]
  exact Site.det_sum A h X Y

theorem det (p : Nat.Primes) (h : 0 < Δ) (X Y : L.Sub Unit) : extendedHeight (X ⊓ Y) +
    ∫⁻ ω, .ofReal (Δ * (GaussianFoundations.rk ((I.site ω).red Δ X ⊓ (I.site ω).red Δ Y) - GaussianFoundations.rk (X ⊓ Y))) ∂𝒲.above p ≤ extendedHeight X + extendedHeight Y := by
  simpa only [Finset.sum_singleton] using I.det_sum {p} h X Y

omit [Layers S] in
theorem sym [Finite Ω] [Nonempty Ω] (γ : Ω ≃ Ω) : ∃ g : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit), IsEmb g ∧ (∀ T, TensorSquare₂.Left T → g T = T) ∧
    ∀ X, g (I.right Ω X) = I.right Ω (𝒲.map γ X) := by
  obtain ⟨τ, -, hτ⟩ := I.iso γ
  obtain ⟨g, e, a, b⟩ := (FiniteCoverTheory.DivisibilityMarkings.Host.isEmb_smul τ).exists_tensor
  exact ⟨g, e, by rintro _ ⟨k, -, rfl⟩; exact a k, fun X => (b _).trans (congrArg _ (hτ X).symm)⟩

end HeightedPlaceSystem.In
end ShtukaTheory
