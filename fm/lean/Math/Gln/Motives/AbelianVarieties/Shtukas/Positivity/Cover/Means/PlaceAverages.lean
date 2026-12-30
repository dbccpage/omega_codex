import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.ColoursFromCover
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Means.StepFunctions
import Gln.Motives.AbelianVarieties.Model.Average.Depth
import Gln.Motives.AbelianVarieties.Model.Pushforward
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ShtukaTheory.Positive.PlaceMeans
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter ShtukaTheory.ModelOverPrimes ShtukaTheory.Model
open GaussianFoundations (Lin Sheaves Places)
open GaussianFoundations.Motives (Aut)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (isEmb_smul)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} (I : 𝒲.In S) {Ω Ω' : Type}

theorem marks_sub {m : PrimePlace L → 𝒲.Flag Ω} (h : Marks Zn.D m) : Marks Zn.D fun x => GaussianFoundations.Flag.map (m x) I.sub :=
  h.map (GaussianFoundations.Flag.map · I.sub) (GaussianFoundations.Flag.map_zero _)

theorem stable {m : PrimePlace L → 𝒲.Flag Ω} (h : Marks Zn.D m) : ∃ y : 𝒲.Flag Ω, GaussianFoundations.Flag.map y I.sub = av Zn.D fun x => GaussianFoundations.Flag.map (m x) I.sub := by
  have e := I.embed Ω
  have g (τ : Aut L) := (isEmb_smul τ).embed.toIsSpec
  have key (τ : Aut L) (t) : τ • (av Zn.D fun x => GaussianFoundations.Flag.map (m x) I.sub) t = (av Zn.D fun x => GaussianFoundations.Flag.map (m x) ((Aut.toMap τ).comp I.sub)) t := by
    refine (flagMap_apply (g τ) _ t).symm.trans (congrArg (DFunLike.coe (F := GaussianFoundations.Flag _) · t) ?_)
    rw [← av_map₂ (isEmb_smul τ) (marks_sub I h)]
    exact congrArg _ (funext fun x => GaussianFoundations.Flag.map_map _ _ _)
  refine exists_flagMap_eq e fun t => I.full Ω (fun σ τ k => ?_) fun τ T _ k => ?_
  · rw [key, key, show (Aut.toMap σ).comp (I.sub (Ω := Ω)) = (Aut.toMap τ).comp I.sub from DFunLike.ext _ _ k]
  · rw [key]
    exact on_average₂ (h.map (GaussianFoundations.Flag.map · ((Aut.toMap τ).comp I.sub)) (GaussianFoundations.Flag.map_zero _)) (fun x t => k _) t

theorem map_map_sub_comm {f : GaussianFoundations.Flag.Map (𝒲.L Ω) (𝒲.L Ω')} {φ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (a : GaussianFoundations.Flag.Map.IsEmb f) (b : GaussianFoundations.Flag.Map.IsEmb φ)
    (h : ∀ X, I.sub (f X) = φ (I.sub X)) (y) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y f) I.sub = GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y I.sub) φ :=
  GaussianFoundations.Flag.ext fun _ => h _

open Classical in
def hn (C : 𝒲.Place → 𝒲.Flag Ω) : 𝒲.Flag Ω :=
  Function.invFun (GaussianFoundations.Flag.map · I.sub) (av Zn.D fun x => GaussianFoundations.Flag.map (if h : x ∈ S.good then C (I.place (⟨x, h⟩, 1)) else 0) I.sub)

theorem hn_eq {m : PrimePlace L → 𝒲.Flag Ω} (h : Marks Zn.D m) :
    GaussianFoundations.Flag.map (hn I fun ω => m (I.site ω).x) I.sub = av Zn.D fun x => GaussianFoundations.Flag.map (m x) I.sub := by
  classical
  have e (x) : (if h : x ∈ S.good then m (I.site (I.place (⟨x, h⟩, 1))).x else 0) = S.good.indicator m x := by
    simp only [I.site_place]
    exact dite_eq_ite.trans (Set.indicator_apply ..).symm
  have k := marks_indicator S h
  simp only [hn, e]
  exact (Function.invFun_eq (stable I k)).trans (average_congr_ae (marks_sub I k) (marks_sub I h)
    (S.conull.mono fun x i => by rw [Set.indicator_of_mem i]))

theorem integral_eq (g : Site S → ℝ) : ∫ ω, g (I.site ω) = ∫ ω, g ω := by
  by_cases m : AEStronglyMeasurable fun ω => g (I.site ω)
  · rw [← I.law.map_eq] at m ⊢
    rw [integral_map I.law.aemeasurable m]
    simp [I.site_place, integral_fun_fst]
  · rw [integral_non_aestronglyMeasurable m, integral_non_aestronglyMeasurable fun k => m (k.comp_measurePreserving I.law_site)]

theorem integral_plain (g : PrimePlace L → ℝ) : ∫ ω, g (I.site ω).x = ∫ x, g x ∂allPlaces Zn.D :=
  (integral_eq I fun ω => g ω.x).trans (Site.integral_x g)

theorem ae_site {P : PrimePlace L → Prop} (h : ∀ᵐ ω, P (I.site ω).x) : ∀ᵐ x ∂allPlaces Zn.D, P x := by
  rw [← (Site.measurePreserving_x (S := S)).map_eq, Site.measurableEmbedding_x.ae_map_iff]
  refine (Measure.ae_ae_of_ae_prod (I.law.quasiMeasurePreserving.ae h)).mono fun ω h => ?_
  obtain ⟨a, h⟩ := h.exists
  simpa only [I.site_place] using h

structure Fits (X : Colours 𝒲) : Prop where
  harderNarasimhan_def {Ω : Type} (C : 𝒲.Place → 𝒲.Flag Ω) : X.hn C = hn I C
  real {c : 𝒲.Place → ℝ} : X.Step c → ∃ c', Marks Zn.D c' ∧ c = fun ω => c' (I.site ω).x
  flag {Ω : Type} {C : 𝒲.Place → 𝒲.Flag Ω} : X.Step C → ∃ C', Marks Zn.D C' ∧ C = fun ω => C' (I.site ω).x

variable {I} in
theorem Fits.means {X : Colours 𝒲} (H : Fits I X) : X.Means where
  harderNarasimhan_prime {Ω} _ _ C h _ := (I.embed Ω).map_injective <| by
    simp only [H.harderNarasimhan_def, I.prime_site, I.hn_eq h]
    exact hn_eq I (Zn.marks h)
  harderNarasimhan_move {Ω Ω'} _ _ e C h := (I.embed Ω').map_injective <| by
    obtain ⟨C, s, rfl⟩ := H.flag h
    obtain ⟨f, -, k⟩ := I.iso e
    have k := map_map_sub_comm I (𝒲.embed_map e) (isEmb_smul f).embed k
    simp only [H.harderNarasimhan_def, System.move_eq, k, hn_eq I s, hn_eq I (s.map (GaussianFoundations.Flag.map · (𝒲.mapM e)) (GaussianFoundations.Flag.map_zero _))]
    exact av_map₂ (isEmb_smul f) (marks_sub I s)
  harderNarasimhan_mono {Ω} _ _ C C' h k l := ((I.embed Ω).map_le).1 <| by
    obtain ⟨C, s, rfl⟩ := H.flag h
    obtain ⟨C', s', rfl⟩ := H.flag k
    rw [H.harderNarasimhan_def, H.harderNarasimhan_def, hn_eq I s, hn_eq I s']
    exact average_mono_of_ae_le (marks_sub I s) (marks_sub I s') (ae_site I (l.mono fun _ => ((I.embed Ω).map_le).2))
  length_harderNarasimhan {Ω} _ _ C h := by
    obtain ⟨C, s, rfl⟩ := H.flag h
    rw [H.harderNarasimhan_def, integral_plain I fun x => GaussianFoundations.Flag.mean (C x)]
    simpa only [← hn_eq I s, (I.embed Ω).mean] using mean_av₂ (marks_sub I s)
  harderNarasimhan_shift {Ω} _ _ C c h k := (I.embed Ω).map_injective <| by
    obtain ⟨C, s, rfl⟩ := H.flag h
    obtain ⟨c, t, rfl⟩ := H.real k
    simp only [H.harderNarasimhan_def, integral_plain I c, hn_eq I (s.map₂ t GaussianFoundations.Flag.shift (shift_zero 0)), hn_eq I s, GaussianFoundations.Flag.map_shift]
    exact average_shift_eq (marks_sub I s) t
  harderNarasimhan_oplus {Ω Ω'} _ _ _ _ C C' h k := (I.embed _).map_injective <| by
    obtain ⟨C, s, rfl⟩ := H.flag h
    obtain ⟨C', s', rfl⟩ := H.flag k
    obtain ⟨φ, ψ, p, a, b⟩ := I.prod Ω Ω'
    have l := 𝒲.embed_inl Ω Ω'
    have r : GaussianFoundations.Flag.Map.IsEmb (𝒲.inrFlagMap₃ Ω : GaussianFoundations.Flag.Map (𝒲.L Ω') _) := (GaussianFoundations.Flag.Map.IsEmb.comp (𝒲.embed_map (.prodComm Ω' Ω)) (𝒲.embed_inl Ω' Ω) :)
    simp only [H.harderNarasimhan_def]
    refine (hn_eq I (s.map₂ s' 𝒲.oplus (by simp [System.oplus_eq_map]))).trans ?_
    simp only [System.oplus_eq_map, (I.embed _).map_add, map_map_sub_comm I l p.left.embed a, map_map_sub_comm I r p.right.embed b, hn_eq I s, hn_eq I s']
    exact av_map_add_map p (marks_sub I s) (marks_sub I s')
  le_pair_harderNarasimhan {Ω} _ _ C z h := by
    obtain ⟨C, s, rfl⟩ := H.flag h
    have e := I.embed Ω
    rw [H.harderNarasimhan_def, integral_plain I fun x => GaussianFoundations.Flag.pair (C x) z]
    simpa only [← hn_eq I s, e.pair, flagMap_apply e.toIsSpec, Preworld.height, I.ht_eq] using
      integral_pair_sub_pair_av_le (GaussianFoundations.Flag.map z I.sub) (marks_sub I s)
  height_harderNarasimhan {Ω} _ _ C b h k c := by
    obtain ⟨C, s, rfl⟩ := H.flag h
    obtain ⟨b, t, rfl⟩ := H.real k
    have e := I.embed Ω
    rw [H.harderNarasimhan_def, integral_plain I b]
    simpa only [← hn_eq I s, flagMap_apply e.toIsSpec, Preworld.height, I.ht_eq] using
      lintegral_eht_av_le (marks_sub I s) t (ae_site I (.of_forall fun ω => inCap_map _ (c ω)))
  distOne_harderNarasimhan {Ω} _ _ C C' b h h' k c c' := by
    obtain ⟨C, s, rfl⟩ := H.flag h
    obtain ⟨C', s', rfl⟩ := H.flag h'
    obtain ⟨b, t, rfl⟩ := H.real k
    have e := I.embed Ω
    have := dist1_av S (marks_sub I s) (marks_sub I s') t (ae_site I (.of_forall fun ω => inCap_map _ (c ω)))
      (ae_site I (.of_forall fun ω => inCap_map _ (c' ω)))
    rw [← hn_eq I s, ← hn_eq I s', e.dist, ← integral_plain I b, ← integral_eq I, ← H.harderNarasimhan_def, ← H.harderNarasimhan_def] at this
    refine this.trans_eq (congrArg (fun g : 𝒲.Place → ℝ => 100 * √((∫ ω, b (I.site ω).x) * ∫ ω, g ω)) (funext fun ω => ?_))
    obtain ⟨f, a, q⟩ := I.red_eq ω (2 * b (I.site ω).x) Ω
    have q (y : 𝒲.Flag Ω) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y I.sub) ((I.site ω).red (2 * b (I.site ω).x)) =
        GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y (𝒲.red ω (2 * b (I.site ω).x)).subFlagMap₂) f := GaussianFoundations.Flag.ext fun _ => (q _).symm
    simp only [System.Hom.flag_eq_map, q, a.dist]

end ShtukaTheory.Positive.PlaceMeans

namespace ShtukaTheory.Positive.Cover
open MeasureTheory Set Filter ShtukaTheory.ModelOverPrimes PlaceMeans
open AbelianMotives (Z QGroup)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Motives (Onto IsPart)
open GaussianFoundations.Crossings (IsFrob)
open GaussianFoundations.Integers (PrimePlace)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} {𝒵 : Flow}
  {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

theorem exists_colours (F : Fit Zn c γ) (I : 𝒲.In S) [Layers S] {G : QGroup} (π₀ : Onto 𝒵 (Z.flow G)) (lie : (Z.flow G).Lie)
    (T : Finset ℕ) : ∃ q₀ lt g m, ∃ hn : ∀ {Ω : Type}, (𝒲.Place → 𝒲.Flag Ω) → 𝒲.Flag Ω,
      Colours.Means ⟨G, g, m, T, q₀, lt, hn⟩ ∧ Carries ⟨G, g, m, T, q₀, lt, hn⟩ I c π₀ := by
  classical
  have := Tied.arith F.toTied
  choose θ me _ frob using GaussianFoundations.Crossings.exists_frob c π₀
  obtain ⟨n, bound⟩ := (((eventually_cofinite.1 (GaussianFoundations.Crossings.eventually_unramified c π₀ lie)).image Subtype.val).union
    T.finite_toSet).bddAbove
  have fr (q : Nat.Primes) (l : n + 5 ≤ q.val) : IsFrob c π₀ q (θ q) :=
    frob q (by_contra fun no => by have : q.val ≤ n := bound (.inl ⟨q, no, rfl⟩); omega)
  let e (r : Nat.Primes) : Nat.Primes := if h : (natOf r).Prime then ⟨_, h⟩ else r
  have m : Measurable fun ω => Z.g (θ (e (I.site ω).r) (I.site ω).v) :=
    (measurable_from_prod_countable_right (f := fun x : PrimePlace L => Z.g (θ (e x.1) x.2)) fun r => Z.measurable_g.comp (me (e r))).comp
      (Site.measurableEmbedding_x.measurable.comp I.law_site.measurable)
  let X : Colours 𝒲 := ⟨G, _, m, T, n + 5, fun q i => by have : q ≤ n := bound (.inr i); omega, hn I⟩
  have col (q : Nat.Primes) (ω) (h : 𝒲.char ω = q.val) : X.g ω = Z.g (θ q (I.site ω).v) := by
    rw [I.char_site, Site.site_underlyingPrime_p] at h
    have : e (I.site ω).r = q := (dite_eq_left (h ▸ q.2)).trans (Subtype.ext h)
    rw [← this]
  have st (q : Nat.Primes) (l : X.q₀ ≤ q.val) : ∃ θ : L.Place → X.G, (∀ U, MeasurableSet U → IsPart Zn.primes q (θ ⁻¹' U)) ∧
      ∀ ω, 𝒲.char ω = q.val → X.g ω = θ (I.site ω).v :=
    ⟨fun v => Z.g (G := G) (θ q v), fun U u => F.parts π₀ lie (le_add_self.trans l) (fr q l) (Z.measurable_g u), col q⟩
  refine ⟨_, X.lt, _, m, hn I, Fits.means (I := I) (X := X) ⟨fun _ => rfl, simple_of_step I st, simple_of_step I st⟩,
    le_add_self, fun q l => ⟨_, fr q l, col q⟩, fun h => ?_⟩
  obtain ⟨C, s, rfl⟩ := simple_of_step I st h
  have k (ω) : C (I.site ω).x = S.good.indicator C (I.site ω).x := (indicator_of_mem (I.site ω).mem _).symm
  refine ⟨_, marks_indicator S s, k, fun _ i => indicator_of_notMem i _, ?_⟩
  rw [funext k]
  exact hn_eq I (marks_indicator S s)

end ShtukaTheory.Positive.Cover
