import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.ThetaDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.ThetaDivisorUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.EffectiveThetas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.EquationOrders
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.TotalSpaceUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.LieCoverBands

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.Link FormsAsCovers.Cover.GraphMeasures Filter Topology MeasureTheory NumberField
open FormsAsCovers.Powers.Bands (IsTheta)
open FormsAsCovers.Period.Over (extra)
open Grand.Limit (units Divisors IsConvex)

def _root_.FormsAsCovers.Summit.Total.Regular {n : ℕ} (G : Set (Grand.Chain n × (ℕ → ℝ))) : Prop := ∀ i, ∃ C, ∀ q ∈ G, 0 ≤ q.2 i + C * (q.1.z + q.1.mirror.z)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {Γ : LanglandsGroupTheory.Labels N (Fld n)} (S : Finset (Ideles.Place (Fld n))) {Fr : Ideles.DegOne (Fld n) → flow Γ}
  [NeZero n] [IsGauss (Fld n)]

theorem admissible_of_balanced {f} : f ∈ Powers.Bands.balanced R.curve.square → Admissible R (f, 0, 0) := by
  rintro ⟨θ, θ', m, rfl⟩
  have x := theta_mem_triples m.1; have y := theta_mem_triples m.2.1
  rw [show ((θ - θ', 0, 0) : Triple L' Z) = (θ, 0, 0) - (θ', 0, 0) by simp]
  exact ⟨sub_mem x y, by rw [(hasDegrees_of_mem x).deg₁_sub (hasDegrees_of_mem y)]; simp [Triple.deg₁, m.2.2.1],
    by rw [(hasDegrees_of_mem x).deg₂_sub (hasDegrees_of_mem y)]; simp [Triple.deg₂, m.2.2.2]⟩

variable (Γ) in
def larger (E : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z) : Set ((flow Γ → ℝ) × (ℕ →₀ ℝ)) := {x | ((E x.2).1, 0, 0) ∈ triples R ∧ profileDivisor (n := base n) Γ x.1 ≤ (E x.2).1 ⊔ 0}

variable (Fr) in
def IsGoodFor (𝓔 𝓥 : Set ((flow Γ → ℝ) × (ℕ →₀ ℝ))) (G : Set (Chain (base n) × (ℕ → ℝ))) : Prop := ∀ ⦃P : Type⦄ [Divisors P] (y : P → Chain (base n) × (ℕ → ℝ)),
  (∀ p, y p ∈ G) → IsChains (fun p => (y p).1) → (∀ χ, (fun p => extra (y p).2 χ) ∈ units P) →
    ∃ B : Cover.Bands (n := base n) R Γ S Fr fun p => (y p).1, (∀ p, IsFinite (y p).1 → ∀ x ∈ 𝓔, B.order p x.1 = extra (y p).2 x.2) ∧
      (∀ ψ, Profile ψ → ∀ ε > 0, ∃ χ a b, (ψ, χ) ∈ 𝓥 ∧ IsTight (fun p => (y p).1) B.order ψ ε (fun p => extra (y p).2 χ) a b) ∧
        HasThetasIn (fun p => (y p).1) B.order (.range fun χ p => extra (y p).2 χ) ∧
        HasUnitProfiles (fun p => (y p).1) B.order (fun ψ u => ∃ χ, (ψ, χ) ∈ 𝓥 ∧ u = fun p => extra (y p).2 χ) ∧
        (∀ J, ∃ χ, ∀ p, B.base.fibre J p - (y p).1.z / fdeg (base n) = extra (y p).2 χ) ∧
        ∀ ⦃P' : Type⦄ [Divisors P'] (ρ : P' → P), IsChains (fun p => (y (ρ p)).1) → (∀ χ, (fun p => extra (y (ρ p)).2 χ) ∈ units P') →
          ∀ ψ, Profile ψ → ∀ ε > 0, ∃ χ a b, (ψ, χ) ∈ 𝓥 ∧ IsTight (fun p => (y (ρ p)).1) (B.order <| ρ ·) ψ ε (fun p => extra (y (ρ p)).2 χ) a b

variable (le : legField L (base n) ≤ N.field) (group : Γ.group = Graph.Base.fixing le) (even : IsEven (n := base n) R Fr) (rich : (Powers.Bands.consts R.curve).Rich)
  (lie : Z.Lie) (two : 2 ≤ frank n) (𝓗 : Grand.Setting L (base n))
include group even rich lie two

theorem exists_isGoodFor_of_follows {more : Set (Z → ℝ)} (some : more.Countable) : ∃ 𝓜 𝓣 imitates E u, AreEquations R E u ∧
    (∀ f ∈ more, f ∈ Powers.Bands.balanced R.curve.square → ∃ χ, E χ = (f, 0, 0)) ∧ ∀ᶠ p in R.ext.copies, ∃ U cauchy steady,
      ∀ ⦃P : Type⦄ ⦃𝓛 : Filter P⦄ [CountableInterFilter 𝓛] ⦃x⦄, Hartogs.Follows 𝓗 ⟨.of N, 𝓜, 𝓣, imitates, u p, U, cauchy, steady⟩ 𝓛 x →
        ∃ G, IsGoodFor R S Fr {x | profileDivisor (n := base n) Γ x.1 ∈ Powers.Bands.balanced R.curve.square ∧ E x.2 = (profileDivisor (n := base n) Γ x.1, 0, 0)} (larger R Γ E) G ∧
          (∀ᶠ p in 𝓛, ((x p).1.det, (x p).2) ∈ G) ∧ FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G} ∧ Summit.Total.Regular G := by
  obtain ⟨⟨𝓜⟩, 𝓣, imitates⟩ := And.intro (CoverField.moderate_of_lie N lie) (CoverField.exists_two (F := .of N) n (Graph.Base.legField_base (L := L) (n := n) ▸ le))
  have half := group ▸ isHalf le
  obtain ⟨𝓕, Θ, s, near, count, ready⟩ := exists_ready R le group lie
  have bump (t) : 0 < back (base n) Θ t := mul_pos (div_pos (Real.exp_pos t) Link.field_degree_pos) ((ready ⊤ (by simp)).pos _)
  choose 𝒯 slack supplies tiny using fun K : ℕ => exists_slack near (K := K + 2) (by simp) (by have := (ready ⊤ (by simp)).fast.1; unfold back; fun_prop) bump
  have few (K) := (supplies K).countable
  choose A small good enough using fun K => (FormsAsCovers.Cover.boxes (n := base n) R Γ).exists_enough S (𝒯 K)
  have few' (K) := (small K).to_subtype
  have all := Set.countable_iUnion small
  obtain ⟨χ, prof, dense⟩ := GraphMeasures.exists_dense (flow Γ)
  choose θ B₁ B₂ early close theta₁ theta₂ signed using fun (i : {i // Window (3 / 4) 0 (χ i)} × ℕ) => exists_early (n := base n) R half i.1.2 (Nat.one_div_pos_of_nat (n := i.2))
  obtain ⟨Ω, tame, wide⟩ := have r := ready ⊤ (by simp); exists_wide (n := base n) (R := R) half r.fast r.pos (by simpa using! (r.bump 0).2)
  obtain ⟨𝓑, several, belts⟩ := exists_belts (n := base n) R half tame wide
  obtain ⟨E, u, eqs, effective, mem, h⟩ := Link.main_of_follows le rich lie 𝓗 𝓜 𝓣 imitates <| ((some.union several).image (·, 0, 0)).union <|
    (((count.insert Ω).union ((Set.countable_range fun i : _ × ℤ => Z.shift (Z.real i.2) (B₁ i.1)).union
    (Set.countable_range fun i : _ × ℤ => Z.shift (Z.real i.2) (B₂ i.1)))).image (·, 0, 0)).union <| ((((all.image (·.whole)).union
      (all.image fun J => J.whole ⊓ J.depth • crossings R)).insert (crossings R)).union (t := gens (n := base n) R (𝒯 0)) (Set.countable_range _)).image (0, ·, 0)
  have flat {f} (b : f ∈ Powers.Bands.balanced R.curve.square) : balance R (base n) (f, 0, 0) = (f, 0, 0) := by
    have a := admissible_of_balanced R b
    rw [balance, a.2, a.3, zero_smul]; exact sub_zero _
  have given (f) (m : f ∈ more) (b : f ∈ Powers.Bands.balanced R.curve.square) : ∃ χ, E χ = (f, 0, 0) :=
    flat b ▸ (mem _ (.inl ⟨f, .inl m, rfl⟩) (admissible_of_balanced R b).1).2
  specialize belts E.range fun f m t => mem _ (.inl ⟨f, .inr m, rfl⟩) (theta_mem_triples t)
  replace mem := fun T m => mem T (.inr m)
  have bands {f} (m) (t) : f ∈ trueEquationBands R (base n) E.range := mem _ (.inl ⟨f, m, rfl⟩) (theta_mem_triples t)
  have firsts {J} (m) (t) : (0, J, 0) ∈ named R (base n) E.range := mem _ (.inr ⟨J, m, rfl⟩) (first_mem t)
  replace ready := ready _ fun f m => bands (.inl (.inr m))
  have cross := (exists_crossings R).choose_spec.1
  have has (K J) (m : J ∈ A K) : HasFibre E.range J := have m := Set.mem_iUnion_of_mem K m
    ⟨firsts (.inl (.inr (.inl ⟨J, m, rfl⟩))) J.stable, firsts (.inl (.inl rfl)) cross, firsts (.inl (.inr (.inr ⟨J, m, rfl⟩))) (J.stable.inf (cross.smul J.depth_pos.le))⟩
  replace firsts := fun J m => firsts (J := J) (.inr m) (stable_gens le m)
  refine ⟨𝓜, 𝓣, imitates, E, u, eqs, given, h.mono fun p₀ ⟨U, cauchy, steady, h⟩ => ?_⟩
  have every {P₀ : Type} (𝓛 : Filter P₀) [CountableInterFilter 𝓛] (x₀) (r : Hartogs.Follows 𝓗 ⟨_, 𝓜, 𝓣, imitates, u p₀, U, cauchy, steady⟩ 𝓛 x₀) : ∃ G' : Set _,
      (∀ᶠ p in 𝓛, ((x₀ p).1.det, (x₀ p).2) ∈ G') ∧ (FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G'} ∧ Summit.Total.Regular G') ∧
      ∀ {P : Type} [Divisors P] (y : P → Chain (base n) × (ℕ → ℝ)), (∀ p, y p ∈ G') → (IsChains fun p => (y p).1) → (∀ χ, (fun p => extra (y p).2 χ) ∈ units P) →
      ∃ τ w, AreOrders (n := base n) R Γ E.range (y · |>.1) τ w ∧ (∀ T ∈ triples R, ∀ χ, E χ = balance R (base n) T → ∀ p,
        w p T - (T.deg₁ * (y p).1.z + T.deg₂ * (y p).1.mirror.z) = extra (y p).2 χ) ∧ ((∀ f ∈ trueEquationBands R (base n) E.range, ∃ χ, (E χ).1 = f ∧
          ∀ p, w p (f, 0, 0) - (Rules.mass f * (y p).1.z + Rules.comass f * (y p).1.mirror.z) = extra (y p).2 χ) ∧
        ∀ p, (y p).1.z = 0 → ∀ f ∈ Powers.Bands.balanced R.curve.square, ∀ χ, E χ = (f, 0, 0) → τ p f = extra (y p).2 χ) ∧ Sharp (n := base n) R (𝒯 0) (y · |>.1) (τ · ∘ₗ profileDivisor Γ) (w · ∘ₗ .inr .. ∘ₗ .inl ..) ∧
        ∀ K, GraphMeasures.Obeys ((FormsAsCovers.Cover.boxes (n := base n) R Γ).only (A K)) (𝒯 K) (y · |>.1) (τ · ∘ₗ profileDivisor (n := base n) Γ)
          (fun J p => w p (0, J.1.div, 0) / (fdeg (base n) * ∫ v, J.1.div v)) ⊤ := by
    obtain ⟨o, h⟩ := h r
    obtain ⟨τ, zero, spreads⟩ : ∃ τ : P₀ → (Z → ℝ) →ₗ[ℝ] ℝ, (∀ p, (x₀ p).1.det.z ≠ 0 → τ p = 0) ∧ ∀ᶠ p in 𝓛, (x₀ p).1.det.z = 0 →
        Spreads Γ.group (trueEquationBands R (base n) E.range) (graph (x₀ p).1.det) (τ p) ∧
          ∀ f ∈ trueEquationBands R (base n) E.range, τ p f = orderAt R o (fun p => (x₀ p).1.det) p (f, 0, 0) := by
      obtain ⟨G, full, k⟩ := h.spreads.exists_mem
      choose! τ k using k
      exact ⟨fun p => if (x₀ p).1.det.z = 0 then τ p else 0, fun _ z => ite_eq_right z, Eventually.mono full fun p m z => by rw [group]; simpa only [z, ite_true] using k p m z⟩
    choose T full obeys using fun K => (h.toAnchored.rules ready (has K) (supplies K).1 zero spreads).exists_top
    obtain ⟨G, full, facts⟩ := ((eventually_countable_forall (p := fun p K => p ∈ T K)).2 full |>.and <| h.eq.and <| h.bounded.and <| h.nonneg.and <| spreads.and <|
      eventually_sharp h.toAnchored ready (supplies 0).1 firsts spreads).exists_mem
    let G' := (fun p => ((x₀ p).1.det, (x₀ p).2)) '' G
    replace full : ∀ᶠ p in 𝓛, ((x₀ p).1.det, (x₀ p).2) ∈ G' := mem_of_superset full fun p m => ⟨p, m, rfl⟩
    have bounded : FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G'} := fun i => ⟨(0, .single i 1), fun q ⟨p, m, e⟩ fin => by
      rw [Prod.mk.injEq] at e; simp [Over.val, extra, abs_of_nonneg (e.2 ▸ (facts p m).2.2.1 (e.1 ▸ fin) i)]⟩
    have regular : Summit.Total.Regular G' := fun i => let ⟨F, eff, single⟩ := effective i; ⟨max F.deg₁ F.deg₂, Set.forall_mem_image.2 fun p m => by
      have k := (facts p m).2.2.2.1 F ⟨eff.mem, _, single⟩ eff.1.nonneg eff.2.nonneg eff.3.nonneg
      rw [orderAt_eq eff.mem, ← single, (facts p m).2.1, add_assoc] at k
      exact k.trans (add_le_add (by simp [extra]) ((add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (Grand.Chain.z_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Grand.Chain.z_nonneg _))).trans (mul_add ..).ge))⟩
    refine ⟨G', full, ⟨bounded, regular⟩, fun {P} _ y m chains unit => ?_⟩
    choose f m e using m
    obtain rfl := funext e
    replace facts (p) := facts _ (m p)
    have k : AreOrders (n := base n) R Γ E.range (fun p => (x₀ (f p)).1.det) (τ <| f ·) fun p => orderAt R o (fun p => (x₀ p).1.det) (f p) :=
      ⟨chains, fun ⟨t, χ, eq⟩ => Set.mem_of_eq_of_mem (funext fun p => by rw [orderAt_eq t, ← eq, (facts p).2.1]; ring) (unit χ),
        fun p _ m l => (facts p).2.2.2.1 _ m l .rfl .rfl, fun _ => zero _, (facts · |>.2.2.2.2.1)⟩
    have name (p) (z : (x₀ (f p)).1.det.z = 0) (g) (b : g ∈ Powers.Bands.balanced R.curve.square) (χ) (eq : E χ = (g, 0, 0)) : τ (f p) g = extra (x₀ (f p)).2 χ := by
      have a := admissible_of_balanced R b
      refine ((k.spreads p z).2 g ⟨a.1, χ, eq.trans (flat b).symm⟩).trans ?_
      rw [orderAt_eq a.1, flat b, a.2, a.3, ← eq, (facts p).2.1]; ring
    exact ⟨_, _, k, fun _ t _ eq p => by rw [orderAt_eq t, ← eq, (facts p).2.1]; ring, ⟨fun g ⟨t, χ, eq⟩ => ⟨χ, by simp [eq, balance], fun p => by
      rw [orderAt_eq (show (g, 0, 0) ∈ _ from t), ← show _ = balance R (base n) (g, 0, 0) from eq, (facts p).2.1]; simp [Triple.deg₁, Triple.deg₂, add_assoc]⟩, name⟩, ⟨k.lies, le, (supplies 0).1, few 0, (facts · |>.2.2.2.2.2), fun m => by simpa [Triple.deg₁, Triple.deg₂] using k.unit (firsts _ m)⟩,
      fun K => obeys K f fun p => (facts p).1 K⟩
  replace wide : ∃ Ω ∈ trueEquationBands R (base n) E.range ⊓ (mild _).map (profileDivisor (n := base n) Γ), IsTheta R.curve.square Ω ∧ ∀ u ∈ Γ.group, slow Z 1 u ≤ Ω u :=
    ⟨Ω, ⟨bands (.inl (.inl rfl)) wide.1, tame⟩, wide⟩
  refine ⟨U, cauchy, steady, fun P₀ 𝓛 _ x₀ r => ?_⟩
  obtain ⟨G', full, bounded, key⟩ := every 𝓛 x₀ r
  refine ⟨G', fun P _ y m chains unit => ?_, full, bounded⟩
  obtain ⟨τ, w, k, each, name, sharp, obeys⟩ := key y m chains unit
  obtain ⟨K, make⟩ := ((tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).eventually (GraphMeasures.exists_base (Y := flow Γ) chains)).exists
  obtain ⟨D, orders, fibre, slacks⟩ := make (supplies K) (obeys K) (fun _ => near.1) (fun θ m => (k.exists_unit (ready.signed m).1.mem).imp fun u => .imp_right fun e p fin =>
      ((k.spreads p fin.1).2 _ (ready.signed m).1.mem).trans (by rw [e, fin.1, fin.2]; ring)) fun J => by
    have := Link.field_degree_pos (n := base n); have : 0 < ∫ v, J.1.div v := J.1.pos
    convert Submodule.smul_mem _ (fdeg (base n) * ∫ v, J.1.div v)⁻¹ (k.unit (has K J J.2).div) using 2 with p
    simp only [Triple.deg₁, Triple.deg₂]
    generalize ∫ v, J.1.div v = a at this; simp; field_simp
  refine ⟨⟨⟨_, k.lies.nonneg, k.lies.plain, fun {ψ} window ε pos => ?_, _, sharp.areFibres, degree (n := base n) R, fun _ ε => ?_, fun 𝔭 _ _ a e _ => sharp.squeeze a 𝔭 e⟩, A K, 𝒯 K,
    ⟨small K, few K⟩, good K, (supplies K).1, enough K, D, orders, fibre ▸ obeys K, fun j => ⟨_, (slacks j).2.1, (slacks j).1, (supplies K).small j⟩,
    have ⟨m, e⟩ := fast_mild (n := base n) (Γ := Γ) ready.fast
    ⟨_, m, fun _ => (bump _).le, k.exists_max m (fun _ => (bump _).le) (by simpa [e] using! (ready.bump 0).1), fun j y l => by
      rw [(slacks j).1, two_nsmul]; exact (add_le_add (tiny K j _ l) (tiny K j _ l)).trans_eq (by dsimp; ring)⟩, fun m c _ => k.above half ready wide m c,
      k.thetas half ready wide, fun J => by rw [fibre]; exact k.unit_fibre (has K J J.2)⟩,
    fun p fin x m => name.2 p fin.1 _ m.1 _ m.2, fun ψ a ε e => by
      obtain ⟨f, m, l, tight⟩ := k.exists_tight half ready wide a e
      obtain ⟨χ, rfl, eq⟩ := name.1 f m
      exact ⟨χ, _, _, ⟨m.1, le_sup_of_le_left l⟩, funext eq ▸ tight⟩, 
      k.thetasIn half ready wide fun f m => (name.1 f m).imp fun _ e => (funext e.2).symm,
      k.hasBelts (y := fun p χ => extra (y p).2 χ) (fun _ => ⟨by simp [extra], by simp [extra]⟩) sharp belts firsts each, fun J => by
        obtain ⟨t, χ, eq⟩ := (has K J J.2).div
        refine ⟨(fdeg (base n) * ∫ v, J.1.div v)⁻¹ • χ, fun p => ?_⟩
        have := Link.field_degree_pos (n := base n); have : 0 < ∫ v, J.1.div v := J.1.pos
        refine (congrArg (· - _) (congrFun₂ fibre J p)).trans ?_
        rw [show ∀ t : ℝ, extra (y p).2 (t • χ) = t * extra (y p).2 χ by simp [extra], ← each _ t χ eq p]
        simp only [Triple.deg₁, Triple.deg₂]
        generalize ∫ v, J.1.div v = a at this; simp; field_simp,
      fun P' _ ρ chains unit ψ a ε e => by
        have k' : AreOrders (n := base n) R Γ E.range (fun p => (y (ρ p)).1) (τ <| ρ ·) (w <| ρ ·) := ⟨chains, fun ⟨t, χ, eq⟩ => Set.mem_of_eq_of_mem (funext fun p => each _ t χ eq (ρ p)) (unit χ),
          fun p => k.nonneg (ρ p), fun p => k.zero (ρ p), fun p => k.spreads (ρ p)⟩
        obtain ⟨f, m, l, tight⟩ := k'.exists_tight half ready wide a e
        obtain ⟨χ, rfl, eq⟩ := name.1 f m
        exact ⟨χ, _, _, ⟨m.1, le_sup_of_le_left l⟩, funext (eq <| ρ ·) ▸ tight⟩⟩
  · obtain ⟨⟨i, under⟩, j, tiny⟩ := And.intro (dense window.1 _ (half_pos pos)) (exists_nat_one_div_lt (half_pos pos))
    let x : {i // Window (3 / 4) 0 (χ i)} × ℕ := (⟨i, prof i, fun z => window.near fun e => z (((under _).1.trans_eq e).antisymm ((prof i).1 _))⟩, j)
    exact ⟨θ x, early x, fun y l => (abs_sub_le _ (χ i y) _).trans ((add_le_add ((close x y l).trans tiny.le)
      (abs_le.2 (by constructor <;> linarith [under y]))).trans_eq (add_halves ε)), k.sized (theta₁ x) (theta₂ x) (signed x) fun j =>
        ⟨bands (.inr (.inl ⟨(x, j), rfl⟩)) (Eqns.isTheta_shift (theta₁ x) _), bands (.inr (.inr ⟨(x, j), rfl⟩)) (Eqns.isTheta_shift (theta₂ x) _)⟩⟩
  obtain ⟨𝓖, -, -, uses⟩ := Total.exists_setting (L := L) two Classical.ofNonempty (S := ∅) (by simp)
  obtain ⟨C, -⟩ := Total.exists_core two uses 𝓗 ⟨_, 𝓜, 𝓣, imitates, u p₀, U, cauchy, steady⟩ Classical.ofNonempty
  obtain ⟨P₁, _, x₁, r⟩ := FormsAsCovers.Cover.Model.exists_carries (C.variety.sized steady)
    ((C.variety.sized steady).livesOn (S := .univ) ((Square.livesOn_round C).mono fun _ ⟨p, _, e⟩ => ⟨p, trivial, e⟩))
  obtain ⟨G', full, bounded, key⟩ := every _ x₁ (Hartogs.follows_self C r.toRealises)
  obtain ⟨P, _, x, places⟩ := FormsAsCovers.Cover.Model.exists_places (S := {q | (q.1.det, q.2) ∈ G'}) C.variety steady two (r.lives full) bounded.1
  obtain ⟨τ, w, k, -, -, sharp, -⟩ := key (fun p => ((x p).1.det, (x p).2)) (places.mem · |>.1) places.dets fun χ => (places.mem_units _).2 ⟨(0, χ), by simp [Over.val]⟩
  refine sharp.degree_near ⟨by omega, (convex_legs k.1).1, (convex_legs k.1).2.1, Thick.exists_pos places.toRealises, fun {φ} a z => ?_⟩ lie even
  have pos := a.2.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) a.3 a.1 z.ne'
  obtain ⟨u, m, s, near, l⟩ := k.above half ready wide (neg_mem (mem_weightDominated a)) a.2.neg (half_pos pos)
  rw [integral_neg'] at near
  exact ⟨-u, neg_mem m, -s, by linarith [le_of_abs_le near], fun p z => by
    have := (l p z).1; simp only [map_neg] at this; exact (neg_le.1 this).trans_eq' (by dsimp; ring)⟩

theorem exists_good_of_follows : ∃ X : Total.Surface L n, X.F = .of N ∧ ∀ ⦃P : Type⦄ ⦃𝓛 : Filter P⦄ [CountableInterFilter 𝓛] ⦃x⦄, Hartogs.Follows 𝓗 X 𝓛 x →
    ∃ G, IsGood R S Fr G ∧ (∀ᶠ p in 𝓛, ((x p).1.det, (x p).2) ∈ G) ∧ FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G} := by
  obtain ⟨𝓜, 𝓣, imitates, _, u, -, -, h⟩ := exists_isGoodFor_of_follows R S le group even rich lie two 𝓗 Set.countable_empty
  obtain ⟨p, U, cauchy, steady, h⟩ := h.exists
  exact ⟨⟨_, 𝓜, 𝓣, imitates, u p, U, cauchy, steady⟩, rfl, fun _ _ _ _ r => (h r).imp fun _ => .imp (fun h _ _ y a b c => (h y a b c).nonempty) (.imp_right And.left)⟩

end FormsAsCovers.Summit.Cover
