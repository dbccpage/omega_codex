import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.OrdinaryDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.TwoVarietyAlgebra
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.BoxProfileDependence

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open FormsAsCovers.Tests.Space FormsAsCovers.Period Filter Topology NumberField MeasureTheory Grand.GradedComplexes
open FormsAsCovers.Tests (Cox Sheaves)
open FormsAsCovers.Tests.Cox (ob)
open Grand (HasField Fld Chain fdeg)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (IsGauss IsChains RankOne)
open FormsAsCovers.Summit.Cover (mild HasThetaClasses mem_mild_of_weightDominated)
open FormsAsCovers.Cover.GraphMeasures (weightDominated)
open Transport (Dom IsAmple)
open RamanujanBound (Axes BigLength)

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] [RankOne n] {Y : GaussianFoundations.Flow}
  {c : P → Chain n} {c₀ : P₀ → Chain n} {τ₀ : P₀ → (Y → ℝ) →ₗ[ℝ] ℝ} {θ ψ : Y → ℝ} {ε : ℝ} (lies : Summit.Cover.Lies c₀ τ₀) (t : HasThetaClasses c₀ τ₀)
include lies t

theorem exists_above (late : θ ∈ weightDominated Y 2) (cont : Continuous θ) (θ0 : 0 ≤ θ) (int : Integrable θ) (pos : 0 < ε) :
    ∃ E g, InClass c₀ E g ∧ g.2 ≤ (∫ y, θ y) + 2 * ε ∧ ∀ p, (c₀ p).z = 0 → τ₀ p θ ≤ E p := by
  let Ω (y : Y) := Real.exp (Y.pos y / 2 - |Y.pos y|)
  have m : Ω ∈ mild Y := ⟨1, by simp [Ω]⟩
  obtain ⟨W, b, cls, _, -, wide⟩ := t.wide m
  obtain ⟨⟨a, cls⟩, δ, δ0, lt⟩ := And.intro (inClass_of cls) (exists_pos_mul_lt pos b)
  have profile : Profile fun y => (θ y - δ * Ω y) ⊔ 0 := ⟨fun _ => le_sup_right, by fun_prop, by
    obtain ⟨W, w, l⟩ := late
    obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (w.mono (r := -1) (by norm_num)).le (w.mono (r := 2) (by norm_num)).le
    refine .intro (Y.isCompact_preimage_pos (isCompact_closedBall 0 (2 * ((A ⊔ B) / δ)))) fun y far => sup_eq_right.2 (sub_nonpos.2 ?_)
    rw [Set.mem_preimage, mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at far
    have top : A ⊔ B ≤ δ * Real.exp (|Y.pos y| / 2) := (div_le_iff₀' δ0).1 (by linarith [Real.add_one_le_exp (|Y.pos y| / 2)])
    obtain e | e := abs_choice (Y.pos y)
    · grw [l y |> le_of_abs_le, a, le_sup_left.trans top, mul_assoc, ← Real.exp_add]; unfold Ω; gcongr _ * Real.exp ?_; linarith
    grw [l y |> le_of_abs_le, b, le_sup_right.trans top, mul_assoc, ← Real.exp_add]; unfold Ω; gcongr _ * Real.exp ?_; linarith⟩
  obtain ⟨E, _, g, _, ⟨k, -⟩, -, near, -, le⟩ := exists_near lies t profile pos
  refine ⟨_, _, k.add (cls.smul δ0.le), ?_, fun p z => ?_⟩
  · have := integral_mono (profile.2.integrable_of_hasCompactSupport profile.3) int fun y => sup_le (sub_le_self _ (by positivity)) (θ0 y)
    dsimp; linarith [le_of_abs_le near]
  grw [lies.mono (mem_mild_of_weightDominated late) (add_mem profile.mild (Submodule.smul_mem _ δ m)) fun y => sub_le_iff_le_add.1 le_sup_left, map_add, map_smul, (le p z).1, (wide p z).2]; rfl

theorem exists_over (profile : Profile ψ) (pos : 0 < ε) : ∃ E e g h, InClass c₀ E g ∧ InClass c₀ e h ∧ g.2 - (∫ y, ψ y) ∈ Set.Ico 0 ε ∧ h.2 ≤ ε ∧
    ∃ θ ∈ mild Y, ∀ p, (c₀ p).z = 0 → τ₀ p ψ ≤ E p ∧ E p ≤ τ₀ p ψ + e p ∧ E p ≤ τ₀ p θ := by
  have I0 : 0 ≤ ∫ y, ψ y := integral_nonneg profile.1
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt (half_pos pos) ((∫ y, ψ y) + ε / 2)
  obtain ⟨γ, γ0, small, big⟩ : ∃ γ > 0, γ ≤ ε / 2 ∧ ∀ b ≥ 0, (∫ y, ψ y) - γ ≤ b → ∫ y, ψ y ≤ b + δ * b := by
    obtain z | p := I0.eq_or_lt
    · exact ⟨_, half_pos pos, le_rfl, fun b _ _ => z.ge.trans (by positivity)⟩
    exact ⟨ε / 2 ⊓ δ * (∫ y, ψ y) / (1 + δ), by positivity, inf_le_left, fun b _ l => by grw [← l, inf_le_right]; exact le_of_eq (by field_simp; ring)⟩
  obtain ⟨E, e, b, b', x, y, near, tiny, θ, m, le⟩ := t.near profile γ γ0
  obtain ⟨⟨a, x⟩, a', y⟩ := And.intro (inClass_of x) (inClass_of y)
  rw [abs_le] at near
  have : δ * b < ε / 2 := lt.trans_le' (by rw [mul_comm]; gcongr; linarith)
  refine ⟨_, _, _, _, x.add (x.smul δ0.le), y.add (x.smul δ0.le), ⟨sub_nonneg.2 (big b x.1.1.2 (by linarith)), by dsimp; linarith⟩, by dsimp; linarith,
    (1 + δ) • (ψ + θ), Submodule.smul_mem _ _ (add_mem profile.mild m), fun p z => ?_⟩
  obtain ⟨eq, low, high⟩ := le p z
  simp only [map_smul, map_add, ← eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨le_add_of_le_of_nonneg low (mul_nonneg δ0.le (x.1.2 p)), by linarith, by grw [← high]; linarith⟩

omit lies t in
theorem eventually_unit {u : P → ℝ} (m : u ∈ units P) : ∀ᶠ T in (total P).rich, ∀ s ∈ [(1 : ℝ), -1], s • u ∈ T.Nef :=
  (List.finite_toSet _).eventually_all.2 fun s _ => Tests.Space.eventually_nef (Y := total P) (Divisors.unit_mem (Submodule.smul_mem _ s m))

set_option maxHeartbeats 1200000 in
theorem exists_ordinary [HasPlainBands c] {P' : Type} [Divisors P'] {c' : P' → Chain n} {τ' : P' → (Y → ℝ) →ₗ[ℝ] ℝ} {ℓ'} (above' : IsAbove c₀ c' ℓ')
    (pull' : ∀ p, (c' p).z = 0 → ∀ θ ∈ Summit.Cover.mild Y, τ' p θ = ℓ' (τ₀ · θ) p) {ℓ 𝒯 τ f} {𝓑 : Boxes (Fld n) Y ι} {D : Base 𝓑 (total P) 𝒯} (k : IsChains c) (above : IsAbove c₀ c ℓ) (orders : FormsAsCovers.Cover.GraphMeasures.HasOrders c τ D)
    (deg : HasDegrees D (slow c)) (pull : ∀ p, (c p).z = 0 → ∀ θ ∈ Summit.Cover.mild Y, τ p θ = ℓ (τ₀ · θ) p) (J) (cls : InClass c₀ f (1, 0)) (fibre : D.fibre J = ℓ f) (mem : ψ ∈ 𝒯) :
    ∃ 𝓤 ⊆ polar c₀, 𝓤.Countable ∧ ∀ᶠ T in (total P).rich, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
      {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Module ℝ G] {K : Cox 𝔸 P} (reg) {A' : Type} [Ring A'] {d} {F : Tests.Filtration (convex P') d A'}
      {O : Over 𝒜} {z z'} {α : Acts F (fast c') (slow c') O K z z'} {A 𝓡 𝓥 W fibres} (X : Finer.Cover R α A 𝓡 𝓑 𝒯), letI 𝕋 := K.sheaves reg R
      𝕋.Nef = T.Nef → Both c c' c₀ 𝓥 ℓ ℓ' α 𝓡 → 𝓤 ⊆ 𝓥 → X.Uses c τ' fibres W → fibres J = ℓ' f → ∀ ⦃h ν U⦄, IsAmple A h → Tendsto ν (𝓝[>] 0) (𝓝 0) →
      (∀ g, 0 ≤ K.ord g → ((O.cox K).form g).x ∈ U) → ∀ μ a : ℝ, ∀ ε > 0, ∀ᶠ p : ℕ in atTop, ∀ ⦃V δ v⦄ (light : IsLight A 𝓡 U (h + (4 * p) • z) (μ * p) V ν),
        𝕋.IsTest (𝕋.LiesOn (D.special (𝓑.prime J))) a δ → (X.system light.tied).Has reg J ψ δ v → |v - δ (D.box 𝕋 (low (O.map 𝔸) (ob V)) J ψ)| ≤ ε := by
  have profile := deg.supply.profile mem; have small (i : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := i)
  have sharp {p} (l : 0 < D.fibre J p) : (c p).z = 0 := Summit.Cover.sharp_of_leg ((D.z_pos l).trans_eq (congrFun₂ orders.legs.1 _ p))
  have slack (i : ℕ) : ∃ e g, InClass c e g ∧ g.2 ≤ 6 * (1 / (i + 1)) ∧ ∀ p, 0 < D.fibre J p → τ p ψ ≤ D.band ψ p + e p := by
    obtain ⟨j, tiny, ⟨θ, m, low, high⟩, le⟩ := ((deg.slack.eventually_le_const (small i)).and ((D.near mem).and (D.leBandFunction J mem))).exists
    obtain ⟨o, s0⟩ := D.slack_mem j
    obtain ⟨b, b0, le⟩ := le (sub_mem (sub_mem m o) o) (by simpa using high)
    obtain ⟨e, g, x, l, top⟩ := exists_above lies t (deg.late o) (orders.continuous o) s0 (deg.integrable o) (small i)
    refine ⟨_, _, ((above.inClass x).smul two_pos.le).add ((inClass_leg k (𝓑.prime J)).smul b0), by dsimp; linarith, fun p q => ?_⟩
    have h₁ := deg.nonneg p (sub_mem (deg.late m) (FormsAsCovers.Cover.GraphMeasures.mem_weightDominated profile)) (sub_nonneg.2 low); have h₂ := le p q
    grw [Pi.inf_apply, inf_le_left, show D.z _ p = Summit.Cover.leg c (𝓑.prime J) p from congrFun₂ orders.legs.1 _ p] at h₂
    simp only [orders.order, map_sub] at h₁ h₂
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [pull p (sharp q) (D.slack j) (Summit.Cover.mem_mild_of_weightDominated (deg.late o)), above.le top p (sharp q)]
  choose s gs cs ds slack using slack
  choose E e g g' cE ce near tiny θ mild le using fun i => exists_over lies t profile (small i)
  have cx (i) := (above.inClass (ce i)).add (cs i); have band := D.band_mem_div mem; have dE (i) := (above.inClass (cE i)).div k
  refine ⟨insert _ (.range fun i => _), Set.insert_subset ⟨_, _, cls, rfl⟩ (Set.range_subset_iff.2 fun i => ⟨_, _, cE i, rfl⟩), (Set.countable_range _).insert _, ?_⟩
  filter_upwards [eventually_nef (eventually_inf (D.legs_div (𝓑.prime J)).1 band), eventually_nef <| (eventually_div band).and <| (eventually_div (D.fibre_div J)).and <|
    eventually_countable_forall.2 fun i => (eventually_div (dE i)).and <| (eventually_div ((cx i).div k)).and <|
      (eventually_eff (sub_mem band (dE i))).and (eventually_eff (sub_mem (sub_mem (dE i) band) ((cx i).div k))),
    eventually_nef <| eventually_countable_forall.2 fun i => (eventually_unit (above.inClass (cE i)).2).and (eventually_unit (cx i).2)]
  intro T inf div convex G B S _ _ _ _ _ 𝒜 _ r _ 𝔸 R _ _ _ _ K reg A' _ d F O z z' α A 𝓡 𝓥 W fibres X eq both sub uses same h ν U am lim all μ a ε pos
  let 𝕊 := (O.cox K).sheaves A.regular R
  have ord {u} (m : u ∈ 𝕊.Div) : K.ord (K.deg u) = u := by obtain ⟨g, rfl⟩ := (Cox.mem_div _).1 m; exact congrArg _ (K.deg_ord g)
  obtain ⟨⟨d₁, d₂, d₃⟩, convex⟩ := And.intro (div 𝕊 eq) (convex 𝕊 eq)
  have nef {g} (m : K.ord g ∈ 𝕊.Nef) : g ∈ A.nef := let ⟨x, m, e⟩ := m; X.nef ▸ ((K.deg_ord x).symm.trans ((congrArg K.deg e).trans (K.deg_ord g)) ▸ m)
  have nz : z ∈ A.nef := X.nef ▸ (X.spot (𝓑.prime J)).nef
  obtain ⟨b, one, dz, dU⟩ : ∃ b ≥ (1 : ℝ), Dom A (b • h) z' ∧ Dom A (b • h) (K.deg (D.band ψ)) := let ⟨x, u⟩ := exists_dom am z'; let ⟨y, v⟩ := exists_dom am (K.deg (D.band ψ))
    ⟨1 ⊔ x ⊔ y, by simp, u.of_le am.nef (by simp), v.of_le am.nef (by simp)⟩
  have dom {u g} {x : ℝ} {p : ℕ} (cls : InClass c (K.ord u) g) (m : ∀ s ∈ [(1 : ℝ), -1], s • (K.ord u - plane (fast c) (slow c) g) ∈ 𝕊.Nef) (l₁ : g.1 ≤ x * (4 * p)) (l₂ : g.2 * b ≤ x) :
      Dom A (x • (h + (4 * p) • z)) u :=
    have k : Dom A 0 (u - plane z z' g) := ⟨nef (by simpa [both.poles] using m 1 (by simp)), nef (by simpa [both.poles] using m (-1) (by simp))⟩
    ((k.add (dom_smul (.refl nz) ((abs_of_nonneg cls.1.1.1).trans_le l₁))).add (((dom_smul dz (abs_of_nonneg cls.1.1.2).le).congr (smul_smul ..) rfl).of_le am.nef l₂)).congr
      (by module) (by rw [plane_apply]; module)
  have I0 : 0 ≤ ∫ y, ψ y := integral_nonneg profile.1
  obtain ⟨C, own⟩ := X.exists_ordinary_density_approx (reg := reg) J am (((∫ y, ψ y) + 1) * b)
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (14 * b); rw [mul_zero] at zero
  obtain ⟨i, l₁, l₂⟩ := ((zero.eventually_le_const one_pos).and ((((lim.comp (tendsto_nhdsWithin_iff.2 ⟨zero, .of_forall fun _ => Set.mem_Ioi.2 (by positivity)⟩)).const_mul
    (a * C)).mul_const μ).eventually_le_const (u := ε) (by simpa))).exists
  have large (x) {y : ℝ} (p : 0 < y) := ((tendsto_natCast_atTop_atTop.const_mul_atTop four_pos).const_mul_atTop p).eventually_ge_atTop x
  filter_upwards [eventually_gt_atTop 0, large (g i).1 (by positivity : 0 < ((∫ y, ψ y) + 1) * b), large (g' i + gs i).1 (by positivity : 0 < 7 * b * (1 / (i + 1)))]
    with p p0 l₃ l₄ V δ v light test has
  obtain ⟨d₃, d₄, d₅, d₆⟩ := d₃ i
  have special : (X.toFibre light.tied J).special = D.special (𝓑.prime J) :=
    congrArg₂ _ ((uses.spot _).1.trans (congrFun orders.legs.1 _).symm) ((uses.spot _).2.1.trans (congrFun orders.legs.2 _).symm)
  have meets {N} (x : ∀ ρ ∈ (X.toFibre light.tied J).𝓡, NilpotentlyAnnihilates ρ N) (y) (u : NilpotentlyAnnihilates ((O.cox K).form (K.deg (D.band ψ))) N) : 𝕊.LiesOn (X.toFibre light.tied J).special N :=
    let ⟨c, c0, l⟩ := D.legs_meet deg.supply (𝓑.prime J) mem
    special ▸ (inf 𝕊 eq N (((uses.spot _).1.trans (congrFun orders.legs.1 _).symm) ▸ (X.toFibre light.tied J).lies x y)
      (ord d₁ ▸ (liesOn_iff (K := O.cox K) ((D.bandFunctionNonneg mem).trans (ord d₁).ge)).2 u)).of_le c (fun p _ => le_of_abs_le (l p)) c0
  obtain ⟨⟨x, ⟨g0, tie⟩, dx, zx⟩, j, ⟨-, obj599⟩, dj, zj⟩ := And.intro (both.multiple (cE i) (sub (.inr ⟨i, rfl⟩)) (ord d₃)) (both.multiple cls (sub (.inl rfl)) ((ord d₂).trans fibre))
  have more : 1 / (i + 1) ≤ 14 * b * (1 / (i + 1)) := le_mul_of_one_le_left (small i).le (by linarith)
  have sends (g) : Local.Sends (O.map 𝔸) (K.form g) ((O.cox K).form g) := by
    refine ⟨rfl, ?_⟩; dsimp only [Cox.form]; split <;> rename_i k
    exacts [(ite_eq_left k).symm, (map_zero _).trans (ite_eq_right k).symm]
  have f0 := (D.fibre_nonneg J).trans (ord d₂).ge
  refine le_of_eq_of_le (congrArg (|v - δ ·|) ?_) ((own light p0 l₁ (special ▸ test) has (fun _ x y u => (meets x y u).mono fun p _ => (X.spot _).mem.1 p)
    (liesOn_low reg (meets (fun ρ m => ((X.toFibre light.tied J).fades _ ρ m).cone _) ((fades_cone ..).cone _) (fades_cone ..)))
    (uses.mild (mild i) fun p z => by rw [zx, pull' p (fast_eq.1 z) _ (mild i)]; exact above'.le (le i · · |>.2.2) p (fast_eq.1 z))
    ⟨dx ▸ ⟨(near i).1, (near i).2.trans_le more⟩, fun p z => by rw [zx, uses.order, pull' p (fast_eq.1 z) ψ profile.mild]; exact above'.le (le i · · |>.1) p (fast_eq.1 z)⟩ tie
    ⟨(D.bandFunctionNonneg mem).trans (ord d₁).ge, g0, (cx i).1.2.trans (ord d₄).ge⟩ (D := K.deg (D.fibre J)) ((liesOn_iff (K := O.cox K) f0).2 ?_)
    (atMost_of (by rw [ord d₁, ord d₃]; exact ⟨_, ord d₅.1⟩) f0 ?_) (atMost_of (by rw [ord d₁, ord d₃, ord d₄]; exact ⟨_, ord d₆.1⟩) f0 ?_)
    (((dU.of_le am.nef (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left I0))).add (dom_smul (.refl (nsmul_mem nz (4 * p))) (abs_zero.trans_le (by positivity)))).congr
      (smul_add ..).symm (by simp))
    (dom ((ord d₃).symm ▸ above.inClass (cE i)) ((ord d₃).symm ▸ (convex i).1) l₃ (by gcongr; linarith [(near i).2, div_le_self zero_le_one (by simp : (1 : ℝ) ≤ i + 1)]))
    ((dom_smul (dom ((ord d₄).symm ▸ cx i) ((ord d₄).symm ▸ (convex i).2) l₄ (by grw [Prod.snd_add, tiny, ds]; linarith only)) abs_two.le).congr (by module) rfl)
    (all _ (by rw [map_smul, ord d₄]; exact smul_nonneg two_pos.le (cx i).1.2))).trans l₂)
  any_goals have cones {M : Cox.IsomorphismClass (O.axes 𝔸) R} := α.cone_eq (M := M) ((X.deg J).trans dj.symm) (((uses.fibre J).trans same).trans zj.symm)
  · rw [show (X.toFibre light.tied J).j = α.form (X.fibre J) from rfl, cones, obj599.cone_eq light.tied, low_cone _ (sends _), low_cone _ (sends _)]; rfl
  · rw [show (X.toFibre light.tied J).j = α.form (X.fibre J) from rfl, ← AddChar.map_nsmul_eq_pow, α.cone_eq (E' := p • j) (by simp only [map_nsmul, X.deg, dj])
      (by simp only [map_nsmul, uses.fibre, same, zj]), AddChar.map_nsmul_eq_pow, (obj599.pow p).cone_eq light.tied]
    exact (fades_cone ..).of_pow
  all_goals simp only [ord d₁, ord d₂, ord d₃, ord d₄]; intro q l
  · exact (orders.band mem (sharp l)).trans ((pull q (sharp l) ψ profile.mild).trans_le (above.le (le i · · |>.1) q (sharp l)))
  have := above.le (v := (τ₀ · ψ) + e i) (le i · · |>.2.1) q (sharp l)
  rw [map_add, Pi.add_apply, ← pull q (sharp l) ψ profile.mild] at this
  dsimp only [Pi.add_apply, Pi.sub_apply]; linarith [slack i q l]

end FormsAsCovers.Summit.Fibres.Finer
