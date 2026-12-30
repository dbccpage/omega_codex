import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.CoverEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.FlatPrimes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open FormsAsCovers.Tests.Space FormsAsCovers.Period Filter NumberField MeasureTheory
open FormsAsCovers.Tests (Cox Sheaves)
open Grand (HasField Fld Chain fdeg)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (IsGauss IsChains IsFinite band RankOne)
open FormsAsCovers.Summit.Cover (mild HasThetaClasses IsThetaClass)
open FormsAsCovers.Cover.GraphMeasures (turn)
open GaussianFoundations.Ideles (Place)
open scoped ContDiff

variable {P P' P₀ : Type} [Divisors P] [Divisors P'] [Divisors P₀] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {Y Y₀ : GaussianFoundations.Flow}

theorem compact_pos {W : ℝ → ℝ} (h : HasCompactSupport W) : HasCompactSupport (W ∘ Y.pos) :=
  .intro (Y.isCompact_preimage_pos h) fun _ => image_eq_zero_of_notMem_tsupport (f := W)

theorem exists_submonoid {M I : Type} [AddCommMonoid M] [Countable I] (S : AddSubmonoid M) (f : I → M) (m : ∀ i, f i ∈ S) : ∃ T ≤ S, Countable T ∧ ∀ i, f i ∈ T :=
  ⟨(Submodule.span ℕ (.range f)).toAddSubmonoid, (Submodule.span_le (p := S.toNatSubmodule)).2 (Set.range_subset_iff.2 m),
    inferInstanceAs (Countable (Submodule.span ℕ _)), fun i => Submodule.subset_span ⟨i, rfl⟩⟩

def IsPlateau (ψ : Y → ℝ) (W : ℝ → ℝ) : Prop := ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ 0 ≤ W ∧ ψ ≤ W ∘ Y.pos ∧ ∀ s, Window (1 / 32) s ψ → Window (1 / 16) s (W ∘ Y.pos)

theorem exists_plateau {ψ : Y → ℝ} (h : Profile ψ) : ∃ W, IsPlateau ψ W := by
  have k := (h.3.image Y.continuous_pos).isBounded.subset (Set.image_mono subset_closure)
  obtain ⟨W, d, r, s, one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) Metric.isOpen_thickening isClosed_closure
    (Metric.closure_subset_thickening (δ := 1 / 32) (by norm_num) (Y.pos '' ψ.support))
  obtain ⟨M, le⟩ := h.2.bddAbove_range_of_hasCompactSupport h.3
  have pos (t) : 0 ≤ M * W t := mul_nonneg ((h.1 1).trans (le ⟨1, rfl⟩)) (r ⟨t, rfl⟩).1
  have cpt : HasCompactSupport (M * W ·) := .mul_left (f := fun _ => M) (s ▸ k.thickening :).isCompact_closure
  refine ⟨_, by fun_prop, cpt, pos, fun y => ?_, fun t w => ⟨⟨fun _ => pos _, (d.continuous.const_mul M).comp Y.continuous_pos, compact_pos cpt⟩, fun {y} ne => ?_⟩⟩
  · by_cases z : ψ y = 0
    exacts [z.trans_le (pos _), by simpa [(one _).1 (subset_closure ⟨y, z, rfl⟩)] using le ⟨y, rfl⟩]
  obtain ⟨_, ⟨x, m, rfl⟩, l⟩ := Metric.mem_thickening_iff.1 (s.le (right_ne_zero_of_mul ne))
  linarith [w.near m, abs_sub_le (Y.pos y) (Y.pos x) t, Real.dist_eq (Y.pos y) (Y.pos x)]

section
variable (c₀ : P₀ → Chain n) (c : P → Chain n)

def largestMildBand (p : P) : ℝ := band (c p) (turn n fun t => Real.exp (t / 2 - |t|))

def IsMild (E : P → ℝ) : Prop := ∃ M : ℕ, ∀ p, (c p).z = 0 → E p ≤ M * largestMildBand c p

def InClass (E : P → ℝ) (g : ℝ × ℝ) : Prop := (0 ≤ g ∧ 0 ≤ E) ∧ E - plane (fast c) (slow c) g ∈ units P

structure IsAbove (ℓ : (P₀ → ℝ) →ₗ[ℝ] P → ℝ) : Prop where
  unit {u : P₀ → ℝ} : u ∈ units P₀ → ℓ u ∈ units P
  nonneg {u : P₀ → ℝ} : 0 ≤ u → 0 ≤ ℓ u
  poles : ℓ (fast c₀) = fast c ∧ ℓ (slow c₀) = slow c
  leg (𝔭 : Place (Fld n)) : ℓ (Summit.Cover.leg c₀ 𝔭) = Summit.Cover.leg c 𝔭
  leg' (𝔭 : Place (Fld n)) : ℓ (leg₂ c₀ 𝔭) = leg₂ c 𝔭
  band (W : ℝ → ℝ) : ℓ (fun p => band (c₀ p) W) = fun p => band (c p) W
  le {u v : P₀ → ℝ} : (∀ p, (c₀ p).z = 0 → u p ≤ v p) → ∀ p, (c p).z = 0 → ℓ u p ≤ ℓ v p

variable {c₀ c} {E e : P → ℝ} {g h : ℝ × ℝ} {τ : P → (Y → ℝ) →ₗ[ℝ] ℝ}

theorem fast_eq {p} : fast c p = 0 ↔ (c p).z = 0 := by simp [fast, (FormsAsCovers.Cover.Link.field_degree_pos (n := n)).ne']

theorem InClass.add (a : InClass c E g) (b : InClass c e h) : InClass c (E + e) (g + h) :=
  ⟨⟨add_nonneg a.1.1 b.1.1, add_nonneg a.1.2 b.1.2⟩, by rw [map_add, add_sub_add_comm]; exact add_mem a.2 b.2⟩

theorem InClass.smul {t : ℝ} (a : InClass c E g) (p : 0 ≤ t) : InClass c (t • E) (t • g) :=
  ⟨⟨smul_nonneg p a.1.1, smul_nonneg p a.1.2⟩, by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ t a.2⟩

theorem IsMild.add : IsMild c E → IsMild c e → IsMild c (E + e) | ⟨M, a⟩, ⟨N, b⟩ => ⟨M + N, fun p z => by simpa [add_mul] using add_le_add (a p z) (b p z)⟩

theorem IsAbove.inClass {ℓ E} (l : IsAbove c₀ c ℓ) (a : InClass c₀ E g) : InClass c (ℓ E) g := ⟨⟨a.1.1, l.nonneg a.1.2⟩, by simpa [l.poles] using l.unit a.2⟩

theorem inClass_of {b} : IsThetaClass c E b → ∃ a, InClass c E (a, b) := fun ⟨p, q, a, r, u⟩ => have := FormsAsCovers.Cover.Link.field_degree_pos (n := n)
  ⟨a * fdeg n, ⟨⟨mul_nonneg r this.le, q⟩, p⟩, Set.mem_of_eq_of_mem (funext fun _ => by rw [plane_apply]; dsimp [fast, slow]; field_simp) u⟩

variable (l : Summit.Cover.Lies c τ)
include l

theorem isMild_of {θ} (m : θ ∈ mild Y) (le : ∀ p, (c p).z = 0 → E p ≤ τ p θ) : IsMild c E := by
  have k : (fun t => Real.exp (t / 2 - |t|)) ∘ Y.pos ∈ mild Y := ⟨1, by simp⟩
  refine ⟨⌈m.choose⌉₊, fun p z => (le p z).trans ((l.mono m (Submodule.smul_mem _ (⌈m.choose⌉₊ : ℝ) k) fun y => ?_).trans_eq (by rw [map_smul, l.plain p (by fun_prop) k]; rfl))⟩
  exact (le_of_abs_le (m.choose_spec y)).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))

variable (t : HasThetaClasses c τ)
include t

theorem exists_near {ψ ε} (a : Profile ψ) (pos : 0 < ε) : ∃ E e g h, (InClass c E g ∧ IsMild c E) ∧ (InClass c e h ∧ IsMild c e) ∧ |g.2 - ∫ y, ψ y| ≤ ε ∧ h.2 ≤ ε ∧
    ∀ p, (c p).z = 0 → τ p ψ ≤ E p ∧ E p ≤ τ p ψ + e p := by
  obtain ⟨E, e, _, _, x, y, near, small, θ, m, k⟩ := t.near a ε pos
  exact ⟨E, e, _, _, ⟨(inClass_of x).choose_spec, isMild_of l (add_mem a.mild m) fun p z => by rw [map_add, ← (k p z).1]; exact (k p z).2.2⟩,
    ⟨(inClass_of y).choose_spec, isMild_of l m (k · · |>.1.le)⟩, near, small, (k · · |>.2)⟩

theorem exists_wide : ∃ E g, InClass c E g ∧ IsMild c E ∧ (0 < g.1 ∧ 0 < g.2) ∧ ∀ p, (c p).z = 0 → largestMildBand c p ≤ E p := by
  have k : (fun t => Real.exp (t / 2 - |t|)) ∘ Y.pos ∈ mild Y := ⟨1, by simp⟩
  obtain ⟨Ω, b, x, θ, m, le⟩ := t.wide k
  obtain ⟨a, x⟩ := inClass_of x
  obtain ⟨ψ, lip, p, -, one⟩ := FormsAsCovers.Close.lipschitzCompactSupport.exists_bump (z := (1 : Y)) univ_mem
  obtain ⟨E, _, g, _, y, -, near, -⟩ := exists_near l t ⟨p, FormsAsCovers.Close.lipschitzCompactSupport.continuous lip, lip.2⟩ one_half_pos
  have z : InClass c (fast c) (1, 0) := ⟨⟨by simp [Prod.le_def], fun p => div_nonneg (c p).z_nonneg (by positivity)⟩, by simp⟩
  refine ⟨_, _, x.add (y.1.add z), (isMild_of l m (le · · |>.1.le)).add (y.2.add ⟨0, by simp +contextual [fast]⟩), ⟨?_, ?_⟩,
    fun p e => le_add_of_le_of_nonneg ((l.plain p (by fun_prop) k).ge.trans (le p e).2) ((y.1.add z).1.2 p)⟩
  · exact add_pos_of_nonneg_of_pos x.1.1.1 (add_pos_of_nonneg_of_pos y.1.1.1.1 one_pos)
  · exact add_pos_of_nonneg_of_pos x.1.1.2 (by dsimp; linarith [abs_le.1 near])

end

variable [NeZero n] [IsGauss (Fld n)] [RankOne n] {c : P → Chain n} {c' : P' → Chain n} {c₀ : P₀ → Chain n}

theorem inClass_leg (k : IsChains c) (𝔭) : InClass c (Summit.Cover.leg c 𝔭) (Graph.step 𝔭, 0) :=
  ⟨⟨⟨Graph.GraphBandOrders.step_pos.le, le_rfl⟩, Summit.Cover.leg_nonneg c 𝔭⟩, Set.mem_of_eq_of_mem (funext fun p => by rw [plane_apply]; dsimp [fast, Summit.Cover.leg]; ring)
    (Submodule.smul_mem _ (Graph.step 𝔭) (Plain.leg_convex k.fixed (unit_fast k) 𝔭).1)⟩

theorem InClass.div {E g} (h : InClass c E g) (k : IsChains c) : E ∈ (total P).Div := by
  obtain ⟨I, m⟩ := Ideal.exists_maximal (𝓞 (Fld n))
  let 𝔭 : Place (Fld n) := ⟨I, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField _)⟩
  exact (Submodule.sub_mem_iff_left _ (add_mem (Submodule.smul_mem _ _ (mem_div (Plain.leg_convex k.fixed (unit_fast k) 𝔭).2.2))
    (Submodule.smul_mem _ _ (mem_div (convex_slow k 𝔭))))).1 (mem_div (Y := total P) (Divisors.unit_mem h.2))

open RamanujanBound (Axes BigLength)

variable (c₀) in
def polar : Set (P₀ → ℝ) := {u | ∃ E g, InClass c₀ E g ∧ E - plane (fast c₀) (slow c₀) g = u}

variable (c c' c₀) in
structure Both (𝓤 : Set (P₀ → ℝ)) (ℓ : (P₀ → ℝ) →ₗ[ℝ] P → ℝ) (ℓ' : (P₀ → ℝ) →ₗ[ℝ] P' → ℝ) {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G] {K : Cox 𝔸 P} {A' : Type} [Ring A'] {d : ℕ}
    {F : Tests.Filtration (convex P') d A'} {O : Over 𝒜} {z z' : G} (α : Acts F (fast c') (slow c') O K z z') (𝓡 : Set (Axes.Form O.deg)) : Prop where
  poles : K.ord z = fast c ∧ K.ord z' = slow c
  scalar {u : P' → ℝ} : u ∈ units P' → ∃ x : (Subring.center A')ˣ, x.1.1 ∈ F.sec (-u) ∧ x⁻¹.1.1 ∈ F.sec u
  multiple {E : P₀ → ℝ} {g : ℝ × ℝ} {D : G} : InClass c₀ E g → E - plane (fast c₀) (slow c₀) g ∈ 𝓤 → K.ord D = ℓ E →
    ∃ e, (0 ≤ K.ord D ∧ IsMultiple 𝓡 (α.form e) ((O.cox K).form D)) ∧ degrees e = g ∧ zeros e = ℓ' E

variable (c) in
structure Cover.Uses [HasPlainBands c] {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
    {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Module ℝ G] {K : Cox 𝔸 P} {A' ι : Type} [Ring A'] {d : ℕ} {F : Tests.Filtration (convex P') d A'} {O : Over 𝒜} {w w' z z'}
    {α : Acts F w w' O K z z'} {A 𝓡} {𝓑 : Boxes (Fld n) Y ι} {𝒯} (X : Finer.Cover R α A 𝓡 𝓑 𝒯) (τ : P' → (Y → ℝ) →ₗ[ℝ] ℝ) (fibre : ι → P' → ℝ) (W : (Y → ℝ) → ℝ → ℝ) : Prop where
  order : X.order = τ
  corner (p : P') : w p = 0 → 0 < w' p → zeros X.Ω p = 0
  mild {e : eqns F w w'} {θ : Y → ℝ} : θ ∈ mild Y → (∀ p, w p = 0 → zeros e p ≤ τ p θ) → e ∈ milds X.Ω
  fibre (J : ι) : zeros (X.fibre J) = fibre J
  spot (𝔭 : Place (Fld n)) : K.ord (X.spot 𝔭).leg = Summit.Cover.leg c 𝔭 ∧ K.ord (X.spot 𝔭).leg' = leg₂ c 𝔭 ∧ IsWide c 𝔭 (X.spot 𝔭).wide
  band : ∀ ψ ∈ 𝒯, K.ord (X.band ψ) = plain c fun σ => (64 * (d + 1) : ℕ) * turn n (W ψ) σ

variable {ℓ : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {ℓ' : (P₀ → ℝ) →ₗ[ℝ] P' → ℝ} {τ₀ : P₀ → (Y₀ → ℝ) →ₗ[ℝ] ℝ} {τ : P' → (Y → ℝ) →ₗ[ℝ] ℝ} {ι : Type} {𝓑 : Boxes (Fld n) Y ι}
  {𝒯 : AddSubmonoid (Y → ℝ)} [Countable 𝒯] {fibre : ι → P' → ℝ}

set_option maxHeartbeats 500000 in
theorem exists_cover [HasPlainBands c] (k : IsChains c) (k₀ : ∀ 𝔭, InClass c₀ (Summit.Cover.leg c₀ 𝔭) (Graph.step 𝔭, 0))
    (l : IsAbove c₀ c ℓ) (l' : IsAbove c₀ c' ℓ') (lies₀ : Summit.Cover.Lies c₀ τ₀) (t₀ : HasThetaClasses c₀ τ₀)
    (lies : Summit.Cover.Lies c' τ) (t : HasThetaClasses c' τ) (supply : IsDenseProfileMonoid 𝒯) (obeys : FormsAsCovers.Cover.GraphMeasures.Obeys 𝓑 𝒯 c' τ fibre ⊤) (flat : ∀ J, fibre J - fast c' ∈ units P')
    (mass : ∀ {J φ ψ}, Profile φ → Profile ψ → 𝓑.Divides J φ ψ → ∫ y, φ y ≤ ∫ y, ψ y) (d : ℕ) {W : (Y → ℝ) → ℝ → ℝ} (plateau : ∀ ψ ∈ 𝒯, IsPlateau ψ (W ψ))
    (k' : IsChains c') :
    ∃ (𝒯₀ : AddSubmonoid (Y → ℝ)) (D : Base (noBoxes (Fld n) Y) (total P) 𝒯₀), Countable 𝒯₀ ∧
      (D.z = Summit.Cover.leg c ∧ D.z' = leg₂ c ∧ ∀ ψ ∈ 𝒯₀, IsPlain c (Plain.trace ψ) (D.band ψ)) ∧ ∃ 𝓤 ⊆ polar c₀, 𝓤.Countable ∧ ∀ᶠ T in (total P).rich,
      ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type}
        [Ring R] [Algebra ℚ R] [BigLength R] [Module ℝ G] {K : Cox 𝔸 P} {A' : Type} [Ring A'] {F : Tests.Filtration (convex P') d A'} {O : Over 𝒜} {z z' : G}
        {α : Acts F (fast c') (slow c') O K z z'} {𝓡} (A : Language.Rich (O.axes 𝔸)), K.nef.map K.ord = T.Nef → A.nef = K.nef → Both c c' c₀ 𝓤 ℓ ℓ' α 𝓡 →
        ∃ X : Finer.Cover R α A 𝓡 𝓑 𝒯, X.Uses c τ fibre W ∧ ∀ V tied, (X.system (V := V) tied).IsOver D := by
  obtain ⟨Ω, g, cls, ⟨M, top⟩, pos, big⟩ := exists_wide lies₀ t₀
  replace big (p z) : largestMildBand c' p ≤ ℓ' Ω p := (congrFun (l'.band _) p).ge.trans (l'.le big p z)
  have wide (𝔭) : IsWide c 𝔭 (Summit.Cover.leg c 𝔭 ⊓ (ℓ Ω + leg₂ c 𝔭)) := ⟨inf_div ((inClass_leg k 𝔭).div k)
    (add_mem ((l.inClass cls).div k) (mem_div (Plain.leg_convex (k.fixed · |>.isFixed_fieldMirror) (unit_slow k) 𝔭).2.1)),
    ⟨inf_le_inf_left _ (le_add_of_nonneg_left (l.nonneg cls.1.2)), inf_le_left⟩, fun p q => by_contra fun no => by
      have z := Summit.Cover.sharp_of_leg (c := c) (lt_min_iff.1 q).1
      have := l.le (v := (M : ℝ) • fun p => band (c₀ p) _) top p z
      simp only [map_smul, l.band, Pi.smul_apply, FormsAsCovers.Cover.Link.band_eq_zero_of_not_isFinite (k.fixed p) no, smul_zero] at this
      exact no ⟨z, by simpa [Chain.fieldMirror_z] using Summit.Cover.sharp_of_leg (c := (c · |>.fieldMirror)) ((lt_min_iff.1 q).2.trans_le (add_le_of_nonpos_left this))⟩⟩
  choose smooth compact nonneg above window using plateau
  let N : ℝ := (64 * (d + 1) : ℕ)
  have N0 : 0 < N := by positivity
  obtain ⟨φ, defn⟩ : ∃ φ : (Y → ℝ) → Y → ℝ, ∀ ψ, φ ψ = fun y => N * turn n (W ψ) (-Y.pos y) := ⟨_, fun _ => rfl⟩
  have trace (ψ) : Plain.trace (φ ψ) = fun σ => N * turn n (W ψ) σ := by ext; simp [Plain.trace, defn]
  replace window (ψ) (m : ψ ∈ 𝒯) (s) (w : Window (1 / 32) s ψ) : Window (1 / 16) s (φ ψ) := by
    replace w := window ψ m s w
    simp only [defn, turn, neg_neg, ← mul_assoc]
    exact ⟨⟨fun y => mul_nonneg (by positivity) (w.1.1 y), .mul (by fun_prop) w.1.2, w.1.3.mul_left⟩, fun ne => w.near (right_ne_zero_of_mul ne)⟩
  obtain ⟨𝒯₀, sub, few, mem⟩ := exists_submonoid ((Plain.smooth Y).toAddSubmonoid ⊓ .nonneg _) (φ ∘ Subtype.val : 𝒯 → _) fun ψ => by
    have := smooth _ ψ.2
    refine ⟨⟨?_, ?_⟩, fun y => (mul_nonneg N0.le (mul_nonneg (by positivity) (nonneg _ ψ.2 _))).trans (congrFun (defn ψ) y).ge⟩ <;> rw [Function.comp, trace]
    exacts [by unfold turn; fun_prop, .mul_left (f := fun _ => N) (.mul_left (f := fun σ => fdeg n * Real.exp σ) ((compact _ ψ.2).comp_homeomorph (.neg ℝ)))]
  replace mem {ψ} (m : ψ ∈ 𝒯) : φ ψ ∈ 𝒯₀ := mem ⟨ψ, m⟩
  obtain ⟨D, e₀, e₁, e₂, plain⟩ := exists_base (𝒯 := 𝒯₀) k fun m => sub m
  choose E e gE ge x y _ small near using fun (ψ : 𝒯) (j : ℕ) => exists_near lies₀ t₀ (ψ := W ψ ∘ Y₀.pos) ⟨fun _ => nonneg _ ψ.2 _, (smooth _ ψ.2).continuous.comp Y₀.continuous_pos,
    compact_pos (compact _ ψ.2)⟩ (Nat.one_div_pos_of_nat (α := ℝ) (n := j))
  choose L holds using fun 𝔭 (ψ : 𝒯) => (plain _ (mem ψ.2)).holds k (wide 𝔭)
  let list : Option (Place (Fld n) ⊕ 𝒯 × ℕ × Bool) → polar c₀
    | none => ⟨_, _, _, cls, rfl⟩
    | some (.inl 𝔭) => ⟨_, _, _, k₀ 𝔭, rfl⟩
    | some (.inr (ψ, i, true)) => ⟨_, _, _, (x ψ i).1, rfl⟩
    | some (.inr (ψ, i, false)) => ⟨_, _, _, (y ψ i).1, rfl⟩
  refine ⟨_, D, few, ⟨e₁, e₂, plain⟩, .range (list · |>.1), Set.range_subset_iff.2 (list · |>.2), Set.countable_range _, ?_⟩
  filter_upwards [eventually_nef <| eventually_countable_forall.2 fun 𝔭 => (wide 𝔭).fits k,
    eventually_nef <| eventually_countable_forall.2 fun 𝔭 => eventually_countable_forall.2 (holds 𝔭),
    eventually_nef <| (eventually_div ((l.inClass cls).div k)).and <|
      (eventually_countable_forall.2 fun 𝔭 => eventually_div (inf_div ((inClass_leg k 𝔭).div k) ((l.inClass cls).div k))).and <|
      eventually_countable_forall.2 fun ψ : 𝒯 => eventually_countable_forall.2 fun j => (eventually_div (D.band_mem_div (mem ψ.2))).and <|
      (eventually_div ((l.inClass (x ψ j).1).div k)).and <| (eventually_div ((l.inClass (y ψ j).1).div k)).and <| eventually_eff <|
        sub_mem ((l.inClass (x ψ j).1).div k) (add_mem (Submodule.smul_mem _ N⁻¹ (D.band_mem_div (mem ψ.2))) ((l.inClass (y ψ j).1).div k))]
    with T fits holds div G B S _ _ _ _ _ 𝒜 _ r _ 𝔸 R _ _ _ _ K A' _ F O z z' α V A eq nef both
  rw [← eq] at fits holds div
  let 𝕊 := (O.cox K).sheaves A.regular R
  obtain ⟨d₁, d₂, d₃⟩ := div 𝕊 rfl
  have ord {u} (m : u ∈ 𝕊.Div) : K.ord (K.deg u) = u := by obtain ⟨g, rfl⟩ := (Cox.mem_div _).1 m; exact congrArg _ (K.deg_ord g)
  have f := fits 𝕊 rfl
  have o : (O.cox K).ord = K.ord := rfl
  have eqn {E g} (h : InClass c' E g) : ∃ e : eqns F (fast c') (slow c'), degrees e = g ∧ zeros e = E :=
    let ⟨x, a, b⟩ := both.scalar h.2; ⟨⟨(g, E, .ofMul x), h.1, h.2, sec_congr a (neg_sub ..), b⟩, rfl, rfl⟩
  have ties {E g D} (a b c) := (both.multiple (E := E) (g := g) (D := D) a b c).imp fun e => And.imp_left (b := Tied α V e D) (.imp_right (·.tied))
  obtain ⟨Ω', tie, rfl, zero⟩ := ties cls ⟨none, rfl⟩ (ord d₁)
  have mild {e : eqns F (fast c') (slow c')} (h : IsMild c' (zeros e)) : e ∈ milds Ω' := h.imp fun M h p z => by grw [h p (fast_eq.1 z), zero, big p (fast_eq.1 z)]
  have spot (𝔭) : ∃ x : Spot z z' (O.cox K), K.ord x.leg = Summit.Cover.leg c 𝔭 ∧ K.ord x.leg' = leg₂ c 𝔭 ∧ x.wide = Summit.Cover.leg c 𝔭 ⊓ (ℓ Ω + leg₂ c 𝔭) := by
    refine ⟨⟨K.deg (Summit.Cover.leg c 𝔭), K.deg (leg₂ c 𝔭), _, ?_, ?_, ?_, by simpa [← both.poles.1] using! K.deg_mem (f 𝔭).nef, ?_, ?_, ?_⟩,
      ord (f 𝔭).div.2.1, ord (f 𝔭).flat.2.2.1, rfl⟩ <;> simp only [flats, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, o,
        map_neg, map_add, map_smul, both.poles, ord (f 𝔭).div.2.1, ord (f 𝔭).flat.2.2.1]
    exacts [⟨Summit.Cover.leg_nonneg _ _, Summit.Cover.leg_nonneg _ _⟩, (wide 𝔭).mem, ⟨_, ord (f 𝔭).div.2.2⟩,
      ⟨(fits · · 𝔭 |>.flat.1), (fits · · 𝔭 |>.flat.2.1), (fits · · 𝔭 |>.flat.2.2)⟩, (fits · · 𝔭 |>.steady), (fits · · 𝔭 |>.grows)]
  choose spot s₁ s₂ s₃ using spot
  have apart (𝔭) {u : P → ℝ} (pos : 0 ≤ u) (z : ∀ p, IsFinite (c p) → u p = 0) : u ⊓ (spot 𝔭).wide = 0 := s₃ 𝔭 ▸ funext fun p =>
    ((Summit.Cover.special_nonneg c 𝔭 p).trans ((wide 𝔭).mem.1 p)).eq_or_lt'.elim (fun e => (congrArg _ e).trans (min_eq_right (pos p)))
      fun q => (congrArg (min · _) (z p ((wide 𝔭).finite p q))).trans (min_eq_left q.le)
  choose C C0 under using obeys.fibre_le
  choose j deg zeros using fun J => eqn (E := fibre J) (g := (1, 0)) ⟨⟨by simp [Prod.le_def], (under J · |>.1)⟩, by simpa using flat J⟩
  refine ⟨⟨nef, supply, τ, j, deg, fun J p z => ?_, Ω', pos, fun {b} p => ?_, fun m ε p => ?_, fun a b d => ⟨mass (supply.profile a) (supply.profile b) d, zeros _ ▸
    obeys.divides _ ⟨_, a⟩ ⟨_, b⟩ d⟩, spot, fun 𝔭 => ⟨⟨_, s₃ 𝔭 ▸ ord (f 𝔭).div.1⟩, fun a p => ?_⟩, fun J => ?_, ⟨_, tie, fun 𝔭 => ?_⟩, fun ψ => K.deg (D.band (φ ψ)),
    fun {ψ} 𝔭 _ x m e => ?_, fun {ψ} m => ?_⟩, 
    ⟨rfl, fun p z q => (zeros_nonneg Ω' p).antisymm' (by
      simpa only [zero, map_smul, l'.band, Pi.smul_apply, FormsAsCovers.Cover.Link.band_eq_zero_of_not_isFinite (k'.fixed p) (q.ne' ·.2), smul_zero] using!
        l'.le (v := (M : ℝ) • fun p => band (c₀ p) _) top p (fast_eq.1 z)), fun m l => mild (isMild_of lies m (l · <| fast_eq.2 ·)), zeros,
      fun 𝔭 => ⟨s₁ 𝔭, s₂ 𝔭, s₃ 𝔭 ▸ wide 𝔭⟩, fun ψ m => (ord (d₃ ⟨ψ, m⟩ 0).1).trans ((e₀ _).trans (congrArg _ (trace ψ)))⟩, fun _ _ => ⟨fun 𝔭 => ⟨e₁ ▸ s₁ 𝔭, e₂ ▸ s₂ 𝔭⟩, fun {ψ} m => ⟨_, mem m, ord (d₃ ⟨ψ, m⟩ 0).1, window ψ m⟩⟩⟩
  · exact zeros J ▸ (under J p).1.antisymm' (not_lt.1 fun q => z (fast_eq.2 (Summit.Cover.sharp_of_leg (c := c')
      (mul_pos (pos_of_mul_pos_right (q.trans_le (under J p).2) (C0 J).le) Graph.GraphBandOrders.step_pos))))
  · obtain ⟨e, x, y⟩ := eqn ((l'.inClass cls).smul (div_nonneg p pos.2.le))
    exact ⟨e, ⟨_, fun p _ => by rw [y, zero]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (l'.nonneg cls.1.2 p)⟩, by simp [x, pos.2.ne']⟩
  · obtain ⟨_, _, _, _, a, b, x, y, l⟩ := exists_near lies t (supply.profile m) p
    obtain ⟨⟨E, rfl, rfl⟩, e, rfl, rfl⟩ := And.intro (eqn a.1) (eqn b.1)
    exact ⟨E, mild a.2, e, mild b.2, x, y, (l · <| fast_eq.1 ·)⟩
  · rw [plane_apply, map_add, map_smul, map_smul, both.poles.1, both.poles.2]
    exact apart 𝔭 (add_nonneg (smul_nonneg p.1 fun p => div_nonneg (c p).z_nonneg (by positivity)) (smul_nonneg p.2 fun p => (c p).mirror.z_nonneg))
      fun p f => by simp [fast, slow, f.1, f.2]
  · obtain ⟨e, tie, x, y⟩ := ties (k₀ (𝓑.prime J)) ⟨some (.inl (𝓑.prime J)), rfl⟩ ((s₁ _).trans (l.leg _).symm)
    obtain ⟨n, big⟩ := exists_lt_nsmul (Graph.GraphBandOrders.step_pos (v := 𝓑.prime J)) (max (C J) 1)
    rw [max_lt_iff, nsmul_eq_mul] at big
    refine ⟨e, tie, n, fun p => ?_, by simp [x, deg, big.2.le]⟩
    have := under J p; have z := nonneg_of_mul_nonneg_right (this.1.trans this.2) (C0 J)
    simp [zeros, y, l'.leg, Summit.Cover.leg]; nlinarith [this.2]
  · rw [s₁, s₃, ord d₁]; exact ⟨inf_le_inf_left _ (le_add_of_nonneg_right (Summit.Cover.leg_nonneg _ _)), _, ord (d₂ 𝔭)⟩
  · replace holds T e := holds T e 𝔭 ⟨ψ, m⟩
    obtain ⟨a, cross, b, dom⟩ := holds 𝕊 rfl
    have key {g} (k : K.ord g ∈ [D.band (φ ψ), slow c, leg₂ c 𝔭]) : Transport.Dom A (K.deg (L 𝔭 ⟨ψ, m⟩)) g := by
      unfold Transport.Dom; rw [nef, ← K.deg_ord g, ← map_add, ← map_sub]; exact (dom _ k).imp K.deg_mem K.deg_mem
    refine ⟨(plain _ (mem m)).nonneg.trans (ord a.1).ge, fun T k => ?_, ?_, _, fun T k => ?_, key (by simp [ord a.1]), key (by simp [both.poles]), key (by simp [e, s₂])⟩ <;>
      simp only [o, e, s₁, s₂, s₃, ord a.1, ord b.1]
    exacts [(holds T k).1, cross _, (holds T k).2.2.1]
  have u := plain _ (mem m)
  refine ⟨N⁻¹ • K.deg (D.band (φ ψ)), by rw [map_smul, ord (d₃ ⟨ψ, m⟩ 0).1]; exact smul_nonneg (by positivity) u.nonneg,
    by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ N0.ne'], fun ε p => ?_⟩
  obtain ⟨i, lt⟩ := exists_nat_one_div_lt p
  lift ψ to 𝒯 using m
  obtain ⟨a₁, a₂, a₃, a₄, -⟩ := d₃ ψ i
  obtain ⟨⟨E', t₁, -, z₁⟩, e', t₂, deg, z₂⟩ := And.intro (ties (x ψ i).1 ⟨some (.inr (ψ, i, true)), rfl⟩ (ord a₂)) 
    (ties (y ψ i).1 ⟨some (.inr (ψ, i, false)), rfl⟩ (ord a₃))
  replace near := near ψ i
  simp only [fun p => lies₀.plain p (smooth _ ψ.2).continuous (Summit.Cover.mild_of_compact ((smooth _ ψ.2).continuous.comp Y₀.continuous_pos)
    (compact_pos (compact _ ψ.2)))] at near
  refine ⟨E', e', _, _, _, t₁, t₂, mild ((y ψ i).2.imp fun M h p z => by simpa [z₂, l'.band] using! l'.le (v := (M : ℝ) • fun p => band (c₀ p) _) h p z),
    deg ▸ (small ψ i).trans lt.le, fun p z => ?_, le_sup_right.trans (ord a₄).ge, ?_, fun 𝔭 => ?_⟩
  · have k := Summit.Cover.mild_of_compact ((smooth _ ψ.2).continuous.comp Y.continuous_pos)
      (compact_pos (compact _ ψ.2))
    grw [z₁, ← l'.le (near · · |>.1) p (fast_eq.1 z), l'.band, lies.mono (supply.profile ψ.2).mild k (above _ ψ.2), lies.plain p (smooth _ ψ.2).continuous k]
  · rw [map_add K.ord, map_add K.ord, map_smul K.ord, ord a₁, ord a₂, ord a₃, ord a₄]; exact sub_le_iff_le_add'.1 le_sup_left
  rw [ord a₄]
  refine apart 𝔭 le_sup_right fun p f => max_eq_right (sub_nonpos.2 ((l.le (v := (fun p => band (c₀ p) _) + e ψ i) (near · · |>.2) p f.1).trans_eq ?_))
  rw [map_add, l.band]
  simp [u.eq p f.1, trace, band, mul_left_comm _ N, tsum_mul_left, N0.ne']

end FormsAsCovers.Summit.Fibres.Finer
