import Gln.GaussianModel.RankTwo.Descent.DirectImage.ModelTerm

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Filter Topology
set_option linter.unusedSectionVars false
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k) (P : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop)

structure Stage (d : ℝ) (η : ℝ → ℝ) (θ : ℝ) (as : Finset ℚ) (R : Set Site) (𝒜 : Finset (Ω.Sub Unit)) where
  {T₀ T₂ T₃ T₄ : Set Site}
  {t : Finset (Sys Ω)}
  {τ a' ε c γ : ℝ}
  {A₀ : Ω.Sub Unit}
  {D : ThickenedDiagonal S T₀ t τ a' ε}
  C : Term T₂ θ γ c D Y f P A₀
  B : ℚ → Ω.Sub Unit
  small : γ ∈ Set.Icc 0 θ
  sites : R ⊆ T₀ \ (Y.sites ∪ T₂ ∪ T₃ ∪ T₄) ∧ T₃ ⊆ T₀ \ (Y.sites ∪ T₂ ∪ T₄) ∧ T₄ ⊆ T₀ \ Y.sites
  relates : ∀ δ ≥ θ, D.Relates Y f d (η δ) δ
  box : ∀ a ∈ as, On T₃ (B a) ∧ IsEvenLe S a γ (sys ⊤ (B a)) ∧ D.Pure (B a) γ θ ∧ ∀ A ∈ 𝒜, C.Holds (T₄ ∪ T₂) (A ⊔ B a) (11 * θ * (1 - rk (A ⊔ B a)))
  late : ∀ a ∈ as, ∀ t₁, ∃ l, IsPadAt S t₁ a γ (sys (D.N' l) (D.A' l ⊔ B a)) (D.κ' l) ∧
    Spectates S (sys (D.N' l) (D.A' l)) (sys D.N D.A * sys ⊤ (B a)) ((1 + γ) * D.κ' l / D.κ) γ (γ * D.κ' l)

variable {Y f P} {R : Set Site} {V : Sys Ω} {d θ z x y : ℝ}

theorem IsEvenLe.mono (h : IsEvenLe S z x V) (l : x ≤ y) : IsEvenLe S z y V :=
  let ⟨a, B, m, b, e⟩ := h
  ⟨a, B, m, b.mono (mul_le_mul_of_nonneg_right l ((m 0).1.trans (m 0).2)) l, e⟩

theorem isEvenLe_one (p : 0 ≤ x) : IsEvenLe S 1 x 1 :=
  ⟨0, 1, by simp, ⟨fun _ => .one, fun i => by simpa using (S.height i).even_one p p, fun _ => by simpa using Height.even_one _ p p⟩, by simp⟩

theorem IsPadAt.mono {t a κ} (h : IsPadAt S t a x V κ) (l : x ≤ y) : IsPadAt S t a y V κ :=
  ⟨h.pos, h.box.imp fun _ b => ⟨b.1.mono l l, b.2⟩, fun i Λ p => by linarith [h.tilt i Λ p], fun X m o Λ p => (h.hull X m o Λ p).trans (by gcongr)⟩

theorem place (s : V.size = 1) (o : V.Over S.const ⊤) (c : R.Countable) : ∃ (A : _) (T : Set Site), T.Countable ∧ Disjoint R T ∧ On T A ∧ rk A < 1 ∧ sys ⊤ A = V := by
  obtain ⟨N, A, T, c, d, -, a, rfl⟩ := V.exists_off c
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using s.ge)
  exact ⟨A, T, c, d, a, by simpa [excess_of_ge₂] using o.pos, rfl⟩

theorem exists_stage (fatPointFilter : HasFats S) (pads : HasPads S) (d0 : 0 ≤ d) (deg : Y.HasDegree f d) (sound : Y.Sound f) (supply : Y.Supplies P)
    (cR : R.Countable) (dR : Disjoint Y.sites R) : ∃ η : ℝ → ℝ, (∀ δ > 0, 0 < η δ) ∧ ∀ (θ) (as : Finset ℚ) (𝒜 : Finset _), 0 < θ → 16 * θ ≤ 1 →
      as.Nonempty → 𝒜.Nonempty → (∀ a ∈ as, 0 < a ∧ a ≤ 1) → (∀ A ∈ 𝒜, rk A < 1 ∧ On R A) → Nonempty (Stage Y f P d η θ as R 𝒜) := by
  classical
  obtain ⟨η, η0, fatPointFilter⟩ := fatPointFilter d d0
  refine ⟨η, η0, fun θ as 𝒜 θ0 θ1 ⟨a₁, m₁⟩ ⟨A₁, m₂⟩ has h𝒜 => ?_⟩
  obtain ⟨τ, hτ, c, c0, fatPointFilter⟩ := fatPointFilter θ θ0
  obtain ⟨M, gen⟩ := sound
  obtain ⟨z₀, z1, large⟩ : ∃ z : ℝ, 1 ≤ z ∧ (z + d) ^ 2 ≤ (1 + θ) * z ^ 2 := by
    obtain ⟨z, a, b⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop ((2 * d + d ^ 2) / θ))).exists
    rw [div_le_iff₀ θ0] at b
    exact ⟨z, a, by nlinarith [sq_nonneg d]⟩
  have B0 : 0 < 4 * ((1 + d) ^ 2 + θ) / c := by positivity
  obtain ⟨γ, γ0, small⟩ := exists_between (lt_min (lt_min θ0 (η0 θ θ0)) (lt_min (half_pos c0) (div_pos θ0 B0)))
  simp only [lt_min_iff, lt_div_iff₀ B0] at small
  obtain ⟨⟨γθ, γη⟩, γc, γB⟩ := small
  obtain ⟨a', ha, V₀, _, V, z, t, z0, ⟨s, _, rfl, spans⟩, oZ, even, size, hV, ev⟩ := pads z₀ τ γ as (𝒜.image (sys ⊤))
    (fun z Z => ∃ s ρ, S.prod s = Z ∧ M.Spans s ρ (z ^ 2) ((1 - θ) * z ^ 2)) z1 hτ γ0 has
    (Finset.forall_mem_image.2 fun A m => Sys.over_sys.2 ⟨Class.top _, trivial, by simpa [excess_of_ge₂] using (h𝒜 A m).1⟩)
    fun ε e => (gen _ (lt_min e θ0)).mono fun z ⟨s, ρ, b, T, A, U, h₁, h₂, h₃, h₄, h₅, h₆, h⟩ =>
      ⟨_, b.imp fun _ b => ⟨b.1.mono (min_le_left ..) (min_le_left ..), b.2⟩, s, ρ, rfl, T, A, U, h₁, h₂, h₃, h₄, h₅, h₆, fun _ _ _ _ _ a b c t =>
        le_trans (by have := Y.pos; have := sub_nonneg.2 (rk_le_one A); gcongr; exacts [exc_nonneg .., min_le_right ..]) (h _ _ _ _ _ a b c t)⟩
  obtain ⟨ε, counts, ε0, εθ⟩ := (ev.and (Ioo_mem_nhdsGT θ0)).exists
  have c₁ := Y.countable.union cR
  obtain ⟨A₀, g, T₂, c₂, d₂, o₂, og, kg, compl, v₀, rfl⟩ : ∃ (A g : _) (T : Set Site), T.Countable ∧ Disjoint (Y.sites ∪ R) T ∧ On T A ∧ On T g ∧
      S.const g ∧ IsCompl A g ∧ rk A < 1 ∧ sys ⊤ A = V₀ := by
    obtain ⟨A, T, c, d, o, h⟩ := place size even.over c₁
    obtain ⟨g, kg, og, compl⟩ := S.rich.exists_isCompl_off (S.rich.swaps_iff_le_exchangeable.1 S.swaps trivial) c₁ (On.compl o d)
    obtain ⟨T', _, c', _⟩ := On.exists_countable og
    exact ⟨A, g, _, c.union c', by sites, by sites, by sites, kg, compl, h⟩
  obtain ⟨T₄, Z, U, c₄, d₄, o₄, -, eZ, -, spans⟩ := spans.exists_off (cR.union c₂)
  choose! B T cB dB oB vB eB using fun a m => place (hV a m).1 (hV a m).2.over ((c₁.union c₂).union c₄)
  obtain ⟨T₃, d₃, c₃, o₃⟩ := On.exists_countable_family (X := fun a : as => B a) fun a => On.compl (oB a a.2) (dB a a.2)
  clear cB dB oB
  have c₀ := ((c₁.union c₂).union c₄).union c₃
  obtain ⟨D, firm, pure, rel⟩ := fatPointFilter a' ⟨ha.1, by linarith [ha.2]⟩ _ (as.image B ∪ Finset.image₂ (fun a A => A₀ ⊔ (A ⊔ B a) ⊔ Z) as 𝒜) t c₀
    (Finset.forall_mem_union.2 ⟨Finset.forall_mem_image.2 fun a m => by sites [o₃ ⟨a, m⟩],
      Finset.forall_mem_image₂.2 fun a m A n => by sites [o₃ ⟨a, m⟩, (h𝒜 A n).2]⟩) ε ε0
  rw [Finset.forall_mem_union, Finset.forall_mem_image, Finset.forall_mem_image₂] at pure
  replace rel := rel k f Y (by sites) deg
  choose l hl using counts _ _ ⟨D.pos, D.box, D.tilt, D.hull⟩
  replace hl t₁ := hl t₁ _ _ (D.later _)
  rw [← eZ] at hl oZ
  obtain ⟨C⟩ := exists_core (T₂ := T₂) (rel θ le_rfl) supply c₀ (by sites) (by sites) o₂ z1
    (isEvenLe_one (η0 θ θ0).le) (even.mono γη.le) large (hl ∅).1 c0 θ0 γ0.le γB.le
  have holds (a) (m : a ∈ as) (A) (n : A ∈ 𝒜) : C.Holds (T₄ ∪ T₂) (A ⊔ B a) (11 * θ * (1 - rk (A ⊔ B a))) ∧
      (1 - 8 * θ) * (D.expect Y * (1 - rk A₀)) ≤ exc C.I C.ker := by
    have ⟨_, v, _⟩ := And.intro (o₃ ⟨a, m⟩ : On T₃ (B a)) (h𝒜 A n)
    exact C.holds (T := T₄) (A := A ⊔ B a) ⟨M, Z, U, z ^ 2, l ∅, o₄, by simpa [excess_of_ge₂] using oZ.pos, by positivity, spans, (pure.2 a m A n).mono (by linarith),
      (hl ∅).2.1, by
        have := ((hl ∅).2.2 a m).2.2 _ (Finset.mem_image_of_mem _ n)
        rwa [← eB a m, mul_comm _ (sys ⊤ A), sys_mul (S := R) (N := ⊤) (by simp) (by sites) (by simp) (by sites), inf_idem,
          sys_mul (N := ⊤) (by simp) o₂ (by simp) (by sites), inf_idem] at this⟩
      firm εθ.le θ0.le γ0.le (by sites) (by sites) (by sites) (by sites) (by rw [Indep.rk_sup (by sites)]; nlinarith [vB a m])
  refine ⟨{
    T₃, T₄, B, relates := rel, small := ⟨γ0.le, γθ.le⟩, sites := ⟨by sites, by sites, by sites⟩
    C := ⟨C, g, kg, og, compl, ⟨c₀, by sites, by sites⟩, firm, ⟨εθ.le, θ0.le, θ1, sub_pos.2 v₀⟩, (holds _ m₁ _ m₂).2⟩
    box := fun a m => ⟨o₃ ⟨a, m⟩, eB a m ▸ (hV a m).2, (pure.1 m).mono (by linarith), fun A n => (holds a m A n).1⟩
    late := fun a m t₁ => ⟨l t₁, ?_⟩ }⟩
  have e := sys_mul (N' := ⊤) (A' := B a) (D.on_N' (l t₁)) (D.on_A' (l t₁)) (by simp) (by sites [o₃ ⟨a, m⟩, D.off'])
  rw [inf_top_eq] at e
  rw [← e, eB a m]
  exact ((hl t₁).2.2 a m).imp_right And.left

end RankTwoForms.Descent.Image
