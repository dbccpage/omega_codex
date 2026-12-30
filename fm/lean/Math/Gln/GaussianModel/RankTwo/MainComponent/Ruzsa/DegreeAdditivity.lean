import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.NearSystems
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.FlatLattice

namespace RankTwoForms.Component.Ruzsa
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points Filter Topology Member Heights Heights.Complete Heights.Complete.Near

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {P : Type} {z ε : ℝ}

def Tight (w : Weight P) (θ ε : ℝ) (X V : Samp K P) (a A : ℝ) : Prop := ∃ C, Constant C ∧ ∃ u > 0,
  (X * C).BalancedAt w θ ε (a * u) ∧ (X * C).AtMost w ε (a * u) ∧ (C * V).BalancedAt w θ ε (A * u)

theorem Constant.balancedAt {w : Weight P} {X Y Z : Samp K P} {θ μ} (y : Constant Y) (h : X.BalancedAt w θ ε μ) (e : X * Y = Z := by ac_rfl)
    (p : 0 < θ := by positivity) (l : 0 ≤ μ := by positivity) : Z.BalancedAt w θ ε μ :=
  y.elim fun _ y => e ▸ h.mul (.of_forall y.2) p l y.1.le

omit [ValuedField K] in
theorem atMost_of_iso {w : Weight P} {M N X Z : Samp K P} {μ} (i : M.Iso N) (Y : Samp K P) (h : Z.AtMost w ε μ) (e : N * Y = Z := by ac_rfl)
    (e' : M * Y = X := by ac_rfl) (l : 0 ≤ μ / ε := by positivity) : X.AtMost w ε μ := by
  rwa [← e', Samp.AtMost, (i.mul_right Y).hull_eq w l, (i.mul_right Y).rank_eq, e]

variable {Q : Sample S f} {𝓢 : Surface K Q.P} [Counted 𝓢] {𝓕 : Complete.Frames 𝓢}

set_option maxHeartbeats 800000 in
theorem exists_tight (alg : 𝓕.Algebraic Q) (R : Near.Rules Q 𝓢) (keep : Q.KeepsShares 𝓢.g) (B : 𝓕.Blocks) (e0 : 0 < ε) (e1 : ε ≤ 1 / 4) (z0 : 0 < z) :
    ∃ ξ > 0, ∀ ν₀ > 0, ∀ᶠ y in 𝓝[>] 0, ∀ᶠ q in 𝓝[>] 0 ×ˢ atTop, ∀ θ > 0, ∀ d ≥ 0, ∀ᶠ σ in atTop, ∀ ν ≥ ν₀, ∀ b ∈ Set.Ioc 0 (y * σ), ∀ Y, Under Q 𝓢.g d (ξ * σ) Y →
      ∀ᶠ A in atTop, ∃ᶠ V in eventualBlocks 𝓕 A, Constant V ∧ ∀ᶠ N in 𝓕.frames (ν * σ) b, ∀ M : Samp K Q.P, M.Iso N.toSample₂ → M.BalancedAt 𝓢.g θ y (ν * σ * b * N.κ) →
        Tight 𝓢.g θ (6 * ε) (M * (Y * (Q.near σ).plain (box z q.1 q.2))) V ((ν + z) * σ) A := by
  obtain ⟨η, h0, he, ruzsa⟩ : ∃ η > 0, η ≤ ε ∧ ∀ {X V W : Samp K Q.P} {θ a b A t κ κ' : ℝ}, Constant X → Constant V → Constant W →
      X.BalancedAt 𝓢.g θ η (a * b * κ) → (V * W).BalancedAt 𝓢.g θ η (A * t * κ') → (X * V).AtMost 𝓢.g η (A * b * κ) → (X * W).AtMost 𝓢.g η (a * t * κ') →
      0 < θ ∧ 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < t ∧ 0 < κ ∧ 0 < κ' → (X * W).BalancedAt 𝓢.g θ ε (a * t * κ') := by
    obtain ⟨η, h0, h⟩ := Near.ruzsa K 𝓢.g e0
    have l := min_le_left η ε
    refine ⟨_, lt_min h0 e0, min_le_right .., fun ⟨_, x0, x⟩ ⟨_, v0, v⟩ ⟨_, w0, w⟩ a b c d ⟨p, _, _, _, _, _, _⟩ =>
      h p (by positivity) (by positivity) (by positivity) x0 v0 w0 x v w (a.mono le_rfl l) ?_ (c.mono l) (d.mono l)⟩
    convert b.mono le_rfl l using 1; field_simp
  obtain ⟨ξ, x0, frame, boxes⟩ := exists_atMost alg R.fits.gauss h0
  refine ⟨ξ * z, by positivity, fun ν₀ n0 => ?_⟩
  obtain ⟨D, d0, eq⟩ : ∃ D > 0, ε * D = 2 * z := ⟨2 * z / ε, by positivity, by field_simp⟩
  obtain ⟨γ, g0, g1, g2, g3, g4⟩ := (Near.pos.and <| (small_id (c := 1 / 2)).and <| (small_id (c := η / 12)).and <| (small_id (c := ξ * ν₀ / 9)).and <|
    small_id (c := ξ * D / 9)).exists
  filter_upwards [Near.pos, small_id (c := γ), small_id (c := ξ * γ ^ 2 / 9)] with y y0 y1 y2
  have fine := (Near.pos.and ((small_id (c := y)).and (exists_partner alg R h0 y0 d0))).mono fun ρ ⟨p, l, h⟩ =>
    (h.and (boxes.and (eventually_gt_atTop 0))).and (.of_forall fun _ => And.intro p l)
  filter_upwards [exists_widens R.fits.gauss keep fine e0 e1 d0 eq y0, (Near.pos.and (small_id (c := y))).prod_mk boxes]
  intro ⟨ρ, n⟩ ⟨ρ', n', ⟨⟨partner, high', k0⟩, r2, r3⟩, wide⟩ ⟨⟨r0, r1⟩, high⟩ θ p d d1
  dsimp only at wide r0 r1 high ⊢; clear fine boxes
  obtain ⟨t, ⟨t0, t1⟩, O, o, partner⟩ := partner θ p
  filter_upwards [partner, wide, eventually_gt_atTop 0, (tendsto_id.const_mul_atTop y0).eventually_ge_atTop (D + z + d + 9 * y)]
  intro σ ⟨Y₁, v, rank, partner⟩ ⟨Y₂, τ, u₂, τ0, time, wide⟩ s0 (large : _ ≤ y * σ) ν (n1 : _ ≤ ν) b ⟨b0, b1⟩ Y u
  replace n0 := n0.trans_le n1; grw [n1] at g3
  have u₁ := under_of_small o s0 v ⟨_, o.over.pos, rank⟩
  have rest := u.mul (u₁.mul (u₂.mul (under_block Q 𝓢.g 0 d0 r2 k0 s0)))
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at rest
  filter_upwards [eventually_ge_atTop σ, (tendsto_id.const_mul_atTop x0).eventually_ge_atTop ((ν + D + 2 * y) * σ)] with A a1 (a2 : _ ≤ ξ * A)
  have a0 := s0.trans_le a1
  have up {x y : ℝ} (h : x ≤ y) := mul_le_mul_of_nonneg_right h s0.le
  have := up g3; have := up g4; have := up y1; have := up y2; have := up r1; have := up r3; have := up t1; have := up d0.le; have := up n0.le
  have := up (mul_pos x0 z0).le
  obtain ⟨ζ, w0, w1, pair⟩ := (Near.pos.and <| (small_id (c := y)).and <| exists_pair 𝓕 B (a := γ * σ) (b := γ * (γ * σ)) (A := A) (by positivity) p
    ⟨g0, by linarith⟩ le_rfl (by gcongr)).exists
  set X := (Q.near σ).plain (box z ρ n); set Z := Y₁ * (Q.near σ).plain (box D ρ' n') with ez
  set E := Y * (Y₁ * (Y₂ * (Q.near σ).plain (block 0 D ρ' n'))) * X with ee
  have h₁ := eventually_blocks 𝓕 (a := ν * σ) (fun N κ => N.AtMost 𝓢.g η (A * b * κ)) (frame b A (by positivity : 0 < _ + A) b0 (by linarith) (by nlinarith only [x0, b0]))
  have h₂ := eventually_blocks 𝓕 (a := t * σ) (fun N κ => (N * Z).AtMost 𝓢.g η (A * D * κ))
    (high' D A u₁ d0 r2 s0 (by positivity : 0 < _ + A) t0 (by linarith) (by linarith) (by linarith) (by linarith))
  have mul (a b : ℝ) {a' b'} (p : Samp K Q.P → ℝ → Prop) (h : 0 < a ∧ 0 < b ∧ 0 < a' ∧ 0 < b') :=
    eventually_frames_mul_samp (𝓕 := 𝓕) (p := p) h.1 h.2.1 h.2.2.1 h.2.2.2
  let q (Z : Samp K Q.P) (a : ℝ) (N : Samp K Q.P) (κ : ℝ) := (N * Z).AtMost 𝓢.g η (a * σ * (γ * (γ * σ)) * κ)
  let later (Z a N) (_ : ℝ) := ∀ᶠ T in 𝓕.frames ζ ζ, q Z a (N * T.toSample₂) T.κ
  have h₃ := mul (γ * σ) (γ * (γ * σ)) (a' := ν * σ) (b' := b) (later 1 ν) (by and_intros <;> positivity) <| mul _ _ (q 1 ν) (by and_intros <;> positivity) <| by
    simp only [q, mul_one]; exact frame _ _ (by positivity) (by positivity) (by linarith) (by linarith)
  have h₄ := mul (γ * σ) (γ * (γ * σ)) (a' := t * σ) (b' := t) (later Z D) (by and_intros <;> positivity) <| mul _ _ (q Z D) (by and_intros <;> positivity) <|
    high' _ _ u₁ d0 r2 s0 (by positivity) (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
  have h₅ := mul (γ * σ) (γ * (γ * σ)) (a' := ν * σ) (b' := b) (fun N _ => ∀ᶠ T in 𝓕.frames (t * σ) t, later E (ν + z) (N * T.toSample₂) T.κ)
    (by and_intros <;> positivity) <| mul _ _ (later E (ν + z)) (by and_intros <;> positivity) <| mul _ _ (q E (ν + z)) (by and_intros <;> positivity) <|
      high _ _ rest z0 r0 s0 (by positivity) (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
  refine tendsto_fst.frequently (pair.mp ?_)
  filter_upwards [(h₁.and h₂).prod_mk (eventually_valid.and (h₃.and (h₄.and h₅)))] with ⟨V, F⟩ ⟨⟨h₁, h₂⟩, f, h₃, h₄, h₅⟩ ⟨(v : Constant V), W, iw, pair⟩
  refine ⟨v, ?_⟩
  filter_upwards [eventually_valid, h₁, h₃, h₅] with N n h₁ h₃ h₅ M im flat
  obtain ⟨G, flat', g, h₂, h₄, h₅⟩ := (partner.and_eventually (eventually_valid.and (h₂.and (h₄.and h₅)))).exists
  have := 𝓕.neBot_frames w0 w0
  obtain ⟨T, t, pair, h₃, h₄, h₅⟩ := (eventually_valid.and (pair.and (h₃.and (h₄.and h₅)))).exists
  simp only [q, mul_one] at h₁ h₂ h₃ h₄ h₅ iw pair
  have := n.κ_pos; have := g.κ_pos; have := t.κ_pos
  have m := (constant_samp_of_valid n.1).of_iso im; have w := ((constant_samp_of_valid f.1).of_iso iw).mul (constant_samp_of_valid t.1); have g := constant_samp_of_valid g.1
  replace pair := pair.mono le_rfl (show _ ≤ η by linarith)
  have far := ruzsa m v w (flat.mono le_rfl (by linarith)) pair (atMost_of_iso im V h₁) (atMost_of_iso (im.mul iw) T.toSample₂ h₃) (by and_intros <;> positivity)
  have near := ruzsa (X := G.toSample₂ * Z) (a := D * σ) (g.mul (u₁.1.mul (constant_plain ..))) v w (by rwa [mul_right_comm D, ez, ← mul_assoc]) pair
    (atMost_of_iso (.refl V) (G.toSample₂ * Z) h₂) (atMost_of_iso iw (G.toSample₂ * T.toSample₂ * Z) h₄) (by and_intros <;> positivity)
  rw [ez, Sample.plain_add] at near
  have c := g.mul (u₁.1.mul (constant_plain (Q.near σ) (block 0 D ρ' n')))
  generalize (Q.near σ).plain (block 0 D ρ' n') = Z₀, (Q.near σ).plain (block 1 D ρ' n') = Z₁ at *
  have sum := wide ((m.mul w).mul (u.1.mul c)) p (by positivity) (by positivity) ((u.1.mul c).balancedAt far rfl) ((m.mul u.1).balancedAt near)
  rw [ee] at h₅
  refine ⟨_, w.mul (u₂.1.mul c), γ * (γ * σ) * T.κ, by positivity, ?_, ?_, ?_⟩
  · convert sum.raise (μ' := (ν + z) * σ * (γ * (γ * σ) * T.κ)) (τ := 2 * ε) (by linear_combination σ * (γ * (γ * σ) * T.κ) * (time + 2 * ν * e0))
      (by positivity) (by positivity) using 1
    exacts [by ac_rfl, by ring]
  · rw [← mul_assoc _ _ T.κ]
    exact atMost_of_iso (im.mul iw) (G.toSample₂ * T.toSample₂ * Y * Y₁ * Y₂ * Z₀ * X) (h₅.mono (by linarith))
  · rw [← mul_assoc A]; exact (u₂.1.mul c).balancedAt (pair.mono le_rfl (by linarith))

end RankTwoForms.Component.Ruzsa
