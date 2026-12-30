import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.InteriorLengths

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.InteriorAlongRays
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Robustness.Inner Set
open Grand.Limit (Divisors IsConvex)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} (𝒰 : Ultrafilter ι) (C : ι → Inner.Cover X)

abbrev Degs := ∀ i, Deg (C i).H

structure Parts (Q r : Degs C) : Prop where
  theta (i : ι) : Dom (C i).A 0 (Q i - (C i).e)
  rest (i : ι) : Dom (C i).A 0 ((C i).q - (Q i + r i))

abbrev Close (x : ℝ) (Q ω : Degs C) : Prop := Within 𝒰 C Q (-x) x ω

variable {C} in
abbrev source (Q r ω : Degs C) (a t b : ℝ) : Degs C := fun i => t • ω i + (b • r i + a • (Q i - (C i).e))

variable {C} in
abbrev top (Q r ω : Degs C) (a t b : ℝ) (i : ι) := (C i).Γ.row (source Q r ω a t b i)

variable {C} in
abbrev bot (r ω : Degs C) (a t b : ℝ) (i : ι) := (C i).Rel.row ((t + a) • ω i + b • r i)

structure IsSmall (x : ℝ) (u : Degs C) : Prop where
  nef (i : ι) : u i ∈ (C i).A.nef
  fixed : ∃ k : ℝ, ∀ᶠ i in 𝒰, Dom (C i).A (k • (C i).p) (u i)
  slight : Slight 𝒰 C fun i => |(u i).1| - x • (C i).e.1

structure HasSmallDefect [NeZero d] (N K : ℕ) (Λ δ δ' w τ s a x : ℝ) : Prop where
  lengths ⦃Q r ω t t' b⦄ : Parts C Q r → Close 𝒰 C x Q ω → t ∈ Icc w τ → t' ∈ Icc w τ → b ∈ Icc w τ → ∀ᶠ i in 𝒰,
    letI ℓ t := Rk (top Q r ω a t b i) (bot r ω a t b i)
    ℓ t ≤ .ofReal Λ ∧ ℓ t ≤ ℓ t' + .ofReal (Λ * |t - t'| + w) ∧ Rk (top Q r ω a t b i) (top Q r ω (a + s) (t - s) b i ⊔ bot r ω a t b i) ≤ .ofReal w
  near ⦃Q r ω₁ ω₂ ω₃ ω₄ t b⦄ : Parts C Q r → (∀ ω ∈ [ω₁, ω₂, ω₃, ω₄], Close 𝒰 C x Q ω) → t ∈ Icc δ' τ → b ∈ Icc δ' τ → ∀ᶠ i in 𝒰,
    Rk (top Q r ω₁ a t b i) (top Q r ω₃ a t b i ⊔ bot r ω₂ a t b i) ≤ .ofReal δ' ∧ Rk (top Q r ω₁ a t b i ⊓ bot r ω₄ a t b i) (bot r ω₂ a t b i) ≤ .ofReal δ'
  test ⦃Q r ω h u : Degs C⦄ ⦃Z t t'⦄ ⦃σ₀ σ : (∀ i, (C i).Mod) → ℝ⦄ ⦃ξ : ℝ⦄ ⦃A R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ⦄ (am : ∀ i, IsAmple (C i).A ((h + r) i)) :
    Parts C Q r → Close 𝒰 C x Q ω → Close 𝒰 C x Q h → (∃ k : ℝ, ∀ᶠ i in 𝒰, Dom (C i).A (k • (C i).p) ((h + r) i)) → ξ ∈ Icc 0 δ →
    IsTestCompatible 𝒰 C Z K δ t → Inner.IsTest 𝒰 C Z (h + r) t' → IsSmall 𝒰 C x u → HasNorm 𝒰 (fun i => (C i).p + u i) (Member C Z) (t - t') δ →
    Ranks.Extends 𝒰 (L := fun i => (C i).stage (Z i) (C i).ample) N t σ₀ → Ranks.Extends 𝒰 (L := fun i => (C i).stage (Z i) (am i)) N t' σ → (∀ i, (A i).IsFinite) →
    (∀ n ∈ Finset.Icc 1 N, ∀ᶠ i in 𝒰, (A i).row (n • (h + r) i) = top Q r ω a (n - ξ) n i ∧ (R i).row (n • (h + r) i) = bot r ω a (n - ξ) n i) →
    |σ (fun i => (A i).sp (R i)) - σ₀ fun i => (C i).Γ.sp (C i).Rel| ≤ Λ * δ

variable {𝒰 C} {Q r ω B B' D G : Degs C} {a b s t w x y z : ℝ}

theorem flat_smul {C : Inner.Cover X} {g} (h : Dom C.A 0 g) (t : ℝ) : Dom C.A 0 (t • g) :=
  (le_total 0 t).elim (fun p => (h.smul p).congr) fun p => (h.neg.smul (neg_nonneg.2 p)).congr

theorem flat_nef {C : Inner.Cover X} {g} (h : Dom C.A 0 g) (t : ℝ) : t • g ∈ C.A.nef := by simpa using (flat_smul h t).1

namespace Parts
variable (h : Parts C Q r)
include h

theorem nef (i) : r i ∈ (C i).A.nef := by convert add_mem (add_mem (C i).e_le (flat_nef (h.theta i) (-1))) (flat_nef (h.rest i) (-1)) using 1; module

theorem win {K : ℝ} (u : t ∈ Icc w K) (v : b ∈ Icc w K) (pos : 0 ≤ K) (a : ℝ) (i) : (C i).InNefDegreeRange w K (t • (C i).e + b • r i + a • (Q i - (C i).e)) := by
  have sum {t b : ℝ} (u : 0 ≤ t) (v : 0 ≤ b) (a c) :=
    add_mem (add_mem ((C i).A.nef.smul_mem u (C i).e_nef) ((C i).A.nef.smul_mem v (h.nef i))) (add_mem (flat_nef (h.theta i) a) (flat_nef (h.rest i) c))
  constructor
  · convert sum (sub_nonneg.2 u.1) (sub_nonneg.2 v.1) (a - w) (-w) using 1; module
  · convert add_mem ((C i).A.nef.smul_mem pos (C i).q_le) (sum (sub_nonneg.2 u.2) (sub_nonneg.2 v.2) (K - a) K) using 1; module

theorem nef_rest (p : 0 ≤ b) (a : ℝ) (i) : b • r i + a • (Q i - (C i).e) ∈ (C i).A.nef := add_mem ((C i).A.nef.smul_mem p (h.nef i)) (flat_nef (h.theta i) a)

end Parts

theorem within_ray (h : Close 𝒰 C x Q ω) (edge : Slight 𝒰 C fun i => -(C i).e.1) (pos : 0 ≤ t) (nef : ∀ i, G i ∈ (C i).A.nef) (s : ℝ)
    (eq : ∀ i, B i = t • Q i + G i - s • (C i).e) (lo : 0 ≤ s - t * x - y) (hi : 0 ≤ z - s - t * x) : Within 𝒰 C B y z fun i => t • ω i + G i :=
  ⟨h.1.mono fun i c => Divisors.add_mem (Divisors.smul_mem pos c) (nef i), ((h.low.smul pos).add (edge.smul lo)).le fun i _ => by rw [eq]; dsimp; linarith only,
    ((h.high.smul pos).add (edge.smul hi)).le fun i _ => by rw [eq]; dsimp; linarith only⟩

theorem within_rebase (h : Within 𝒰 C B (y + x) (z - x) D) (k : Within 𝒰 C B (-x) x B') : Within 𝒰 C B' y z D :=
  ⟨h.1, (h.low.add k.high).le fun _ _ => by dsimp; linarith only, (h.high.add k.low).le fun _ _ => by dsimp; linarith only⟩

theorem close_self (edge : Slight 𝒰 C fun i => -(C i).e.1) (pos : 0 ≤ x) (c : ∀ i, Q i ∈ (C i).A.nef) : Close 𝒰 C x Q Q :=
  ⟨.of_forall c, (edge.smul pos).le fun _ _ => by simp, (edge.smul pos).le fun _ _ => by simp⟩

variable (X)

theorem exists_rays (K : ℕ) : ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {Q r ω₁ ω₂ ω₃ ω₄} {η δ w τ x s a t t' b : ℝ}, IsCover 𝒰 C K η → Parts C Q r →
    (∀ ω ∈ [ω₁, ω₂, ω₃, ω₄], Close 𝒰 C x Q ω) → t ∈ Icc w τ → t' ∈ Icc w τ → b ∈ Icc w τ → τ + 1 ≤ K → 0 ≤ x → 0 ≤ s → 2 * (K * x) ≤ a → s + 2 * (K * x) < w →
    s + 2 * (K * x) + a ≤ 1 → (∀ᶠ i in 𝒰, (C i).IsFlat K (a - 2 * (K * x)) (s + 2 * (K * x) + a) δ) → ∀ᶠ i in 𝒰,
      letI ε := ENNReal.ofReal (δ + Λ * (|t - t'| + (s + 2 * (K * x)) + η)); letI U := top Q r ω₁ a t b i; letI V := bot r ω₂ a t b i
      letI U' := top Q r ω₃ (a + s) (t' - s) b i; letI V' := bot r ω₄ a t' b i
      Rk U V ≤ .ofReal (Λ * (1 + η)) ∧ Rk U V ≤ Rk U' V' + ε ∧ (t = t' → Rk U (U' ⊔ V) ≤ ε ∧ Rk (U ⊓ V') V ≤ ε) := by
  refine (exists_lengths X K).imp fun Λ => .imp_right fun k ι 𝒰 C Q r ω₁ ω₂ ω₃ ω₄ η δ w τ x s a t t' b h parts close m m' mb big x0 s0 a0 lt one flat => ?_
  have X0 : 0 ≤ K * x := by positivity
  have b0 : 0 ≤ b := by linarith only [mb.1, lt, s0, X0]
  let B (t : ℝ) : Degs C := fun i => (t + K * x) • (C i).e + b • r i + (t + a) • (Q i - (C i).e)
  have win {t} (m : t ∈ Icc w τ) (i) : (C i).InNefDegreeRange w K (B t i) :=
    parts.win ⟨by linarith only [m.1, X0], by linarith only [m.2, big, one, s0, a0, X0]⟩ ⟨mb.1, by linarith only [mb.2, big]⟩ K.cast_nonneg ..
  have S {ω t u} (c : Close 𝒰 C x Q ω) (m : t ∈ Icc w τ) (p : 0 ≤ u) (l : u ≤ s) : Within 𝒰 C (B t) (-(s + 2 * (K * x))) 0 (source Q r ω (a + u) (t - u) b) :=
    have : (t - u) * x ≤ K * x := mul_le_mul_of_nonneg_right (by linarith only [m.2, big, p]) x0
    within_ray c h.edge (by linarith only [m.1, lt, l, X0]) (parts.nef_rest b0 _) (-u - K * x) (fun _ => by dsimp only [B]; module)
      (by linarith only [this, l]) (by linarith only [this, p])
  have T {ω t} (c : Close 𝒰 C x Q ω) (m : t ∈ Icc w τ) : Within 𝒰 C (B t) (a - 2 * (K * x)) (a - 2 * (K * x) + 2 * (K * x)) fun i => (t + a) • ω i + b • r i :=
    have : (t + a) * x ≤ K * x := mul_le_mul_of_nonneg_right (by linarith only [m.2, big, one, s0, X0]) x0
    within_ray c h.edge (by linarith only [m.1, lt, s0, X0, a0]) (fun i => (C i).A.nef.smul_mem b0 (parts.nef i)) (a - K * x) (fun _ => by dsimp only [B]; module)
      (by linarith only [this]) (by linarith only [this])
  have first := S (close ω₁ (by simp)) m le_rfl s0
  rw [add_zero, sub_zero] at first
  exact (k (ξ := |t - t'|) h (by positivity) (sub_nonneg.2 a0) (by positivity) (abs_nonneg _) lt (by linarith only [one])
    (flat.mono fun i f => ⟨f.mono le_rfl (by linarith only) le_rfl, win m i, win m' i, (((Dom.of_abs (x := t' - t) (C i).e_nef (abs_sub_comm t' t).le).add
      (flat_smul (parts.theta i) (t' - t))).add
      (.zero ((C i).A.nef.smul_mem (abs_nonneg (t - t')) (add_mem (C i).e_le (C i).q_le)))).congr (by module) (by dsimp only [B]; module)⟩)
    first (T (close ω₂ (by simp)) m) (S (close ω₃ (by simp)) m' s0 le_rfl) (T (close ω₄ (by simp)) m')).mono fun _ e => ⟨e.1, e.2.1, fun u => e.2.2 (congrArg B u)⟩

private theorem tiny (c : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ x in 𝓝 (0 : ℝ), c * x < ε := ((continuous_const_mul c).tendsto' 0 0 (by simp)).eventually_lt_const p

set_option maxHeartbeats 1600000 in
theorem exists_isUniformUpTo [NeZero d] (N A : ℕ) (τ : ℝ) : ∀ᶠ K : ℕ in atTop, ∃ Λ > 0, ∀ δ > (0 : ℝ), K * δ ≤ 1 → ∀ w > (0 : ℝ), ∀ V ∈ 𝓝[>] (0 : ℚ),
    ∃ 𝓥 : Finset ℚ, (∀ v ∈ 𝓥, 0 < v ∧ v ∈ V) ∧ ∀ δ' > (0 : ℝ), ∃ 𝓐 : Finset ℚ, ∃ x > (0 : ℝ), ∀ᶠ η in 𝓝[>] 0,
    ∀ {ι : Type} {𝒰 : Ultrafilter ι} (C : Bool → ι → Inner.Cover X), (∀ j, IsCover 𝒰 (C j) K η) →
      ∃ v ∈ 𝓥, ∃ a ∈ 𝓐, a ∈ Icc (v / 2) v ∧ ∀ j, HasSmallDefect 𝒰 (C j) N K Λ δ δ' w τ (A * v) a x := by
  filter_upwards [Inner.exists_test X N, tendsto_natCast_atTop_atTop.eventually_ge_atTop (τ + 1), tendsto_natCast_atTop_atTop.eventually_ge_atTop (N + 2 : ℝ)]
    with K ⟨Λ₁, p₁, test⟩ big wide
  obtain ⟨Λ, p, rays⟩ := exists_rays X K
  refine ⟨Λ₁ + 2 * Λ, by positivity, fun δ δ0 small w w0 V mem => ?_⟩
  obtain ⟨𝓥, good, flat⟩ := exists_flat X K A (lt_min δ0 (half_pos w0)) (inter_mem mem (nhdsWithin_le_nhds ((Rat.continuous_coe_real.tendsto' 0 0 Rat.cast_zero).eventually
    ((tiny 1 δ0).and ((tiny (A + 2) one_pos).and ((tiny (A + 1) w0).and (tiny (4 * Λ * (A + 1)) w0)))))))
  refine ⟨𝓥, fun v m => (good v m).imp_right And.left, fun δ' pos => ?_⟩
  obtain ⟨𝓐, y, y0, flat⟩ := flat _ (half_pos pos)
  obtain ⟨x, x0, x₁, x₂, x₃, x₄⟩ := ((tiny (2 * K) y0).and ((tiny (2 * K) pos).and ((tiny (8 * Λ * K) pos).and (𝓥.eventually_all.2 fun v m =>
    (tiny (8 * K) (Rat.cast_pos.2 (good v m).1)).and (tiny (16 * K * K) (Rat.cast_pos.2 (good v m).1)))))).exists_gt
  refine ⟨𝓐, x, x0, ?_⟩
  filter_upwards [flat, nhdsWithin_le_nhds ((tiny 1 δ0).and ((tiny Λ p).and ((tiny (4 * Λ) w0).and (tiny (4 * Λ) pos))))] with η flat ⟨η₁, η₂, η₃, η₄⟩ ι 𝒰 C cover
  obtain ⟨v, mv, a, ma, mid, flat⟩ := flat C cover
  refine ⟨v, mv, a, ma, mid, fun j => ?_⟩
  replace flat := flat j; replace cover := cover j
  generalize C j = C at flat cover
  obtain ⟨⟨v0, -, v₁, v₂, v₃, v₄⟩, x₅, x₆⟩ := And.intro (good v mv) (x₄ v mv)
  replace v0 : (0 : ℝ) < v := Rat.cast_pos.2 v0
  have a₁ : (v / 2 : ℝ) ≤ a := by exact_mod_cast mid.1
  have a₂ : (a : ℝ) ≤ v := Rat.cast_le.2 mid.2
  have X0 : 0 ≤ K * x := by positivity
  have s0 : (0 : ℝ) ≤ A * v := by positivity
  have lo := min_le_left δ (w / 2); have hi := min_le_right δ (w / 2)
  refine ⟨fun Q r ω t t' b parts close m m' mb => ?_, fun Q r ω₁ ω₂ ω₃ ω₄ t b parts close m mb => ?_, ?_⟩
  · have k {s t' : ℝ} (m' : t' ∈ Icc w τ) (z : 0 ≤ s) (l : s ≤ A * v) := rays (ω₁ := ω) (ω₂ := ω) (ω₃ := ω) (ω₄ := ω) (a := a) cover parts (by simpa using close) m m' mb big x0.le z
      (by linarith only [x₅, a₁, v0]) (by linarith only [x₅, l, v₃, v0]) (by linarith only [x₅, l, v₂, v0, a₂])
      (flat.mono fun _ f => f.1.mono (by linarith only [x₅, a₁]) (by linarith only [x₅, l, a₂, v0]) hi)
    have u := mul_lt_mul_of_pos_left x₅ p
    filter_upwards [k m' le_rfl s0, k m s0 le_rfl] with i ⟨e₁, e₂, _⟩ ⟨_, _, e₃⟩
    rw [add_zero, sub_zero] at e₂
    exact ⟨e₁.trans (ENNReal.ofReal_le_ofReal (by linarith only [η₂, p₁])), e₂.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (by linarith only [u, v₄, η₃, mul_nonneg p.le s0, mul_pos p v0, mul_nonneg (add_pos p₁ p).le (abs_nonneg (t - t'))]))),
      (e₃ rfl).1.trans (ENNReal.ofReal_le_ofReal (by rw [sub_self, abs_zero]; linarith only [u, v₄, η₃, mul_pos p v0]))⟩
  · filter_upwards [rays (a := a) cover parts close m m mb big x0.le le_rfl (by linarith only [x₅, a₁, v0]) (by linarith only [x₂]) (by linarith only [x₅, v₂, v0, a₂, s0])
      (flat.mono fun _ f => f.2.mono (by linarith only [x₁]) (by linarith only [x₁]) le_rfl)] with i ⟨_, _, e⟩
    rw [add_zero, sub_zero, sub_self, abs_zero] at e
    refine (e rfl).imp (·.trans ?_) (·.trans ?_) <;> exact ENNReal.ofReal_le_ofReal (by linarith only [x₃, η₄])
  intro Q r ω h u Z t t' σ₀ σ ξ I R am parts close near fixed ⟨ξ0, ξ1⟩ tested test' little norm rank₀ rank fin rows
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have half : δ ≤ 2⁻¹ := by nlinarith only [small, wide, N0, δ0]
  have under {t : ℝ} (l : t ≤ N + 2) := mul_le_mul_of_nonneg_right (le_trans l wide) x0.le
  have unit := under (t := 1) (by linarith only [N0])
  have tiny := little.slight.add (cover.edge.smul (x := 2 * (K * x) - x) (by linarith only [unit, X0]))
  refine (test (h' := fun i => (C i).p + u i) (x := 2 * (K * x)) (a := a) (α := fun i => (a : ℝ) • (Q i - (C i).e) - ξ • h i) (α₀ := fun i => (a : ℝ) • (Q i - (C i).e) - ξ • Q i) am
    (cover.mono (by linarith only [η₁])) tested (by positivity) (by linarith only [x₆, a₁]) (by linarith only [a₂, v₁]) small
    (flat.mono fun _ f => f.1.mono (by linarith only [a₁]) (by linarith only [a₂, s0]) lo)
    ⟨fixed, _, .of_forall (parts.win (t := 1) (b := 1) (by simp) (by simp) zero_le_two 1), ?_⟩
    ⟨little.fixed.elim fun k dom => ⟨1 + k, dom.mono fun i l => ((Dom.refl (C i).ample.nef).add l).congr⟩, _, .of_forall fun i => (C i).mem_interval_p.mono le_rfl one_le_two,
      .of_forall fun i => ((C i).ample.add (little.nef i)).nef, tiny.le fun _ _ => by dsimp; clear * -; grind, tiny.le fun _ _ => by dsimp; clear * -; grind⟩
    (fun i => ((C i).ample.add (little.nef i)).nef) test' norm rank₀ rank (near.1.mono fun i c => ⟨?_, ?_⟩) ?_ fin fun n m => ?_).trans (by nlinarith only [p, δ0])
  · simpa only [one_smul] using! within_ray (B := fun i => (1 : ℝ) • (C i).e + (1 : ℝ) • r i + (1 : ℝ) • (Q i - (C i).e)) (y := -(2 * (K * x))) (z := 2 * (K * x))
      near cover.edge zero_le_one parts.nef 0 (fun _ => by module) (by linarith only [unit, X0]) (by linarith only [unit, X0])
  · exact (((flat_smul (parts.theta i) a).sub (.of_abs (h := h i) (x := ξ) c ((abs_of_nonneg ξ0).trans_le ξ1))).add
      (.zero ((C i).A.nef.smul_mem δ0.le (parts.nef i)))).congr (by rw [Pi.add_apply]; module) (add_zero _)
  · exact (((flat_smul (parts.theta i) (a - ξ)).sub (.of_abs (x := ξ) (C i).e_nef ((abs_of_nonneg ξ0).trans_le (ξ1.trans half)))).add
      (.zero ((C i).A.nef.smul_mem (inv_pos.2 two_pos).le (C i).e_le))).congr
  · exact ((near.abs₀.smul ξ0).add (cover.edge.smul (x := 2 * (K * x) - ξ * x) (by linarith only [under (t := ξ) (by linarith only [ξ1, half, N0]), X0]))).le fun _ _ => by
      dsimp; rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg ξ0, abs_sub_comm]; linarith only
  obtain ⟨n₁, n₂⟩ : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ N := by exact_mod_cast Finset.mem_Icc.1 m
  have u₁ := under (t := n - ξ) (by linarith only [n₂, ξ0])
  have u₂ := under (t := n - ξ + a) (by linarith only [n₂, ξ0, a₂, v₁, half])
  have S {ω y z} (c : Close 𝒰 C x Q ω) (e : y = -(K * x)) (f : z = K * x) : Within 𝒰 C (source Q r Q a (n - ξ) n) y z (source Q r ω a (n - ξ) n) :=
    within_ray c cover.edge (by linarith only [n₁, ξ1, half]) (parts.nef_rest n.cast_nonneg _) 0 (by simp) (by linarith only [u₁, e]) (by linarith only [u₁, f])
  rw [show n • (h + r) + (fun i => (a : ℝ) • (Q i - (C i).e) - ξ • h i) = source Q r h a (n - ξ) n from funext fun _ => by simp only [Pi.add_apply, Pi.smul_apply, source]; module]
  exact ⟨_, _, within_rebase (S close (by ring) (by ring)) (S near rfl rfl), within_rebase (within_ray (t := n - ξ + a) close cover.edge (by linarith only [n₁, ξ1, half, a₁, v0])
    (fun i => (C i).A.nef.smul_mem n.cast_nonneg (parts.nef i)) a (fun _ => by dsimp only [source]; module) (by linarith only [u₂]) (by linarith only [u₂])) (S near rfl rfl), rows n m⟩

end FormsAsCovers.Summit.Robustness.InteriorAlongRays
