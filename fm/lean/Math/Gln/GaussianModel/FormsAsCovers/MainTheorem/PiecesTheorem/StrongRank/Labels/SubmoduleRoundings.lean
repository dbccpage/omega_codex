import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.EventualTermsOfStage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.RoundingCompatibility

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Strong
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Filter Topology Transport Products
open Fibres.Finer (Mirrors)
open Fibres.Finer.FibreRefinement (leftMap)
open Prime.Ends (Wide Ready)
open Products.Lat (Dir)
open Products.Steps (tick)
open scoped NNReal
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F}

def HasRoundings {V : Wide Y H} (Z : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) (J : GaussianFoundations.Site ↪ GaussianFoundations.Site) (h z z' o : Deg H) (α β : ℕ) (𝒯 : Deg H → Set (Test H)) (χ : Deg H → ℝ) (η δ : ℝ) : Prop :=
  ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ {κ : Type} {𝒰 : Ultrafilter κ} {m p} (ray : Fibres.Finer.FibreRefinement.IsRay 𝒰 m p), (∀ i, ∃ a b : ℕ, m i + p i = (β + 1) * 2 ^ a ∧ m i = (α + 1) * 2 ^ b) →
    ∀ {A U : Generic.Part ((leftMap Y H J).res V)}, (∀ a, A.row a = ⊤) → U.row = Z → ∀ᶠ i in 𝒰, letI l := Fibres.Finer.FibreRefinement.long h 0 z z' m p i
      ∃ T : Rounded Y l η ω, Mirrors T (ray.weight i) A U o ∧ ∀ θ : Test H, (p i * m i) • θ ∈ 𝒯 l → |p i * m i * θ T.chi - θ (Rough.shift o χ)| ≤ δ

theorem exists_models {S : Products.Generic.Site W} {q t Q : ℕ} {T : ℕ → ℕ → W.Sub} {x η n E} {e h : Deg H} {Z : ∀ a, Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj a)}
    (r : S.Rounds (fun a : Finset.Iic Q => tick .one Q a) (T ·) x n E) (t0 : 0 < t) (mesh : t * q = Q) (step : h = F.deg (tick .one q 1) n + e) (le : x ≤ η)
    (near : ∀ a ≤ q, ∀ᶠ i in atTop, letI U := (T (t * a) (2 ^ i) n).1 (F.deg (S.far i) n + a • h)
      xs ⊤ ((S.add (tick .one Q (t * a))).space (T (t * a)) n i) ≤ xs ⊤ U + η * S.unit n i ∧ xs (Z _) U + xs U (Z _) ≤ η * S.unit n i) :
    ∃ π : W.M n ⟶ Frame.rowsOf E, ∀ a ≤ q, Models n S π Z (a • tick .one q 1) (a • e) η := r.agrees.imp fun π agrees a l => by
  have point : a • tick .one q 1 = tick .one Q (t * a) := by
    subst mesh; ext1 i; simp only [tick, Dir.by, Pi.smul_apply, Pi.single_apply]; split <;> simp [mul_div_mul_left, t0.ne', ← div_eq_mul_inv]
  rw [point]
  filter_upwards [near a l, agrees ⟨t * a, Finset.mem_Iic.2 (mesh ▸ Nat.mul_le_mul_left t l)⟩] with i near agrees
  rw [show F.deg (S.far i) n + a • h = F.deg ((S.add (tick .one Q (t * a))).far i) n + a • e by
    simp only [step, Products.Generic.Site.far, F.deg_add, F.deg_by, ← mesh]; push_cast; rw [mul_div_mul_left _ _ (by positivity)]; module] at near
  refine ⟨T (t * a) (2 ^ i) n, agrees_mono (agrees _) ?_, near⟩
  exact (add_le_add (mul_le_mul_of_nonneg_right le (S.unit_pos n i).le) (add_le_add (relLength_eq_zero_of_le le_rfl).le (relLength_eq_zero_of_le le_rfl).le)).trans_eq (by simp)

end

set_option maxHeartbeats 1600000 in
theorem exists_roundings (d : ℕ) [NeZero d] : ∃ (N : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ {P ι : Type} [Grand.Limit.Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {E : Lat.Stage F}
    {h : Ready E} {ν ν'} (S : Products.Generic.Site ((h.stage.pow ν').pow ν)) {b : Deg H} {𝒯 U} {a κ ε : ℝ} (μ Λ : ℝ) (p : Lat.Point) (s k : ℕ) {e 𝔥 : ι → Deg H},
    letI u := F.deg (S.L.up 1); letI v := F.deg (Dir.slow.by 1); letI w := ((h.stage.pow ν').pow ν).unit
    HasNorm X 𝒯 U ∅ b a → 0 < a → Cvx b.1 → 0 < κ → 0 < ε → S.g.Pos → S.g .slow = 1 → p .slow = 0 → F.Tiny e → (∀ n, Cvx (e n).1 ∧ 0 ≤ (e n).1) → (∀ n, 𝔥 n = F.deg p n + e n) →
    DominatesPolarisation F b (fun n => s • 𝔥 n + (u n + v n)) → ∀ᶠ n in F.𝒰, ∀ {Z D₀} {V : Wide (E.Y n) H} [∀ a, IsLat (E.Y n).flat.C (V.obj a)] {Z' J σ} {Q} (π : _ ⟶ Frame.rowsOf Q)
    {c z z' : Deg H} {α β γ m : ℕ} {φ} {r : ℝ}, ∀ η ∈ Set.Icc ε Λ, KeptOff (V := h.all ν ν' n) Z (GaussianFoundations.TestsBoundedBy.odd '' D₀) → Copies (V' := V) Z Z' J σ → 0 < σ →
    σ * w n / ((α + 1) * (β + 1)) = r → Cvx ((s • 𝔥 n).1 - U) → (∃ t : ℝ, Cvx (t • (u n + v n) - b).1) → Fibres.Finer.FibreRefinement.IsLeg X z.1 → Fibres.Finer.FibreRefinement.IsLeg X z'.1 →
    (β + 1) • z = u n → (α + 1) • z' = v n → Cvx c.1 → (X.val m · φ) = (c + γ • z' - F.deg S.g n).1 → IsThick Q → Rough.IsTame (F.deg 1 n) κ (μ * w n) Q →
    (∀ j ≤ k + N * s, Models n S π Z (j • p) (j • e n) η) → HasRoundings Z' J (s • 𝔥 n) z z' (c + k • 𝔥 n) α β 𝒯 (σ • Q.obj.chi) (D * (r * η)) (a * (D * (r * η))) := by
  obtain ⟨N, D, D0, stage⟩ := exists_stage d
  refine ⟨N, 2 * (D + 2), by positivity, ?_⟩
  intro P ι _ X H F E h ν ν' S b 𝒯 U a κ ε μ Λ p s k e 𝔥 norm a0 nb κ0 ε0 pos slow flat tiny cv step tall
  have steps (j : ℕ) (n) : F.deg (j • p) n + (j • e) n = j • 𝔥 n := by rw [step, ← Nat.cast_smul_eq_nsmul ℚ≥0 j p, F.deg_smul, NNRat.cast_natCast, Pi.smul_apply]; module
  have more (j : ℕ) (n) : Cvx ((j • e) n).1 ∧ 0 ≤ ((j • e) n).1 := ⟨(convex P).Convex.nsmul_mem (cv n).1 j, nsmul_nonneg (cv n).2 j⟩
  filter_upwards [stage (ε := min ε (a * ε)) S μ Λ (k • p) (s • p) norm a0 nb κ0 (by positivity) pos ⟨slow, by simp [flat]⟩ ⟨tiny.nsmul k, tiny.nsmul s⟩ (fun n => ⟨more k n, more s n⟩)
    (by simpa only [steps] using tall)]
  intro n stage Z D₀ V _ Z' J σ Q π c z z' α β γ m φ r η mem kept copies σ0 ratio has long x y eu ev start unit thick tame models
  obtain ⟨ω, lim, all⟩ := stage kept.evens π η ⟨(min_le_left ..).trans mem.1, mem.2⟩ (by rwa [steps]) long x y eu ev start unit thick tame fun j l => by
    simpa only [add_smul, mul_smul] using! models (k + j * s) (by grw [(Finset.mem_Icc.1 l).2])
  have w0 : 0 < ν.ν n * (ν'.ν n * E.unit n) := ((h.stage.pow ν').pow ν).pos n; have η0 := ε0.trans_le mem.1
  simp only [steps, ← eu, ← ev] at all
  generalize ν.ν n * (ν'.ν n * E.unit n) = w at all ratio w0
  have : ∀ a, IsLat (E.Y n).flat.C ((h.all ν ν' n).obj a) := (((h.stage.pow ν').pow ν).isTame.plain n).space
  have r0 : 0 < r := by rw [← ratio]; positivity
  refine ⟨fun θ => 2 * r * |ω θ|, by simpa using lim.abs.const_mul (2 * r), ?_⟩
  rintro I 𝒰 m p ray whole A W top rfl
  obtain ⟨⟨i₀, j₀⟩, all⟩ := eventually_atTop.1 all
  filter_upwards [ray.eventually (q := fun m p => ((β + 1) * 2 ^ i₀ ≤ m ∧ (α + 1) * 2 ^ j₀ ≤ m) ∧ m ≤ p)
    (((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono fun m l => (eventually_ge_atTop m).mono fun _ => .intro l)] with t ⟨⟨l₁, l₂⟩, le⟩
  obtain ⟨⟨i, j, e₁, e₂⟩, m0, p0⟩ := And.intro (whole t) (ray.pos t)
  have order {i j γ : ℕ} (l : (γ + 1 : ℝ) * 2 ^ i ≤ (γ + 1) * 2 ^ j) : i ≤ j := (pow_le_pow_iff_right₀ one_lt_two).1 (le_of_mul_le_mul_left l (by positivity))
  obtain ⟨T, mirrors, close⟩ := all (i, j) (Prod.le_def.2 ⟨order (γ := β) (by linarith only [l₁, e₁, p0]), order (l₂.trans_eq e₂)⟩) (l := Fibres.Finer.FibreRefinement.long (s • 𝔥 n) 0 z z' m p t)
    (x := .mk (2 ^ i * 2 ^ j * w)⁻¹ (by positivity)) (by rw [Fibres.Finer.FibreRefinement.long, e₁, e₂]; simp [Fibres.Finer.FibreRefinement.twists]; module) rfl
  obtain ⟨f, hf⟩ : ∃ f : ℝ≥0, f = r * ((m t + p t) / p t) := ⟨.mk _ (by positivity), rfl⟩
  have f0 : 0 < f := NNReal.coe_pos.1 (by rw [hf]; positivity)
  have small : f ≤ 2 * r := by grw [hf, le]; exact le_of_eq (by field)
  have weight : f * (2 ^ i * 2 ^ j * w)⁻¹ = (p t * m t)⁻¹ * σ := by rw [hf, e₁, e₂, ← ratio]; field_simp
  refine ⟨(T.scale f0).weaken (by grw [small]; linarith only [mul_pos r0 η0]) fun θ => by dsimp only; grw [← small, ← le_abs_self],
    Copies.mirrors (V := h.all ν ν' n) (U' := W) (w := σ) copies (fun _ => rfl) top mirrors f0 weight, fun θ admits => ?_⟩
  replace close := mul_le_mul small (close _ admits) (abs_nonneg _) (by positivity)
  grw [min_le_right, mem.1, ← f.abs_eq, ← abs_mul] at close
  refine le_of_eq_of_le (congrArg abs ?_) (close.trans_eq (by ring))
  change _ * θ ((f * T.c : ℝ) • T.Q.obj.chi) - _ = f * (p t * m t * θ ((T.c : ℝ) • T.Q.obj.chi) - (2 ^ i * 2 ^ j * w)⁻¹ * (p t * m t * _))
  simp only [map_smul, smul_eq_mul]; rw [mul_sub, ← mul_assoc (f : ℝ) _⁻¹, weight]; field_simp

end FormsAsCovers.Summit.Strong
