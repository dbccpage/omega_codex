import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.SubmoduleRoundings

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Strong
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Filter Topology Transport Products
open Fibres.Finer (Mirrors)
open Fibres.Finer.FibreRefinement (leftMap)
open Prime.Ends (Wide Ready)
open Products.Lat (Dir)
open scoped NNReal
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} (F : Lat.Frame ι X H)

def smalls : AddSubmonoid (ι → Deg H) where
  carrier := {ν | F.Tiny ν ∧ ∀ n, Cvx (ν n).1 ∧ 0 ≤ (ν n).1}
  add_mem' x y := ⟨tiny_add x.1 y.1, fun n => ⟨(x.2 n).1.add (y.2 n).1, add_nonneg (x.2 n).2 (y.2 n).2⟩⟩
  zero_mem' := ⟨fun θ p => .of_forall fun n => have k : Cvx (θ • F.deg 1 n).1 := (F.convex_deg 1 n).const_mul p.le
    ⟨(congrArg (Cvx ·.1) (add_zero (θ • F.deg 1 n))).mpr k, (congrArg (Cvx ·.1) (sub_zero (θ • F.deg 1 n))).mpr k⟩, fun _ => ⟨.zero, le_rfl⟩⟩

variable {F} in
theorem exists_model [NeZero d] {τ : Type} {W : Lat.Stage F} {S : Products.Generic.Site W} {Z : W.Sub} {rows : τ → Lat.Point} {η n Q} (r : S.Rounds rows (fun _ _ => Z) η n Q) (pos : 0 < η) :
    ∃ π : W.M n ⟶ Frame.rowsOf Q, ∀ {p e}, (∃ k, rows k = p) →
      (∀ᶠ i in atTop, xs ⊤ ((S.add p).space (fun _ => Z) n i) ≤ xs ⊤ ((Z n).1 (F.deg ((S.add p).far i) n + e)) + η * (S.add p).unit n i) → Models n S π (Z n).1 p e η :=
  r.agrees.imp fun π agrees => by
    rintro _ e ⟨k, rfl⟩ same
    filter_upwards [agrees k, same] with i agrees same
    have none {a} (U : Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj a)) : xs U U + xs U U ≤ 0 := (add_le_add (relLength_eq_zero_of_le le_rfl).le (relLength_eq_zero_of_le le_rfl).le).trans_eq (add_zero 0)
    exact ⟨Z n, agrees_mono (agrees _) (add_le_of_nonpos_right (none _)), same, (none _).trans (mul_pos pos (S.unit_pos n i)).le⟩

end

set_option maxHeartbeats 1600000 in
theorem exists_shifted (d : ℕ) [NeZero d] : ∃ (N : ℕ) (D : ℝ), 0 < D ∧ ∀ {P ι τ : Type} [Grand.Limit.Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {E : Lat.Stage F}
    {h : Ready E} {ν ν'} (S : Products.Generic.Site ((h.stage.pow ν').pow ν)) {b : Deg H} {𝒯 U} {a κ η : ℝ} (μ : ℝ) (o p : Lat.Point) {e₀ e : ι → Deg H}
    {Z : ((h.stage.pow ν').pow ν).Sub} {rows : τ → Lat.Point}, letI u := F.deg (S.L.up 1); letI v := F.deg (Dir.slow.by 1); letI w := ((h.stage.pow ν').pow ν).unit
    HasNorm X 𝒯 U ∅ b a → 0 < a → Cvx b.1 → 0 < κ → 0 < η → S.g.Pos → S.g .slow = 1 ∧ o .slow = 0 ∧ p .slow = 0 → e₀ ∈ smalls F → e ∈ smalls F →
    DominatesPolarisation F b (fun n => F.deg p n + e n + (u n + v n)) → (∀ j ∈ Finset.Icc 1 N, Products.Generic.IsFamily S.L (S.add (o + j • p)).g (fun _ => Z) ∧ ∃ k, rows k = o + j • p) →
    ∀ᶠ n in F.𝒰, ∀ {D₀} {V : Wide (E.Y n) H} [∀ a, IsLat (E.Y n).flat.C (V.obj a)] {Z' J σ} {Q} {c z z' : Deg H} {α β γ m : ℕ} {φ} {r : ℝ},
      KeptOff (V := h.all ν ν' n) (Z n).1 (GaussianFoundations.TestsBoundedBy.odd '' D₀) → Copies (V := h.all ν ν' n) (V' := V) (Z n).1 Z' J σ → 0 < σ → σ * w n / ((α + 1) * (β + 1)) = r →
      Cvx ((F.deg p n + e n).1 - U) → (∃ t : ℝ, Cvx (t • (u n + v n) - b).1) → Fibres.Finer.FibreRefinement.IsLeg X z.1 → Fibres.Finer.FibreRefinement.IsLeg X z'.1 → (β + 1) • z = u n →
      (α + 1) • z' = v n → Cvx c.1 → (X.val m · φ) = (c + γ • z' - F.deg S.g n).1 → Rough.IsTame (F.deg 1 n) κ (μ * w n) Q → S.Rounds rows (fun _ _ => Z) η n Q →
      HasRoundings Z' J (F.deg p n + e n) z z' (c + (F.deg o n + e₀ n)) α β 𝒯 (σ • Q.obj.chi) (D * (r * η)) (a * (D * (r * η))) := by
  obtain ⟨N, D, D0, stage⟩ := exists_stage d
  refine ⟨N, 2 * (D + 2), by positivity, ?_⟩
  intro P ι τ _ X H F E h ν ν' S b 𝒯 U a κ η μ o p₀ e₀ e Z rows norm a0 nb κ0 η0 pos slow first second tall family
  filter_upwards [stage (ε := min η (a * η)) S μ η o p₀ norm a0 nb κ0 (by positivity) pos slow ⟨first.1, second.1⟩ (fun n => ⟨first.2 n, second.2 n⟩) tall,
    (eventually_all_finset _).2 fun j l => eventually_same (S := S.add (o + j • p₀)) (family j l).1 (by simp [slow]) (tiny_add first.1 (second.1.nsmul j)) η0]
  intro n stage same D₀ V _ Z' J σ Q c z z' α β γ m φ r kept copies σ0 ratio has long x y eu ev start unit tame rounds
  obtain ⟨π, models⟩ := exists_model (S := S) (Z := Z) rounds η0
  obtain ⟨ω, lim, all⟩ := stage kept.evens π η ⟨min_le_left .., le_rfl⟩ has long x y eu ev start unit rounds.1 tame fun j l => models (family j l).2 (same j l)
  have w0 : 0 < ν.ν n * (ν'.ν n * E.unit n) := ((h.stage.pow ν').pow ν).pos n
  simp only [← eu, ← ev] at all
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
  obtain ⟨T, mirrors, close⟩ := all (i, j) (Prod.le_def.2 ⟨order (γ := β) (by linarith only [l₁, e₁, p0]), order (l₂.trans_eq e₂)⟩) (l := Fibres.Finer.FibreRefinement.long (F.deg p₀ n + e n) 0 z z' m p t)
    (x := .mk (2 ^ i * 2 ^ j * w)⁻¹ (by positivity)) (by rw [Fibres.Finer.FibreRefinement.long, e₁, e₂]; simp [Fibres.Finer.FibreRefinement.twists]; module) rfl
  obtain ⟨f, hf⟩ : ∃ f : ℝ≥0, f = r * ((m t + p t) / p t) := ⟨.mk _ (by positivity), rfl⟩
  have f0 : 0 < f := NNReal.coe_pos.1 (by rw [hf]; positivity)
  have small : f ≤ 2 * r := by grw [hf, le]; exact le_of_eq (by field)
  have weight : f * (2 ^ i * 2 ^ j * w)⁻¹ = (p t * m t)⁻¹ * σ := by rw [hf, e₁, e₂, ← ratio]; field_simp
  refine ⟨(T.scale f0).weaken (by grw [small]; linarith only [mul_pos r0 η0]) fun θ => by dsimp only; grw [← small, ← le_abs_self],
    Copies.mirrors (V := h.all ν ν' n) (U' := W) (w := σ) copies (fun _ => rfl) top mirrors f0 weight, fun θ admits => ?_⟩
  replace close := mul_le_mul small (close _ admits) (abs_nonneg _) (by positivity)
  grw [min_le_right, ← f.abs_eq, ← abs_mul] at close
  refine le_of_eq_of_le (congrArg abs ?_) (close.trans_eq (by ring))
  change _ * θ ((f * T.c : ℝ) • T.Q.obj.chi) - _ = f * (p t * m t * θ ((T.c : ℝ) • T.Q.obj.chi) - (2 ^ i * 2 ^ j * w)⁻¹ * (p t * m t * _))
  simp only [map_smul, smul_eq_mul]; rw [mul_sub, ← mul_assoc (f : ℝ) _⁻¹, weight]; field_simp

end FormsAsCovers.Summit.Strong
