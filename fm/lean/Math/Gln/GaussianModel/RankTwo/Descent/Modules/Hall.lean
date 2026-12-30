import Gln.GaussianModel.RankTwo.Descent.Modules.Generation
import Gln.GaussianModel.RankTwo.Descent.Modules.Petridis
import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.Variety.Degree.Boxes

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {I : Type} {l : Filter I} {L : I → Lin}
  [∀ i, Sited (L i)] {P : I → Type} {w : ∀ i, Weight (P i)} {T R : Set Site} {δ Λ m t ε μ ν η e : ℝ} {X W J : k.Sub Unit} {A : Ω.Sub Unit}
set_option linter.unusedSectionVars false

theorem Grows.exists_general [Complete k] [IsRich k] (h : Grows R X J t m) (c : R.Countable) (c' : T.Countable) (d : Disjoint T R) (x : On T X) (p : 0 ≤ t)
    (e : 0 < ε) : ∃ U, On Tᶜ U ∧ rk U ≤ t ∧ m - ε ≤ exc (X ⊓ U) J := by
  obtain le | le := le_total 1 t
  · exact ⟨⊤, Class.top _, by simpa, by simpa using (sub_le_self m e.le).trans (h X le_rfl (by sites))⟩
  obtain ⟨Q, G, C, -, r, d', hall, near⟩ := exists_isHall (J := fun _ : Unit => J) rich_top c c' (N := ⊤) trivial (Class.top _) p (by simpa) (half_pos e) fun _ => auxiliaryOperator_top
  obtain ⟨-, J', j, lt⟩ := near ()
  have a := hall.near (X := X) (by sites) j J
  rw [hallRank, r, ← excess_of_ge₂ hallSub_le, pow_unit, pow_unit, inf_top_eq] at a
  exact ⟨G, by sites [hall.on_sites], r.le, by nlinarith [h (hallSub R ⊤ t X J) hallSub_le (hallSub_off (by sites)), rk_le_one X]⟩

namespace Stages
variable (𝒮 : Stages S f l L w) (τ : Target L P T)

def HasLaterFrame (X : k.Sub Unit) (A : Ω.Sub Unit) (Λ μ η e : ℝ) : Prop := ∃ (x a : _) (R : Set Site), 𝒮.const.Rep X x ∧ 𝒮.value.Rep A a ∧ R.Countable ∧
  Disjoint T R ∧ (∀ i, x i ≤ τ.N i ∧ On Rᶜ (x i)) ∧ (∀ y, Flat (a y) ∧ On R (a y) ∧ 1 - rk (a y) = 1 - rk A) ∧
  ∀ᶠ i in l, SubsequentFrameCondition (w i) R (x i) (τ.ker i) (fun z => a ⟨i, z⟩) (1 - rk A) Λ μ (η * τ.r i) (e * τ.r i)

variable {𝒮 τ} [∀ i, (w i).IsMean] [l.NeBot]

theorem Holds.of_le {x} (h : 𝒮.Holds τ W A Λ m) (t : 𝒮.Takes τ J A δ) (p : 0 ≤ Λ) (r : 𝒮.const.Rep W x) (n : ∀ i, x i ≤ τ.N i) (le : X ≤ W) :
    𝒮.Holds τ X A Λ (m - Λ * δ - (exc W J - exc X J)) := fun y a r' _ v o => by
  obtain ⟨Z, z, -, s⟩ := t.out
  rw [show exc W J - exc X J = exc W (X ⊔ J) by simp only [exc]; rw [← sup_assoc, sup_of_le_left le]; ring]
  refine (((h x a r n v o).add ((s a v o).mul_const p)).add ((𝒮.const.exc r (𝒮.const.sup r' z)).sub_const (Λ * δ + exc W (X ⊔ J))).atMost).mono
    (fun i => ?_) (by linarith)
  have : τ.hull w Λ a i (x i) ≤ τ.hull w Λ a i (y i ⊔ Z i) + _ := (w i).hull_le_add_excess ..
  have : τ.hull w Λ a i (y i ⊔ Z i) ≤ τ.hull w Λ a i _ + τ.hull w Λ a i _ := (w i).hull_sup_le _ _ _ (div_nonneg p (τ.pos i).le)
  linarith [τ.hull_le (w := w) a i (Z i) (Z i) Λ, excess_self₃ (Z i)]

theorem HasLaterFrame.grows {u v E : ℝ} (h : 𝒮.HasLaterFrame τ X A Λ μ η e) (dim : 𝒮.Holds τ X ⊥ (u * μ) v) (t : 𝒮.Takes τ J A ((1 - rk A) * δ)) (α0 : 0 < 1 - rk A)
    (Λ0 : 0 < Λ) (μ0 : 0 < μ) (E0 : 0 < E) (u0 : 0 < u) (lt : μ * (η + δ) < E) (n : ℕ) : ∃ R : Set Site, R.Countable ∧ Disjoint T R ∧
    Grows R X J (n / (n + 1) * (Λ * (1 - rk A) / μ)) ((n / (n + 1) * v - u * (e + 3 * n * E)) * (Λ * (1 - rk A) / μ)) := by
  obtain ⟨⟨x, a, R, r, ra, c, d, ox, oa, h⟩, Z, z, -, s⟩ := And.intro h t.out
  refine ⟨R, c, d, fun F le o => ?_⟩
  obtain ⟨y, R', r', -, d', oy⟩ := 𝒮.const.exists_off c o
  replace r' := inf_of_le_left le ▸ 𝒮.const.inf r' r
  obtain ⟨δ', big, lt⟩ := (ContinuousAt.eventually_lt (f := fun δ => μ * (η + δ)) (by fun_prop) continuousAt_const lt).exists_gt
  refine ContinuousWithinAt.closure_le (s := .Iio v) (f := fun v => (n / (n + 1) * v - u * (e + 3 * n * E)) * (Λ * (1 - rk A) / μ)) (by simp) (by fun_prop)
    continuousWithinAt_const fun v' small => ge_of_tendsto (((𝒮.const.exc r r').const_mul _).add (𝒮.const.exc r' z)) ?_
  filter_upwards [h, s a ra (fun y => On.compl (oa y).2.1 d) _ (mul_pos α0 (sub_pos.2 big)),
    dim x _ r (ox · |>.1) 𝒮.value.bot (fun _ => Class.bot _) _ (sub_pos.2 small)] with i h s dim
  have := HasLim.of_on τ.countable (τ.on_ker i)
  have p := τ.pos i
  simp only [Target.share, Target.hull, pow_unit, sup_bot_eq, div_le_iff₀ p, mul_div_right_comm u] at s dim
  refine le_trans ?_ <| h.grows (J := Z i) (δ := δ' * τ.r i) (E := E * τ.r i) (u := u / τ.r i) (v := v') c (fun z => by sites [τ.on_ker i z]) (fun z => oa ⟨i, z⟩)
    α0 Λ0 μ0 (by positivity) (by positivity) (s.trans (by linarith)) (by nlinarith) (by linarith) n (y i ⊓ x i) inf_le_right (by sites [oy i, (ox i).2])
  apply le_of_eq; field

theorem Presents.hasHull [Complete k] [IsRich k] {Y : Presented k S} (p : 𝒮.Presents τ Y) (gen : 𝒮.Generic) {γ : ℝ} (μ0 : 0 < μ)
    (dim : 𝒮.Holds τ Y.source ⊥ (Y.unit * μ) (Y.unit * ν))
    (h : ∀ ε > 0, ∃ᶠ z in atTop, ∃ s A J, IsBox S z ε (S.prod s) ∧ sys ⊤ A = S.prod s ∧
      𝒮.Holds τ Y.source A (Y.unit * z ^ 2) (Y.unit * ((1 - γ - ε) * z ^ 2) * (1 - rk A)) ∧ 𝒮.Takes τ J A ((1 - rk A) * ε) ∧
      exc Y.source J ≤ Y.unit * ((1 + ε) * z ^ 2) * (1 - rk A) ∧ 𝒮.HasLaterFrame τ Y.source A (z ^ 2) μ ε (e + ε)) :
    p.meaning.HasHull μ (ν - e - μ * γ) := by
  intro ε₀ pos
  obtain ⟨n, small⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (|ν| / μ)).eventually_lt_const (u := ε₀) (by simpa)).exists
  obtain ⟨ε, ε0, rfl⟩ : ∃ ε > 0, ε * (4 + μ⁻¹ + 9 * n) + |ν| / μ * (1 / (n + 1)) = ε₀ :=
    ⟨_ / (4 + μ⁻¹ + 9 * n), div_pos (sub_pos.2 small) (by positivity), by rw [div_mul_cancel₀ _ (by positivity), sub_add_cancel]⟩
  have le : ε ≤ ε * (4 + μ⁻¹ + 9 * n) + |ν| / μ * (1 / (n + 1)) := by rw [← sub_nonneg]; ring_nf; positivity
  refine ((h ε ε0).and_eventually (eventually_gt_atTop 0)).mono fun z ⟨⟨s, A, J, ⟨B, b, eB⟩, eA, low, t, up, later⟩, z0⟩ => ⟨s, ⟨B, b.mono le le, eB⟩, ?_⟩
  have α0 : 0 < 1 - rk A := by simpa [← eA, excess_of_ge₂] using (S.over_prod s).pos
  have u0 := Y.pos
  obtain ⟨R, c, d, g⟩ := later.grows (E := 3 * (μ * ε)) dim t α0 (by positivity) μ0 (by positivity) u0 (by nlinarith) n
  obtain ⟨U, o, r, big⟩ := g.exists_general (ε := Y.unit * (ε * z ^ 2) * (1 - rk A)) c τ.countable d (p.sites ▸ Y.on_source) (by positivity) (by positivity)
  obtain ⟨⟨R₁, d₁, c₁, o₁⟩, ⟨R₂, d₂, c₂, o₂⟩, x, rx, nx⟩ := And.intro (On.exists_countable t.off) (And.intro (On.exists_countable o) p.source)
  refine ⟨R₁ ∪ R₂, A, U, c₁.union c₂, by rw [p.sites]; sites, On.inl o₁, On.inr o₂, eA, r.trans ?_,
    p.spansAt gen ((low.of_le t (by positivity) rx nx inf_le_left).mono ?_) (by positivity) (c₁.union c₂) (by sites) (On.inl o₁) (On.inr o₂)⟩
  · rw [div_mul_eq_mul_div (z ^ 2)]; exact mul_le_of_le_one_left (by positivity) (by bound)
  · grw [up, ← big, ← le_abs_self ν]; apply le_of_eq; field

end Stages
end RankTwoForms.Descent
