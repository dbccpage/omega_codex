import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.LatticeQuotientPair

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {U : P → ℝ} {B : (P → ℝ) → Set X.self.Fn} {τ g θ e m : ℝ}

local notation "𝔽" => X.self.Fn

section

variable {A : Native X} {V V' W W' : A.Sub} {δ ε : ℝ≥0∞} {f σ q : X.self.Fn}

theorem within_fraction (near : ‖f * σ - q‖ ≤ θ) (foot : 𝔤 V (V'.map (A.y σ)) ≤ δ) (into : 𝔤 (V'.map (A.y q)) W = 0) : Within A θ δ (V.map (A.y f)) W := by
  obtain ⟨w, share, l⟩ := Within.near (A := A) (U := V') (W := W) (ε := 0) (δ := 0) near ⟨0, by simp, (Gauge.anti_right _ le_sup_left).trans into.le⟩
  rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp] at l
  exact ⟨w, by simpa using share, (Gauge.triangle ..).trans ((add_le_add ((Gauge.map_le ..).trans foot) l).trans_eq (add_zero _))⟩

theorem Within.sup : Within A θ δ V W → Within A θ ε V' W' → Within A (θ + θ) (δ + ε) (V ⊔ V') (W ⊔ W')
  | ⟨v, a, b⟩, ⟨w, c, e⟩ => by
    obtain ⟨x, f, g, l⟩ := exists_dvd_both v w
    exact ⟨x, by linarith, (Gauge.sup_le_add ..).trans (add_le_add ((Gauge.anti_right _ (sup_le_sup le_sup_left (range_le_of_dvd A.y f))).trans b)
      ((Gauge.anti_right _ (sup_le_sup le_sup_right (range_le_of_dvd A.y g))).trans e))⟩

variable (A U τ g θ) in
structure IsLetter (E : P → ℝ) (Z : ℝ × ℝ → A.Sub) (v : ℝ × ℝ) (f : 𝔽) : Prop where
  ratio : ∃ σ ∈ X.self.secs (θ • (U + E)), ∃ q ∈ X.self.secs (v.1 • U + v.2 • E + θ • (U + E)), IsUnit σ ∧ ‖f * σ - q‖ < θ
  takes ⦃a b⦄ : 0 ≤ a → a + v + (g, g) ≤ b → b ≤ (τ, τ) → Within A θ (.ofReal θ) ((Z a).map (A.y f)) (Z b)

end

theorem exists_grid (pos : 0 < g) (τ : ℝ) : ∃ G : Finset (ℝ × ℝ), ∀ a ∈ Set.Icc 0 (τ, τ), ∃ c ∈ G, c ∈ Set.Icc a (a + (g, g)) := by
  let S := (Finset.Iic ⌈τ / g⌉₊).image fun n : ℕ => n * g
  have this {x} (p : 0 ≤ x) (q : x ≤ τ) : ⌈x / g⌉₊ * g ∈ S ∧ x ≤ ⌈x / g⌉₊ * g ∧ ⌈x / g⌉₊ * g ≤ x + g := ⟨Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (by gcongr)),
    (div_le_iff₀ pos).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity), add_one_mul, div_mul_cancel₀ _ pos.ne']⟩
  exact ⟨S ×ˢ S, fun a m => have x := this m.1.1 m.2.1; have y := this m.1.2 m.2.2; ⟨(_, _), Finset.mem_product.2 ⟨x.1, y.1⟩, ⟨x.2.1, y.2.1⟩, x.2.2, y.2.2⟩⟩

variable {l : Filter ι} {E : ι → P → ℝ} {h : ι → (convex P).Convex} {A : ι → Native X} {Z : ∀ i, ℝ × ℝ → (A i).Sub} (slow : IsSlowFamily B U l E h A τ m Z) (large : IsLarge U)
include slow large

theorem eventually_letter (up : ∀ i, 0 ≤ E i) (z : 0 ≤ e) (margin : 0 < g) (pos : 0 < θ) :
    ∀ᶠ s in (X.self.nearby (e • U)).comap X.self.embed, ∀ᶠ i in l, IsLetter U τ g θ (A i) (E i) (Z i) (e, 0) (X.self.embed s) := by
  obtain ⟨G, dense⟩ := exists_grid (half_pos margin) τ
  have near {η} (p : 0 < η) := (tendsto_comap (f := X.self.embed)).eventually_mem ((Model.Over.hasBasis_nearby (e • U)).mem_of_mem p)
  obtain ⟨η, ⟨p, narrow⟩, -, tiny⟩ := ((eventually_narrow (X := X) large pos).and (Ioo_mem_nhdsGT (half_pos pos))).exists
  have all (a) (_ : a ∈ G) : ∀ᶠ s in (X.self.nearby (e • U)).comap X.self.embed, ∀ᶠ i in l, 0 ≤ a → a + (e + g / 2, g / 2) ≤ (τ, τ) →
      Within (A i) θ (.ofReal θ) ((Z i a).map ((A i).y (X.self.embed s))) (Z i (a + (e + g / 2, g / 2))) := by
    simp only [eventually_imp_distrib_left]
    exact fun x y => let ⟨_, p, k⟩ := slow.takes x z (half_pos margin) y θ pos; (near p).mono k
  filter_upwards [near p, G.eventually_all.2 all] with s near all
  obtain ⟨f, ⟨σ, den, num⟩, close⟩ := exists_fraction p near
  refine (G.eventually_all.2 all).mono fun i all => ?_
  replace narrow := narrow.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (up i)) pos.le)
  refine ⟨⟨σ, mem_sections_of_le₂ narrow den, _, mem_sections_of_le₂ (by grw [narrow]; simp) num, σ.isUnit, by grw [← sub_mul, OpField.rank_mul_le_left, close]; linarith⟩, fun a b x y t => ?_⟩
  obtain ⟨c, o, p, q⟩ := dense a ⟨x, by simp only [Prod.le_def] at *; dsimp at *; grind⟩
  have le : c + (e + g / 2, g / 2) ≤ b := by grw [q, ← y]; constructor <;> dsimp <;> linarith
  exact (all c o (x.trans p) (le.trans t)).mono (Submodule.map_mono (slow.mono i p)) (Gauge.eq_zero _ (slow.mono i le))

variable (B) in
def AreCleared (E : P → ℝ) (𝓕 : ℝ → Filter X.F) : Prop := ∀ e ≥ 0, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓕 e, ∃ σ ∈ B (ε • E), ∃ q ∈ B ((e + ε) • E), IsUnit σ ∧ ‖X.self.embed s * σ - q‖ < ε

theorem eventually_base {b : ℝ≥0} (up : ∀ i, 0 ≤ E i) (le : ∀ D, B D ⊆ X.self.secs D) (bound : ∀ᶠ i in l, 𝔤 (Z i (τ, τ)) ⊥ ≤ b) : ∀ᶠ i in l, ∀ ⦃𝓕 e g θ⦄, AreCleared B (E i) 𝓕 → 0 ≤ e → 0 < g → 0 < θ →
    ∀ᶠ s in 𝓕 e, IsLetter U τ g θ (A i) (E i) (Z i) (0, e) (X.self.embed s) := by
  filter_upwards [slow.base, bound] with i base bound 𝓕 e g θ cleared z margin pos
  obtain ⟨n, many⟩ := ENNReal.exists_nat_mul_gt (b := b) (ENNReal.ofReal_pos.2 pos).ne' (by simp)
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (lt_min margin pos) (2 * n + 1)
  rw [lt_min_iff] at small
  have nε := mul_nonneg n.cast_nonneg p.le
  have narrow : ε • E i ≤ θ • (U + E i) := smul_le_smul (by linarith) (le_add_of_nonneg_left large.nonneg) p.le (add_nonneg large.nonneg (up i))
  refine (cleared e z ε p).mono fun s ⟨σ, den, q, num, unit, near⟩ => ⟨⟨σ, mem_sections_of_le₂ narrow (le _ den), q, mem_sections_of_le₂ (by grw [add_smul, narrow]; simp) (le _ num), unit, by linarith⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨u, v⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; dsimp at *
  refine Within.mono le_rfl (Gauge.eq_zero _ (slow.mono i (a := (x, v)) ⟨by dsimp; linarith, le_rfl⟩)) (within_fraction (V' := Z i (x, y + n * (2 * ε))) (near.le.trans (by linarith)) ?_
    (base (c := v) ⟨‹_›, by linarith⟩ (by linarith) (by linarith) (by linarith) ‹_› q num))
  refine le_of_eq_of_le (by simp) (gauge_foot (G := 𝔤) (U := fun k => Z i (x, y + k * (2 * ε))) (n := n) (fun _ _ _ => slow.mono i ⟨le_rfl, by dsimp; gcongr⟩) (unit.map (A i).y) ?_)
  rw [Finset.sum_eq_zero fun k o => base ⟨‹_›, by linarith⟩ (by positivity) p (by push_cast; linarith) (by grw [show k + 1 ≤ n from Finset.mem_range.1 o]; linarith) σ den, add_zero]
  exact ((Gauge.mono_left _ (slow.mono i (by constructor <;> dsimp <;> linarith))).trans bound).trans_lt many

end FormsAsCovers.Summit.Robustness.Compare
