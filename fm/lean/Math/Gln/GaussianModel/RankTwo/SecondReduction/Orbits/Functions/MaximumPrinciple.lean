import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.OrbitConditions
import Mathlib.MeasureTheory.Integral.Regular

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset MeasureTheory

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} {𝔸 : Type} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

def grid : Filter (ℕ × ℝ) := atTop.curry (𝓝[>] 0)

theorem eventually_grid {p : ℕ × ℝ → Prop} : (∀ᶠ i in grid, p i) ↔ ∀ᶠ d in atTop, ∀ᶠ ε in 𝓝[>] 0, p (d, ε) := .rfl

instance : grid.NeBot := ⟨fun h => (eventually_grid.1 (eventually_false_iff_eq_bot.2 h)).exists.elim fun _ h => h.exists.elim fun _ => id⟩

theorem tendsto_arcs : Tendsto Prod.fst grid atTop := fun _ h => eventually_grid.2 (Eventually.mono h fun _ m => .of_forall fun _ => m)

theorem tendsto_order : Tendsto Prod.snd grid (𝓝[>] 0) := fun _ h => eventually_grid.2 (.of_forall fun _ => h)

theorem eventually_small (c : ℝ) {η : ℝ} (p : 0 < η) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε * c ≤ η :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (by simp)).eventually_le_const p))

theorem eventually_fine {v : ℕ} (p : 0 < v) : ∀ᶠ i : ℕ × ℝ in grid, 0 < i.1 ∧ 0 < i.2 ∧ i.2 ≤ v := by
  filter_upwards [tendsto_arcs.eventually_gt_atTop 0, tendsto_order.eventually (eventually_small 1 (η := v) (mod_cast p))] with i a b
  exact ⟨a, by simpa using b⟩

variable (𝔸) in
abbrev most : Filter (Angle × 𝔸) := cofinite.comap Prod.snd

theorem eventually_most {p : Angle × 𝔸 → Prop} : (∀ᶠ z in most 𝔸, p z) ↔ ∀ᶠ a in cofinite, ∀ θ, p (θ, a) := by
  rw [eventually_comap]; exact eventually_congr (.of_forall fun a => ⟨fun h θ => h _ rfl, fun h z e => by subst e; exact h _⟩)

theorem dist_angle_le (s t : Adele) : dist (s : Angle) t ≤ ‖s - t‖ := by
  rw [dist_eq_norm, ← Angle.coe_sub]; exact Angle.norm_coe_le _

theorem exists_nodes {U : Set Adele} (o : IsOpen U) (p : 0 < volume.restrict (Adele.cell 1) U) :
    ∃ δ > (0 : ℝ), ∀ᶠ d : ℕ in atTop, ∃ B ⊆ range d, δ / 2 * d ≤ #B ∧ ∀ r ∈ B, Angle.node d r ∈ U := by
  classical
  simp only [o.measure_eq_biSup_integral_continuous, lt_iSup_iff, ENNReal.ofReal_pos] at p
  obtain ⟨f, c, z, -, l, p⟩ := p
  refine ⟨_, p, ?_⟩
  filter_upwards [(Angle.tendsto_nodes c).eventually_const_le (half_lt_self p), eventually_gt_atTop 0] with d h q
  refine ⟨{r ∈ range d | Angle.node d r ∈ U}, filter_subset _ _, ((le_div_iff₀ (mod_cast q)).1 h).trans ?_, by simp⟩
  rw [← sum_boole]; exact sum_le_sum fun r _ => by split; exacts [l _, (z ‹_›).le]

def Steady (A : Angle × 𝔸 → F.Sub ι) : Prop :=
  ∀ η > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ a in cofinite, ∀ θ θ', dist θ θ' ≤ δ → dist (A (θ, a)) (A (θ', a)) ≤ η

section
variable {A : Angle × 𝔸 → F.Sub ι} {B : Angle × 𝔸 → F.Sub κ}

theorem Steady.map₂ (h : Steady A) (k : Steady B) (f : F.Sub ι → F.Sub κ → F.Sub μ) (l : ∀ X Y X' Y', dist (f X Y) (f X' Y') ≤ dist X X' + dist Y Y') :
    Steady fun z => f (A z) (B z) := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with δ h k
  filter_upwards [h, k] with a h k θ θ' n using (l ..).trans (by linarith [h θ θ' n, k θ θ' n])

theorem Steady.map (h : Steady A) (f : F.Sub ι → F.Sub κ) (l : ∀ X X', dist (f X) (f X') ≤ dist X X') : Steady fun z => f (A z) :=
  h.map₂ h (fun X _ => f X) fun _ _ _ _ => le_add_of_le_of_nonneg (l ..) dist_nonneg

theorem Steady.of_snd (X : 𝔸 → F.Sub ι) : Steady fun z => X z.2 := fun _ p => by simp [p.le]

theorem Steady.exists_arc (h : Steady A) {l η : ℝ} (f : ∃ᶠ z in most 𝔸, rk (A z) ≤ l) (p : 0 < η) :
    ∃ t, ∃ δ > 0, ∃ᶠ a in cofinite, ∀ θ ∈ Metric.ball t δ, rk (A (θ, a)) ≤ l + η := by
  obtain ⟨δ, h, z⟩ := ((h η p).and self_mem_nhdsWithin).exists
  obtain ⟨N, -, fin, net⟩ := finite_cover_balls_of_compact (isCompact_univ (X := Angle)) (half_pos z)
  have := fin.to_subtype
  have : ∃ᶠ a in cofinite, ∃ t : N, ∀ θ ∈ Metric.ball t.1 (δ / 2), rk (A (θ, a)) ≤ l + η := by
    refine ((frequently_comap.1 f).and_eventually h).mono ?_
    rintro _ ⟨⟨⟨s, a⟩, rfl, r⟩, h⟩
    obtain ⟨t, n, m⟩ := Set.mem_iUnion₂.1 (net (Set.mem_univ s))
    refine ⟨⟨t, n⟩, fun θ k => ?_⟩
    have := h θ s ((dist_triangle_right ..).trans ((add_lt_add k m).le.trans_eq (add_halves _)))
    linarith [le_of_abs_le (abs_rk_sub_le (A (θ, a)) (A (s, a)))]
  exact (frequently_exists.1 this).elim fun t h => ⟨t, _, half_pos z, h⟩

end

variable [Zero 𝔸] (Z : Cover 𝒜 𝔸) {X : Adele → 𝔸 → F.Sub ι} {v d : ℕ} {l η : ℝ}

def Fits (i : ℕ × ℝ) (ξ : ℝ) (Γ : F.Sub (Fin v × ι)) (X : Adele → 𝔸 → F.Sub ι) : Prop := ∀ᶠ a in cofinite, exc Γ (Z.cond v a i.1 i.2 (X · a)) ≤ ξ * i.2

variable {Z} in
theorem Fits.mono {i ξ ξ'} {Γ Γ' : F.Sub (Fin v × ι)} (h : Z.Fits i ξ Γ X) (p : 0 ≤ i.2) (l : ξ ≤ ξ') (s : Γ' ≤ Γ) : Z.Fits i ξ' Γ' X :=
  Eventually.mono h fun _ h => (excess_mono₃ s le_rfl).trans (h.trans (by gcongr))

theorem rk_le_cells (o : ∀ θ a, On 𝒜.sitesᶜ (X θ a)) {E B : Finset ℕ} {s : Finset 𝔸} {m ε ξ : ℝ} {Γ : F.Sub (Fin v × ι)} (hE : E ⊆ range d) (hB : B ⊆ range d)
    (hm : m ∈ Set.Icc (0 : ℝ) v) (hε : ε ∈ Set.Icc (0 : ℝ) v) (z : ∀ a ∈ s, a ≠ 0) (mass : #E * (m / d) + #s * (#B * (ε / d)) ≤ v)
    (van : ∀ r ∈ E, Γ ≤ (Z.arc v 0 d r m).left ι) (fit : ∀ a ∈ s, exc Γ (Z.cond v a d ε (X · a)) ≤ ξ) (low : ∀ a ∈ s, ∀ r ∈ B, rk (X (Angle.node d r) a) ≤ l) :
    rk Γ ≤ (v - #E * (m / d)) * Nat.card ι - #s * (#B * (ε / d * (Nat.card ι - l))) + #s * ξ := by
  classical
  have j : Disjoint ({0} ×ˢ E) (s ×ˢ B) := disjoint_product.2 (.inl (disjoint_singleton_left.2 fun h => z _ h rfl))
  have c := Z.corank_cells (v := v) (d := d) ({0} ×ˢ E ∪ s ×ˢ B) (fun a => if a = 0 then m else ε) (fun x => if x.1 = 0 then ⊥ else (X (Angle.node d x.2) x.1).right _)
    (fun x n => mem_range.1 ((mem_union.1 n).elim (fun n => hE (mem_product.1 n).2) fun n => hB (mem_product.1 n).2))
    (fun a => by split; exacts [hm.1, hε.1]) (fun a => by split; exacts [hm.2, hε.2]) (by simpa +contextual only [sum_union j, sum_product, sum_singleton, z, ↓reduceIte, sum_const, nsmul_eq_mul])
  simp +contextual only [sum_union j, sum_product, sum_singleton, z, ↓reduceIte, inf_union, inf_product_left, inf_singleton, sup_bot_eq] at c
  rw [inf_congr rfl (g := fun a => B.inf fun r => (Z.arc v a d r ε).left ι ⊔ (X (Angle.node d r) a).right _) (s₁ := s) fun a n => by simp only [z a n, ↓reduceIte], corank_eq] at c
  have a : ∑ r ∈ E, exc ⊤ ((Z.arc v 0 d r m).left ι) = ∑ _ ∈ E, Nat.card ι * (m / d) :=
    sum_congr rfl fun r n => by rw [← left_top, excess_left₂, Z.corank_arc (mem_range.1 (hE n)) hm.1 hm.2]
  have b : ∑ _ ∈ s, ∑ _ ∈ B, ε / d * (Nat.card ι - l) ≤ ∑ a ∈ s, ∑ r ∈ B, exc ⊤ ((Z.arc v a d r ε).left ι ⊔ (X (Angle.node d r) a).right _) := by
    gcongr with a n r k
    rw [corank_mul (Z.indep_arc (o ..)), Z.corank_arc (mem_range.1 (hB k)) hε.1 hε.2, corank_eq]
    have := hε.1; gcongr; exact low a n r k
  have e := (excess_inf_le₂ Γ (E.inf fun r => (Z.arc v 0 d r m).left ι) (s.inf fun a => B.inf fun r => (Z.arc v a d r ε).left ι ⊔ (X (Angle.node d r) a).right _)).trans
    (add_le_add (excess_eq_zero₂.2 (Finset.le_inf van)).le ((excess_finsetInf_right_le_sum ..).trans (sum_le_sum fun a n => (excess_mono₃ le_rfl (inf_mono hB)).trans (fit a n))))
  have e := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl e)
  simp only [sum_const, nsmul_eq_mul, Nat.card_prod, Nat.card_fin, Nat.cast_mul] at a b c e
  linarith

def Caps (X : Adele → 𝔸 → F.Sub ι) (v : ℕ) (l η ξ : ℝ) (i : ℕ × ℝ) : Prop := ∀ ⦃Γ : F.Sub (Fin v × ι)⦄, Z.Fits i ξ Γ X → ∀ E ⊆ range i.1, ∀ m ∈ Set.Icc (0 : ℝ) v,
  (∀ r ∈ E, Γ ≤ (Z.arc v 0 i.1 r m).left ι) → rk Γ ≤ (v - #E * (m / i.1)) * l + η

variable {Z} in
theorem Caps.rk_le {ξ i} {Γ : F.Sub (Fin v × ι)} (h : Z.Caps X v l η ξ i) (f : Z.Fits i ξ Γ X) : rk Γ ≤ v * l + η := by
  simpa using h f ∅ (by simp) 0 (by simp) (by simp)

theorem caps_of_arc (o : ∀ θ a, On 𝒜.sitesᶜ (X θ a)) {U : Set Adele} (u : IsOpen U) (pos : 0 < volume.restrict (Adele.cell 1) U)
    (h : ∃ᶠ a in cofinite, ∀ θ ∈ U, rk (X θ a) ≤ l) (v0 : 0 < v) (p : 0 < η) : ∀ᶠ ξ in 𝓝[>] 0, ∀ᶠ i in grid, Z.Caps X v l η ξ i := by
  have l0 : 0 ≤ l := h.exists.elim fun _ h => (rk_nonneg _).trans (h _ (nonempty_of_measure_ne_zero pos.ne').some_mem)
  obtain ⟨δ, δ0, nodes⟩ := exists_nodes u pos
  filter_upwards [eventually_small (2 * v / δ) (half_pos p)] with ξ ⟨ξ0, hξ⟩
  filter_upwards [eventually_fine v0, tendsto_arcs.eventually nodes,
    tendsto_order.eventually (eventually_small (Nat.card ι) (half_pos p))] with ⟨d, ε⟩ ⟨d0, ε0, εv⟩ ⟨B, hB, hd, mem⟩ ⟨_, hε⟩ Γ fit E hE m hm van
  dsimp only [Function.comp] at *
  have d0 : (0 : ℝ) < d := mod_cast d0
  have frac {E} (h : E ⊆ range d) {m : ℝ} (p : 0 ≤ m) : #E * (m / d) ≤ m :=
    (mul_le_mul_of_nonneg_right (show (#E : ℝ) ≤ d by simpa using card_le_card h) (by positivity)).trans_eq (by field_simp)
  have cB : δ / 2 * ε ≤ #B * (ε / d) := le_trans (by field_simp; rfl) (mul_le_mul_of_nonneg_right hd (by positivity))
  have cB' := frac hB ε0.le
  have w0 : 0 ≤ v - #E * (m / d) := by linarith [frac hE hm.1, hm.2]
  have β0 : 0 < #B * (ε / d) := lt_of_lt_of_le (by positivity) cB
  obtain ⟨s, hs, k⟩ := (frequently_cofinite_iff_infinite.1 (h.and_eventually (fit.and (eventually_cofinite_ne 0)))).exists_subset_card_eq
    ⌊(v - #E * (m / d)) / (#B * (ε / d))⌋₊
  have k₁ := (le_div_iff₀ β0).1 (Nat.floor_le (div_nonneg w0 β0.le))
  have k₂ := (div_lt_iff₀ β0).1 (Nat.lt_floor_add_one ((v - #E * (m / d)) / (#B * (ε / d))))
  rw [← k] at k₁ k₂
  have := Z.rk_le_cells (l := l) o hE hB hm ⟨ε0.le, εv⟩ (fun a n => (hs n).2.2) (by linarith) van (fun a n => (hs n).2.1) fun a n r k => (hs n).1 _ (mem r k)
  have m0 : 0 ≤ #E * (m / d) := by have := hm.1; positivity
  have u : #s * ε ≤ 2 * v / δ := by rw [le_div_iff₀ δ0]; nlinarith [mul_le_mul_of_nonneg_left cB (#s).cast_nonneg]
  have g : v - #E * (m / d) - #s * (#B * (ε / d)) ≤ ε := by linarith
  nlinarith [mul_le_mul_of_nonneg_left u ξ0.le, mul_le_mul_of_nonneg_right g (Nat.card ι).cast_nonneg, mul_le_mul_of_nonneg_right k₁ l0]

theorem caps {A : Angle × 𝔸 → F.Sub ι} (o : ∀ z, On 𝒜.sitesᶜ (A z)) (s : Steady A) (h : ∀ η > 0, ∃ᶠ z in most 𝔸, rk (A z) ≤ l + η) (v0 : 0 < v) (p : 0 < η) :
    ∀ᶠ ξ in 𝓝[>] 0, ∀ᶠ i in grid, Z.Caps (fun θ a => A (θ, a)) v l η ξ i := by
  obtain ⟨γ, γ0, hγ⟩ := (eventually_small (2 * v) (half_pos p)).exists
  obtain ⟨t, δ, δ0, h⟩ := s.exists_arc (h γ γ0) γ0
  refine (Z.caps_of_arc (X := fun θ a => A (θ, a)) (fun _ _ => o _) (Metric.isOpen_ball.preimage Angle.continuous_coe)
    ((Metric.measure_ball_pos volume t δ0).trans_eq (Angle.preserving_coe.measure_preimage measurableSet_ball.nullMeasurableSet).symm)
    (h.mono fun _ h _ => h _) v0 (half_pos p)).mono fun ξ h => h.mono fun i h Γ f E e m n van => ?_
  have : 0 ≤ #E * (m / i.1) * γ := by have := n.1; positivity
  linarith [h f E e m n van]

end RankTwoForms.Integers.Orbits.Cover
