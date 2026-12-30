import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Generation

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Grand.Toric Filter Set

variable {E E' κ ι 𝔾 : Type} [AddCommGroup E] [AddCommGroup E'] {S : Set (Val E)} {𝔅 : Point S} {d : ℕ} {D : Val E → ℝ}

variable (E) in
def fixing : Filter (E →+ E) := .ofCountableInter {s | ∃ T : Set E, T.Countable ∧ ∀ p : E →+ E, (∀ φ ∈ T, p φ = φ) → p ∈ s}
  (fun S c h => by
    choose! T k m using h
    exact ⟨⋃ s ∈ S, @T s, c.biUnion k, fun p f s i => m i p fun φ j => f φ (mem_biUnion i j)⟩) fun _ _ ⟨T, c, m⟩ l => ⟨T, c, fun p f => l (m p f)⟩

instance : CountableInterFilter (fixing E) := countableInter_ofCountableInter ..

theorem eventually_fixes (φ : E) : ∀ᶠ p in fixing E, p φ = φ := ⟨{φ}, by simp⟩

theorem eventually_comp (h : IsPolytope D) : ∀ᶠ p in fixing E, ∀ G : Val E, D (G.comp p) = D G :=
  let ⟨s, e⟩ := h.toric.exists_finset; ⟨s, s.countable_toSet, fun _ f G => e _ _ fun φ m => congrArg G (f φ m)⟩

def Point.restrict (𝔅 : Point S) (f : E' →+ E) (π : E →+ E') (h : f (π 𝔅.ϖ) = 𝔅.ϖ ∧ f (π 𝔅.ϖ') = 𝔅.ϖ') : Point ((·.comp f) '' S) where
  ϖ := π 𝔅.ϖ
  ϖ' := π 𝔅.ϖ'
  C := 𝔅.C
  val c := (𝔅 c).comp f
  neg c := by simpa [h] using 𝔅.neg c
  all := forall_mem_image.2 fun G m a b => (𝔅.all G m (h.1 ▸ a) (h.2 ▸ b)).imp fun _ e => by rw [e]

theorem IsFlat.comp (h : IsFlat d D) (π : E →+ E') : IsFlat d fun G : Val E' => D (G.comp π) :=
  ⟨h.1.comp π, by rw [← Chow.map_of π h.1.toric, ← map_pow, h.2, map_zero]⟩

theorem Grid.restrict [Countable ι] [Countable κ] {lam ε k N z} {μ : ι → _} (G : Grid κ 𝔅 d lam ε k N μ z) :
    ∀ᶠ p in fixing E, ∀ {E' : Type} [AddCommGroup E'] (f : E' →+ E) (π h), f.comp π = p → Grid κ (𝔅.restrict f π h) d lam ε k N μ (π z) := by
  obtain ⟨P₀, flat₀, z₀, near₀⟩ := G.frame
  choose P flat zP near using G.frames
  choose ℓ peak using G.peak
  choose y o e zoom using G.zoom
  filter_upwards [eventually_fixes z, eventually_comp flat₀.1, eventually_countable_forall.2 fun i => eventually_comp (flat i).1,
    eventually_countable_forall.2 fun i => eventually_fixes (ℓ i), eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun v => eventually_fixes (y i v)]
  rintro _ hz h₀ hP hℓ hy E' _ f π h rfl
  simp only [AddMonoidHom.comp_apply] at hz hℓ hy
  refine ⟨fun i c => ?_, ⟨_, flat₀.comp π, fun G => z₀ (G.comp π), fun c => (h₀ (𝔅 c) ▸ near₀ c :)⟩,
    fun i => ⟨_, (flat i).comp π, fun G => zP i (G.comp π), fun c => (hP i (𝔅 c) ▸ near i c :)⟩, fun i => ⟨π (ℓ i), fun c => ?_⟩,
    fun i => ⟨fun v => π (y i v), o i, congrArg π (e i), fun c => ?_⟩⟩
  · simpa only [Point.e, Point.restrict, AddMonoidHom.comp_apply, h] using G.inside i c
  · simpa only [Point.B, Point.restrict, AddMonoidHom.comp_apply, h, hz, hℓ] using peak i c
  · simpa only [Point.B, hull, Point.restrict, AddMonoidHom.comp_apply, h, hy] using zoom i c

variable [Group 𝔾] [MulAction 𝔾 𝔅.C]

instance {f : E' →+ E} {π h} : MulAction 𝔾 (𝔅.restrict f π h).C := ‹_›

theorem Models.restrict [Countable κ] (P : Models κ 𝔾 𝔅 d) : ∃ T : Set 𝔾, T.Countable ∧ ∀ᶠ p in fixing E, ∀ {E' : Type} [AddCommGroup E'] (f : E' →+ E) (π h),
    f.comp π = p → ∀ H : Subgroup 𝔾, T ⊆ H → ∃ P' : Models κ H (𝔅.restrict f π h) d, P'.lam = P.lam ∧ P'.h = P.h ∧ ∀ g, P'.twist g = f ⁻¹' P.twist g := by
  choose k C s ps ι _ _ card grid using fun L : ℕ => P.grid L
  choose g τ z ε twist grid one two chart using fun L v N (j : ℕ) => grid L v (s L * N) (dvd_mul_right ..) (1 / (j + 1)) Nat.one_div_pos_of_nat
  have all {α : Type} [Countable α] {p : α → _ → Prop} (h : ∀ a, ∀ᶠ f in fixing E, p a f) : ∀ᶠ f in fixing E, ∀ a, p a f := eventually_countable_forall.2 h
  refine ⟨⋃ (L) (v) (N) (j), range (g L v N j), by simp [countable_range], ?_⟩
  filter_upwards [eventually_fixes P.θ, all fun L => all fun v => all fun N => all fun j => (grid L v N j).restrict.and
    ((eventually_fixes (z L v N j)).and (all fun i => eventually_fixes (τ L v N j i)))]
  rintro _ hθ fix E' _ f π h rfl H sub
  have val (c φ) : 𝔅.restrict f π h c φ = 𝔅 c (f φ) := rfl
  have e (c) : (𝔅.restrict f π h).e c = 𝔅.e c := by simp only [Point.e, Point.restrict, AddMonoidHom.comp_apply, h]
  refine ⟨⟨P.lam, P.h, P.nonneg, π P.θ, fun c => (congrArg (𝔅 c) hθ).trans (P.eq c), P.chart, fun g => f ⁻¹' P.twist g, fun L₀ => ?_⟩, rfl, rfl, fun _ => rfl⟩
  obtain ⟨L, l⟩ := exists_nat_ge L₀
  refine ⟨k L, C L, s L, ps L, fun v => ⟨ι L v, inferInstance, inferInstance, le_trans (by gcongr) (card L v), ?_⟩⟩
  rintro _ ⟨N, rfl⟩ δ p
  obtain ⟨j, l⟩ := exists_nat_one_div_lt p
  obtain ⟨G, hz, hτ⟩ := fix L v N j
  simp only [AddMonoidHom.comp_apply] at hz hτ
  have le (c) := mul_le_mul_of_nonneg_right l.le (P.nonneg c)
  refine ⟨fun i => ⟨g L v N j i, sub (by simp only [mem_iUnion]; exact ⟨L, v, N, j, i, rfl⟩)⟩, fun i => π (τ L v N j i), π (z L v N j), ε L v N j, ?_⟩
  simp only [val, e, hz, hτ, mem_preimage]
  exact ⟨twist L v N j, G f π h rfl, fun c => (one L v N j c).trans (add_le_add (le _) le_rfl), fun i c => (two L v N j i c).trans (add_le_add (le _) le_rfl), chart L v N j⟩

end FormsAsCovers.Blur.Periods
