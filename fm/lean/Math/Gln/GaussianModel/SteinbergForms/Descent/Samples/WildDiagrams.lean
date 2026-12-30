import Gln.GaussianModel.SteinbergForms.Descent.Samples.WildRanks

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass Angle Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {h n s d : ℕ} {γ : ℝ}

theorem eventually_small (M : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, M * δ ≤ ε :=
  nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (mul_zero M)).eventually_le_const p)

variable (γ d) in
structure Fits (U : Vertex h n s → Set Site) (Y : Diagram Ω (Finset (Coin h n s))) (y : Coin h n s → Ω.Sub Unit) {μ : ℝ} (p : 0 < μ) (B ε u : ℝ)
    (W : Rep Ω (Vertex h n s)) : Prop where
  norm_le (q S T) : ‖W.f ⟨q, disjSum S T⟩ ⟨q, S.disjSum T⟩‖ / u ≤
    ∑ R, chance d γ (unselectedIndices q) R T / γ ^ h * (Y.restrict y p R).rank (S.map (picked q)) + ε * μ ^ #S
  bounds (q T) (A : Matrix (Finset (Fin h × Fin s)) (Finset (Fin h × Fin s)) (Op Ω)) : (∀ S' S, (¬S ≤ S' → A S' S = 0) ∧ On (U ⟨q, S.disjSum T⟩)ᶜ (A S' S).graph) →
    ∀ t : Finset (Fin h × Fin s) → Ω.Sub Unit, (∀ S', On (U ⟨q, S'.disjSum T⟩)ᶜ (t S') ∧ ∀ S, (A S' S).range ≤ t S') → ∀ e ≥ ε,
      let r := ‖value (fun S' S => W.f ⟨q, S'.disjSum T⟩ ⟨q, S.disjSum T⟩) A‖ / u
      let error := e * ∑ S, μ ^ #S * (rk (t S) + ∑ S', ‖A S' S‖)
      ∑ R, chance d γ (unselectedIndices q) R T / γ ^ h * (((Y.restrict y p R).comap (·.map (picked q)) fun _ _ => map_subset_map.2).dg.rank A / (Y.unit * μ ^ #R)) ≤ r + error ∧
      r ≤ B * ∑ R with ∀ k, picked q k ∉ R, (Y.comap (·.map (picked q) ∪ R) fun _ _ l => union_subset_union_left (map_subset_map.2 l)).dg.rank A /
        (Y.unit * μ ^ #R) + error

variable (Ω n) in
theorem Slow.exists_fits (S : Slow γ h s d) : ∃ B, ∀ M, ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {Y y μ η Z V P A X u} {ω : Oper Ω A _ _}
    (r : Reg d μ δ C Y y), 0 ≤ M → Setting γ η Z V C P ω → Y.toTwoTermComplex.In (C.within P) → η ≤ δ * C.unit univ → Close μ (M * (δ * Y.unit)) V C (ω.act Y.toTwoTermComplex) X → 0 < u →
      ∀ᶠ R in roomy V C, (∀ k, C.spare k ⊆ R) → (Y.LiesOn fun S => R ∪ ⋃ k ∈ S, C.sites k) → ∀ W : Rep Ω _, (∀ v, ‖W.f v v‖ = u / (Y.unit * γ ^ h) * X.h 0 v) →
        (∀ A ∈ adm (sitesOf R C), ‖value W.f A‖ = u / (Y.unit * γ ^ h) * X.dg.rank A) → Fits d γ (sitesOf R C) Y y r.pos B ε u W := by
  obtain ⟨B, -, upper⟩ := exists_upper Ω h n s S.pos
  obtain ⟨L, pL, lower⟩ := S.exists_lower Ω n
  obtain ⟨E, -, est⟩ := S.exists_estimate Ω n
  have pγ := S.pos
  refine ⟨B / γ ^ h, fun M ε pε => ?_⟩
  filter_upwards [eventually_small 1 one_pos, eventually_small (E + M) (by positivity : 0 < ε * γ ^ h), eventually_small (L + M) (by positivity : 0 < ε * γ ^ h)]
    with δ one sE sL C Y y μ η Z V P A X u ω r pM H i small close pu
  have := Y.unit_pos; have := r.pos; have := r.err_pos
  filter_upwards [close.rank, H.subset, roomy_countable] with R near z cR spare lies W norm rank
  refine ⟨fun q S T => ?_, fun q T A a t o e le => ?_⟩
  · have a := (abs_le.1 (est r H.honest (small.trans (mul_le_of_le_one_right r.err_pos.le unit_le_one)) (H.isIn i) ⟨q, S.disjSum T⟩)).2
    have b := (abs_le.1 (close.h_le ⟨q, S.disjSum T⟩)).1
    simp only [low, toLeft_disjSum, toRight_disjSum, ← mul_assoc, ← sum_mul] at a b
    simp only [norm, div_mul_eq_mul_div, ← sum_div]
    linear_combination (norm := skip) (a + b + Y.unit * μ ^ #S * sE) / (Y.unit * γ ^ h); exact le_of_eq (by field)
  have av : Avoid Z C Y q (termSites C R q T) := ⟨fun _ => z.trans le_sup_left, fun S k m => Set.union_comm .. ▸ Set.union_subset_union (spare k)
      (Set.subset_iUnion₂_of_subset k (mem_union_right _ m) le_rfl), fun S Q =>
    have : R ∪ ⋃ k ∈ face q S Q, C.sites k ⊆ termSites C R q T S := Set.union_subset_union_right _ (Set.iUnion₂_mono' fun k m => ⟨k, by simp [face_apply] at m ⊢; tauto, le_rfl⟩)
    (lies _).imp (On.mono · this) (On.mono · this), H.isIn i⟩
  obtain ⟨t', w, big⟩ := exists_within (U := termSites C R q T) (fun _ => cR.1.union (Set.countable_iUnion fun k => Set.countable_iUnion fun _ => C.countable_sites k)) a o
  obtain ⟨A', a', val, same⟩ := exists_extension (U := sitesOf R C) (A := A) (f := fun S => (⟨q, disjSum S T⟩ : Vertex h n s))
    ((Vertex.of q).monotone.comp (disjSum_mono_left T)) (by simp [Function.Injective]) a
  have x₁ := abs_le.1 (near q T A t' w)
  have x₂ := lower r H.honest small av w T
  have x₃ := upper H.honest (small.trans (mul_le_mul_of_nonneg_right (by linarith) (C.unit_pos _).le)) av A a T
  have pt : 0 ≤ ∑ S, μ ^ #S * rk (t' S) := sum_nonneg fun _ _ => mul_nonneg (by positivity) (rk_nonneg _)
  have x₄ : ε * ∑ S, μ ^ #S * rk (t' S) ≤ e * ∑ S, μ ^ #S * (rk (t S) + ∑ S', ‖A S' S‖) := mul_le_mul le (by gcongr; exact big _) pt (by linarith)
  have k (a b c : ℝ) : a / γ ^ h * (b / c / Y.unit) = a * (b / c) / (Y.unit * γ ^ h) := by ring
  simp only [← val, rank A' a', same, mul_comm Y.unit (μ ^ _), ← div_div _ (μ ^ _), k, ← sum_div _ _ (Y.unit * _), ← sum_div _ _ Y.unit]; simp only [unit_eq r.μ_eq] at x₃
  constructor
  · linear_combination (norm := skip) (x₁.2 + x₂ + Y.unit * (∑ S, μ ^ #S * rk (t' S)) * sL) / (Y.unit * γ ^ h) + x₄
    exact le_of_eq (by generalize ∑ S, μ ^ #S * rk (t' S) = a; field)
  · linear_combination (norm := skip) (x₁.1 + x₃ + Y.unit * (∑ S, μ ^ #S * rk (t' S)) * (sL + δ * pL.le)) / (Y.unit * γ ^ h) + x₄
    exact le_of_eq (by generalize ∑ S, μ ^ #S * rk (t' S) = a; field)

variable (Ω n) in
theorem Slow.exists_reps (S : Slow γ h s d) : ∃ B, ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ {C : CoinSiteAssignment Ω (Coin h n s)} {Y y μ V P} {Z : ℕ → _} {A : ℕ → _} {ω : ∀ m, Oper Ω (A m) _ _}
    (r : Reg d μ δ C Y y), (∀ m : ℕ, Setting γ (δ * C.unit univ / (m + 1) ^ 3) (Z m) V C P (ω m)) → V.Countable → Y.toTwoTermComplex.In (C.within P) →
      ∀ᶠ u in 𝓝[>] 0, ∀ᶠ R in roomy V C, (∀ k, C.spare k ⊆ R) → (Y.LiesOn fun S => R ∪ ⋃ k ∈ S, C.sites k) → ∃ W : ℕ → Rep Ω _,
        (∀ m, (W m).LiesOn (sitesOf R C) ∧ Fits d γ (sitesOf R C) Y y r.pos B ε u (W m)) ∧ ∀ ε > 0, ∀ᶠ m in atTop, ∃ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → _), 0 ≤ p ∧
          (∀ t, Nonempty (Slice m γ (Z m) R C P (ω m) (ρ t))) ∧ |∑ t, p t - (W m).total| ≤ ε ∧
            ∀ A ∈ adm (sitesOf R C), ∑ t, p t * ‖value (ρ t).f A‖ ≤ ‖value (W m).f A‖ + ε := by
  obtain ⟨B, fits⟩ := S.exists_fits Ω n
  obtain ⟨M, pM, wild⟩ := S.exists_wild Ω n
  refine ⟨B, fun ε pε => ?_⟩
  filter_upwards [eventually_small 1 one_pos, fits M ε pε] with δ one fits C Y y μ V P Z A ω r H cV i
  have := Y.unit_pos; have := S.pos; have := r.err_pos; have := C.unit_pos univ
  obtain ⟨b, wild⟩ := wild r
  choose G g total sliced close using fun m => wild (m := m) (H m) cV i (by gcongr; grw [unit_le_one]; linarith)
  filter_upwards [self_mem_nhdsWithin, eventually_small (b / (Y.unit * γ ^ h)) one_pos] with u (pu : 0 < u) small
  obtain ⟨R₀, -, ⟨c₀, d₀⟩, lies⟩ := Site.exists_large (roomy_countable.and (eventually_countable_forall.2 fun m => (H m).lies (g m)))
  dsimp only at c₀ d₀ lies; generalize R₀ \ _ = R₀ at c₀ d₀ lies
  have cs := Set.countable_iUnion C.countable_sites
  obtain ⟨N, cN, inf, dN⟩ := exists_infinite_off (c₀.union (cV.union cs))
  filter_upwards [eventually_countable_forall.2 sliced, roomy_countable, roomy_subset (c₀.union cN), eventually_countable_forall.2 fun m : ℕ =>
    fits r pM.le (H m) i (div_le_self (by positivity) (one_le_pow₀ (by simp))) (close m) pu] with R mix cR big fits spare on
  have sub (v : Vertex h n s) : ⋃ k ∈ used v, C.sites k ⊆ ⋃ k, C.sites k := Set.iUnion₂_subset_iUnion ..
  have inside {A} (a : A ⊆ ⋃ k, C.sites k) : R₀ ∪ A ⊆ (R ∪ A) \ N := by clear * - a big d₀ dN; sites
  have pr : 0 < u / (Y.unit * γ ^ h) := by positivity
  choose W o norm rank using fun m => Dg.exists_scaled (D := ((ω m).act (G m)).dg) (U := sitesOf R C) (fun v => cR.1.union (cs.mono (sub v))) inf
    (fun _ => Set.subset_union_of_subset_left (by clear * - big dN; sites) _) (liesOn_diagram fun k v => On.mono (lies m k v) (inside (sub v))) pr.le
    (by grw [total]; linear_combination small)
  refine ⟨W, fun m => ⟨o m, fits m spare on _ (norm m) (rank m)⟩, fun ε p => ?_⟩
  filter_upwards [((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b).const_mul (u / (Y.unit * γ ^ h))).eventually_le_const (u := ε) (by simpa)] with m le
  obtain ⟨k, p, ρ, a₁, a₂, a₃, a₄⟩ := mix m
  rw [mul_one_div] at le
  refine ⟨k, fun t => u / (Y.unit * γ ^ h) * p t, ρ, fun t => mul_nonneg pr.le (a₁ t), a₂, ?_, fun A a => ?_⟩
  · simp only [Rep.total, norm, ← mul_sum, ← mul_sub, abs_mul, abs_of_pos pr]; exact (mul_le_mul_of_nonneg_left a₃ pr.le).trans le
  · simp only [mul_assoc, ← mul_sum]; grw [a₄ A a, rank m A a, mul_add, le]

end SteinbergForms.Descent.Sample
