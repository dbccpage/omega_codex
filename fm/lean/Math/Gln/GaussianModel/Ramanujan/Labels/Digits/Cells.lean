import Gln.GaussianModel.Ramanujan.Labels.Digits.SeparatingPlaces
import Gln.GaussianModel.Ramanujan.Pigeonhole.Entropy

namespace RamanujanBound.Labels
open MeasureTheory Filter Finset

namespace Digits
variable {F ι : Type} [NormedField F] [Fintype ι] {b : ℕ} (B : Base F b) (a : Matrix ι ι ℚ)

def Base.Spreads (D : ℕ) : Prop :=
  ∀ j (u : ι → F) i, ∃ s : Finset F, #s ≤ D ∧ ∀ u' : ι → F, (∀ k, B.cut j (u' k) = B.cut j (u k)) → B.cut j (∑ k, a i k * u' k) ∈ s

theorem Base.eventually_spreads : ∀ᶠ D in atTop, B.Spreads a D := by
  filter_upwards [eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * max 1 (∑ k, ‖(a i k : F)‖ * 2))] with D h j u i
  obtain ⟨s, card, mem⟩ := B.count j (∑ k, a i k * u k) (le_max_left 1 (∑ k, ‖(a i k : F)‖ * 2))
  refine ⟨s, Nat.cast_le.1 (card.trans (h i)), fun u' e => mem _ ?_⟩
  grw [← le_max_right, ← sum_sub_distrib, sum_div]
  exact norm_sum_le_of_le _ fun k _ => by rw [← mul_sub, mul_div_assoc]; exact norm_mul_le_of_le le_rfl (B.norm_le (e k))

theorem Base.spreads_one [IsUltrametricDist F] (int : ∀ i j, ‖(a i j : F)‖ ≤ 1) : B.Spreads a 1 := fun j u i => by
  refine ⟨{B.cut j (∑ k, a i k * u k)}, le_rfl, fun u' e => mem_singleton.2 (B.ultra ?_)⟩
  rw [← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [← mul_sub]
  refine (norm_mul_le_of_le (int i k) ?_).trans_eq (one_mul _)
  rw [← dist_eq_norm]
  exact (dist_triangle_max _ (B.cut j (u k)) _).trans (max_le (by rw [dist_eq_norm, ← e]; exact B.norm_sub ..) (by rw [dist_eq_norm']; exact B.norm_sub ..))

variable {Γ Ω : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω]

theorem exists_cells [h : IsAdelic Γ Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (G : Finset Γ) {ε : ℝ} (hε : 0 < ε) : ∃ D : ℕ,
    ∀ (κ : Type) [Finite κ] (P : SimpleFunc Ω κ), ∃ (Ω₀ : Set Ω) (ι : Type) (_ : Finite ι) (Q : SimpleFunc Ω ι), MeasurableSet Ω₀ ∧ μ.real Ω₀ᶜ ≤ ε ∧
      (∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, Q ω = Q ω' → P ω = P ω') ∧
        ∀ γ ∈ G, ∀ ω₀ ∈ Ω₀, ∃ s : Finset ι, #s ≤ D ∧ ∀ ω ∈ Ω₀, γ • ω ∈ Ω₀ → Q ω = Q ω₀ → Q (γ • ω) ∈ s := by
  classical
  obtain ⟨c, sep⟩ := h.out
  let W (S : Finset c.G) : Set Ω := {ω | ∀ γ ∈ G, c.a γ ω ∈ S}
  have mW (S) : MeasurableSet (W S) := by
    convert G.measurableSet_biInter fun γ _ => S.measurableSet_biUnion fun g _ => c.measurable γ g; ext; simp [W]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun S => (mW S).compl.nullMeasurableSet)
    (fun _ _ l => Set.compl_subset_compl.2 fun _ h γ m => mem_of_subset l (h γ m)) ⟨∅, by finiteness⟩
  rw [Set.iInter_eq_empty_iff.2 fun ω => ⟨G.image (c.a · ω), not_not.2 fun _ => mem_image_of_mem _⟩, measure_empty] at lim
  obtain ⟨S, rare⟩ := (lim.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hε))).exists
  choose n int using c.integral
  choose b _ B using fun v => (place c v).base 0
  replace B := fun v => (B v).some
  have ex (v) : ∃ D ≥ 1, (S.sup n < v → D = 1) ∧ ∀ g ∈ S, (B v).Spreads ((place c v).c.ρ g) D := by
    by_cases l : S.sup n < v
    · obtain _ | v := v
      · omega
      exact ⟨1, le_rfl, fun _ => rfl, fun g m => Base.spreads_one (F := ℚ_[Nat.nth Nat.Prime v]) _ _
        (int g _ (by have := le_sup (f := n) m; have := Nat.add_two_le_nth_prime v; omega))⟩
    · simpa [l] using ((eventually_ge_atTop 1).and ((eventually_all_finset S).2 fun g _ => (B v).eventually_spreads ((place c v).c.ρ g))).exists
  choose D one large spreads using ex
  refine ⟨#S * ∏ v ∈ range (S.sup n + 1), D v ^ Fintype.card (place c v).c.ι, fun κ _ P => ?_⟩
  obtain ⟨Ω₀, m, small, bdd, r, δ, hδ, apart⟩ := exists_apart (place c) (place_injective c sep) μ P (half_pos hε)
  choose K hK bdd using bdd
  choose j hj using fun v => ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (B v).two_le))).eventually_le_const hδ |>.exists
  choose s Q _ _ hQ using fun v : Fin (r + 1) => (B v).exists_round (place c v).c (hK v) (bdd v) (j v)
  have same {ω ω'} (h : ω ∈ Ω₀) (h' : ω' ∈ Ω₀) (e : simplePi Q ω = simplePi Q ω') (v i) :=
    (hQ v ω h i).symm.trans ((congrArg Subtype.val (congrFun₂ e v i)).trans (hQ v ω' h' i))
  refine ⟨Ω₀ ∩ W S, _, inferInstance, simplePi Q, m.inter (mW S), ?_, fun ω h ω' h' e => by_contra fun ne => ?_, fun γ hγ ω₀ h₀ => ?_⟩
  · rw [Set.compl_inter, ← add_halves ε]
    exact (measureReal_union_le ..).trans (add_le_add small (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le rare))
  · obtain ⟨v, i, l⟩ := apart ω h.1 ω' h'.1 ne
    exact l.not_ge (((B v).norm_le (same h.1 h'.1 e v i)).trans (hj v))
  choose! t card mem using fun (v : Fin (r + 1)) g m => spreads v g m (j v) ((place c v).c.u ω₀)
  refine ⟨S.biUnion fun g => Fintype.piFinset fun v => Fintype.piFinset fun i => (t v g i).subtype (· ∈ s v), ?_, fun ω h h' e => ?_⟩
  · refine card_biUnion_le_card_mul _ _ _ fun g m => ?_
    let f (v : ℕ) : ℕ := D v ^ Fintype.card (place c v).c.ι
    simp only [Fintype.card_piFinset, card_subtype]
    calc _ ≤ ∏ v ∈ range (r + 1), f v := by
          rw [prod_range]; refine prod_le_prod fun v _ => ?_
          exact prod_le_pow_card _ _ _ fun i _ => (card_filter_le ..).trans (card v g m i)
      _ ≤ ∏ v ∈ range (r + 1) ∪ range (S.sup n + 1), f v :=
          prod_le_prod_of_subset_of_one_le subset_union_left fun v _ _ => Nat.one_le_pow _ _ (one v)
      _ = _ := (prod_subset subset_union_right fun v _ h => by simp only [f, large v (by rw [mem_range] at h; omega), one_pow]).symm
  simp only [mem_biUnion, Fintype.mem_piFinset, mem_subtype]
  refine ⟨_, h.2 γ hγ, fun v i => ?_⟩
  rw [show (simplePi Q (γ • ω) v i).1 = _ from hQ v _ h'.1 i, (place c v).c.smul]
  exact mem v _ (h.2 γ hγ) i _ (same h.1 h₀.1 e v)

end Digits

theorem finiteEntropy {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) (Γ : Type) [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] [IsAdelic Γ Ω]
    (all : ∀ B, MeasurableSet B → B ∈ 𝒞.sets) : 𝒞.FiniteEntropy Γ := by
  classical
  refine ⟨fun G ε hε => (Digits.exists_cells 𝒞.μ G hε).imp fun D h 𝔅 ε' pos => ?_⟩
  obtain ⟨Ω₀, ι, _, Q, m, small, fine, meets⟩ :=
    h _ (Digits.simplePi fun B : 𝔅 => .piecewise B.1.1 (𝒞.measurable _ B.1.2) (.const _ true) (.const _ false))
  have := Fintype.ofFinite ι
  let c (i) : 𝒞 := ⟨Ω₀ ∩ Q ⁻¹' {i}, all _ (m.inter (Q.measurableSet_fiber i))⟩
  have sup (s : Finset ι) : (s.sup c).1 = Ω₀ ∩ Q ⁻¹' s := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s _ ih => ext; simp [ih, c, and_or_left]
  refine ⟨ι, this, c, fun i j ne => disjoint_iff_inf_le.2 fun ω h => ne (h.1.2.symm.trans h.2.2), by simpa [Colours.mass, sup, -Finset.compl_sup] using small,
    fun B hB => ⟨univ.filter (∃ ω ∈ Ω₀, ω ∈ B.1 ∧ Q ω = ·), ?_⟩, fun γ hγ i => ?_⟩
  · rw [symmDiff_eq_bot.2]
    · simpa [Colours.mass] using pos.le
    ext ω
    suffices ω ∈ B.1 ∧ ω ∈ Ω₀ ↔ ω ∈ Ω₀ ∧ ∃ x ∈ Ω₀, x ∈ B.1 ∧ Q x = Q ω by simpa [sup]
    refine ⟨fun h => ⟨h.2, ω, h.2, h.1, rfl⟩, fun ⟨h, x, k, b, e⟩ => ⟨?_, h⟩⟩
    refine Iff.mp ?_ b
    simpa [Digits.simplePi, Set.piecewise] using congrFun (fine x k ω h e) ⟨B, hB⟩
  have ex {j} (h : 𝒞.mass (γ • c i ⊓ c j) ≠ 0) : ∃ ω ∈ Ω₀, γ • ω ∈ Ω₀ ∧ Q ω = i ∧ Q (γ • ω) = j := by
    obtain ⟨_, ⟨ω, h, rfl⟩, k⟩ := nonempty_of_measureReal_ne_zero h
    exact ⟨ω, h.1, k.1, h.2, k.2⟩
  by_cases e : ∃ ω ∈ Ω₀, Q ω = i
  · obtain ⟨ω₀, h₀, rfl⟩ := e
    obtain ⟨s, card, mem⟩ := meets γ hγ ω₀ h₀
    refine (card_le_card fun j k => ?_).trans card
    obtain ⟨ω, h, h', e, rfl⟩ := ex (mem_filter.1 k).2
    exact mem ω h h' e
  · rw [filter_eq_empty_iff.2 fun j _ h => e ((ex h).imp fun _ h => ⟨h.1, h.2.2.1⟩)]; simp

end RamanujanBound.Labels
