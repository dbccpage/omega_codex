import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.IndependentPointsSpan

noncomputable section
namespace RankTwoForms.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Finset Entropy
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} [Fintype α] {ε : ℝ} (Y : Coordinate W) (p : α → Equiv.Perm Site) (m : α → Member)

theorem tendsto_successive {n} (i : Fin n) : Tendsto (· i) (successive n) atTop := fun s h => by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    change ∀ᶠ ζ in successive n, ∀ᶠ z in atTop, Fin.snoc (α := fun _ => ℕ) ζ z i ∈ s
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, eventually_const] using! h
    | cast i => simpa only [Fin.snoc_castSucc, eventually_const] using! ih i

theorem tendsto_ex_fixed (g) (m : Member) (e : Cls := 0) : Tendsto (fun l => Y.ex (m.problem (.ofPoint g l.1 l.2 e))) farLegs (𝓝 (Y.least (some ⟨g, e⟩, m))) :=
  fun _ h => (mem_bind'.1 (Y.tendsto_ex_letter 1 (some ⟨g, e⟩, m) h) |> Eventually.mono (f := farLegs) <| fun _ h => (Eventually.exists (f := atTop) h).choose_spec)

theorem frequently_principal_rows {n} (B : Fin n → G) : ∃ᶠ c in genericRows B, (c.w / c.s).cls = 0 := fun H =>
  (tendsto_real_leg.eventually (eventually_farLegs.1 (eventually_genericRows.1 H))).exists.elim fun _ h => (h 1).exists.elim fun _ h => h (by simp)

abbrev test (K : L.Sub (Σ _ : α, Unit)) (P : Problem) : ℝ := rk (blockOf (Y.member P) p m ⊓ K)

theorem far_le (e : 0 < ε) : ∃ ξ > 0, ∀ B, ∀ᶠ l in farLegs, ∀ K, ∀ᶠ ζ in atTop, ∀ A {u}, Good Y m ξ A l.1 l.2 u →
    test Y p m K (onLine B l ζ) ≤ test Y p m K (.on u A l.1 l.2 0) + ε := by
  have d : 0 < ε / 3 := by positivity
  obtain ⟨n, ω, t, i, ξ, o, h⟩ := exists_spanning Y p m d
  refine ⟨ξ, o, fun B => ?_⟩
  filter_upwards [eventually_genericRows.1 ((eventually_good Y m (fun _ : Fin n => B) o).and ((i.tendsto (fun _ => B) (table m)).eventually_le_const (lt_add_of_pos_right _ o))),
    eventually_all.2 fun a => farLegs_ordered (m a)] with l late ord K
  obtain ⟨v, lim⟩ := Y.hasLimits.line p B K ord
  obtain ⟨z, ⟨b, c⟩, lo⟩ := (late.and (eventually_all.2 fun j => (tendsto_successive j).eventually (lim.eventually_const_le (sub_lt_self _ d)))).exists
  filter_upwards [lim.eventually_le_const (lt_add_of_pos_right _ d)] with ζ hi A u g
  obtain ⟨j, le⟩ := h ⟨fun i => B * upper (z i : Adele), l.1, l.2⟩ A 0 u b c g K
  have : v - ε / 3 ≤ test Y p m K (.on u A l.1 l.2 0) + ε / 3 := (lo j).trans le
  exact hi.trans (by generalize test Y p m K (.on u A l.1 l.2 0) = x at this; linarith only [this])

theorem exists_fixed (e : 0 < ε) : ∃ n, ∃ ξ > 0, ∀ N, ∀ δ > 0, ∃ g : Fin N → G, (∀ i a, Y.least (some (g i), m a) ≤ δ) ∧
    ∀ᶠ l in farLegs, ∀ A K, Good Y m ξ A l.1 l.2 → #{i | test Y p m K ⟨A, l.1, l.2, 0⟩ + ε < test Y p m K (.ofPoint (g i) l.1 l.2)} < n := by
  obtain ⟨n, ω, t, i, ξ, o, h⟩ := exists_spanning Y p m e
  obtain ⟨η, o', late⟩ := Y.exists_eventually_test_le (Fin n × α) 0 (div_pos (half_pos o) i.pos)
  refine ⟨n, ξ, o, fun N δ d => ?_⟩
  obtain ⟨c, cls, good, le⟩ := ((frequently_principal_rows 1).and_eventually <| (eventually_good Y m (1 : Fin N → G) (lt_min d (lt_min o' (half_pos o)))).and (eventually_all.2 fun f : Fin n ↪ Fin N =>
    (i.tendsto 1 _).eventually_le_const ((Y.limit_map f t (table m)).trans_lt (lt_add_of_pos_right _ (half_pos o))))).exists
  obtain ⟨g, eq⟩ : ∃ g : Fin N → G, ∀ j, c.B j = g j * dil (c.w / c.s) := ⟨_, fun _ => (inv_mul_cancel_right ..).symm⟩
  have row (B : Fin 0 → G) j a : Rows.problem ⟨B, c.s, c.w⟩ (.inl (g j), m a) = (m a).problem ⟨c.B j, c.s, c.w, 0⟩ := by rw [Rows.problem_inl, cls, eq]; rfl
  simp only [Good, le_min_iff, Problem.on_zero, ← row 1] at good
  have least j a := sub_nonneg.1 (Y.surplus_nonneg ⟨(1 : Fin 0 → G), c.s, c.w⟩ (.inl (g j), m a))
  refine ⟨g, fun j a => (least j a).trans (good j a).1, ?_⟩
  filter_upwards [eventually_all.2 fun j => eventually_all.2 fun a =>
      (tendsto_ex_fixed Y (g j) (m a)).eventually_le_const (((least j a).trans (good j a).2.2).trans_lt (half_lt_self o)),
    eventually_all.2 fun f : Fin n ↪ Fin N => eventually_genericRows.1 (@late (fun z => (.inl (g (f z.1)), m z.2)) ⟨1, c.s, c.w⟩
      (fun z => (Y.surplus_le_ex _).trans (good ..).2.1) 1)] with l small late A K a
  by_contra! many
  obtain ⟨f, mem⟩ := Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin n).trans_le many)
  have near := (late f).exists.choose_spec i
  specialize le f
  unfold Rows.array at le near
  simp only [↓row, Member.problem_mk, Sum.map_inr, Rows.problem_inr, mul_div_cancel₀ _ i.pos.ne'] at le near
  obtain ⟨j, l⟩ := h ⟨fun j => g (f j) * dil (l.2 / l.1), l.1, l.2⟩ A (fun _ => 0 + (l.2 / l.1).cls) 0 (fun j => small (f j)) (near.trans (by linarith)) a K
  exact (mem_filter.1 (mem ⟨j, rfl⟩)).2.not_ge l

theorem eventually_test (e : 0 < ε) (B) : ∀ᶠ A in 𝓝 B, ∀ K l ζ, |test Y p m K (onLine B l ζ) - test Y p m K (onLine A l ζ)| ≤ ε := by
  filter_upwards [(Continuous.tendsto' (f := fun A => ∑ a, √(Y.C * (size (m a).g ^ 2 * move (A * B⁻¹)))) 
    (continuous_finsetSum _ fun _ _ => (((continuous_move.comp (continuous_mul_const _)).const_mul _).const_mul _).sqrt) B 0 (by simp)).eventually_le_const e]
    with A le K l ζ
  grw [abs_rk_sub_le, dist_inf_inf, dist_self, add_zero, dist_sigma, ← le]
  refine sum_le_sum fun a _ => Real.le_sqrt_of_sq_le ?_
  simpa [Rules.member, Member.problem, mul_assoc] using! Y.dist_near ((Near.of_move (P := ⟨B * upper (ζ : Adele), (m a).leg 0 * l.1, (m a).leg 1 * l.2, 0⟩)
    (A * B⁻¹)).translate (m a).g)

theorem _root_.RankTwoForms.Planes.Coordinate.hasSamples : Y.HasSamples := fun α _ p m ε e => by
  have := Fintype.ofFinite α
  have d : 0 < ε / 3 := by positivity
  obtain ⟨η, o, lo⟩ := far_le Y p m d
  obtain ⟨n, ξ, o', hi⟩ := exists_fixed Y p m d
  obtain ⟨N, big⟩ := exists_nat_gt (n * Fintype.card α / (ε / 3))
  have pos : (0 : ℝ) < N := big.trans_le' (by positivity)
  obtain ⟨g, least, hi⟩ := hi N _ (lt_min e (half_pos o))
  simp only [le_min_iff] at least
  refine ⟨N, mod_cast pos, g, fun i a => (least i a).1, fun R => ?_⟩
  obtain ⟨S, -, cover⟩ := (isCompact_size_le R).elim_nhds_subcover _ fun B _ => eventually_test Y p m d B
  have good B : ∀ᶠ l in farLegs, ∀ᶠ ζ : ℕ in atTop, Good Y m ξ (B * upper (ζ : Adele)) l.1 l.2 :=
    eventually_bind.1 (eventually_all.2 fun a => (Y.tendsto_ex_letter B (none, m a)).eventually_le_const ((Y.least_none _).trans_lt o'))
  filter_upwards [hi, S.eventually_all.2 fun B _ => (lo B).and (good B), eventually_all.2 fun i => eventually_all.2 fun a =>
    (tendsto_ex_fixed Y (g i) (m a)).eventually_le_const ((least i a).2.trans_lt (half_lt_self o))] with l hi lo small K
  filter_upwards [S.eventually_all.2 fun B s => ((lo B s).1 K).and (lo B s).2] with ζ lo A r
  obtain ⟨B, s, near⟩ := Set.mem_iUnion₂.1 (cover r)
  have key i : |test Y p m K (.ofPoint (g i) l.1 l.2) - test Y p m K (onLine A l ζ)| ≤
      2 * ε / 3 + if test Y p m K (onLine B l ζ) + ε / 3 < test Y p m K (.ofPoint (g i) l.1 l.2) then (Fintype.card α : ℝ) else 0 := by
    have a := abs_le.1 (near K l ζ)
    have b : _ ≤ test Y p m K (.ofPoint (g i) l.1 l.2) + _ := (lo B s).1 (g i * dil (l.2 / l.1)) (u := 0 + (l.2 / l.1).cls) (small i)
    have c : test Y p m K (.ofPoint (g i) l.1 l.2) ≤ Fintype.card α := (rk_mono le_top).trans (by simp)
    have : 0 ≤ test Y p m K (onLine A l ζ) := rk_nonneg _
    split_ifs <;> refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [a.1, a.2, (Fintype.card α).cast_nonneg (α := ℝ)]
  refine (expect_le_expect fun i _ => key i).trans ?_
  rw [expect_eq_sum_div_card, sum_add_distrib, ← sum_filter]
  simp only [sum_const, card_fin, nsmul_eq_mul, div_le_iff₀ pos]
  exact le_trans (b := N * (2 * ε / 3) + n * Fintype.card α) (by gcongr; exact (hi _ K (lo B s).2).le) (by linarith [(div_lt_iff₀ d).1 big])

end RankTwoForms.Limit
