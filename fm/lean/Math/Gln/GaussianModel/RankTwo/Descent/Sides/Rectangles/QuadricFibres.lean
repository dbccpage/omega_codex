import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.ParameterOrder
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.CellHulls

noncomputable section
namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent Rectangles
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)
  {U : Set Lattices.Lat} {X : Sys (Fun K)} {M T : Samp K Q.P} {F : Samp K.Res Q.P} {p : ℝ × ℝ} {q : Sys Ω × ℝ} {l : Filter (Sys Ω × ℝ)}
  {a b x κ μ α β α' β' e ε η τ A C L : ℝ}

abbrev fibres : Fibres K.Res Q.P where
  w := Q.w
  Deg F a b := ∃ X M, (S.surf.map f).Fixed X ∧ Q.IsLattice Q.w X M ∧ M.map red = F ∧ (S.surf.map f).degrees X 0 ≤ a ∧ (S.surf.map f).degrees X 1 ≤ b
  level := fun ⟨_, _, x, m, e, _⟩ => e ▸ .of_hasRank m.fibreRank x.isOver.pos
  nonneg := fun ⟨_, _, x, _, _, a, b⟩ => ⟨(degrees_nonneg x 0).trans a, (degrees_nonneg x 1).trans b⟩
  mono := fun ⟨X, M, x, m, e, a, b⟩ c d => ⟨X, M, x, m, e, a.trans c, b.trans d⟩
  one := ⟨1, 1, .one, .one, by simp, by simpa using degrees_prod_le S f 0 0, by simpa using degrees_prod_le S f 0 1⟩
  mul := fun ⟨_, _, x, m, e, _, _⟩ ⟨_, _, y, n, e', _, _⟩ => ⟨_, _, x.mul y, m.mul n, by simp [e, e'], by simp only [degrees_mul x y]; constructor <;> linarith⟩
  V p := (Q.member (skew p.1 p.2)).map red
  V' p := (Q.member (skew p.1 p.2).mirror).map red
  size := by simp
  rank := by simp
  deg {p} d r := by
    have h j k := degree_blocks d r j k ▸ degrees_prod_le S f (blocks p.1 p.2 j k)
    exact ⟨⟨_, _, fixed_prod S f (blocks p.1 p.2 1 0), Q.isLattice_plain Q.w _, by simp [blocks], by simpa using h 1 0⟩,
      _, _, fixed_prod S f (blocks p.1 p.2 0 1), Q.isLattice_plain Q.w _, by simp [blocks], by simpa using h 0 1⟩

theorem fibres_fst : Q.fibres.fst p a = Q.blockFibre p a 0 := by simp [Fibres.fst, block, blockFibre, blocksOf, blocks]
theorem fibres_snd : Q.fibres.snd p a = Q.blockFibre p 0 a := by simp [Fibres.snd, block, blockFibre, blocksOf, blocks]

theorem mass_add_compl (U) : (Q.above U).mass + (Q.above Uᶜ).mass = 1 := by
  simp only [Weight.mass_restrict, Weight.prob, ← Q.w.map_add, Set.preimage_compl, Set.indicator_self_add_compl_apply]; simp

variable {Q}

theorem hasRect_of_rect (h : Q.fibres.Rect F (Q.above U) a p α β ε) (r : F.HasRank Q.w x) : Q.HasRect F x U a p α β ε := by
  simpa only [Fibres.Rect, HasRect, fibres_fst, fibres_snd, r.mean_eq, Weight.IsMean.mass_eq, one_mul] using h

theorem Full.le_dim (h : Q.Full F x κ U p a b μ ε) (r : F.HasRank Q.w x) (x0 : 0 < x) (k : 0 < κ) :
    (Q.above U).mass * μ - ε ≤ dim Q.w (Q.above U) κ (F * Q.blockFibre p a b) μ := by
  have r' := r.mul (Q.hasRank_blockFibre Q.w p a b)
  refine ((Level.of_hasRank r' (mul_pos x0 (by simp [S.rank_prod]))).le_dim_iff k (Q.above_le U)).2 (h.trans ?_)
  simp [r'.mean_eq, mul_assoc]

theorem splits_of_computes (u : MeasurableSet U) (k : Computes S f l τ η C) {T : Sys Ω × ℝ → Samp K Q.P}
    (h : ∀ᶠ q in l, 0 < q.1.rank ∧ 0 < q.2 ∧ Q.IsLattice Q.w (sysOver S f q.1) (T q)) (t : 0 < τ) (te : 2 * τ ≤ e) (small : η ≤ τ ^ 2) (big : 4 * A ^ 2 + 2 ≤ C) :
    Q.fibres.Splits (l.map fun q => ((T q).map red, q.2)) A e (Q.above U) (Q.above Uᶜ) := by
  rintro _ a b ⟨X, M, x, m, rfl, da, db⟩ le μ ⟨μ0, μA⟩ μ' ⟨μ0', μA'⟩
  have := degrees_nonneg x 0; have := degrees_nonneg x 1; have := (Q.above U).mass_nonneg; have := (Q.above Uᶜ).mass_nonneg
  have vol : (S.surf.map f).padVol X τ + 3 * τ ^ 2 ≤ (a + e) * (b + e) :=
    le_trans (b := ((S.surf.map f).degrees X 0 + 2 * τ) * ((S.surf.map f).degrees X 1 + 2 * τ)) (by grw [Surf.padVol_le]; nlinarith) (by gcongr; linarith)
  have key := Q.eventually_bogomolov (U := ![U, Uᶜ]) (μ := ![μ, μ']) (Λ := ![4 * μ, μ']) (c := 2) (m := (Q.above U).mass * μ + (Q.above Uᶜ).mass * μ')
    (δ := ((a + e) * (b + e) - ((Q.above U).mass * μ + (Q.above Uᶜ).mass * μ')) / 2) (by simpa) (by simp [Pairwise, disjoint_compl_left, disjoint_compl_right]) k t x
    (Fin.forall_fin_two.2 (by constructor <;> linarith [sq_nonneg (2 * A - 1)])) (by simp [μ0.le, μ0'.le])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← Q.mass_above u, ← Q.mass_above u.compl] at key
  rw [eventually_map]
  filter_upwards [h, key trivial one_le_two (by simp [μ0.le, μ0'.le]) (by linear_combination 3 * (Q.above Uᶜ).mass * μ0'.le)
    (by linear_combination big + 4 * ((Q.above U).mass * μA + (Q.above Uᶜ).mass * μA' + A * A * Q.mass_add_compl U)) (by linarith [pow_pos t 2])]
    with q ⟨r, κ0, n⟩ key η low low'
  have lev := Level.of_hasRank (m.mul n).fibreRank (by simpa using mul_pos x.isOver.pos r)
  have eq : X.rank * q.1.rank = Q.w ((M * T q).map red).rank := by rw [(m.mul n).fibreRank.mean_eq]; simp
  simp only [← Samp.map_mul] at low low' ⊢
  specialize key r κ0 _ (m.mul n)
  rw [lev.le_dim_iff κ0 (Q.above_le _)] at low low'
  rw [eq, lev.hull_eq κ0, lev.hull_eq κ0] at key
  have pos := mul_pos κ0 lev.pos
  have := mul_le_mul_of_nonneg_left (dim_mono (w := Q.w) (v := Q.above U) (F := (M * T q).map red) κ0 (by linarith : μ ≤ 4 * μ)) pos.le
  exact le_of_mul_le_mul_left (by linarith) pos

variable (Q) in
structure IsSlim (q : Sys Ω × ℝ) (T : Samp K Q.P) (p : ℝ × ℝ) (A e : ℝ) : Prop extends Q.IsFlat q T p A e where
  pos : 0 < q.2
  fixed : (S.surf.map f).Fixed (sysOver S f q.1)
  degrees (i) : (S.surf.map f).degrees (sysOver S f q.1) i ≤ e

theorem IsSlim.rank_pos (h : Q.IsSlim q T p A e) : 0 < q.1.rank := by simpa using h.fixed.isOver.pos

theorem IsSlim.flat (h : Q.IsSlim q T p A e) : Q.fibres.Flat p A e (T.map red) q.2 :=
  ⟨h.pos, ⟨_, _, h.fixed, h.lattice, rfl, h.degrees 0, h.degrees 1⟩, fun a m b n => by
    simpa only [above_univ, Weight.IsMean.mass_eq, one_mul, Q.blockFibre_split p a b, fibres_fst, fibres_snd, mul_assoc] using
      (h.full a m b n).le_dim (by simpa using h.lattice.fibreRank) h.rank_pos h.pos⟩

theorem eventually_side (p : 0 < α) : ∀ᶠ L in atTop, 0 < α ∧ α ≤ L ∧ 1 ≤ L * α := by
  filter_upwards [eventually_ge_atTop α, eventually_ge_atTop (1 / α)] with L a b using ⟨p, a, (div_le_iff₀ p).1 b⟩

theorem hasRect_of_fullSides (r : Q.fibres.HasWideGeneratingCuts ∧ Q.fibres.swap.HasWideGeneratingCuts) (α0 : 0 < α) (β0 : 0 < β) (α0' : 0 < α') (β0' : 0 < β') (ε0 : 0 < ε) :
    ∀ᶠ e in 𝓝[>] 0, ∀ᶠ a in atTop, ∀ᶠ A in atTop, ∀ᶠ p in late, ∀ {l : Filter _} [l.NeBot] {T : Sys Ω × ℝ → Samp K Q.P} {τ η C U X M}, Computes S f l τ η C → 0 < τ → 2 * τ ≤ e →
      η ≤ τ ^ 2 → 4 * A ^ 2 + 2 ≤ C → (S.surf.map f).Fixed X → Q.IsLattice Q.w X M → MeasurableSet U →
      ∑ i, (S.surf.map f).degrees X i ≤ (Q.above U).mass * (α + β) + (Q.above Uᶜ).mass * (α' + β') + e →
      (∀ᶠ q in l, Q.IsSlim q (T q) p A e ∧ Q.FullSides ((M * T q).map red) (X.rank * q.1.rank) q.2 U A p α β e ∧
        Q.FullSides ((M * T q).map red) (X.rank * q.1.rank) q.2 Uᶜ A p α' β' e) →
      ((S.surf.map f).degrees X 0 ≤ (Q.above U).mass * α + (Q.above Uᶜ).mass * α' + 8 * e ∧
        (S.surf.map f).degrees X 1 ≤ (Q.above U).mass * β + (Q.above Uᶜ).mass * β' + 8 * e) ∧
      ∀ᶠ q in l, Q.fibres.Rect ((M * T q).map red) (Q.above U) a p ((1 - ε) * α) ((1 - ε) * β) ε := by
  obtain ⟨L, L1, ⟨a, b⟩, a', b'⟩ := ((eventually_ge_atTop 1).and (((eventually_side α0).and (eventually_side β0)).and
    ((eventually_side α0').and (eventually_side β0')))).exists
  refine (r.1.rect r.2 L1 α0 β0 ε0).mono fun e h => h.mono fun _ h => h.mono fun A h => h.mono fun p H l _ T τ η C U X M k t te small big x m u deg h => ?_
  have cell {U α β} (a : 0 < α ∧ α ≤ L ∧ 1 ≤ L * α) (b : 0 < β ∧ β ≤ L ∧ 1 ≤ L * β)
      (s : ∀ᶠ q in l, Q.FullSides ((M * T q).map red) (X.rank * q.1.rank) q.2 U A p α β e) :
      Q.fibres.Cell p (l.map fun q => ((T q).map red, q.2)) (M.map red) A L e (Q.above U) α β := by
    refine ⟨Q.above_le U, a, b, ?_, ?_, ?_⟩ <;> rw [eventually_map] <;> filter_upwards [h, s] with q ⟨h, _⟩ s <;>
      have low {a b μ ε} (s : Q.Full ((M * T q).map red) (X.rank * q.1.rank) q.2 U p a b μ ε) :=
        s.le_dim (by simpa using (m.mul h.lattice).fibreRank) (mul_pos x.isOver.pos h.rank_pos) h.pos
    · simpa only [blockFibre_zero, mul_one, Samp.map_mul] using low s.area
    · rw [fibres_snd, mul_right_comm (M.map red), ← Samp.map_mul]; exact low s.fst
    · rw [fibres_fst, mul_right_comm (M.map red), ← Samp.map_mul]; exact low s.snd
  have d : Q.fibres.Deg _ _ _ := ⟨X, M, x, m, rfl, le_rfl, le_rfl⟩
  rw [Fin.sum_univ_two] at deg
  have H := H ⟨inferInstance, eventually_map.2 (h.mono fun _ h => h.1.flat),
    splits_of_computes u k (h.mono fun _ h => ⟨h.1.rank_pos, h.1.pos, h.1.lattice⟩) t te small big, cell a b (h.mono fun _ h => h.2.1),
    cell a' b' (h.mono fun _ h => h.2.2), Q.mass_add_compl U, _, _, d, deg⟩
  exact ⟨H.1 _ _ d deg, by simpa only [eventually_map, Samp.map_mul] using H.2⟩

end RankTwoForms.Points.Quadrics
