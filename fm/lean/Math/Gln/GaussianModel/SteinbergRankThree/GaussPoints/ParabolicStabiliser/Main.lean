import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.OrdinaryPoints
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicTubeBound
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.ValuedLimit

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open SteinbergRankThree.Gauss.Count (Kernel tr plain)
open scoped ENNReal NNReal Pointwise

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {R : 𝓜.S.Laws} {O : Set G} {δ : ℝ} {N : ℕ}

theorem Periodic.count (a : Periodic x.s x.𝒟.emb) : Count.Periodic x.𝒟.emb x.s a.n a.γ a.y :=
  ⟨a.ordinary, mem_levi_iff_single.1 a.levi, slopeAt_pow (s := x.s) a.n ▸ a.fixed⟩

theorem contraction_eq : contraction x = x.Φ⁻¹ := eq_inv_of_mul_eq_one_left <| by
  have : x.Φ = shift x (slopeAt x.s ^ 1)⁻¹ * x.frobPair ^ 3 := by rw [slopeAt_pow, pow_one, ← map_inv]; rfl
  rw [this, (commute_contraction _).left_comm]; simp [contraction]

theorem tendsto_usual {D : Set G} (d : IsCompact D) : Tendsto (fun a : Periodic _ _ => (a.n, a.γ, a.y)) (typical x.s x.𝒟.emb) (Count.usual x (G.toGt '' D)) := by
  rintro P h ⟨V, v, c, c₀, often⟩
  obtain ⟨C, few⟩ := Count.eventually_usual.1 h
  obtain ⟨c', c₁, sparse⟩ := exists_sparse d v
  obtain ⟨n, many, few, big⟩ := (often.and_eventually (few.and ((x.tendsto_degree.const_mul_atTop (mul_pos c₁ c₀)).eventually_gt_atTop C))).exists
  obtain ⟨t, sub, apart, card⟩ := sparse _ _ many
  have := card.trans <| few t (fun y m _ ⟨g, k, e⟩ m' => (apart.eq m m' fun n => n g k (e ▸ rfl)).symm) fun y m => by
    obtain ⟨a, bad, rfl, rfl⟩ := sub m
    exact ⟨_, a.count, bad⟩
  exact (this.trans_lt (mul_lt_mul_of_pos_right big (pow_pos (Nat.cast_pos.2 x.prime.out.pos) _))).ne (by ring)

theorem eventually_steady (k : Kernel R) (sep : 𝓜.Separated) (c : IsCompact O) (lt : δ < k.a / 2) :
    ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V), Steady ((most x O).map 𝓢.cm) (𝓢.old k.B) δ := by
  obtain ⟨D, d, nbd⟩ := exists_compact_mem_nhds (1 : G)
  filter_upwards [k.eventually_steady sep c (V := G.toGt '' D) (G.isOpenEmbedding_toGt.isOpenMap.image_mem_nhds nbd) lt] with x h 𝓢 M t ε e
  exact eventually_map.2 (eventually_map.2 (eventually_inf_principal.2 ((tendsto_usual d).eventually (eventually_inf_principal.1 (h 𝓢 M t ε e)))))

theorem eventually_unit (n : N ≠ 0) : ∀ᶠ x in sound W σ, ‖(N : ℚ_[x.p])‖ = 1 := (Place.tendsto_p.eventually_gt_atTop N).mono fun x l =>
  Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime n l x.prime.out)

theorem isolated_smul {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {I : Type*} {a b} {s : Finset I} {g} (z : B.Isolated a b s g) (t : ℝ≥0) :
    B.Isolated (t • a) (t • b) s (t • g ·) := by
  obtain ⟨e, G, o, d, h⟩ := z
  refine ⟨_, (t • G ·), o.smul t, d.imp fun i j z => inf_eq_zero_iff.2 fun w n => ?_, fun i m =>
    ⟨(h i m).1.smul t, fun w => mul_le_mul_right ((h i m).2.1 w) _, fun w n => mul_le_mul_right ((h i m).2.2 w (right_ne_zero_of_smul (a := t) n)) _⟩⟩
  exact smul_eq_zero_of_right t (inf_eq_zero_iff.1 z w (right_ne_zero_of_smul (a := t) n))

theorem exists_degree {A : 𝓜.Fn.Sub Unit} (s : A ∈ Count.contactElements R) (p : 0 < exc ⊤ A) (𝓢 : Setting 𝓜 x) :
    ∃ C > 0, ∀ φ, Degree 𝓢.v (plain 𝓢 (𝓜.act φ A)) (C * Z.exp φ.1.1) :=
  (Count.exists_plain s p).imp fun _ h => ⟨h.1, fun φ => ⟨(h.2 𝓢 φ).finite, (h.2 𝓢 φ).degree.2⟩⟩

theorem exists_fine (k : Kernel R) (sep : 𝓜.Separated) (cpt : IsCompact O) (near : ∀ γ ∈ O, dist (tr 𝓜 (G.toGt γ) k.B) k.B ≤ k.a / 100) :
    ∃ δ X, ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V), Fine 𝓢 O δ X := by
  obtain ⟨d⟩ := k.nonempty_diagonal (div_pos k.pos (by norm_num : (0 : ℝ) < 100))
  obtain ⟨U, u, zeros⟩ := d.exists_zeros 1
  obtain ⟨D, cD, nbd⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨f, sub, apart⟩ := Count.exists_separating R sep (U := U ∩ G.toGt '' D) (inter_mem u (G.isOpenEmbedding_toGt.isOpenMap.image_mem_nhds nbd))
  obtain ⟨C, C', zeros⟩ := zeros f fun _ m => (sub m).1
  have pos := f.pos
  obtain ⟨N, n, level⟩ := G.exists_level_subset
    (G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) (Count.eventually_dist_tr f.B (ε := f.a / 10 / 12) (by positivity)))
  refine ⟨f.a / 10, f.B, ?_⟩
  filter_upwards [zeros, apart, eventually_unit n, eventually_steady f sep cpt (δ := f.a / 10) (by linarith)] with x zeros apart unit steady 𝓢 M
  have reg := Count.mem_regular_of_mem_slim f.isSlim
  replace apart {y y' : CMPoint} (o : y.Ordinary x.𝒟.emb x.s) (o' : y'.Ordinary x.𝒟.emb x.s)
      (l : exc ((𝓢.cm y).x (𝓢.old f.B)) ((𝓢.cm y').x (𝓢.old f.B)) ≤ 2 / 5 * f.a) : ∃ g ∈ D, G.toGt g • y = y' := by
    have one := mem_of_mem_nhds Count.integral_mem
    obtain ⟨_, ⟨-, g, m, rfl⟩, e⟩ := apart 𝓢 o o' 1 one 1 one (by rwa [one_smul, one_smul])
    exact ⟨g, m, by rwa [one_smul, one_smul] at e⟩
  refine ⟨reg, ⟨N, unit, fun u m => (excess_le_dist₂ ..).trans (by rw [dist_comm, ← Count.tr_eq]; exact level m)⟩, by positivity, ?_, steady 𝓢 M,
    D, cD, fun y y' o o' l => apart o o' (by linarith)⟩
  obtain ⟨c₁, p₁, D₁⟩ := exists_degree d.isSlim (d.pos.trans_le d.le_excess_top) 𝓢
  obtain ⟨c₂, p₂, D₂⟩ := exists_degree k.isSlim (k.pos.trans_le k.le_excess_top) 𝓢
  obtain ⟨_, -, D₃⟩ := exists_degree f.isSlim (pos.trans_le f.le_excess_top) 𝓢
  refine ⟨C • plain 𝓢 (𝓜.act 1 d.A), C * (c₁ + c₂), (D₁ 1).finite.smul C, fun V v => ?_⟩
  obtain ⟨c, c₀, sparse⟩ := exists_sparse (cD.union ((cpt.mul cD).mul cpt.inv)) v
  refine ⟨c, c₀, zeros.mono fun n zeros Y sub r many => ?_⟩
  obtain ⟨t, mem, far, card⟩ := sparse r Y many
  have iso (j : ℤ) (h : ∀ a b : Periodic x.s x.𝒟.emb, a.n = n → b.n = n → a.γ ∈ O → b.γ ∈ O →
      exc ((𝓢.cm a.y).x (𝓢.act (x.Φ ^ j) (𝓢.old f.B))) ((𝓢.cm b.y).x (𝓢.act (x.Φ ^ j) (𝓢.old f.B))) ≤ 2 / 5 * f.a →
        ∃ g ∈ D ∪ O * D * O⁻¹, G.toGt g • a.y = b.y) :
      𝓢.B.Isolated (C • (plain 𝓢 (𝓜.act (x.frobenius ^ n * x.frobenius ^ j).1 d.A) + plain 𝓢 (𝓜.act (x.frobenius ^ j).1 k.B)))
        (C' • plain 𝓢 (𝓜.act (x.frobenius ^ j).1 f.B)) t
        fun y w => w.ord (f.a / 10) (𝓢.act (x.Φ ^ j) (𝓢.old f.B)) ((𝓢.cm y).x (𝓢.act (x.Φ ^ j) (𝓢.old f.B))) := by
    obtain ⟨e, o, between⟩ := zeros 𝓢 j
    rw [← 𝓜.act.mul_apply, (tr 𝓜).one_apply] at o
    rw [𝓢.act_Φ] at h ⊢
    refine ⟨e, fun y => C' • (·.ord (f.a / 5) (𝓢.old (𝓜.act (x.frobenius ^ j).1 f.B)) ((𝓢.cm y).x (𝓢.old (𝓜.act (x.frobenius ^ j).1 f.B)))), o,
      fun y m y' m' ne => inf_eq_zero_iff.2 fun w z' => by_contra fun z => ?_, fun y m => ?_⟩
    · obtain ⟨a, p, q, rfl⟩ := sub (mem m)
      obtain ⟨b, p', q', rfl⟩ := sub (mem m')
      obtain ⟨g, k, e⟩ := h a b q q' p p'
        ((Count.excess_lt_add_of_ord_ne_zero (right_ne_zero_of_smul (a := C') z) (right_ne_zero_of_smul (a := C') z')).le.trans_eq (by ring))
      exact far m m' ne g k e
    obtain ⟨a, p, rfl, rfl⟩ := sub (mem m)
    have := between a.count (by rw [(tr 𝓜).one_apply]; exact near _ p)
    refine ⟨((Order.test ?_).mono (Finsupp.single_mono (Real.toNNReal_le_one.2 ((excess_le_rk₂ ..).trans (rk_le_one _))))).smul C',
      fun w => le_of_not_gt fun lt => lt.not_ge (this w lt.ne_bot).1, fun w z => (this w z).2⟩
    simpa [excess_of_ge₂] using (div_le_self (b := 5) pos.le (by norm_num)).trans f.le_excess_top
  have exp : Z.exp (x.frobenius ^ n).1.1.1 = (thickness x n : ℝ)⁻¹ := by rw [x.exp_frobenius]; simp [thickness]
  have τ₀ : (0 : ℝ) < thickness x n := thickness_pos n
  refine ⟨t, mem, card, ?_, ?_⟩
  · specialize iso 0
    simp only [zpow_zero, mul_one, 𝓢.act.one_apply] at iso
    refine ⟨_, _, ((((D₁ _).add (D₂ _)).smul C).smul _).mono ?_, ((D₃ _).finite.smul _).smul _,
      isolated_smul (iso fun a b _ _ _ _ l => (apart a.ordinary b.ordinary l).imp fun _ => .imp_left .inl) (thickness x n)⟩
    have one : Z.exp (1 : Separation.Tubes.centre W).1.1.1 ≤ (thickness x n : ℝ)⁻¹ :=
      Z.exp_one.trans_le ((one_le_inv₀ τ₀).2 (by simpa using thickness_le (x := x) n.zero_le))
    grw [exp, one]; exact le_of_eq (by field_simp)
  · specialize iso (-n)
    simp only [zpow_neg, zpow_natCast, mul_inv_cancel, smul_add] at iso
    rw [← inv_pow x.Φ, ← contraction_eq] at iso
    refine ⟨_, _, ((D₂ _).smul C).mono ?_, (D₃ _).finite.smul _, iso fun a b p q m m' l => ?_⟩
    · rw [show Z.exp (x.frobenius ^ n)⁻¹.1.1.1 = thickness x n from (Z.exp_inv _).trans (inv_eq_iff_eq_inv.2 exp)]
      linear_combination (C * thickness x n : ℝ) * p₁.le
    have value (a : Periodic x.s x.𝒟.emb) (e : a.n = n) :
        (𝓢.cm a.y).x (𝓢.act (contraction x ^ n) (𝓢.old f.B)) = (𝓢.cm (G.toGt a.γ⁻¹ • a.y)).x (𝓢.old f.B) := by
      rw [← congruence reg a.ordinary _ (3 * n), contraction_mul, ← a.slope_smul, (Setting.regular_baseChange reg).cm_smul (.of_ordinary a.ordinary), e]; rfl
    rw [value a p, value b q] at l
    obtain ⟨g, k, e⟩ := apart (a.move (inv_mem a.levi)).ordinary (b.move (inv_mem b.levi)).ordinary l
    refine ⟨_, .inr (Set.mul_mem_mul (Set.mul_mem_mul m' k) (Set.inv_mem_inv.2 m)), ?_⟩
    simpa only [Periodic.move_y, map_mul, map_inv, mul_smul, eq_inv_smul_iff] using e

omit [Datum] in
theorem isGauss_move {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {H : Type} [Group H] [TopologicalSpace H] {ρ : Translations k H} {U : Set H} {A}
    {ζ : B.Pt} (h : IsGauss ρ A δ U ζ) {u : H} (m : ∀ v ∈ U, u * v * u⁻¹ ∈ U) (fix : ρ.toAction u⁻¹ A = A) : IsGauss ρ A δ U (ζ.move ρ u) := by
  intro z e w w' gap le
  obtain ⟨v, k, same⟩ := h (z.move ρ u⁻¹) (by rw [Pt.type_move_eq, e, Pt.type_move_eq, ← onType_mul, inv_mul_cancel, onType_one])
    { κ := w.κ, j := w.j, x := (w.move ρ u⁻¹).x, const c := ((w.move ρ _).const c).trans (congrArg (fun X => w.j (z.x X)) (ρ.const _ c).symm) }
    (w'.move ρ u⁻¹) (by rw [← fix] at gap; exact gap) fun t => le (ρ.toAction u⁻¹ t.1, t.2)
  refine ⟨_, m v k, ?_⟩
  simpa only [Pt.type_move_eq, ← onType_mul, mul_inv_cancel, inv_mul_cancel_right, onType_one] using congrArg (ρ.onType u) same

theorem eventually_limit (k : Kernel R) (sep : 𝓜.Separated) (n : N ≠ 0) (level : ∀ u ∈ G.level N, 𝓜.v.act (G.toGt u) k.B = k.B) (lt : δ < k.a / 2) :
    ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V) (ζ : 𝓢.B.Pt), IsUnique N 𝓢.ρ (𝓢.old k.B) δ ζ → ∃ ℓ : 𝓢.Limit,
      (∃ u ∈ G.level N, ℓ.ζ = ζ.move 𝓢.ρ (G.toGt u)) ∧ IsGauss 𝓢.ρ (𝓢.old k.B) δ (levelSet N) ℓ.ζ ∧ Steady (Filter.map 𝓢.cm ℓ.𝒰) (𝓢.old k.B) δ ∧
        ∃ (g : _) (A : 𝓜.Fn.Sub Unit),
          ℓ.ζ.x (𝓢.ρ.toAction (G.toGt (x.s.sl g)) (𝓢.old (𝓜.act x.S A))) ≠ ℓ.ζ.x (𝓢.ρ.toAction (G.toGt (x.s.sl g)) (𝓢.old A)) := by
  have := (Function.LeftInverse.isClosedEmbedding G.realPart_real G.continuous_realPart G.continuous_real).locallyCompactSpace
  obtain ⟨V, v, near, c⟩ := local_compact_nhds ((G.isOpenEmbedding_toGt.continuous.comp G.continuous_real).tendsto' 1 1 (by simp)
    (Count.eventually_dist_tr k.B (div_pos k.pos (by norm_num : (0 : ℝ) < 100))))
  have cpt := (c.image G.continuous_real).mul (G.isCompact_level (N := N))
  obtain ⟨δ', X, fine⟩ := exists_fine k sep cpt <| by
    rintro _ ⟨_, ⟨r, a, rfl⟩, u, m, rfl⟩
    dsimp only; rw [← (commute_real m r).eq, map_mul, (tr 𝓜).mul_apply, Count.tr_eq (G.toGt u), level u m]; exact near a
  filter_upwards [fine, eventually_unit n, eventually_steady k sep cpt lt] with x fine unit steady 𝓢 M ζ unique
  have h := Inputs.mk (fine 𝓢 M) unit cpt (fun γ m => ?_) (fun _ ⟨_, ⟨r, _, e⟩, u, m, k⟩ => ⟨r, u, m, e ▸ k⟩) (steady 𝓢 M) unique
  · obtain ⟨𝒰, l, u, m, t, mem, stab⟩ := h.exists_limit M
    refine ⟨⟨𝒰, most_ordinary.filter_mono l, _, t, 𝓢.hasPackings, fun {z} le => ?_, fun p => (stab _).1 p _⟩, ⟨u, m, rfl⟩,
      isGauss_move unique.gauss (by rintro _ ⟨v, k, rfl⟩; exact ⟨_, mul_mem (mul_mem m k) (inv_mem m), rfl⟩) (by rw [𝓢.toAction_baseChange_eq_baseChange_act, ← map_inv, level _ (inv_mem m)]),
      fun t ε e => (h.steady t ε e).filter_mono (map_mono l), h.exists_ne mem⟩
    have := unique.maximal (z := z.move 𝓢.ρ (G.toGt u)⁻¹) fun t =>
      (congrArg (fun X => ζ.type (X, t.2)) (by rw [← 𝓢.ρ.mul_apply, inv_mul_cancel, 𝓢.ρ.one_apply] :
        t.1 = 𝓢.ρ.toAction (G.toGt u) (𝓢.ρ.toAction (G.toGt u)⁻¹ t.1))).trans_le (le (𝓢.ρ.toAction (G.toGt u)⁻¹ t.1, t.2))
    rw [Pt.type_move_eq, ← this, Pt.type_move_eq, ← onType_mul, mul_inv_cancel, onType_one]
  · filter_upwards [((continuous_mul_const γ⁻¹).tendsto' γ 1 (mul_inv_cancel γ)).eventually
      ((G.eventually_level n).and (G.continuous_realPart.tendsto' 1 1 (map_one _) v))] with g h
    exact ⟨_, ⟨_, h.2, rfl⟩, _, mul_mem h.1 m, by dsimp only; group⟩

end SteinbergRankThree.Gauss.Parabolic
