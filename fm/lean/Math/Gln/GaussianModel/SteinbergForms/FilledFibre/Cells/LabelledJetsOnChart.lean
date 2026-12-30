import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.ConstantBounds
import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Copies

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField ordOp Ordinary)
open SteinbergRankThree.Bop hiding power
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n m : ℕ} {Γ G ι : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] [Fintype ι] {L : Setting K n Γ G} {s : Leaf.Stage} {P : Set (Pt n)} {Z : ι → Pt n → Cl} {u₀ : ι → ℝ}
  {F F' : σ → Finset (ι →₀ ℕ)} {Y Y' : Set G} {S T : Set Site} {v v' : ℝ}

variable (Z u₀) in
def Grows (F : σ → Finset (ι →₀ ℕ)) (V : Set (Pt n)) (w : Pt n → ℝ≥0) : Prop :=
  ∀ i, ∀ J ∈ F i, ∀ z ∈ V, power (fun a => ‖Z a z‖ * (ℓ : ℝ) ^ u₀ a) J ≤ w z ^ σ.N i

variable (s P Z u₀ F F') in
open Classical in
structure Dual (B : σ → Type) (m : ℕ) where
  q : ∀ i, (Pt n → Cl) → B i → Cl
  e : ∀ i, B i → Pt n → Cl
  (all low : ∀ i, Set (B i))
  le : low ≤ all
  card : ∀ᶠ i in σ.𝒰, (all i).ncard = m * (F i).card ∧ (low i).ncard = m * (F' i).card
  test : IsTest s q
  row : IsRow s e
  indicator (i f) : (all i).indicator (q i f) = q i f
  poly (i x) : e i x ∈ s.polys n
  dual : ∀ᶠ i in σ.𝒰, ∀ x y, q i (e i y) x = if x = y ∧ x ∈ all i then 1 else 0
  grows : ∃ c, ∀ V w i x, ∀ z ∈ V, (Grows Z u₀ F V w → ‖e i x z‖ ≤ c * w z ^ σ.N i) ∧
    (Grows Z u₀ F' V w → ‖(low i).indicator (e i) x z‖ ≤ c * w z ^ σ.N i)
  bound : ∀ᶠ i in σ.𝒰, ∀ f, (∀ z ∈ depths P Z u₀, ‖f z‖₊ ≤ 1) → ∀ x, ‖q i f x‖₊ ≤ 1
  cauchy {u} : 0 ≤ u → ∃ κ, ∀ᶠ i in σ.𝒰, ∀ f t g, s.Analytic P f → Val (depths P Z u) t f → (∀ J ∈ F' i, wt u J - wt u₀ J ≤ g) →
    ∀ x, ‖(low i).indicator (q i f) x‖ ≤ (ℓ : ℝ) ^ (g + κ - t)
  taylor {u₁ u₂} : 0 ≤ u₁ → 0 ≤ u₂ → ∃ κ, ∀ᶠ i in σ.𝒰, ∀ f u t t₁ t₂, s.Analytic P f → Val (depths P Z u₁) t₁ f → Val (depths P Z u₂) t₂ f →
    (∀ J ∉ F i, t ≤ t₁ + wt u J - wt u₁ J ∨ t ≤ t₂ + wt u J - wt u₂ J) → ∀ [Fintype (B i)], Val (depths P Z u) (t - κ) (f - ∑ x, q i f x • e i x)

variable (F F' v v') in
structure Shapes (d : ℕ) : Prop where
  lower (i) : IsLowerSet (F i : Set (ι →₀ ℕ))
  lower' (i) : IsLowerSet (F' i : Set (ι →₀ ℕ))
  subset (i) : F' i ⊆ F i
  bdd : ∃ A : ℕ, ∀ i, ∀ J ∈ F i, ∀ a, J a ≤ A * σ.N i
  tendsto : Tendsto (fun i : σ => ((F i).card / σ.N i ^ d : ℝ)) σ.𝒰 (𝓝 v)
  tendsto' : Tendsto (fun i : σ => ((F' i).card / σ.N i ^ d : ℝ)) σ.𝒰 (𝓝 v')

theorem Split.nonempty_dual [NeZero n] (X : Split s P Z m) (p : 0 < m) (o : 0 ≤ u₀) {d} (h : Shapes F F' v v' d) {B : σ → Type} [∀ i, Fintype (B i)]
    (big : ∀ᶠ i in σ.𝒰, m * (F i).card ≤ Fintype.card (B i)) : Nonempty (Dual s P Z u₀ F F' B m) := by
  classical
  have : Nonempty X.ν := not_isEmpty_iff.1 fun _ => p.ne' (by simpa using X.split.trace.symm)
  obtain ⟨κ, c, κ₀⟩ := ((X.eventually_cauchy o).and (eventually_ge_atTop 0)).exists
  choose d r d₁ d₂ using fun J => show ∃ d ∈ s.1, ‖d‖ ≤ (ℓ : ℝ) ^ (-(wt u₀ J + 2 * κ)) ∧ (ℓ : ℝ) ^ (-(wt u₀ J + 2 * κ + 1)) ≤ ‖d‖ from
    ⟨ℓ ^ ⌈wt u₀ J + 2 * κ⌉, zpow_mem (natCast_mem ..) _, by
      simp only [norm_zpow, Local.norm_p, ← Real.rpow_intCast, ← Real.rpow_neg_eq_inv_rpow, p_rpow_le, neg_le_neg_iff]
      exact ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le⟩⟩
  have b (i) := (X.nonempty_basis r (fun J => norm_pos_iff.1 ((p_rpow_pos _).trans_le (d₂ J))) (h.lower i) (h.lower' i) (h.subset i)).some
  choose A π maps bij using fun i => show ∃ (A : Set (B i)) (π : B i → X.JetIndex₂), MapsTo π A (b i).all ∧ (m * (F i).card ≤ Fintype.card (B i) → BijOn π A (b i).all) by
    by_cases l : m * (F i).card ≤ Fintype.card (B i); swap; · exact ⟨∅, Classical.arbitrary _, by simp [l, mapsTo_empty]⟩
    obtain ⟨A, -, e⟩ := Finset.exists_subset_card_eq l
    obtain ⟨π, k⟩ := A.finite_toSet.exists_bijOn_of_encard_eq (t := ((b i).all : Set X.JetIndex₂)) (by simp [e, (b i).card_all])
    exact ⟨A, π, k.mapsTo, fun _ => k⟩
  have T {u k f t} (c : X.Cauchy u k) (p : 0 ≤ k) (a : s.Analytic P f) (v : Val (depths P Z u) t f) (F x) :
      ‖X.test d F x f‖ ≤ (ℓ : ℝ) ^ (wt u x.2 - wt u₀ x.2 + 2 * (k - κ) - t) := by
    refine (norm_mul_le_of_le (d₁ _) (c (t := t - k) ?_ ?_ ..)).trans_eq (by rw [← Real.rpow_add p_pos]; ring_nf) <;> split
    exacts [a, a.sub (.of_polys (X.trunc_mem a _)), v.mono, c.sub_trunc p a v _]
  obtain ⟨q, test, E⟩ := exists_test (σ := σ) (fun _ => (ofStage s P).toSubmodule) (fun i f x => X.test d (F' i) (π i x) f) (isWide_below s (depths P Z u₀) 0) <|
    .of_forall fun i f (a : s.Analytic P f) => ⟨fun _ _ => funext fun _ => map_add .., fun _ _ => funext fun _ => map_smul .., fun x =>
      ⟨mul_mem (r _) (X.rational (by split; exacts [a, a.sub (.of_polys (X.trunc_mem a _))]) ..),
        fun m => NNReal.coe_le_coe.1 (by simpa using T c κ₀ a (val_iff.2 m) (F' i) (π i x))⟩⟩
  have poly (i x) : (A i).indicator ((b i).e ∘ π i) x ∈ s.polys n := by rw [indicator_apply]; split; exacts [((b i).mem _ (maps i ‹_›)).2, zero_mem _]
  have bdd {f} (m : f ∈ s.polys n) : ∀ᶠ C in atTop, ∀ z, ‖f z‖ ≤ C :=
    let ⟨C, k⟩ := (Stage.Analytic.of_polys (Y := univ) m).exists_le; (eventually_ge_atTop (C : ℝ)).mono fun _ l z => le_trans (k z trivial) l
  obtain ⟨C, β, z, C₁⟩ := ((eventually_all.2 fun a => bdd (X.β_mem a)).and ((eventually_all.2 fun a =>
    (tendsto_id.atTop_div_const (p_rpow_pos (u₀ a))).eventually (bdd (X.Z_mem a))).and (eventually_ge_atTop 1))).exists
  have gr {H V w} (g : Grows Z u₀ H V w) {i} {A' : Set (B i)} (l : ∀ x ∈ A', x ∈ A i ∧ ∀ J ∈ F i, ((π i x).2 ∈ F' i → J ∈ F' i) → J ∈ H i) (x z) (m : z ∈ V) :
      ‖A'.indicator ((b i).e ∘ π i) x z‖ ≤ C * (ℓ : ℝ) ^ (2 * κ + 1) * w z ^ σ.N i := by
    rw [indicator_apply]; split; swap; · simp only [Pi.zero_apply, norm_zero]; positivity
    refine (b i).le _ (maps i (l x ‹_›).1) z _ (by positivity) fun y j k => ?_
    grw [← g i _ ((l x ‹_›).2 _ j k) z m, X.norm_mon, power, power, β, ← d₂]
    have := power_rpow (-u₀) y.2
    simp only [power, Pi.neg_apply, neg_neg, mul_pow, Finset.prod_mul_distrib] at this ⊢
    simp only [this, show wt (-u₀) y.2 = -wt u₀ y.2 by simp [wt], add_assoc, Real.rpow_neg p_pos.le, Real.rpow_add p_pos (wt ..)]
    have := p_pos; apply le_of_eq; field_simp
  refine ⟨fun i f => (A i).indicator (q i f), fun i => (A i).indicator ((b i).e ∘ π i), A, fun i => {x ∈ A i | (π i x).2 ∈ F' i}, fun _ => sep_subset ..,
    big.mono fun i l => ?_, isTest_indicator test A, ⟨.of_forall fun i x => s.polynomials_le_functions (poly i x), ?_⟩, by simp, poly, ?_,
    ⟨_, fun V w i x z m => ⟨fun g => gr g (by simp +contextual) x z m, fun g => by rw [indicator_indicator]; exact gr g (by simp +contextual) x z m⟩⟩,
    E.mono fun i E f m x => ?_, fun p => ?_, fun p₁ p₂ => ?_⟩
  · rw [← (b i).card_all, ← (b i).card_low, ← ncard_coe_finset, ← ncard_coe_finset, Finset.coe_filter]
    exact ⟨(bij i l).ncard_eq, ((bij i l).inter_mapsTo (mapsTo_preimage _ {x : X.JetIndex₂ | x.2 ∈ F' i}) inter_subset_right).ncard_eq⟩
  · obtain ⟨a, k⟩ := h.bdd
    have g : Grows Z u₀ F univ fun _ => C.toNNReal ^ (a * Fintype.card ι) := fun i J j y _ => by
      grw [power, Finset.prod_le_prod₀ (g := fun _ => C ^ (a * σ.N i)) (fun _ _ => by positivity) fun b _ => by
        grw [(le_div_iff₀ (p_rpow_pos _)).1 (z b y)]; exact pow_le_pow_right₀ C₁ (k i J j b)]
      simp [zero_le_one.trans C₁, ← pow_mul, mul_right_comm]
    refine ⟨2 * C.toNNReal ^ (a * Fintype.card ι), (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp σ.tendsto_N).eventually_ge_atTop
      (C * (ℓ : ℝ) ^ (2 * κ + 1))).mono fun i l x z => NNReal.coe_le_coe.1 ((gr g (by simp +contextual) x z trivial).trans ?_)⟩
    grw [l]; simp [mul_pow]
  · filter_upwards [E, big] with i E l x y
    rw [E.1 _ (Stage.Analytic.of_polys (poly i y))]
    by_cases a : x ∈ A i; swap; · simp [a]
    by_cases k : y ∈ A i; swap; · simp [a, k, ne_of_mem_of_not_mem a k]
    simp [a, k, (b i).dual _ (maps i a) _ (maps i k), (bij i l).injOn.eq_iff a k]
  · rw [indicator_apply]; split; exacts [E.2 f (by simpa using m) x, by simp]
  · obtain ⟨k, c, k₀⟩ := ((X.eventually_cauchy p).and (eventually_ge_atTop 0)).exists
    refine ⟨2 * (k - κ), E.mono fun i E f t g a v l x => ?_⟩
    rw [indicator_apply]; split_ifs with j; swap; · simp [(p_rpow_pos _).le]
    rw [indicator_of_mem j.1, E.1 f a]; exact (T c k₀ a v ..).trans (p_rpow_le.2 (by linarith [l _ j.2]))
  obtain ⟨k, c₁, c₂, k₀⟩ := ((X.eventually_cauchy p₁).and ((X.eventually_cauchy p₂).and (eventually_ge_atTop 0))).exists
  refine ⟨2 * k, (E.and big).mono fun i ⟨E, l⟩ f u t t₁ t₂ a v₁ v₂ j _ => ?_⟩
  have a' := a.sub (.of_polys (X.trunc_mem a (F' i)))
  convert Split.val_rest (X := X) (t := t - 2 * k) (v := u) a' fun z m e J n => (j J n).elim (fun _ => c₁.term a' (c₁.sub_trunc k₀ a v₁ _) m e (by linarith))
    fun _ => c₂.term a' (c₂.sub_trunc k₀ a v₂ _) m e (by linarith) using 1
  rw [sub_sub, ← (b i).sum_eq a, E.1 f a, ← finsum_mem_coe_finset _ (b i).all, ← finsum_mem_eq_of_bijOn _ (bij i l) fun _ _ => rfl, finsum_mem_def, finsum_eq_sum_of_fintype]
  congr 2 with x : 1; by_cases m : x ∈ A i <;> simp [m]

variable (L s P Z u₀ F F' Y Y' T) in
structure Reader (μ μ' : ℝ) where
  read : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K
  (jets core : Bop K)
  lift : L.Fun
  proj_jets : IsProj jets
  proj_core : IsProj core
  on_jets : jets.On T
  on_core : core.On T
  on_lift : lift.On T
  on_read {S : Set Site} {φ : L.Fun} : T ⊆ S → φ.On S → (read φ).On S
  read_left {c : Bop K} (φ) : c.On Tᶜ → read (L.left c φ) = c * read φ
  jets_read (φ) : jets * read φ = read φ
  core_jets : core * jets = core
  jets_core : jets * core = core
  rank_jets : jets.rank = (L.cut s.2 Y).rank * μ
  rank_core : core.rank = (L.cut s.2 Y').rank * μ'
  read_lift : read lift = jets
  analytic (V) : lift.Analytic V
  lift_le {V w} : Grows Z u₀ F V w → lift.IsBoundedByPow univ V w
  core_le {V w} : Grows Z u₀ F' V w → (op core • lift).IsBoundedByPow univ V w
  deep {φ t} : Low φ Y (depths P Z u₀) t → Deep t (read φ)
  deep_core {φ : L.Fun} {u t g} : 0 ≤ u → (∀ i, ∀ J ∈ F' i, wt u J - wt u₀ J ≤ g * σ.N i) → φ.Analytic P → Low φ Y' (depths P Z u) t →
    Deep (t - g) (core * read φ)
  taylor {φ : L.Fun} {u u₁ u₂ t t₁ t₂} : 0 ≤ u₁ → 0 ≤ u₂ →
    (∀ i, ∀ J ∉ F i, (t - t₁) * σ.N i ≤ wt u J - wt u₁ J ∨ (t - t₂) * σ.N i ≤ wt u J - wt u₂ J) → φ.Analytic P →
    Low φ Y (depths P Z u₁) t₁ → Low φ Y (depths P Z u₂) t₂ → Low (φ - op (read φ) • lift) Y (depths P Z u) t
  core_only {W} (φ) : MeasurableSet W → Y' ⊆ W → core * read (L.only W φ) = core * read φ
  packed : ∃ (r e : _) (C : Copies r (L.cut s.2 Y) e) (q : _), C.On T ∧ IsTest s q ∧ read = Pack.read C q

omit [AdicField σ K] in
theorem exists_perm_on {α : Type} [Countable α] (a : α → Bop K) (c : S.Countable) (l : S ⊆ T) (i : (T \ S).Infinite) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ ∀ j, (g • a j).On T := by
  choose A k o using fun j => (a j).exists_on
  obtain ⟨g, f, s⟩ := SteinbergRankThree.Near.exists_perm_into c (countable_iUnion k) i
  exact ⟨g, f, fun j => ((o j).perm g).mono ((image_mono (subset_iUnion A j)).trans (s.trans (union_subset l .rfl)))⟩

theorem exists_copies_on {U : Bop K} {r : ℕ} (p : IsProj U) (o : U.On S) (c : S.Countable) (l : S ⊆ T) (i : (T \ S).Infinite) (k : r * U.rank ≤ 1) :
    ∃ (e : _) (C : Copies r U e), C.On T := by
  obtain ⟨e, -, q, k⟩ := exists_proj_rank (K := K) c (mul_nonneg r.cast_nonneg U.rank_nonneg) k
  obtain ⟨C⟩ := Copies.nonempty p q k
  obtain ⟨g, f, s⟩ := exists_perm_on (Sum.elim C.v C.w) c l i
  have u := o.fixed f
  exact ⟨_, ⟨(g • C.v ·), (g • C.w ·), fun b => (C.deep_v b).perm g, fun b => (C.deep_w b).perm g, fun b => by simpa [u] using congr(g • $(C.v_mul b)),
    fun b => by simpa [u] using congr(g • $(C.mul_w b)), fun a b => by simpa [u] using congr(g • $(C.w_mul_v a b)), rfl⟩,
    fun b => ⟨s (.inl b), s (.inr b)⟩⟩

theorem mem_rowGraph {f} (h : IsRow s f) : (f, L.ofRow s f) ∈ rowGraph L s := ⟨h, rfl⟩

theorem Split.nonempty_labelledJetData [NeZero n] (X : Split s P Z m) (p : 0 < m) (o : 0 ≤ u₀) (h : Shapes F F' v v' (2 * n - 1)) (l : L.level ≤ s.2)
    (y : MeasurableSet Y) (y' : MeasurableSet Y') (sub : Y' ⊆ Y) (t : L.sites ⊆ T) (room : (T \ L.sites).Infinite)
    (small : (m * v + 1) * (L.cut s.2 Y).rank ≤ 1) : Nonempty (Reader L s P Z u₀ F F' Y Y' T (m * v) (m * v')) := by
  have v₀ : 0 ≤ v := ge_of_tendsto' h.tendsto fun _ => by positivity
  obtain ⟨r, a, b⟩ : ∃ r : ℕ, m * v < r ∧ r ≤ m * v + 1 := ⟨⌊m * v⌋₊ + 1, by simpa using Nat.lt_floor_add_one _, by simpa using Nat.floor_le (by positivity)⟩
  obtain ⟨e, C, c⟩ := exists_copies_on (r := r) (isProj_cut y s.2) (on_cut.mono subset_union_left) L.countable t room (by grw [b, small]; exact rank_nonneg _)
  obtain ⟨D⟩ := X.nonempty_dual p o h (B := fun i => Fin r × L.Idx i) <| ((h.tendsto.const_mul _).eventually_le_const a).mono fun i k => by
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (mod_cast (σ.base_pos i).trans_le (σ.base_le i)) _)] at k
    simp only [Fintype.card_prod, Fintype.card_fin, L.card_idx]; exact_mod_cast k
  have span {φ : L.Fun} {W} (w : MeasurableSet W) (a : φ.Analytic P) :
      L.only W φ ∈ L.span s fun _ => (⟨(ofStage s P).toAddSubmonoid, fun c _ m => (Stage.Analytic.const c.2.1).mul m⟩ : Submodule s.1.int (Pt n → Cl)) := (a.only w).mem_span X.fixes
  have only {φ : L.Fun} {W V t} (w : MeasurableSet W) (k : Low φ W V t) : Low (L.only W φ) univ V t := (Fun.le_only w).2 (by simpa)
  refine ⟨Pack.read C D.q, Pack.proj C D.all Y, Pack.proj C D.low Y', Pack.row C D.e, Pack.isProj_proj C _ y y, Pack.isProj_proj C _ y y',
    Pack.on_proj C _ c t _, Pack.on_proj C _ c t _, Pack.on_row C _ c,
    fun k => Pack.on_read C _ (fun b => ⟨(c b).1.mono k, (c b).2.mono k⟩) (t.trans k), fun φ o => Pack.read_left C _ c t o φ,
    fun φ => by simp only [Pack.proj_read C _ y y l D.test, D.indicator, Pack.read_only C y],
    by rw [Pack.proj_mul_proj C _ _ y y' y, inf_eq_left.2 D.le, inter_eq_left.2 sub],
    by rw [Pack.proj_mul_proj C _ _ y y y', inf_eq_right.2 D.le, inter_eq_right.2 sub],
    tendsto_nhds_unique (Pack.tendsto_proj C _ y y .rfl) (((h.tendsto.const_mul _).const_mul _).congr' (D.card.mono fun i k => by simp [k, mul_div_assoc])),
    tendsto_nhds_unique (Pack.tendsto_proj C _ y y' sub) (((h.tendsto'.const_mul _).const_mul _).congr' (D.card.mono fun i k => by simp [k, mul_div_assoc])),
    Pack.read_row C _ y D.test D.row (by convert D.dual), fun V => ?_, fun g => ?_, fun g => ?_, fun {φ t} k => ?_, fun {φ u t g} p j a k => ?_,
    fun {φ u u₁ u₂ t t₁ t₂} p₁ p₂ j a k₁ k₂ => ?_, fun φ w k => ?_, r, e, C, _, c, D.test, rfl⟩
  · exact .sum fun b _ => (Fun.analytic_ofRow (isRow_comp D.row _) (.of_forall fun _ _ => .of_polys (D.poly _ _))).smul _
  · obtain ⟨c, k⟩ := D.grows
    exact .sum fun b _ => ((le_ofRow_mul (A := univ) (isRow_comp D.row _) c (.of_forall fun i _ z m => (k _ _ i _ z m).1 g)).smul _).mono (subset_univ _) .rfl
      fun _ _ => mul_le_of_le_one_left' (deep_zero_iff.1 (C.deep_w b))
  · obtain ⟨c, k⟩ := D.grows
    have z {W} : Deep 0 (L.cut s.2 W) := deep_zero_iff.2 norm_cut
    rw [Pack.proj_smul_row C _ D.row]
    exact .sum fun b _ => ((le_ofRow_mul (A := univ) (isRow_comp (isRow_indicator D.row D.low) _) c (.of_forall fun i _ z m => (k _ _ i _ z m).2 g)).smul _).mono
      (subset_univ _) .rfl fun _ _ => mul_le_of_le_one_left' (deep_zero_iff.1 (z.mul (z.mul (θ := 0) (C.deep_w b))))
  · rw [← Pack.read_only C y, Pack.read_apply]
    refine .sum fun b _ => (C.deep_v b).mul (t := t) (deep_iff_power.2 ?_)
    rw [read_only y]
    exact Fun.IsBoundedByPow.read (w := fun _ => 1) (Y := depths P Z u₀) (by simpa) y (X.fixes_depths _) (fixes_indicator (X.fixes_depths _) _) ⟨1, by simp⟩ l
      (isTest_comp D.test _) (D.bound.mono fun i k f _ m _ => k f (by simpa using m) _)
  · obtain ⟨κ, c⟩ := D.cauchy p
    refine deep_of_forall_lt fun t' o => ?_
    obtain ⟨t'', o₁, o₂⟩ := exists_between (lt_sub_iff_add_lt.1 o)
    rw [Pack.proj_read C _ y y' l D.test, Pack.read_apply]
    refine .sum fun b _ => (C.deep_v b).mul (t := t') (deep_iff_power.2 (norm_read_le ((only y' k).mem_inf (X.fixes_depths _) l o₂ (span y' a))
      (isTest_comp (isTest_indicator D.test D.low) _) ?_))
    filter_upwards [c, ((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop (sub_pos.2 o₁)).eventually_ge_atTop κ] with i c z f m _ x
    rw [negPower_pow, ← NNReal.coe_le_coe, power_coe]
    exact (c f _ _ m.1 (val_iff.2 m.2) (j i) _).trans (p_rpow_le.2 (by dsimp at z; linarith))
  · obtain ⟨κ, c⟩ := D.taylor p₁ p₂
    refine Low.of_forall_lt fun t' o => ?_
    suffices Low (L.only Y (L.only Y φ - op (Pack.read C D.q (L.only Y φ)) • Pack.row C D.e)) univ (depths P Z u) t' by
      rwa [map_sub, ← Module.End.mul_apply, ← only_inter y y, inter_self, Pack.read_only C y, ← map_sub, Low, Fun.le_only y, univ_inter] at this
    obtain ⟨J, _, f, x, k, E⟩ := mem_span_iff.1 ((only y k₂).mem_inf (X.fixes_depths _) l (sub_lt_self t₂ (sub_pos.2 o))
      ((only y k₁).mem_inf (X.fixes_depths _) l (sub_lt_self t₁ (sub_pos.2 o)) (span y a)))
    rw [E]; simp only [map_sum (Pack.read ..), map_smul, op_smul_eq_mul, Finset.op_sum, Finset.sum_smul, op_mul, mul_smul, ← Finset.sum_sub_distrib, ← smul_sub]
    rw [map_sum]; refine .sum fun z _ => ?_
    obtain ⟨R, M, N⟩ := k z
    rw [map_smul, ← zero_add t']; refine Low.mul_deep ?_ (deep_zero_iff.2 N)
    rw [Pack.read_smul_row C y D.test D.row R, map_sub, ← Module.End.mul_apply, ← only_inter y y, inter_self, ← map_sub, Low, Fun.le_only y]
    obtain ⟨B, bd⟩ := R.bdd
    obtain ⟨R', E⟩ := (rowGraph L s).sub_mem (mem_rowGraph R) (sum_mem (t := .univ) fun b _ => mem_rowGraph <|
      isRow_mul (isRow_comp D.row fun _ u => (b, u)) (ordinary_test (isTest_comp D.test fun _ u => (b, u)) R)
        (by filter_upwards [D.test.mem, R.mem, bd] with i a b c u v using a _ ⟨b v, _, c v⟩ _))
    simp only [Prod.snd_sub, Prod.snd_sum, Matrix.of_apply] at E R'
    rw [← E]; refine low_ofRow R' κ ((c.and M).mono fun i ⟨c, M⟩ x => ?_)
    simpa [Prod.fst_sum, Fintype.sum_prod_type] using c _ u (t' * σ.N i) _ _ (M x).1.1 (val_iff.2 (M x).1.2) (val_iff.2 (M x).2)
      fun J m => (j i J m).imp (fun _ => by linarith) fun _ => by linarith
  simp only [Pack.proj_read C _ y y' l D.test, ← Module.End.mul_apply, ← only_inter y' w, inter_eq_left.2 k]

namespace Reader
variable {μ μ' μ'' : ℝ} {F'' : σ → Finset (ι →₀ ℕ)} (R : Reader L s P Z u₀ F F' Y Y' T μ μ')

theorem rank_margin : (R.jets - R.core).rank = (L.cut s.2 Y).rank * μ - (L.cut s.2 Y').rank * μ' := by
  rw [← R.rank_jets, ← R.rank_core, eq_sub_iff_add_eq, ← rank_add_of_orthogonal, sub_add_cancel] <;>
    simp [sub_mul, mul_sub, R.proj_jets.idem, R.proj_core.idem, R.core_jets, R.jets_core]

theorem low_lift (W) : Low R.lift W (depths P Z u₀) 0 := Low.of_le (s := 0) (R.lift_le fun _ _ _ z m => by
  simpa [power] using Finset.prod_le_one₀ (fun _ _ => by positivity) fun a _ =>
    pow_le_one₀ (by positivity) (mul_le_of_le_mul_inv₀ zero_le_one (p_rpow_pos (u₀ a)).le (by simpa [Real.rpow_neg] using m.2 a))) (subset_univ _) .rfl

theorem core_eq (R' : Reader L s P Z u₀ F F'' Y Y' T μ μ'') (sub : Y' ⊆ Y) (o : 0 ≤ u₀) {u} (p : 0 ≤ u) {a b : ℝ} (l : a < b)
    (h : ∀ i, ∀ J ∈ F'' i, wt u J ≤ a * σ.N i) (k : ∀ i, ∀ J ∉ F i, b * σ.N i ≤ wt u J) {φ : L.Fun} (an : φ.Analytic P) :
    R'.core * R'.read R.lift * R.read φ = R'.core * R'.read φ := by
  obtain ⟨t, B⟩ : ∃ t, Low φ Y (depths P Z 0) t := by
    obtain ⟨C, h⟩ := φ.exists_le
    obtain ⟨k, l⟩ := (eventually_le_pow C).exists
    exact ⟨-k, h.mono (subset_univ _) (subset_univ _) fun _ _ => NNReal.coe_le_coe.1 (by simpa [power_coe])⟩
  refine (sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto (Local.tendsto_rpow_neg.comp
    (tendsto_atTop_add_const_left _ t (tendsto_id.atTop_mul_const (sub_pos.2 l)))) ((eventually_ge_atTop 0).mono fun c q => ?_)))).symm
  have e (J) : wt (c • u) J = c * wt u J := by simp [wt, Finset.mul_sum, mul_assoc]
  have z (J) : 0 ≤ wt u₀ J := Finset.sum_nonneg fun i _ => mul_nonneg (o i) (Nat.cast_nonneg _)
  refine ((R'.deep_core (g := c * a) (smul_nonneg q p) (fun i J m => by grw [e, h i J m, ← z, sub_zero, mul_assoc]) (an.sub ((R.analytic _).smul _))
    ((R.taylor (t := t + c * b) le_rfl le_rfl (fun i J m => .inl (by grw [e, ← k i J m]; simp [wt, mul_assoc])) an B B).of_le sub .rfl le_rfl)).mono
    (s := t + c * (b - a))).of_eq (by simp [mul_sub, mul_assoc])

end Reader
end SteinbergForms.Filling.Cells
