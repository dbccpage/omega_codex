import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Pairing

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ κ' : Type} [Leaf P] {α : Type*} {𝕜 𝕜' : Coef}
  {R R' : ℕ} {t u : ℝ} {a b : Bop K} {z : P}

omit [Datum] in
theorem exists_finset_of_sequences {X : Type*} [Countable α] {D : X → Prop} (d : ∃ x, D x) {C : α → σ → X → Prop} {Q : σ → X → Prop}
    (h : ∀ x : σ → X, (∀ i, D (x i)) → (∀ n, ∀ᶠ i in σ.𝒰, C n i (x i)) → ∀ᶠ i in σ.𝒰, Q i (x i)) :
    ∃ E : Finset α, ∀ᶠ i in σ.𝒰, ∀ x, D x → (∀ n ∈ E, C n i x) → Q i x := by
  by_contra! k
  obtain ⟨E, m, e⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset α)
  obtain ⟨n, l, k⟩ := σ.exists_slow fun n => k (E n)
  have := nonempty_subtype.2 d
  obtain ⟨x, k⟩ := (k.mono fun _ ⟨x, d, h⟩ => ⟨⟨x, d⟩, h⟩ : ∀ᶠ i in σ.𝒰, ∃ x : Subtype D, (∀ j ∈ E (n i), C j i x) ∧ ¬Q i x).choice
  obtain ⟨i, a, b⟩ := (k.and (h (x ·) (fun i => (x i).2) fun j =>
    (k.and ((e.comp l).eventually_ge_atTop {j})).mono fun _ h => h.1.1 j (by simpa using h.2))).exists
  exact a.2 b

namespace Jets

variable {J : Jets K P} {A B : σ → (P → Cl) → P → Cl} {f g : σ → P → Cl} {X : Type} {𝔉 : Filter (σ × X)} {p : J.Pairing 𝔉} {F : σ × X → P → Cl}

variable (J) in
theorem jetMap_oper (h : IsOper A) : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → ∀ z, J.jetMap i z (A i f) = J.jet i z (A i f) :=
  let ⟨_, h⟩ := h.linear; h.mono fun i h _ _ a => J.jetMap_eq ((h _ le_sup_left).isFn (a.mono le_sup_right)) i

theorem Pairing.Like.limit {s} (h : p.Like F s) (o : IsOper A) (T : ∀ z, J.Approx z A) :
    (∀ z, Tendsto ((T z).value s) atTop (𝓝 (limUnder atTop ((T z).value s)))) ∧ p.Like (fun x => A x.1 (F x)) fun z => limUnder atTop ((T z).value s) := by
  choose a l r using fun z => p.exists_limit (T z) h.bounded fun y _ => h.rel y
  simp only [(l _).limUnder_eq]
  obtain ⟨⟨𝕜, b⟩, 𝕜', k⟩ := And.intro h.bounded o.linear
  refine ⟨l, ⟨𝕜 ⊔ 𝕜', fun R => ?_⟩, r⟩
  obtain ⟨R', c, w⟩ := o.bound R
  obtain ⟨t, b⟩ := b R'
  exact ⟨c + t, (b.and (p.pull (w.and k))).mono fun x ⟨b, w, k⟩ => ⟨(k _ le_sup_right).isFn (b.1.mono le_sup_left), size_add c t x.1 ▸ w _ _ _ b⟩⟩

private theorem Takes.tendsto {s s'} (h : J.Takes A s s') (o : IsOper A) (T : J.Approx z A) : Tendsto (T.value s) atTop (𝓝 (s' z)) := by
  obtain ⟨𝕜, h⟩ := h
  obtain ⟨t, h⟩ := h T.R
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_)
    (tendsto_ell_rpow.comp (tendsto_atBot_add_const_left _ t tendsto_neg_atTop_atBot)))
  let e (y : Option P) : Fin 2 × P := y.elim (1, z) (0, ·)
  have := (Spanned.comp h e (.of_forall fun _ _ => Set.mem_image_of_mem (· ∘ e))).size_le (A := (T.S u).insertNone)
    (q := (Option.elim · (fun _ => 1) fun y i => -T.q u y i)) (t := t - u) (by rintro (_ | y) _; exacts [.one, (T.ord u y).neg]) 1 <| by
      filter_upwards [T.le u 𝕜 t, J.jetMap_oper o] with i l k; rintro _ ⟨_, ⟨_, ⟨f, m, rfl⟩, rfl⟩, rfl⟩
      simpa [e, neg_mulVec, sub_eq_add_neg, k _ _ m.1, J.test_eq m.1] using l f m
  rw [norm_sub_rev]; simpa [e, J.chart_one, sub_eq_add_neg, Approx.value] using this

theorem takes_app (h : IsOper A) (s : J.Fun) : J.Takes A s (J.app A s) := by
  have T (z : P) := (J.nonempty_approx h z).some
  have (s : J.Fun) : ∃ s' : J.Fun, J.Takes A s s' := by
    obtain ⟨𝔉, p, k, b⟩ := s.exists_pairing
    have l := (k.limit h T).2
    exact ⟨.mk _ l.exists_bdd, ⊥, fun R => (s.exists_bdd _).imp fun t m =>
      p.lies (F := fun k x => ![x.2, A x.1 x.2] k) (Fin.forall_fin_two.2 ⟨k, l⟩) ((b R t m).mono fun x m => ⟨_, m, rfl⟩)⟩
  choose Φ k using this
  have l (s z) := Takes.tendsto (k s) h (T z)
  revert s; rw [app]
  refine Classical.epsilon_spec (p := fun Φ : J.End => ∀ s : J.Fun, J.Takes A s (Φ s))
    ⟨⟨⟨Φ, fun s s' => Fun.ext fun z => tendsto_nhds_unique (l _ z) (((l s z).add (l s' z)).congr fun u => ?_)⟩,
      fun a s => Fun.ext fun z => tendsto_nhds_unique (l _ z) (((l s z).mul_const a.unop).congr fun u => ?_)⟩, k⟩
  · simp [Approx.value, mul_add, Finset.sum_add_distrib]
  · simp [Approx.value, Finset.sum_mul, mul_assoc]

theorem Approx.tendsto (T : J.Approx z A) (h : IsOper A) (s : J.Fun) : Tendsto (T.value s) atTop (𝓝 (J.app A s z)) := (takes_app h s).tendsto h T

variable {s : J.Fun}

theorem Takes.app_eq {s' : P → Bop K} (k : J.Takes A s s') (h : IsOper A) : ⇑(J.app A s) = s' :=
  funext fun z => let ⟨T⟩ := J.nonempty_approx h z; tendsto_nhds_unique (T.tendsto h s) (k.tendsto h T)

protected theorem Pairing.Like.app (h : p.Like F s) (o : IsOper A) : p.Like (fun x => A x.1 (F x)) (J.app A s) := by
  have T (z : P) := (J.nonempty_approx o z).some
  simpa only [((T _).tendsto o s).limUnder_eq] using (h.limit o T).2

theorem Off.commute_app (o : J.Off a) (h : IsOper A) : Commute (J.left a) (J.app A) := LinearMap.ext fun s => Fun.ext fun z => by
  obtain ⟨T⟩ := J.nonempty_approx h z
  exact (o.left_apply ..).trans (tendsto_nhds_unique ((T.tendsto h s).const_mul a)
    ((T.tendsto h (J.left a s)).congr fun u => by simp only [Approx.value, o.left_apply, o.mul_test]))

theorem Bdd.lies_app {A : κ → σ → (P → Cl) → P → Cl} (b : J.Bdd (R + 1) t s) (h : ∀ k, IsOper (A k)) :
    J.Lies (fun i => (fun f k => A k i f) '' Sec ⊥ (region P R) fun _ => size t i) fun k => J.app (A k) s :=
  let ⟨_, p, k, l⟩ := s.exists_pairing; p.lies (fun n => k.app (h n)) ((l R t b).mono fun _ m => ⟨_, m, rfl⟩)

variable (J) in
theorem exists_bdd_app (h : IsOper A) (R) : ∃ R' c, ∀ (s : J.Fun) t, J.Bdd R' t s → J.Bdd R (t + c) (J.app A s) := by
  obtain ⟨R', c, w⟩ := h.bound R
  refine ⟨R' + 1, c, fun s t b => ?_⟩
  obtain ⟨_, p, k, l⟩ := s.exists_pairing
  exact (k.app h).bdd (((l R' t b).and (p.pull w)).mono fun x m => by rw [add_comm, size_add]; exact m.2 _ _ _ m.1)

variable (J) in
theorem exists_test (h : IsOper A) (z : P) : ∃ R, ∀ u : ℝ, ∃ (S : Finset P) (q : P → ∀ i, Matrix (J.Idx i) (J.Idx i) Cl), (∀ y, Ordinary (q y)) ∧
    (∀ 𝕜 t, ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P R) fun _ => size t i, ‖J.jet i z (A i f) - ∑ y ∈ S, q y i *ᵥ J.jet i y f‖₊ ≤ size (t - u) i) ∧
    ∀ (s : J.Fun) t, J.Bdd R t s → ‖J.app A s z - ∑ y ∈ S, ordOp K J.chart (q y) * s y‖ ≤ (ℓ : ℝ) ^ (t - u) := by
  obtain ⟨T⟩ := J.nonempty_approx h z
  refine ⟨T.R + 1, fun u => ⟨T.S u, T.q u, T.ord u, fun 𝕜 t => ?_, fun s t b => ?_⟩⟩
  · filter_upwards [T.le u 𝕜 t, J.jetMap_oper h] with i l k f m
    rw [← k _ _ m.1, ← J.test_eq m.1]; exact l f (Sec_mono (region_mono T.R.le_succ) (by simp) m)
  · obtain ⟨_, p, k, l⟩ := s.exists_pairing
    exact p.near ((k.app h).rel z) (p.rel_value T (fun y _ => k.rel y) u) (((l _ t b).and (p.pull (T.le u ⊥ t))).mono fun _ m => m.2 _ m.1)

theorem app_apply (h : IsOper A) {y : P} {q : ∀ i, Matrix (J.Idx i) (J.Idx i) Cl} (o : Ordinary q)
    (e : ∀ᶠ i in σ.𝒰, ∀ f, IsFn ⊥ f → J.jet i z (A i f) = q i *ᵥ J.jet i y f) (s : J.Fun) : J.app A s z = ordOp K J.chart q * s y := by
  obtain ⟨_, p, k, l⟩ := s.exists_pairing
  obtain ⟨u, b⟩ := s.exists_bdd 1
  refine sub_eq_zero.1 (eq_zero_of_forall_rpow fun t => p.near ((k.app h).rel z) (p.mul (k.rel y) o) ?_)
  filter_upwards [l 0 u b, p.pull e, p.pull (J.jetMap_oper h)] with x m e k
  simp [k _ _ m.1, e _ m.1, J.jetMap_eq m.1]

theorem app_eq_of_null (h : IsOper A) (k : IsOper B) (e : ∀ f : σ → P → Cl, IsMult f → (∀ i, IsFn ⊥ (f i)) → IsNull fun i => A i (f i) - B i (f i)) :
    J.app A = J.app B := LinearMap.ext fun s => by
  obtain ⟨_, p, w, l⟩ := s.exists_pairing
  choose u b using fun R => s.exists_bdd (R + 1)
  refine DFunLike.ext' ((w.app h).eq_of_null (w.app k) fun R t => ?_)
  obtain ⟨E, c⟩ := exists_finset_of_sequences ⟨_, isFn_zero (P := P) (𝕜 := ⊥)⟩ (C := fun R (i : σ) f => f ∈ Sec ⊥ (region P R) fun _ => size (u R) i)
    (Q := fun i f => ∀ z ∈ region P R, ‖A i f z - B i f z‖₊ ≤ size t i)
    fun f a c => e f ⟨⟨⊥, .of_forall a⟩, fun R => ⟨_, (c R).mono fun _ m => m.2⟩⟩ a R t
  filter_upwards [p.pull c, E.eventually_all.2 fun R _ => l R _ (b R), l 0 _ (b 0)] with x c m a using c _ a.1 m

theorem app_congr (h : IsOper A) (k : IsOper B) (e : ∀ᶠ i in σ.𝒰, ∀ f, IsFn ⊥ f → A i f = B i f) : J.app A = J.app B :=
  app_eq_of_null h k fun f _ a _ _ => e.mono fun i e => by simp [e _ (a i)]

private theorem app_eq (h : IsOper A) {Φ : J.End} (k : ∀ (s : J.Fun) 𝔉 (p : J.Pairing 𝔉), p.Like (·.2) s → p.Like (fun x => A x.1 x.2) (Φ s)) : J.app A = Φ :=
  LinearMap.ext fun s => let ⟨_, p, w, _⟩ := s.exists_pairing; (w.app h).unique (k s _ p w)

@[simp] theorem app_id : J.app (fun _ f => f) = 1 := app_eq .id fun _ _ _ => id
@[simp] theorem app_zero : J.app (fun _ _ => 0) = 0 := app_eq .zero fun _ _ _ _ => .zero

theorem app_add (h : IsOper A) (k : IsOper B) : J.app (fun i f => A i f + B i f) = J.app A + J.app B :=
  app_eq (h.add k) fun _ _ _ w => (w.app h).add (w.app k)

theorem app_sub (h : IsOper A) (k : IsOper B) : J.app (fun i f => A i f - B i f) = J.app A - J.app B :=
  app_eq (h.sub k) fun _ _ _ w => (w.app h).sub (w.app k)

theorem app_neg (h : IsOper A) : J.app (fun i f => -A i f) = -J.app A := app_eq h.neg fun _ _ _ w => (w.app h).neg

theorem app_sum {F : Finset α} {A : α → σ → (P → Cl) → P → Cl} (h : ∀ n ∈ F, IsOper (A n)) :
    J.app (fun i f => ∑ n ∈ F, A n i f) = ∑ n ∈ F, J.app (A n) := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons n F _ ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.sum_cons]; rw [app_add h.1 (by simpa only [Finset.sum_fn] using IsOper.sum h.2), ih h.2]

theorem app_comp (h : IsOper A) (k : IsOper B) : J.app (fun i f => A i (B i f)) = J.app A * J.app B :=
  app_eq (h.comp k) fun _ _ _ w => (w.app k).app h

@[simp] theorem mul_one' : J.mul (fun _ => 1) = 1 := by simp [mul]
@[simp] theorem mul_zero' : J.mul (fun _ => 0) = 0 := by simp [mul]

theorem mul_mul (h : IsMult f) (k : IsMult g) : J.mul (fun i => f i * g i) = J.mul f * J.mul g := by
  simp only [mul, ← app_comp h.isOper k.isOper, mul_assoc]

theorem mul_add' (h : IsMult f) (k : IsMult g) : J.mul (fun i => f i + g i) = J.mul f + J.mul g := by simp only [mul, ← app_add h.isOper k.isOper, add_mul]
theorem mul_sub' (h : IsMult f) (k : IsMult g) : J.mul (fun i => f i - g i) = J.mul f - J.mul g := by simp only [mul, ← app_sub h.isOper k.isOper, sub_mul]
theorem commute_mul (h : IsMult f) (k : IsMult g) : Commute (J.mul f) (J.mul g) := (mul_mul h k).symm.trans (by simpa only [mul_comm] using mul_mul k h)

theorem mul_eq_of_null (h : IsMult f) (k : IsMult g) (e : IsNull fun i => f i - g i) : J.mul f = J.mul g :=
  app_eq_of_null h.isOper k.isOper fun _ m _ => by simp only [← sub_mul]; exact e.mul_right m

theorem mul_congr (h : IsMult f) (e : ∀ᶠ i in σ.𝒰, f i = g i) : J.mul f = J.mul g :=
  app_congr h.isOper (h.congr e).isOper (e.mono fun _ e _ _ => by rw [e])

theorem _root_.SteinbergRankThree.OrdScalar.toIsMult {c : σ → Cl} (h : OrdScalar c) : IsMult fun i (_ : P) => c i := by
  obtain ⟨⟨C, b⟩, 𝕜, k⟩ := h
  refine ⟨⟨𝕜, k.mono fun _ => isFn_const⟩, fun _ => ⟨C / Real.log ℓ, b.mono fun i b _ _ => ?_⟩⟩
  rwa [← NNReal.coe_le_coe, size_eq_exp, mul_div_cancel₀ _ (Real.log_pos one_lt_ell_real).ne']

theorem mul_const {c : σ → Cl} (h : OrdScalar c) (s : J.Fun) : J.mul (fun i _ => c i) s = op (scalarOp K c) • s := Fun.ext fun z => by
  rw [mul, app_apply (y := z) h.toIsMult.isOper (Ordinary.one.smul h), ordOp_smul _ h, J.chart_one, mul_one]
  · exact commute_scalarOp ..
  · filter_upwards [J.jetMap_oper h.toIsMult.isOper] with i k f a
    rw [← k _ _ a, J.jet_eq a, smul_mulVec, one_mulVec]; exact map_smul _ (c i) f

theorem mul_pow_exponent_eq_dilate_smul (p : 0 ≤ t) (s : J.Fun) : J.mul (fun i _ => (ℓ : Cl) ^ expo t i) s = op (dilate K (-t)) • s := by
  simp [mul_const (ordScalar_pow_exponent ..), dilate, exponent_eq_zero_of_nonpos (neg_nonpos.2 p)]

end Jets

end SteinbergRankThree.Lam
