import Gln.GaussianModel.SteinbergRankThree.Adic.Place.AlgebraicSpan
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.FiniteExtension

noncomputable section

namespace SteinbergRankThree.Place
open Filter GaussianFoundations Maass Half Matrix Maass.Adic Adic.Scalars Module
open scoped Kronecker

variable [Datum] {σ : Scale} {ι : σ → Type} {k : Lin} [Tensor k]

theorem ordinary_pure {a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]} (h : Bounded a) (c : Cl) : Ordinary fun i => c • (a i).map (algebraMap ℚ_[ℓ] Cl) :=
  ⟨h.smul_map c, (Coef.eventually_mem c).exists.imp fun 𝕜 m => .of_forall fun _ _ _ => mul_mem m (𝕜.algebraMap_mem _)⟩

@[elab_as_elim] theorem ordinary_induction {P : ∀ a : ∀ i, Matrix (ι i) (ι i) Cl, Ordinary a → Prop}
    (pure : ∀ (c : Cl) (a : ∀ i, Matrix (ι i) (ι i) ℚ_[ℓ]) (h : Bounded a), P _ (ordinary_pure h c))
    (add : ∀ a b c h h' h'', (∀ᶠ i in σ.𝒰, c i = a i + b i) → P a h → P b h' → P c h'') {a} (h : Ordinary a) : P a h := by
  let b := Basis.ofVectorSpace ℚ_[ℓ] Cl
  obtain ⟨s, e⟩ := exists_sum h b
  have zero : P 0 .zero := add _ _ _ _ _ _ (by simp) (pure 0 _ .zero) (pure 0 _ .zero)
  obtain ⟨_, p⟩ := Finset.sum_induction (s := s) _ (fun a => ∃ h, P a h) (fun _ _ ⟨h, p⟩ ⟨h', q⟩ => ⟨h.add h', add _ _ _ _ _ _ (by simp) p q⟩) ⟨_, zero⟩
    fun j _ => ⟨_, pure (b j) _ (bounded_coord h (b.coord j))⟩
  exact add _ _ _ _ _ _ (by simpa using e) p zero

theorem exists_extend (𝒜 : Adic σ ℚ_[ℓ] k) (e : Cl →+* Scalars k) (lies : ∀ c, e (algebraMap ℚ_[ℓ] Cl c) = 𝒜.scalars bounded_scalar c) :
    ∃ _ : AdicAction σ k, ∀ {ι : σ → Type} (R : Chart ι) (c : Cl) {a}, Bounded a →
      (ordMap k R fun i => c • (a i).map (algebraMap ℚ_[ℓ] Cl)) = val (e c) * 𝒜.act (R.kernel a) := by
  obtain ⟨J, ⟨b⟩⟩ : ∃ J : Type, Nonempty (Basis J ℚ_[ℓ] Cl) := ⟨_, ⟨.ofVectorSpace ..⟩⟩
  obtain ⟨T, eq⟩ : ∃ T : (∀ i, σ.BasisConfiguration i → σ.BasisConfiguration i → Cl) → k.Map Unit Unit, ∀ {ι : σ → Type} (R : Chart ι) a,
      T (R.kernel a) = ∑ᶠ j, val (e (b j)) * 𝒜.act (R.kernel fun i => (a i).map (b.coord j)) :=
    ⟨fun a => ∑ᶠ j, val (e (b j)) * 𝒜.act fun i x y => b.coord j (a i x y), fun R a => by simp only [R.kernel_map a (fun _ => b.coord _) fun _ => map_zero _]⟩
  have congr {ι : σ → Type} (R : Chart ι) {a a'} (h : Ordinary a) (h' : Ordinary a') (l : ∀ᶠ i in σ.𝒰, a i = a' i) : T (R.kernel a) = T (R.kernel a') := by
    simp only [eq, fun j => 𝒜.act_congr R (bounded_coord h (b.coord j)) (bounded_coord h' (b.coord j)) (l.mono fun _ l => by rw [l])]
  have add {ι : σ → Type} (R : Chart ι) {a a' c} (h : Ordinary a) (h' : Ordinary a') (l : ∀ᶠ i in σ.𝒰, c i = a i + a' i) :
      T (R.kernel c) = T (R.kernel a) + T (R.kernel a') := by
    have fin {a} (h : Ordinary a) : (Function.support fun j => val (e (b j)) * 𝒜.act (R.kernel fun i => (a i).map (b.coord j))).Finite := by
      obtain ⟨s, m⟩ := exists_support h b
      refine s.finite_toSet.subset (Function.support_subset_iff'.2 fun j n => mul_eq_zero_of_right _ (𝒜.act_null R (NullMatrix.zero.congr (m.mono fun i m => ?_))))
      ext u v; exact (Finsupp.notMem_support_iff.1 fun k => n (m u v k)).symm
    rw [← congr R (h.add h') ((h.add h').congr (l.mono fun _ => .symm)) (l.mono fun _ => .symm), eq, eq, eq, ← finsum_add_distrib (fin h) (fin h')]
    simp only [Matrix.map_add _ (map_add _), 𝒜.act_add R (bounded_coord h _) (bounded_coord h' _), mul_add]
  have pure {ι : σ → Type} (R : Chart ι) (c : Cl) {a} (h : Bounded a) :
      T (R.kernel fun i => c • (a i).map (algebraMap ℚ_[ℓ] Cl)) = val (e c) * 𝒜.act (R.kernel a) := by
    have (j) (i : σ) : (c • (a i).map (algebraMap ℚ_[ℓ] Cl)).map (b.coord j) = b.repr c j • a i := by
      ext u v; change b.coord j (c * algebraMap _ _ (a i u v)) = _; rw [mul_comm, ← Algebra.smul_def]; simp [mul_comm]
    have t (j) : val (e (b j)) * 𝒜.act (R.kernel fun i => b.repr c j • a i) = val (e (b.repr c j • b j)) * 𝒜.act (R.kernel a) := by
      rw [𝒜.act_scalar_smul R (bounded_scalar _) h, Algebra.smul_def, mul_comm _ (b j), map_mul, map_mul, lies]; rfl
    simp only [eq, this, t]
    rw [finsum_eq_sum_of_support_subset (s := (b.repr c).support) _ (Function.support_subset_iff'.2 (by simp +contextual)), ← Finset.sum_mul, ← map_sum, ← map_sum]
    exact congr(val (e $(b.linearCombination_repr c)) * _)
  refine ⟨⟨⟨T, ?_, congr, fun R _ _ h h' => add R h h' (by simp), fun R _ _ h h' => ?_, fun R R' d _ _ h h' => ?_, fun R g _ h => ?_⟩, fun R _ h n => ?_⟩,
    fun R c a h => (ite_eq_left (ordinary_pure h c)).trans (pure R c h)⟩
  · simpa [𝒜.act_unit] using pure (.unit σ) 1 Bounded.one
  · refine ordinary_induction (fun c a h => ordinary_induction (fun c' a' h' => ?_) (fun _ _ _ p p' _ l x y => ?_) h') (fun _ _ _ p p' _ l x y => ?_) h
    rotate_left
    · rw [pure R c h, pure R c' h', (commute _ _).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← 𝒜.act_mul R h h', ← pure R _ (h.mul h')]
      simp only [Matrix.map_mul, smul_mul_smul_comm]
    · rw [add R p p' l, mul_add, ← x, ← y]; exact add R ((ordinary_pure h c).mul p) ((ordinary_pure h c).mul p') (l.mono fun _ l => by rw [l, mul_add])
    · rw [add R p p' l, add_mul, ← x, ← y]; exact add R (p.mul h') (p'.mul h') (l.mono fun _ l => by rw [l, add_mul])
  · refine ordinary_induction (fun c a h => ordinary_induction (fun c' a' h' => ?_) (fun _ _ _ p p' _ l x y => ?_) h') (fun _ _ _ p p' _ l x y => ?_) h
    rotate_left
    · rw [pure R c h, pure R' c' h', (commute _ _).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← 𝒜.act_tens R R' d h h', ← pure _ _ (h.kronecker h')]
      congr 2; ext; simp; ring
    · rw [add R' p p' l, mul_add, ← x, ← y]
      exact add _ ((ordinary_pure h c).kronecker p) ((ordinary_pure h c).kronecker p') (l.mono fun _ l => by rw [l, kronecker_add])
    · rw [add R p p' l, add_mul, ← x, ← y]; exact add _ (p.kronecker h') (p'.kronecker h') (l.mono fun _ l => by rw [l, add_kronecker])
  · rw [Hom.map_graph]; congr 1
    refine ordinary_induction (fun c a h => ?_) (fun _ _ _ p p' _ l x y => by simp only [add _ p p' l, Hom.onMap_add, x, y]) h
    rw [pure _ c h, pure _ c h, Hom.onMap_mul]
    congr 1 <;> apply Lin.Map.graph_injective <;> rw [← Hom.map_graph]
    exacts [(on_iff Set.countable_empty).1 (on_val _) g (by simp), 𝒜.perm_act R g h]
  · simp only [eq, fun j => 𝒜.act_null R (null_coord h (b.coord j) n), mul_zero, finsum_zero]

end SteinbergRankThree.Place
