import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Value
import Gln.GaussianModel.MaassForms.AdicConstants.Chart

noncomputable section
namespace Maass
open Filter GaussianFoundations Matrix Adic Adic.Scalars
open scoped Kronecker

variable {σ : Scale} {ι κ : σ → Type} {k : Lin} [Tensor k]

namespace Matrices
variable {A : Type} [CommRing A] {Adm : ∀ {ι : σ → Type}, (∀ i, Matrix (ι i) (ι i) A) → Prop} (𝓜 : Matrices σ A Adm k)
  (h : ∀ c : A, Adm (ι := fun _ => Unit) fun _ => .of fun _ _ => c)

def scalars : A →+* Scalars k := Scalars.lift (.mk'
  { toFun c := 𝓜.act ((Chart.unit σ).kernel fun _ => .of fun _ _ => c)
    map_one' := 𝓜.act_unit
    map_mul' c d := by rw [← 𝓜.act_mul _ (h c) (h d)]; congr 2; ext; simp [mul_apply] }
  fun c d => 𝓜.act_add _ (h c) (h d)) fun c => by simpa using! 𝓜.on_act (.unit σ) (h c)

theorem act_scalar_smul (R : Chart ι) {c : σ → A} {a} (h : Adm (ι := fun _ => Unit) fun i => .of fun _ _ => c i) (h' : Adm a) :
    𝓜.act (R.kernel fun i => c i • a i) = 𝓜.act ((Chart.unit σ).kernel fun i => .of fun _ _ => c i) * 𝓜.act (R.kernel a) := by
  rw [← 𝓜.act_tens _ _ (by simp) h h']
  exact congrArg _ (Chart.kernel_eq (fun _ u => ((), u)) (fun _ _ _ _ _ => by rw [Chart.links_tens]; simp [Chart.Links, Chart.unit]) (by simp) (by simp))

end Matrices

namespace Adic
variable {K E : Type} [NontriviallyNormedField K] [NormedField E]

theorem bounded_scalar (c : E) : Bounded fun _ : σ => Matrix.of fun _ _ : Unit => c := bounded_iff.2 (.of_le (c := ‖c‖) (by simp))

theorem exists_norm_le_exp (σ : Scale) {W W' : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup W'] [NormedSpace K W] [NormedSpace K W'] (φ : W →L[K] W') :
    ∀ᶠ i in σ.𝒰, ∀ x r, ‖x‖ ≤ r → ‖φ x‖ ≤ Real.exp (1 * σ.N i) * r :=
  (σ.tendsto_cast.eventually_ge_atTop ‖φ‖).mono fun i l _ _ => φ.le_of_opNorm_le_of_le (by linarith [Real.add_one_le_exp (1 * σ.N i)])

theorem Bounded.linear {W W' : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup W'] [NormedSpace K W] [NormedSpace K W']
    {a : ∀ i, Matrix (ι i) (κ i) W} (h : Bounded a) (φ : W →L[K] W') : Bounded fun i => (a i).map φ :=
  bounded_iff.2 ((bounded_iff.1 h).mono 1 ((exists_norm_le_exp σ φ).mono fun _ l _ _ h p => l _ _ (h p)))

variable [NormedAlgebra K E]

theorem Bounded.smul_map {a : ∀ i, Matrix (ι i) (κ i) K} (h : Bounded a) (c : E) : Bounded fun i => c • (a i).map (algebraMap K E) :=
  (h.linear (.toSpanSingleton K c)).congr (.of_forall fun i => by ext; simp [Algebra.smul_def, mul_comm])

variable [CompleteSpace K] [FiniteDimensional K E] [IsUltrametricDist K] [IsUltrametricDist E]

variable (K) in
@[elab_as_elim] private theorem bounded_induction {P : ∀ a : ∀ i, Matrix (ι i) (ι i) E, Bounded a → Prop}
    (pure : ∀ (c : E) (a : ∀ i, Matrix (ι i) (ι i) K) (h : Bounded a), P _ (h.smul_map c))
    (add : ∀ a b h h', P a h → P b h' → P _ (h.add h')) {a} (h : Bounded a) : P a h := by
  let b := Module.finBasis K E
  have : ∑ j, (fun i => b j • ((a i).map (b.coord j)).map (algebraMap K E)) = a := by
    ext i u v; simpa [Matrix.sum_apply, Algebra.smul_def, mul_comm] using b.sum_repr (a i u v)
  exact (this ▸ Finset.sum_induction_nonempty _ (fun a => ∃ h, P a h) (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, add _ _ _ _ p q⟩) (Finset.univ_nonempty_iff.2 b.index_nonempty)
    fun j _ => ⟨_, pure _ _ (h.linear (b.coord j).toContinuousLinearMap)⟩ : ∃ h, P a h).2

theorem exists_extend (𝒜 : Adic σ K k) (e : E →+* Scalars k) (lies : ∀ c, e (algebraMap K E c) = 𝒜.scalars bounded_scalar c) :
    ∃ 𝓑 : Adic σ E k, ∀ {ι : σ → Type} (R : Chart ι) (c : E) {a}, Bounded a →
      𝓑.act (R.kernel fun i => c • (a i).map (algebraMap K E)) = val (e c) * 𝒜.act (R.kernel a) := by
  let b := Module.finBasis K E
  obtain ⟨T, eq⟩ : ∃ T : (∀ i, σ.BasisConfiguration i → σ.BasisConfiguration i → E) → k.Map Unit Unit, ∀ {ι : σ → Type} (R : Chart ι) a,
      T (R.kernel a) = ∑ j, val (e (b j)) * 𝒜.act (R.kernel fun i => (a i).map (b.coord j)) :=
    ⟨fun a => ∑ j, val (e (b j)) * 𝒜.act fun i x y => b.coord j (a i x y), fun R a => by simp only [R.kernel_map a (fun _ => b.coord _) fun _ => map_zero _]⟩
  have add {ι : σ → Type} (R : Chart ι) {a a'} (h : Bounded a) (h' : Bounded a') : T (R.kernel fun i => a i + a' i) = T (R.kernel a) + T (R.kernel a') := by
    simp only [eq, ← Finset.sum_add_distrib, ← mul_add, Matrix.map_add _ (map_add _)]
    congr! 2 with j; exact 𝒜.act_add R (h.linear (b.coord j).toContinuousLinearMap) (h'.linear (b.coord j).toContinuousLinearMap)
  have pure {ι : σ → Type} (R : Chart ι) (c : E) {a} (h : Bounded a) :
      T (R.kernel fun i => c • (a i).map (algebraMap K E)) = val (e c) * 𝒜.act (R.kernel a) := by
    have (j) (i : σ) : (c • (a i).map (algebraMap K E)).map (b.coord j) = b.repr c j • a i := by
      ext; simp [mul_comm c, ← Algebra.smul_def, mul_comm (a _ _ _)]
    conv_rhs => rw [← b.sum_repr c]
    simp only [eq, this, 𝒜.act_scalar_smul R (bounded_scalar _) h, map_sum, Finset.sum_mul]
    congr! 1 with j; rw [Algebra.smul_def, mul_comm _ (b j), map_mul, map_mul, lies]; rfl
  refine ⟨⟨⟨T, ?_, fun R _ _ h h' l => ?_, add, fun R _ _ h h' => ?_, fun R R' d _ _ h h' => ?_, fun R g _ h => ?_⟩, fun R _ h => ?_⟩, pure⟩
  · simpa [𝒜.act_unit] using pure (.unit σ) 1 Bounded.one
  · simp only [eq]; congr! 2 with j
    exact 𝒜.act_congr R (h.linear (b.coord j).toContinuousLinearMap) (h'.linear (b.coord j).toContinuousLinearMap) (l.mono fun _ l => by rw [l])
  · refine bounded_induction K (fun c a h => bounded_induction K (fun c' a' h' => ?_) (fun a a' p p' x y => ?_) h') (fun a a' p p' x y => ?_) h
    rotate_left
    · rw [pure R c h, pure R c' h', (commute _ _).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← 𝒜.act_mul R h h', ← pure R _ (h.mul h')]
      simp only [Matrix.map_mul, smul_mul_smul_comm]
    · simp only [mul_add, add R p p', add R ((h.smul_map c).mul p) ((h.smul_map c).mul p'), x, y]
    · simp only [add_mul, add R p p', add R (p.mul h') (p'.mul h'), x, y]
  · refine bounded_induction K (fun c a h => bounded_induction K (fun c' a' h' => ?_) (fun a a' p p' x y => ?_) h') (fun a a' p p' x y => ?_) h
    rotate_left
    · rw [pure R c h, pure R' c' h', (commute _ _).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← 𝒜.act_tens R R' d h h', ← pure _ _ (h.kronecker h')]
      congr 2; ext; simp; ring
    · simp only [kronecker_add, mul_add, add R' p p', add _ ((h.smul_map c).kronecker p) ((h.smul_map c).kronecker p'), x, y]
    · simp only [add_kronecker, add_mul, add R p p', add _ (p.kronecker h') (p'.kronecker h'), x, y]
  · rw [Hom.map_graph]; congr 1
    refine bounded_induction K (fun c a h => ?_) (fun a a' p p' x y => by simp only [add _ p p', Hom.onMap_add, x, y]) h
    rw [pure _ c h, pure _ c h, Hom.onMap_mul]
    congr 1 <;> apply Lin.Map.graph_injective <;> rw [← Hom.map_graph]
    exacts [(on_iff Set.countable_empty).1 (on_val _) g (by simp), 𝒜.perm_act R g h]
  · refine (eq ..).trans <| Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (𝒜.act_null R ?_)
    exact h.mono 1 ((exists_norm_le_exp σ (b.coord j).toContinuousLinearMap).mono fun _ l _ _ h p => l _ _ (h p))

end Adic
end Maass
