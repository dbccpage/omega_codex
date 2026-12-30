import Gln.Results.Clauses.Motives.HomologicalMotives.Steps
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory TensorProduct DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

attribute [local instance] Place.prime

namespace Category

theorem finite_sum {F : Type} [Field F] (V : ℕ → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Module.Finite F (V i)] {n : ℕ}
    (top : ∀ i, n < i → Subsingleton (V i)) : Module.Finite F (⨁ i, V i) := by
  refine Module.Finite.of_injective (LinearMap.pi fun i : Fin (n + 1) => DirectSum.component F ℕ V i) fun x y e => DFinsupp.ext fun i => ?_
  by_cases hi : i < n + 1
  · exact congrFun e ⟨i, hi⟩
  · exact (top i (by omega)).elim _ _

theorem lof_injective {F : Type} (K : Type) [Field F] [Field K] [Algebra F K] (V : ℕ → Type) [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)] (i : ℕ) :
    Function.Injective ((lof F ℕ V i).baseChange K) := by
  refine Function.LeftInverse.injective (g := (DirectSum.component F ℕ V i).baseChange K) fun x => ?_
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, show DirectSum.component F ℕ V i ∘ₗ lof F ℕ V i = LinearMap.id from
    LinearMap.ext fun x => DirectSum.component.lof_self F i x, LinearMap.baseChange_id, LinearMap.id_apply]

section total

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{0}}

theorem pullTotal_lof (a : Z ⟶ X) (i : ℕ) (x : H ℓ X i) : pullTotal ℓ a (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = lof ℚ_[ℓ] ℕ (H ℓ Z) i (pull a i x) := by
  rw [pullTotal, toModule_lof, LinearMap.comp_apply]

theorem total_ext {f g : Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y} (e : ∀ i x, f (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = g (lof ℚ_[ℓ] ℕ (H ℓ X) i x)) : f = g :=
  linearMap_ext ℚ_[ℓ] fun i => LinearMap.ext (e i)

theorem pull_id (i : ℕ) (x : H ℓ X i) : pull (𝟙 X) i x = x := LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_id X i) x

theorem pull_comp (a : X ⟶ Y) (b : Y ⟶ Z) (i : ℕ) (x : H ℓ Z i) : pull (a ≫ b) i x = pull a i (pull b i x) := LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_comp a b i) x

theorem pullTotal_id : pullTotal ℓ (𝟙 X) = LinearMap.id := total_ext fun i x => by rw [pullTotal_lof, pull_id, LinearMap.id_apply]

theorem pullTotal_comp (a : X ⟶ Y) (b : Y ⟶ Z) : pullTotal ℓ (a ≫ b) = pullTotal ℓ a ∘ₗ pullTotal ℓ b :=
  total_ext fun i x => by rw [LinearMap.comp_apply, pullTotal_lof, pullTotal_lof, pullTotal_lof, pull_comp]

theorem pushPull_lof_of_dim_eq {κ : Type} [Field κ] (h : Hyper ℓ κ) {e d : ℕ} (ed : e = d) (y : Y ⟶ Spec (.of κ)) (a : Z ⟶ X) (b : Z ⟶ Y) (i : ℕ) (x : H ℓ X i) :
    totalPushPull h e d y a b (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = lof ℚ_[ℓ] ℕ (H ℓ Y) i (push h d d y b i i (pull a i x)) := by
  subst ed
  have key (j : ℕ) (hj : j = i) : lof ℚ_[ℓ] ℕ (H ℓ Y) j (push h e e y b i j (pull a i x)) = lof ℚ_[ℓ] ℕ (H ℓ Y) i (push h e e y b i i (pull a i x)) := by
    subst hj
    rfl
  rw [totalPushPull, toModule_lof, ite_eq_left (Nat.le_add_left _ _), LinearMap.comp_apply, LinearMap.comp_apply]
  exact key _ (Nat.add_sub_cancel _ _)

theorem pushPull_id (push : St_push) (h : Hyper ℓ CharactersWithLocalConditions.Qb) {d : ℕ} {y : Y ⟶ Spec (.of CharactersWithLocalConditions.Qb)} (hy : IsVariety d y) (a : Y ⟶ X) : totalPushPull h d d y a (𝟙 Y) = pullTotal ℓ a := by
  refine total_ext fun i x => ?_
  have := (((push ℓ h).2 d Y Y y (𝟙 Y) hy).2 d i i rfl LinearMap.id).1 fun j h₁ h₂ x w => by
    rw [CategoryTheory.Category.id_comp, pull_id, LinearMap.id_apply]
  rw [pushPull_lof_of_dim_eq h rfl, pullTotal_lof, ← this, LinearMap.id_apply]

theorem roof_comp_lof_eq_gysin_pull (push : St_push) (h : Hyper ℓ CharactersWithLocalConditions.Qb) {e d : ℕ} (ed : e = d) {y : Y ⟶ Spec (.of CharactersWithLocalConditions.Qb)} (hy : IsVariety d y) (a : Z ⟶ X) (b : Z ⟶ Y) (i : ℕ) :
    totalPushPull h e d y a b ∘ₗ lof ℚ_[ℓ] ℕ (H ℓ X) i = lof ℚ_[ℓ] ℕ (H ℓ Y) i ∘ₗ gysin ℓ d y b i ∘ₗ pull a i := LinearMap.ext fun x => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, pushPull_lof_of_dim_eq h ed, ((push ℓ h).2 d Y Z y b hy).1 i]

theorem finite_total {d : ℕ} {y : Y ⟶ Spec (.of CharactersWithLocalConditions.Qb)} (hy : IsVariety d y) : Module.Finite ℚ_[ℓ] (Total ℓ Y) := by
  obtain ⟨fin, top⟩ := EtaleCohomologyTheory.W_fin (l := ℓ) y d hy.sp
  exact finite_sum (H ℓ Y) top

end total

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {X Y W : Variety k} {r s : ℤ}

theorem variety_bar (X : Variety k) : IsVariety X.d (Limits.pullback.snd X.f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) :=
  X.variety.baseChange (IsPullback.of_hasPullback _ _)

theorem finite (X : Variety k) (ℓ : ℕ) [Fact ℓ.Prime] : Module.Finite ℚ_[ℓ] (Total ℓ X.bar) := finite_total (Y := X.bar) (variety_bar X)

theorem galois_one (X : Variety k) (ℓ : ℕ) [Fact ℓ.Prime] : X.galois ℓ 1 = LinearMap.id :=
  (congrArg (pullTotal (X := X.bar) (Z := X.bar) ℓ) (UnitarySimilitudeShimura.ShimuraTowerCohomology.galMap_id (f := X.f) (φ := algebraMap k CharactersWithLocalConditions.Qb))).trans (pullTotal_id (X := X.bar))

theorem galois_mul (X : Variety k) (ℓ : ℕ) [Fact ℓ.Prime] (g h : Gal(CharactersWithLocalConditions.Qb/k)) : X.galois ℓ (g * h) = X.galois ℓ g ∘ₗ X.galois ℓ h :=
  (congrArg (pullTotal (X := X.bar) (Z := X.bar) ℓ) (UnitarySimilitudeShimura.ShimuraTowerCohomology.galMap_comp (f := X.f) (φ := algebraMap k CharactersWithLocalConditions.Qb) (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) (h : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)
    (RingHom.ext g.commutes) (RingHom.ext h.commutes))).trans (pullTotal_comp (X := X.bar) (Y := X.bar) (Z := X.bar) _ _)

theorem isPure (X : Variety k) : IsPure X.d X.f := by
  have := X.variety.1
  refine ⟨X.variety.2, ⊤, by simp, ?_⟩
  have h : SmoothOfRelativeDimension (0 + X.d) ((⊤ : X.X.Opens).ι ≫ X.f) := inferInstance
  rwa [zero_add] at h

def graph (a : Y.X ⟶ X.X) (ha : a ≫ X.f = Y.f) : Roof X Y 0 := ⟨Y.X, Y.f, a, 𝟙 _, ha, CategoryTheory.Category.id_comp _, Y.d, isPure Y, add_zero _⟩

theorem act_graph (push : St_push) (a : Y.X ⟶ X.X) (ha : a ≫ X.f = Y.f) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb) :
    (graph a ha).act h = pullTotal (X := X.bar) (Z := Y.bar) ℓ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) a ha) := by
  have id : UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) (𝟙 Y.X) (CategoryTheory.Category.id_comp Y.f) = 𝟙 Y.bar := by
    apply Limits.pullback.hom_ext <;> simp [UnitarySimilitudeShimura.bcMap]
  exact (congrArg (totalPushPull (X := X.bar) (Y := Y.bar) (Z := Y.bar) h Y.d Y.d (Limits.pullback.snd Y.f _) (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) a ha)) id).trans
    (pushPull_id (X := X.bar) (Y := Y.bar) push h (variety_bar Y) _)

theorem isAlgebraic_pull (push : St_push) (a : Y.X ⟶ X.X) (ha : a ≫ X.f = Y.f) : Family.IsAlgebraic (E := E) (X := X) (Y := Y) 0
    fun v => (pullTotal (X := X.bar) (Z := Y.bar) v.ℓ (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) a ha)).baseChange (PadicAlgCl v.ℓ) := by
  refine ⟨.single (graph a ha) 1, fun v => ?_⟩
  rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), map_one, one_smul, act_graph push]

theorem degree (c : Roof X X 0) : c.e = X.d := by
  have := c.degree
  omega

def correspondence (c : Roof X X 0) : Correspondence X.d X.f := ⟨c.Z, c.g, c.a, c.b, c.ha, c.hb, degree c ▸ c.pure⟩

theorem act_lof (push : St_push) (c : Roof X X 0) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ CharactersWithLocalConditions.Qb) (i : ℕ) :
    c.act h ∘ₗ lof ℚ_[ℓ] ℕ (H ℓ X.bar) i = lof ℚ_[ℓ] ℕ (H ℓ X.bar) i ∘ₗ (correspondence c).act ℓ i :=
  roof_comp_lof_eq_gysin_pull (X := X.bar) (Y := X.bar) (Z := UnitarySimilitudeShimura.bc c.g (algebraMap k CharactersWithLocalConditions.Qb)) push h (degree c) (variety_bar X) (UnitarySimilitudeShimura.bcMap _ c.a c.ha) (UnitarySimilitudeShimura.bcMap _ c.b c.hb) i

theorem sum_comp {F K V T : Type} {I J : Type*} [Field F] [Field K] [Algebra F K] [AddCommMonoid V] [Module F V] [AddCommMonoid T] [Module F T] (j : E →+* K) (ι : V →ₗ[F] T)
    (w : I → T →ₗ[F] T) (u : J → V →ₗ[F] V) (σ : I → J) (e : ∀ c, w c ∘ₗ ι = ι ∘ₗ u (σ c)) (p : I →₀ E) (x : K ⊗[F] V) :
    (p.sum fun c a => j a • (w c).baseChange K) (ι.baseChange K x) = ι.baseChange K (((p.mapDomain σ).sum fun c a => j a • (u c).baseChange K) x) := by
  rw [Finsupp.sum_mapDomain_index (fun _ => by rw [map_zero, zero_smul]) fun _ _ _ => by rw [map_add, add_smul]]
  simp only [Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, LinearMap.baseChange_comp, LinearMap.comp_apply]

theorem idempotent {K V T : Type} [Field K] [AddCommMonoid V] [Module K V] [AddCommMonoid T] [Module K T] {ι : V →ₗ[K] T} (inj : Function.Injective ι)
    {p : T →ₗ[K] T} {u : Module.End K V} (e : ∀ x, p (ι x) = ι (u x)) (hp : p ∘ₗ p = p) : IsIdempotentElem u := by
  refine LinearMap.ext fun x => inj ?_
  rw [Module.End.mul_apply, ← e, ← e]
  exact LinearMap.congr_fun hp _

end Category

end MainClauses.ArithmeticGeometry.Chow
