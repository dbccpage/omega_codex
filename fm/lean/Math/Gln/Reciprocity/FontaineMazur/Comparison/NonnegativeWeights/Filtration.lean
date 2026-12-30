import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Invariants

open TensorProduct Module Filter FontaineMazurTheory.Checks.DeRhamExamples

noncomputable section

namespace FontaineMazurTheory.Checks.NonnegWeightExamples

variable {Q R B C I V W : Type*} [Field Q] [CommRing R] [AddCommGroup V] [Module Q V]
  [AddCommGroup W] [Module Q W]

section Ring

variable [CommRing B] [Algebra Q B] [Algebra R B]

def coord (p : Dual Q V) : B ⊗[Q] V →ₗ[B] B := (Algebra.linearMap Q B ∘ₗ p).liftBaseChange B

@[simp] theorem coord_tmul (p : Dual Q V) (b : B) (v : V) :
    coord p (b ⊗ₜ[Q] v) = b * algebraMap Q B (p v) := rfl

theorem coord_map (p : Dual Q W) (φ : B →ₐ[Q] B) (f : V →ₗ[Q] W) (d : B ⊗[Q] V) :
    coord p (TensorProduct.map φ.toLinearMap f d) = φ (coord (p ∘ₗ f) d) := by
  induction d using TensorProduct.induction_on <;> simp_all

theorem mem_of_coord (d : B ⊗[Q] V) (N : AddSubmonoid (B ⊗[Q] V))
    (h : ∀ p v, coord p d ⊗ₜ v ∈ N) : d ∈ N := by
  let b := Module.Free.chooseBasis Q V
  have key (i) (x : B ⊗[Q] V) : (b.baseChange B).repr x i = coord (b.coord i) x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x v => simp [Algebra.smul_def, mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [← (b.baseChange B).linearCombination_repr d, Finsupp.linearCombination_apply]
  exact sum_mem fun i _ => by simpa [key, smul_tmul'] using h (b.coord i) (b i)

variable (Q R B V) in
def plus : Submodule R (B ⊗[Q] V) := .span R (Set.range fun v => 1 ⊗ₜ v)

theorem tmul_mem_plus (x : R) (v : V) : algebraMap R B x ⊗ₜ v ∈ plus Q R B V := by
  rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

theorem mem_plus_iff_sum {d : B ⊗[Q] V} : d ∈ plus Q R B V ↔
    ∃ (n : ℕ) (a : Fin n → R) (v : Fin n → V), d = ∑ i, algebraMap R B (a i) ⊗ₜ v i := by
  constructor
  · intro h
    obtain ⟨n, a, g, rfl⟩ := Submodule.mem_span_set'.1 h
    choose v hv using fun i => (g i).2
    exact ⟨n, a, v, by simp only [← hv, smul_tmul', Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨n, a, v, rfl⟩
    exact sum_mem fun i _ => tmul_mem_plus _ _

theorem mem_plus_of_coord {d : B ⊗[Q] V} (h : ∀ p, ∃ x, algebraMap R B x = coord p d) :
    d ∈ plus Q R B V :=
  mem_of_coord d (plus Q R B V).toAddSubmonoid fun p v => by
    obtain ⟨x, hx⟩ := h p
    exact hx ▸ tmul_mem_plus x v

variable (R) in
def Positive (a : I → B →ₐ[Q] B) (τ : I → V →ₗ[Q] V) : Prop :=
  Submodule.span B ((plus Q R B V : Set _) ∩ invariants a τ) = ⊤

theorem eq_top_of_tmul {N : Submodule B (B ⊗[Q] V)} (h : ∀ v, 1 ⊗ₜ v ∈ N) : N = ⊤ :=
  Submodule.eq_top_iff'.2 fun d => mem_of_coord d N.toAddSubmonoid fun p v => by
    simpa [smul_tmul'] using N.smul_mem (coord p d) (h v)

theorem tmul_mem_of_map {J : Type*} {a : I → B →ₐ[Q] B} {a' : J → B →ₐ[Q] B} {τ : I → V →ₗ[Q] V}
    {τ' : J → W →ₗ[Q] W} {u : V} (hu : 1 ⊗ₜ u ∈ Submodule.span B ((plus Q R B V : Set _) ∩ invariants a τ))
    (f : V →ₗ[Q] W) (hf : ∀ j, ∃ i, a' j = a i ∧ ∀ v, τ' j (f v) = f (τ i v)) {w : W} (hw : f u = w) :
    1 ⊗ₜ w ∈ Submodule.span B ((plus Q R B W : Set _) ∩ invariants a' τ') := by
  subst hw
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (f.baseChange B) hu)
  rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
  obtain ⟨n, b, v, rfl⟩ := mem_plus_iff_sum.1 h1
  refine ⟨mem_plus_iff_sum.2 ⟨n, b, f ∘ v, by simp⟩, fun j => ?_⟩
  obtain ⟨i, ha, hτ⟩ := hf j
  conv_rhs => rw [← h2 i]
  simp [ha, hτ]

theorem eq_top_of_single {r : ℕ} {N : Submodule B (B ⊗[Q] (Fin r → V))}
    (h : ∀ i v, 1 ⊗ₜ Pi.single i v ∈ N) : N = ⊤ := eq_top_of_tmul fun v => by
  rw [← Finset.univ_sum_single v, tmul_sum]
  exact sum_mem fun i _ => h i _

end Ring

variable [Field B] [Algebra Q B] [Algebra R B] {a : I → B →ₐ[Q] B} {τ : I → V →ₗ[Q] V} {t : R}

theorem positive_iff (hfix : ∀ b, (∀ i, a i b = b) → ∃ x, algebraMap R B x = b) :
    Positive R a τ ↔ Spanned a τ ∧ invariants a τ ⊆ plus Q R B V := by
  refine ⟨fun h => ⟨top_unique (h.ge.trans (Submodule.span_mono Set.inter_subset_right)), fun d hd => ?_⟩,
    fun ⟨h1, h2⟩ => by rwa [Positive, Set.inter_eq_right.2 h2]⟩
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent B ((plus Q R B V : Set _) ∩ invariants a τ)
  rw [h, ← Subtype.range_coe (s := s)] at hspan
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.eq_top_iff'.1 hspan d)
  refine Submodule.sum_mem _ fun x hx => ?_
  obtain ⟨k, hk⟩ := hfix (c x) fun i => by
    have h2 := hd i
    simp only [Finsupp.sum, map_sum, DeRhamExamples.map_smul_left, fun y : s => (hs y.2).2 i] at h2
    exact linearIndependent_iff'ₛ.1 hli _ _ _ h2 x hx
  simpa [← hk] using Submodule.smul_mem _ k (hs x.2).1

theorem positive_of_finite {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (f : K →+* B) (hf : ∀ x, ∃ y, algebraMap R B y = f x) (ρ : Gal(K/F) → V → V) (h1 : ∀ v, ρ 1 v = v)
    (h : ∀ i, ∃ s : Gal(K/F), (∀ x, a i (f x) = f (s x)) ∧ ∀ u v, τ i (ρ u v) = ρ (s * u) v) :
    Positive R a τ := by
  refine eq_top_of_tmul fun v => ?_
  by_contra hv
  obtain ⟨p, hp, hker⟩ := Submodule.exists_le_ker_of_notMem hv
  have hli := (linearIndependent_monoidHom K B).comp
    (fun s : Gal(K/F) => (f.comp s.toRingHom).toMonoidHom)
    fun s u h => AlgEquiv.ext fun x => f.injective (DFunLike.congr_fun h x)
  have := Fintype.linearIndependent_iff.1 hli (fun s => p (1 ⊗ₜ ρ s v)) (funext fun x => by
    have hx : ∑ s : Gal(K/F), f (s x) • (1 : B) ⊗ₜ[Q] ρ s v ∈ invariants a τ := fun i => by
      obtain ⟨s, hs, hτ⟩ := h i
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun u => by simp [DeRhamExamples.map_smul_left, hs, hτ]
    have hy : ∑ s : Gal(K/F), f (s x) • (1 : B) ⊗ₜ[Q] ρ s v ∈ plus Q R B V := sum_mem fun s _ => by
      obtain ⟨y, hy⟩ := hf (s x)
      rw [smul_tmul', smul_eq_mul, mul_one, ← hy]
      exact tmul_mem_plus _ _
    simpa [mul_comm] using hker (Submodule.subset_span ⟨hy, hx⟩)) 1
  exact hp (by simpa [h1] using this)

def IsJump (t : R) (a : I → B →ₐ[Q] B) (τ : I → V →ₗ[Q] V) (k : ℤ) : Prop :=
  ∃ d ∈ invariants a τ, algebraMap R B t ^ (-k) • d ∈ plus Q R B V ∧
    algebraMap R B t ^ (-(k + 1)) • d ∉ plus Q R B V

variable [Field C] [Algebra Q C]

structure Reduction (a : I → B →ₐ[Q] B) (c : I → C →ₐ[Q] C) (χ : I → Q) (θ : R →+* C) (t : R) : Prop where
  irreducible : Irreducible t
  period : ∀ i, a i (algebraMap R B t) = algebraMap Q B (χ i) * algebraMap R B t
  surjective : Function.Surjective θ
  ker : ∀ x, θ x = 0 ↔ t ∣ x
  scalar : ∀ q, ∃ x, algebraMap R B x = algebraMap Q B q ∧ θ x = algebraMap Q C q
  act : ∀ i x, ∃ y, algebraMap R B y = a i (algebraMap R B x) ∧ θ y = c i (θ x)

def Reduces (θ : R →+* C) (d : B ⊗[Q] V) (x : C ⊗[Q] V) : Prop :=
  ∀ p, ∃ y, algebraMap R B y = coord p d ∧ θ y = coord p x

variable {c : I → C →ₐ[Q] C} {χ : I → Q} {θ : R →+* C} {d d' : B ⊗[Q] V} {x x' : C ⊗[Q] V}

theorem Reduces.sub (h : Reduces θ d x) (h' : Reduces θ d' x') : Reduces θ (d - d') (x - x') := fun p => by
  obtain ⟨y, h1, h2⟩ := h p
  obtain ⟨z, h3, h4⟩ := h' p
  exact ⟨y - z, by simp [h1, h3], by simp [h2, h4]⟩

theorem Reduction.sum (H : Reduction a c χ θ t) {J : Type*} (s : Finset J) (b : J → R) (v : J → V) :
    Reduces θ (∑ i ∈ s, algebraMap R B (b i) ⊗ₜ[Q] v i) (∑ i ∈ s, θ (b i) ⊗ₜ v i) := fun p => by
  choose q h1 h2 using H.scalar
  exact ⟨∑ i ∈ s, b i * q (p (v i)), by simp [h1], by simp [h2]⟩

theorem Reduction.exists_reduces (H : Reduction a c χ θ t) (h : d ∈ plus Q R B V) : ∃ x, Reduces θ d x := by
  obtain ⟨n, b, v, rfl⟩ := mem_plus_iff_sum.1 h
  exact ⟨_, H.sum _ _ _⟩

theorem Reduction.exists_lift (H : Reduction a c χ θ t) (x : C ⊗[Q] V) : ∃ d : B ⊗[Q] V, Reduces θ d x := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset x
  choose f hf using H.surjective
  have := H.sum s (fun i => f i.1) (·.2)
  simp only [hf] at this
  exact ⟨_, this⟩

theorem Reduction.map (H : Reduction a c χ θ t) (h : Reduces θ d x) (i) (f : V →ₗ[Q] V) :
    Reduces θ (TensorProduct.map (a i).toLinearMap f d) (TensorProduct.map (c i).toLinearMap f x) := fun p => by
  obtain ⟨y, h1, h2⟩ := h (p ∘ₗ f)
  rw [coord_map, coord_map, ← h1, ← h2]
  exact H.act i y

variable [IsFractionRing R B]

theorem Reduction.ne_zero (H : Reduction a c χ θ t) : algebraMap R B t ≠ 0 :=
  IsFractionRing.to_map_eq_zero_iff.not.2 H.irreducible.ne_zero

theorem Reduction.eq_zero_iff (H : Reduction a c χ θ t) (h : Reduces θ d x) :
    x = 0 ↔ (algebraMap R B t)⁻¹ • d ∈ plus Q R B V := by
  constructor
  · rintro rfl
    refine mem_plus_of_coord fun p => ?_
    obtain ⟨y, h1, h2⟩ := h p
    obtain ⟨z, rfl⟩ := (H.ker y).1 (by simpa using h2)
    exact ⟨z, by rw [map_smul, ← h1, map_mul, smul_eq_mul, inv_mul_cancel_left₀ H.ne_zero]⟩
  · intro hd
    obtain ⟨x', h'⟩ := H.exists_reduces hd
    refine mem_of_coord x ⊥ fun p v => ?_
    obtain ⟨y, h1, h2⟩ := h p
    obtain ⟨z, h3, -⟩ := h' p
    rw [← h2, (H.ker y).2 ⟨z, IsFractionRing.injective R B (by
      rw [map_mul, h3, map_smul, smul_eq_mul, mul_inv_cancel_left₀ H.ne_zero, h1])⟩]
    simp

theorem Reduction.eigen (H : Reduction a c χ θ t) (hd : d ∈ invariants a τ) (k j : ℤ) (i) :
    TensorProduct.map (a i).toLinearMap (χ i ^ k • τ i) (algebraMap R B t ^ j • d) =
      algebraMap Q B (χ i ^ (k + j)) • algebraMap R B t ^ j • d := by
  have h0 : algebraMap Q B (χ i) ≠ 0 := left_ne_zero_of_mul (H.period i ▸ (map_ne_zero (a i)).2 H.ne_zero)
  rw [DeRhamExamples.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_apply, hd i,
    ← algebraMap_smul B (χ i ^ k) d, smul_smul, smul_smul]
  congr 1
  simp only [map_zpow₀, H.period, mul_zpow, zpow_add₀ h0]
  ring

theorem Reduction.twist (H : Reduction a c χ θ t) (hd : d ∈ invariants a τ) (k : ℤ) :
    algebraMap R B t ^ (-k) • d ∈ invariants a fun i => χ i ^ k • τ i := fun i => by
  rw [H.eigen hd]; simp

theorem Reduction.mem_span (H : Reduction a c χ θ t) (hd : d ∈ invariants a τ) {n : ℕ}
    (h : algebraMap R B t ^ n • d ∈ plus Q R B V) :
    d ∈ Submodule.span B ((plus Q R B V : Set _) ∩ invariants a fun i => χ i ^ (-n : ℤ) • τ i) := by
  have := H.twist hd (-n)
  rw [neg_neg, zpow_natCast] at this
  exact (Submodule.smul_mem_iff _ (pow_ne_zero n H.ne_zero)).1 (Submodule.subset_span ⟨h, this⟩)

theorem Reduction.positive_twist (H : Reduction a c χ θ t) (h : Positive R a τ) (n : ℕ) :
    Positive R a fun i => χ i ^ (-n : ℤ) • τ i :=
  top_unique (h.ge.trans (Submodule.span_le.2 fun d hd => H.mem_span hd.2 (by
    rw [← map_pow, algebraMap_smul]; exact Submodule.smul_mem _ _ hd.1)))

theorem Reduction.tmul_mem (H : Reduction a c χ θ t) {v : V} {n : ℕ} (h : ∀ i, τ i v = χ i ^ (-n : ℤ) • v) :
    1 ⊗ₜ v ∈ Submodule.span B ((plus Q R B V : Set _) ∩ invariants a τ) :=
  tmul_mem_of_map (H.mem_span (τ := fun _ => .id) (d := 1 ⊗ₜ (1 : Q)) (n := n) (fun i => by simp) (by
      rw [smul_tmul', smul_eq_mul, mul_one, ← map_pow]; exact tmul_mem_plus _ _))
    (LinearMap.toSpanSingleton Q V v) (fun i => ⟨i, rfl, fun q => by simp [h, smul_smul, mul_comm]⟩) (by simp)

theorem Reduction.exists_invariant (H : Reduction a c χ θ t) {k : ℤ} (h : IsJump t a τ k) :
    ∃ x ∈ invariants c fun i => χ i ^ k • τ i, x ≠ 0 := by
  obtain ⟨d, hd, h1, h2⟩ := h
  obtain ⟨x, hx⟩ := H.exists_reduces h1
  refine ⟨x, fun i => sub_eq_zero.1 ((H.eq_zero_iff ((H.map hx i _).sub hx)).2 ?_), fun h0 => h2 ?_⟩
  · rw [H.twist hd k i]; simp
  · rw [neg_add_rev, zpow_add₀ H.ne_zero, zpow_neg_one, mul_smul]
    exact (H.eq_zero_iff hx).1 h0

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem eventually_integer (ht : Irreducible t) (b : B) :
    ∀ᶠ n : ℕ in atTop, ∃ x, algebraMap R B x = algebraMap R B t ^ n * b := by
  obtain ⟨y, z, hz, rfl⟩ := IsFractionRing.div_surjective (A := R) b
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero hz) ht
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨c, hc⟩ := hm.dvd.trans (pow_dvd_pow t hn)
  have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := B) hz
  exact ⟨c * y, by rw [← map_pow, hc, map_mul, map_mul]; field_simp⟩

theorem eventually_plus (ht : Irreducible t) (d : B ⊗[Q] V) :
    ∀ᶠ n : ℕ in atTop, algebraMap R B t ^ n • d ∈ plus Q R B V := by
  induction d using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
    exact (eventually_integer ht b).mono fun n ⟨x, hx⟩ => by
      rw [smul_tmul', smul_eq_mul, ← hx]; exact tmul_mem_plus _ _
  | add x y hx hy =>
    filter_upwards [hx, hy] with n h1 h2
    rw [smul_add]; exact add_mem h1 h2

theorem Reduction.eventually_mem (H : Reduction a c χ θ t) (hd : d ∈ Submodule.span B (invariants a τ)) :
    ∀ᶠ n : ℕ in atTop,
      d ∈ Submodule.span B ((plus Q R B V : Set _) ∩ invariants a fun i => χ i ^ (-n : ℤ) • τ i) := by
  induction hd using Submodule.span_induction with
  | mem d hd => exact (eventually_plus H.irreducible d).mono fun n => H.mem_span hd
  | zero => simp
  | add u v _ _ hu hv => exact (hu.and hv).mono fun n h => add_mem h.1 h.2
  | smul b u _ hu => exact hu.mono fun n => Submodule.smul_mem _ _

theorem subset_plus_iff (ht : Irreducible t) :
    invariants a τ ⊆ plus Q R B V ↔ ∀ k, IsJump t a τ k → 0 ≤ k := by
  constructor
  · rintro h k ⟨d, hd, -, hno⟩
    by_contra hk
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(k + 1) by omega)
    rw [hn, zpow_natCast, ← map_pow, algebraMap_smul] at hno
    exact hno (Submodule.smul_mem _ _ (h hd))
  · intro h d hd
    obtain ⟨n, hn⟩ := (eventually_plus ht d).exists
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      refine ih (not_not.1 fun hno => ?_)
      have := h (-(n + 1 : ℕ)) ⟨d, hd, by rwa [neg_neg, zpow_natCast],
        by rwa [show -(-((n + 1 : ℕ) : ℤ) + 1) = n by omega, zpow_natCast]⟩
      omega

theorem Reduction.eq_zero (H : Reduction a c χ θ t)
    (tate : ∀ j : ℤ, j < 0 → ∀ z : C, (∀ i, algebraMap Q C (χ i ^ j) * c i z = z) → z = 0)
    (h : Positive R a τ) {k : ℤ} (hk : k < 0) (hx : x ∈ invariants c fun i => χ i ^ k • τ i) : x = 0 := by
  obtain ⟨y, hy⟩ := H.exists_lift x
  let G (i) := TensorProduct.map (a i).toLinearMap (χ i ^ k • τ i)
  let N₀ := (plus Q R B V).comap ((LinearMap.lsmul B (B ⊗[Q] V) (algebraMap R B t)⁻¹).restrictScalars R)
  have hN₀ (z) : z ∈ N₀ ↔ (algebraMap R B t)⁻¹ • z ∈ plus Q R B V := Iff.rfl
  by_contra h0
  obtain ⟨N, hle, ⟨hyN, hG⟩, hmax⟩ := zorn_le_nonempty₀
    {N : Submodule R (B ⊗[Q] V) | y ∉ N ∧ ∀ i, ∀ z ∈ N, G i z ∈ N} (fun s hs hc M hM => by
      refine ⟨sSup s, ?_, fun _ => le_sSup⟩
      simp only [Set.mem_setOf_eq, Submodule.mem_sSup_of_directed ⟨M, hM⟩ hc.directedOn]
      exact ⟨fun ⟨N, h1, h2⟩ => (hs h1).1 h2, fun i z ⟨N, h1, h2⟩ => ⟨N, h1, (hs h1).2 i z h2⟩⟩)
    N₀ ⟨(H.eq_zero_iff hy).not.1 h0, fun i z hz => by
      have := Submodule.smul_mem _ t ((hN₀ z).1 hz)
      rw [← algebraMap_smul B t, smul_inv_smul₀ H.ne_zero] at this
      obtain ⟨w, hw⟩ := H.exists_reduces this
      exact (H.eq_zero_iff (H.map hw i _)).1 (by rw [(H.eq_zero_iff hw).2 hz, map_zero])⟩
  have hfix (i) : G i y - y ∈ N := hle ((H.eq_zero_iff ((H.map hy i _).sub hy)).1 (sub_eq_zero.2 (hx i)))
  have step (z) (j : ℤ) (hj : j < 0) (hz : ∀ i, G i z = algebraMap Q B (χ i ^ j) • z) (htz : t • z ∈ N) :
      z ∈ N := by
    by_contra hno
    have h1 (u : R) : u • z ∈ N ↔ θ u = 0 := by
      rw [H.ker]
      refine ⟨fun hu => ?_, fun ⟨w, hw⟩ => by rw [hw, mul_comm, mul_smul]; exact N.smul_mem _ htz⟩
      rw [← Ideal.mem_span_singleton, ← H.irreducible.maximalIdeal_eq]
      exact fun hunit => hno ((N.smul_mem_iff_of_isUnit hunit).1 hu)
    have h2 (i) (u : R) : ∃ w : R, G i (u • z) = w • z ∧ θ w = algebraMap Q C (χ i ^ j) * c i (θ u) := by
      obtain ⟨q, hq1, hq2⟩ := H.scalar (χ i ^ j)
      obtain ⟨w, hw1, hw2⟩ := H.act i u
      refine ⟨w * q, ?_, by rw [map_mul, hq2, hw2, mul_comm]⟩
      rw [← algebraMap_smul B u, ← algebraMap_smul B (w * q), map_mul, mul_smul, hq1, hw1, ← hz]
      exact DeRhamExamples.map_smul_left _ _ _ _
    have h3 (w) : w ∈ N ⊔ R ∙ z ↔ ∃ n ∈ N, ∃ u : R, n + u • z = w := by
      simp [Submodule.mem_sup, Submodule.mem_span_singleton]
    refine hno (hmax (y := N ⊔ R ∙ z) ⟨fun hmem => ?_, fun i w hw => ?_⟩ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)))
    · obtain ⟨n, hn, u, rfl⟩ := (h3 _).1 hmem
      refine hyN (add_mem hn ((h1 u).2 (tate j hj _ fun i => ?_)))
      obtain ⟨w, hw1, hw2⟩ := h2 i u
      rw [← hw2, ← sub_eq_zero, ← map_sub, ← h1]
      convert sub_mem (hfix i) (sub_mem (hG i n hn) hn) using 1
      rw [map_add, hw1, sub_smul]; abel
    · obtain ⟨n, hn, u, rfl⟩ := (h3 _).1 hw
      obtain ⟨w, hw1, -⟩ := h2 i u
      exact (h3 _).2 ⟨_, hG i n hn, w, by rw [map_add, hw1]⟩
  have all (z) (hz : z ∈ Submodule.span B ((plus Q R B V : Set _) ∩ invariants a τ)) : ∀ b : B, b • z ∈ N := by
    induction hz using Submodule.span_induction with
    | mem d hd =>
      have key (n : ℕ) : algebraMap R B t ^ (-n : ℤ) • d ∈ N := by
        induction n with
        | zero =>
          refine step _ _ (by omega) (H.eigen hd.2 k _) (hle ((hN₀ _).2 ?_))
          rw [← algebraMap_smul B t, inv_smul_smul₀ H.ne_zero]
          simpa using hd.1
        | succ n ih =>
          refine step _ _ (by omega) (H.eigen hd.2 k _) ?_
          rwa [← algebraMap_smul B t, smul_smul, ← zpow_one_add₀ H.ne_zero,
            show 1 + -((n + 1 : ℕ) : ℤ) = -n by omega]
      intro b
      obtain ⟨n, u, hu⟩ := (eventually_integer H.irreducible b).exists
      have := N.smul_mem u (key n)
      rwa [← algebraMap_smul B u, hu, smul_smul, zpow_neg, zpow_natCast, mul_comm,
        inv_mul_cancel_left₀ (pow_ne_zero _ H.ne_zero)] at this
    | zero => simp
    | add u v _ _ hu hv => exact fun b => smul_add b u v ▸ add_mem (hu b) (hv b)
    | smul b' u _ hu => exact fun b => mul_smul b b' u ▸ hu _
  exact hyN (by simpa using all y (Submodule.eq_top_iff'.1 h y) 1)

end FontaineMazurTheory.Checks.NonnegWeightExamples
