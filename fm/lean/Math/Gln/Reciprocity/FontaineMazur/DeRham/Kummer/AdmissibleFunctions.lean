import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.SerreTate
import Gln.ForMathlib.Compatibility.ShortNames

noncomputable section

open TensorProduct Filter

namespace FontaineMazurTheory.DeRham.Kummer

variable {k B G : Type} [Field k] [Field B] [Algebra k B]

theorem mem_of_patch {T : Subalgebra B (G → B)} {u f : G → B} (hu : u ∈ T) (finite : (Set.range u).Finite)
    (h : ∀ g₀, ∃ F ∈ T, ∀ g, u g = u g₀ → f g = F g) : f ∈ T := by
  classical
  have near : ∀ y ∈ finite.toFinset, ∃ F ∈ T, ∀ g, u g = y → f g = F g := by simpa using h
  choose! F mem e using near
  suffices f = ∑ y ∈ finite.toFinset, F y * ∏ z ∈ finite.toFinset.erase y, (y - z)⁻¹ • (u - algebraMap B _ z) from
    this ▸ sum_mem fun y hy => mul_mem (mem y hy) (prod_mem fun z _ => T.smul_mem (sub_mem hu (algebraMap_mem _ _)) _)
  funext g
  simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
  rw [Finset.sum_eq_single_of_mem (u g) (by simp), Finset.prod_eq_one, mul_one, e _ (by simp) g rfl]
  · exact fun z hz => inv_mul_cancel₀ (sub_ne_zero.2 (Finset.ne_of_mem_erase hz).symm)
  · exact fun y _ ne => mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := u g) (by simp [ne.symm]) (by simp))

variable [Group G] (α : G →* B ≃ₐ[k] B) {A : Subalgebra k B} {f : G → B}

def orbitMap : B →ₐ[k] G → B := Pi.algHom _ _ fun g => (α g⁻¹).toAlgHom

theorem orbitMap_apply (a : B) (g : G) : orbitMap α a g = α g⁻¹ a := rfl

variable (A) in
def admissible : Subalgebra B (G → B) := Algebra.adjoin B (A.map (orbitMap α)).toSubmonoid

theorem orbitMap_mem {a : B} (h : a ∈ A) : orbitMap α a ∈ admissible α A := Algebra.subset_adjoin ⟨a, h, rfl⟩

variable {α}

theorem mem_admissible : f ∈ admissible α A ↔
    ∃ (n : ℕ) (a b : Fin n → B), (∀ i, a i ∈ A) ∧ ∀ g, f g = ∑ i, b i * α g⁻¹ (a i) := by
  refine ⟨fun h => ?_, fun ⟨n, a, b, mem, e⟩ => ?_⟩
  · rw [admissible, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
    obtain ⟨n, b, v, rfl⟩ := Submodule.mem_span_set'.1 h
    choose a mem e using fun i => (v i).2
    exact ⟨n, a, b, mem, fun g => by simp only [Finset.sum_apply, ← e]; rfl⟩
  · rw [show f = ∑ i, b i • orbitMap α (a i) from funext fun g => by rw [e, Finset.sum_apply]; rfl]
    exact sum_mem fun i _ => Subalgebra.smul_mem _ (orbitMap_mem α (mem i)) _

theorem admissible_le_top : admissible α A ≤ admissible α ⊤ :=
  Algebra.adjoin_mono (Set.image_mono (Set.subset_univ _))

theorem translate_mem_admissible (h : f ∈ admissible α A) (γ : G) : (fun g => α γ (f (g * γ))) ∈ admissible α A := by
  obtain ⟨n, a, b, mem, e⟩ := mem_admissible.1 h
  exact mem_admissible.2 ⟨n, a, fun i => α γ (b i), mem, by simp [e]⟩

theorem inv_mem_admissible (h : f ∈ admissible α A) : (fun g => α g⁻¹ (f g⁻¹)) ∈ admissible α ⊤ := by
  obtain ⟨n, a, b, -, e⟩ := mem_admissible.1 h
  exact mem_admissible.2 ⟨n, b, a, by simp, by simp [e, mul_comm]⟩

theorem eventually_mem_admissible (h : f ∈ admissible α ⊤) {t : B} (ne : t ≠ 0)
    (clear : ∀ a, ∀ᶠ m : ℕ in atTop, t ^ m * a ∈ A) {χ : G → B} (hχ : ∀ g, α g⁻¹ t = χ g * t) :
    ∀ᶠ m : ℕ in atTop, (fun g => χ g ^ m * f g) ∈ admissible α A := by
  obtain ⟨n, a, b, -, e⟩ := mem_admissible.1 h
  filter_upwards [eventually_all.2 fun i => clear (a i)] with m mem
  refine mem_admissible.2 ⟨n, _, fun i => b i / t ^ m, mem, fun g => ?_⟩
  simp only [e, Finset.mul_sum, map_mul, map_pow, hχ, mul_pow]
  exact Finset.sum_congr rfl fun i _ => by field_simp

theorem exists_admissible {V : Type} [AddCommGroup V] [Module k V] {S : Set (B ⊗[k] V)}
    (span : Submodule.span B S = ⊤) (φ : Module.Dual k V) (mem : ∀ d ∈ S, φ.baseChange B d ∈ A) (v : V) :
    ∃ F ∈ admissible α A, ∀ g (r : V →ₗ[k] V), (∀ d ∈ S, TensorProduct.map (α g).toLinearMap r d = d) →
      algebraMap k B (φ (r v)) = F g := by
  obtain ⟨n, b, d, e⟩ := Submodule.mem_span_set'.1 (span ▸ Submodule.mem_top : (1 : B) ⊗ₜ[k] v ∈ Submodule.span B S)
  refine ⟨_, mem_admissible.2 ⟨n, fun i => φ.baseChange B (d i), b, fun i => mem _ (d i).2, fun _ => rfl⟩,
    fun g r fix => ?_⟩
  have key (x) : α g⁻¹ (φ.baseChange B (TensorProduct.map (α g).toLinearMap r x)) =
      Module.Dual.baseChange B (φ ∘ₗ r) x := by
    induction x with
    | zero => simp
    | tmul a v => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have := congrArg (Module.Dual.baseChange B (φ ∘ₗ r)) e.symm
  rw [Module.Dual.baseChange_apply_tmul, ← Algebra.algebraMap_eq_smul_one, map_sum] at this
  exact this.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, ← key, fix _ (d i).2, smul_eq_mul])

theorem baseChange_sum_mem {V : Type} [AddCommGroup V] [Module k V] (φ : Module.Dual k V) {n : ℕ} {a : Fin n → B}
    (mem : ∀ i, a i ∈ A) (v : Fin n → V) : φ.baseChange B (∑ i, a i ⊗ₜ v i) ∈ A := by
  simpa using sum_mem fun i (_ : i ∈ Finset.univ) => A.smul_mem (mem i) (φ (v i))

variable (α A) in
def admissibleAlong {Γ : Type} (i : G → Γ) : Subalgebra k (Γ → k) :=
  ((admissible α A).restrictScalars k).comap (Pi.algHom _ _ fun g => (Algebra.ofId k B).comp (Pi.evalAlgHom k _ (i g)))

theorem mem_admissibleAlong {Γ : Type} {i : G → Γ} {f : Γ → k} :
    f ∈ admissibleAlong α A i ↔ (fun g => algebraMap k B (f (i g))) ∈ admissible α A := Iff.rfl

theorem mem_admissibleAlong_of_period {Γ : Type} {i : G → Γ} {χ : Γ → k} {t : B} (ne : t ≠ 0) (mem : t ∈ A)
    (h : ∀ g, α g⁻¹ t = algebraMap k B (χ (i g)) * t) : χ ∈ admissibleAlong α A i :=
  mem_admissibleAlong.2 <| mem_admissible.2 ⟨1, fun _ => t, fun _ => t⁻¹, fun _ => mem, fun g => by
    rw [Fin.sum_univ_one, h]; field_simp⟩

theorem inv_mem_admissibleAlong {Γ : Type} [Group Γ] {i : G →* Γ} {f : Γ → k} (h : f ∈ admissibleAlong α A i) :
    (fun g => f g⁻¹) ∈ admissibleAlong α ⊤ i := by
  simpa [mem_admissibleAlong] using inv_mem_admissible (mem_admissibleAlong.1 h)

theorem eventually_mem_admissibleAlong {Γ : Type} {i : G → Γ} {f χ : Γ → k} (h : f ∈ admissibleAlong α ⊤ i) {t : B}
    (ne : t ≠ 0) (clear : ∀ a, ∀ᶠ m : ℕ in atTop, t ^ m * a ∈ A) (hχ : ∀ g, α g⁻¹ t = algebraMap k B (χ (i g)) * t) :
    ∀ᶠ m : ℕ in atTop, χ ^ m * f ∈ admissibleAlong α A i := by
  simpa [mem_admissibleAlong] using eventually_mem_admissible (mem_admissibleAlong.1 h) ne clear hχ

theorem mem_admissible_of_cosets {x : B} (mem : x ∈ A) (finite : (Set.range fun g => α g x).Finite) {f : G → k}
    (h : ∀ γ, ∃ F ∈ admissible α A, ∀ g, α g x = x → algebraMap k B (f (g * γ)) = F g) :
    (fun g => algebraMap k B (f g)) ∈ admissible α A := by
  refine mem_of_patch (orbitMap_mem α mem) (finite.subset (Set.range_subset_iff.2 fun g => ⟨g⁻¹, rfl⟩)) fun γ => ?_
  obtain ⟨F, hF, e⟩ := h γ
  refine ⟨_, translate_mem_admissible hF γ⁻¹, fun g same => ?_⟩
  rw [← e _ (by simpa [orbitMap_apply] using congrArg (α g) same.symm)]
  simp

variable (fixed : ∀ b : B, (∀ g, α g b = b) → ∃ c, algebraMap k B c = b)
include fixed

theorem injective_liftBaseChange : Function.Injective ((orbitMap α).toLinearMap.liftBaseChange B) := by
  let e := Module.Free.chooseBasis k B
  refine LinearMap.injective_of_linearIndependent (e.baseChange B).span_eq ?_
  simp only [Function.comp_def, Module.Basis.baseChange_apply, LinearMap.liftBaseChange_tmul, one_smul]
  refine linearIndependent_iff_finset_linearIndependent.2 fun s => Fintype.linearIndependent_iff.2 fun c hc => ?_
  let W := LinearMap.ker (Fintype.linearCombination B fun i : s => orbitMap α (e i))
  have hW (c) : c ∈ W ↔ ∀ g, ∑ i : s, c i * α g⁻¹ (e i) = 0 := by
    simp only [W, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff, Finset.sum_apply]; rfl
  by_contra ne
  obtain ⟨c, hc, -, i, one, fix⟩ := exists_eigen_relation W (fun g => (α g).toRingHom) (fun _ _ => 1)
    (fun γ c hc => (hW _).2 fun g => by simpa using congrArg (α γ) ((hW c).1 hc (g * γ))) .univ c hc
    (fun e => ne (congrFun e)) (by simp)
  choose q hq using fun i => fixed (c i) fun g => by simpa using fix g i
  have := Fintype.linearIndependent_iff.1 (e.linearIndependent.comp _ Subtype.val_injective) q
    (by simpa [Algebra.smul_def, hq] using (hW c).1 hc 1) i
  simp [← hq, this] at one

theorem exists_periodMatrix {n : Type} [Fintype n] [DecidableEq n] (τ : G →* Matrix n n k)
    (h : ∀ i j, (fun g => algebraMap k B (τ g i j)) ∈ admissible α A) :
    ∃ M : Matrix n n B, (∀ i j, M i j ∈ A) ∧ M.det ≠ 0 ∧ ∀ g, (τ g).map (algebraMap k B) * M.map (α g) = M := by
  let Θ := (orbitMap α).toLinearMap.liftBaseChange B
  have hΘ (b a : B) (g) : Θ (b ⊗ₜ a) g = b * α g⁻¹ a := rfl
  let e := Module.Free.chooseBasis k B
  let coeff (β) : B ⊗[k] B →ₗ[k] B := (TensorProduct.lid k B).toLinearMap ∘ₗ (e.coord β).rTensor B
  have hc (β) (b a : B) : coeff β (b ⊗ₜ a) = e.repr b β • a := rfl
  have tensor (i j) : ∃ T, (∀ g, Θ T g = algebraMap k B (τ g i j)) ∧ ∀ β, coeff β T ∈ A := by
    obtain ⟨m, a, b, mem, eq⟩ := mem_admissible.1 (h i j)
    exact ⟨∑ i, b i ⊗ₜ a i, fun g => by simp only [map_sum, Finset.sum_apply, hΘ, eq],
      fun β => by rw [map_sum]; exact sum_mem fun i _ => A.smul_mem (mem i) _⟩
  choose T hT mem using tensor
  have move (γ) (x) : (∀ g, Θ ((α γ⁻¹).toLinearMap.lTensor B x) g = Θ x (γ * g)) ∧
      ∀ β, coeff β ((α γ⁻¹).toLinearMap.lTensor B x) = α γ⁻¹ (coeff β x) := by
    induction x with
    | zero => simp
    | tmul b a => simp [hΘ, hc]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx.1, hx.2, hy.1, hy.2, implies_true, and_self]
  have expand (x) : ∀ᶠ s in atTop, Θ x 1 = ∑ β ∈ s, e β * coeff β x := by
    induction x with
    | zero => simp
    | tmul b a =>
      filter_upwards [eventually_ge_atTop (e.repr b).support] with s hs
      have := e.linearCombination_repr b
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at this
      simpa [hΘ, hc, Finset.sum_mul] using congrArg (· * a) this.symm
    | add x y hx hy =>
      filter_upwards [hx, hy] with s hx hy
      simp only [map_add, Pi.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
  let S : Set (n → B) := {v | (∀ i, v i ∈ A) ∧ ∀ g i, ∑ l, algebraMap k B (τ g i l) * α g (v l) = v i}
  have period (β j) : (fun i => coeff β (T i j)) ∈ S := ⟨fun i => mem i j β, fun γ i => by
    have : (α γ⁻¹).toLinearMap.lTensor B (T i j) = ∑ l, τ γ i l • T l j :=
      injective_liftBaseChange fixed (funext fun g => by
        change Θ _ g = Θ _ g
        rw [(move _ _).1, hT, map_sum]
        simp only [LinearMap.map_smul_of_tower, Finset.sum_apply, Pi.smul_apply, hT]
        simp [Matrix.mul_apply, Algebra.smul_def])
    have := congrArg (fun x => α γ (coeff β x)) this.symm
    simp only [(move _ _).2, map_sum, map_smul] at this
    simpa [Algebra.smul_def] using this⟩
  have span : ⊤ ≤ Submodule.span B S := by
    rw [← (Pi.basisFun B n).span_eq, Submodule.span_le, Set.range_subset_iff]
    intro j
    obtain ⟨s, hs⟩ := (eventually_all.2 fun i => expand (T i j)).exists
    rw [show Pi.basisFun B n j = ∑ β ∈ s, e β • fun i => coeff β (T i j) from funext fun i => by
      simpa [hT, Matrix.one_apply, Pi.single_apply] using hs i]
    exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span (period β j))
  let b := (Module.Basis.ofSpan span).reindex ((Module.Basis.ofSpan span).indexEquiv (Pi.basisFun B n))
  have hb (j) : b j ∈ S := Module.Basis.ofSpan_subset span ⟨_, (Module.Basis.reindex_apply ..).symm⟩
  exact ⟨.of fun i j => b j i, fun i j => (hb j).1 i,
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 b.linearIndependent)).ne_zero,
    fun g => Matrix.ext fun i j => (hb j).2 g i⟩

theorem exists_periodMatrix_pair {n : Type} [Fintype n] [DecidableEq n] (τ τ' : G →* Matrix n n k)
    (h : ∀ i j, (fun g => algebraMap k B (τ g i j)) ∈ admissible α A)
    (h' : ∀ i j, (fun g => algebraMap k B (τ' g i j)) ∈ admissible α A) {t : B} (ne : t ≠ 0) {χ : G → k}
    (hχ : ∀ g, α g⁻¹ t = algebraMap k B (χ g) * t) {w : ℕ} (pair : ∀ g, (τ' g).transpose * τ g = χ g ^ w • 1) :
    ∃ M N : Matrix n n B, (∀ i j, M i j ∈ A) ∧ (∀ i j, N i j ∈ A) ∧ M * N = t ^ w • 1 ∧
      ∀ g, (τ g).map (algebraMap k B) * M.map (α g) = M := by
  obtain ⟨M, mem, det, act⟩ := exists_periodMatrix fixed τ h
  obtain ⟨M', mem', det', act'⟩ := exists_periodMatrix fixed τ' h'
  have key (g) : M'.transpose * M = algebraMap k B (χ g) ^ w • (M'.transpose * M).map (α g).toRingHom := by
    conv_lhs => rw [← act g, ← act' g, Matrix.transpose_mul, mul_assoc, ← mul_assoc _ _ (M.map _),
      ← Matrix.transpose_map (M := τ' g), ← Matrix.map_mul, pair, Matrix.map_smul' _ _ _ (map_mul _)]
    rw [Matrix.map_one _ (map_zero _) (map_one _), smul_mul_assoc, one_mul, mul_smul_comm, map_pow, Matrix.map_mul]
    rfl
  choose Q hQ using fun i j => fixed ((t ^ w)⁻¹ * (M'.transpose * M) i j) fun g => by
    have e : t = algebraMap k B (χ g) * α g t := by simpa using congrArg (α g) (hχ g)
    have e' : (M'.transpose * M) i j = algebraMap k B (χ g) ^ w * α g ((M'.transpose * M) i j) := congrFun₂ (key g) i j
    conv_rhs => rw [e, e', inv_mul_eq_div, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul (e ▸ ne)))]
    rw [inv_mul_eq_div, map_div₀, map_pow]
  have hQ : (Matrix.of Q).map (algebraMap k B) = (t ^ w)⁻¹ • (M'.transpose * M) := Matrix.ext hQ
  have unit : IsUnit (Matrix.of Q).det := by
    rw [isUnit_iff_ne_zero, ← map_ne_zero (algebraMap k B), RingHom.map_det, RingHom.mapMatrix_apply, hQ]
    simp [ne, det, det']
  refine ⟨M, (Matrix.of Q)⁻¹.map (algebraMap k B) * M'.transpose, mem,
    fun i j => sum_mem fun l _ => mul_mem (algebraMap_mem _ _) (mem' _ _), ?_, act⟩
  rw [← inv_smul_eq_iff₀ (pow_ne_zero w ne), ← smul_mul_assoc, mul_eq_one_comm, mul_assoc, mul_smul_comm, ← hQ,
    ← Matrix.map_mul, Matrix.nonsing_inv_mul _ unit, Matrix.map_one _ (map_zero _) (map_one _)]

theorem exists_periodMatrix_along {Γ n : Type} [Group Γ] [Fintype n] [DecidableEq n] (ι : G →* Γ)
    (τ : Γ →* Matrix n n k) (χ : Γ →* k) (w : ℕ) (h : ∀ i j, (fun g => τ g i j) ∈ admissibleAlong α A ι)
    (h' : ∀ i j, (fun g => χ g ^ w * τ g⁻¹ i j) ∈ admissibleAlong α A ι) {t : B} (ne : t ≠ 0)
    (hχ : ∀ g, α g⁻¹ t = algebraMap k B (χ (ι g)) * t) :
    ∃ M N : Matrix n n B, (∀ i j, M i j ∈ A) ∧ (∀ i j, N i j ∈ A) ∧ M * N = t ^ w • 1 ∧
      ∀ g, (τ (ι g)).map (algebraMap k B) * M.map (α g) = M :=
  let τ' : Γ →* Matrix n n k := ⟨⟨fun g => χ g ^ w • (τ g⁻¹).transpose, by simp⟩, by simp [smul_smul, mul_pow, mul_comm]⟩
  exists_periodMatrix_pair fixed (τ.comp ι) (τ'.comp ι) h (fun i j => h' j i) ne hχ fun g => by
    simp [τ', ← map_mul]

attribute [irreducible] admissible admissibleAlong

end FontaineMazurTheory.DeRham.Kummer
