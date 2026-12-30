import Gln.GaussianModel.Foundations.SlidingFunctions.SatoTate.CompactForms
import Gln.GaussianModel.Foundations.Motives.ArtinInduction.Characters

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix MeasureTheory ComplexConjugate Function
variable {n d : ℕ}

section
variable {Γ : Type*} [Monoid Γ] {π : Γ →* Mat n}

theorem exists_left_inv {I : Type} [Fintype I] [DecidableEq I] {π : Γ → Mat n} (i : IsIrreducible π) {T : Γ → Matrix I I ℂ} {A : Matrix I (Fin n) ℂ}
    (z : A ≠ 0) (e : ∀ g, T g * A = A * π g) : ∃ B : Matrix (Fin n) I ℂ, B * A = 1 := by
  obtain k | k := i.2 A.toLin'.ker fun g x (m : A *ᵥ x = 0) => show A *ᵥ _ = 0 by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, m, mulVec_zero]
  · obtain ⟨B, e⟩ := A.toLin'.exists_leftInverse_of_injective k
    exact ⟨B.toMatrix', toLin'.injective (by simpa)⟩
  · simp [z] at k

theorem irreducible_of_unitary {Γ : Type*} {π : Γ → Mat n} (pos : 0 < n) (u : ∀ g, ∃ g', star (π g) = π g')
    (s : ∀ M, (∀ g, Commute M (π g)) → ∃ c : ℂ, M = c • 1) : IsIrreducible π := by
  refine ⟨pos, fun V h => ?_⟩
  let W := V.comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  obtain ⟨P, e⟩ := EquivLike.surjective (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) W.starProjection
  have p (x) : P *ᵥ x = W.starProjection (.toLp 2 x) := e ▸ rfl
  have mem (x) : P *ᵥ x ∈ V := p x ▸ W.starProjection_apply_mem _
  have fix {x} (m : x ∈ V) : P *ᵥ x = x := by rw [p, W.starProjection_eq_self_iff.2 m]
  have adj : star P = P := EquivLike.injective (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (by rw [map_star, e]; exact isSelfAdjoint_starProjection W)
  have k (g) : P * π g * P = π g * P := ext_iff_mulVec.2 fun x => by simpa only [← mulVec_mulVec] using fix (h g _ (mem x))
  obtain ⟨c, rfl⟩ := s P fun g => by
    obtain ⟨g', e⟩ := u g
    simpa [commute_iff_eq, ← e, adj, ← mul_assoc, k] using congr(star $(k g')).symm
  by_cases z : c = 0
  · exact .inl (eq_bot_iff.2 fun x m => by simpa [z] using (fix m).symm)
  · exact .inr (eq_top_iff.2 fun x _ => by simpa [smul_mulVec, V.smul_mem_iff z] using mem x)

end

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

theorem class_mem [TopologicalSpace.MetrizableSpace H] {V : Submodule ℂ C(H, ℂ)} (c : IsClosed (V : Set C(H, ℂ)))
    (h : ∀ (n) (π : H →ₜ* Mat n) (f : C(H, ℂ)), IsIrreducible π → (∀ g, f g = (π g).trace) → f ∈ V) (f : C(H, ℂ))
    (e : ∀ g x, f (g * x * g⁻¹) = f x) : f ∈ V := by
  borelize H
  obtain ⟨μ, _, _⟩ := Galois.exists_haar H
  obtain ⟨I, χ, k⟩ := Motives.Induction.exists_characters μ
  refine closure_minimal (Submodule.span_le.2 (range_subset_iff.2 fun i => ?_)) c (k.dense f fun x y => by simp [← e y (x * y), mul_assoc])
  obtain ⟨ι, _, _, π, c, u, s, t⟩ := k.rep i
  cases isEmpty_or_nonempty ι
  · simp [show χ i = 0 by ext; simp [t, trace]]
  let e := reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)
  refine h _ ⟨(e : _ →* _).comp π, c.matrix_reindex _ _⟩ _ (irreducible_of_unitary Fintype.card_pos (fun g => ⟨g⁻¹, congr(e $(u g))⟩) fun M m => ?_)
    fun g => (t g).trans (Equiv.sum_comp (Fintype.equivFin ι).symm _).symm
  obtain ⟨M, rfl⟩ := e.surjective M
  exact (s M fun g => (m g).of_map e.injective).imp fun c h => by rw [h, map_smul, map_one]

theorem connected_of_characters
    (h : ∀ (n) (π : H →ₜ* Mat n), IsIrreducible π → (range π).Finite → ∀ g, π g = 1) : ConnectedSpace H := by
  suffices ∀ W : Set H, IsClopen W → 1 ∈ W → W = univ from connectedSpace_iff_clopen.2 ⟨⟨1⟩, fun W c =>
    (em' (1 ∈ W)).imp (fun m => compl_univ_iff.1 (this _ c.compl m)) (this W c)⟩
  intro W c m
  obtain ⟨N, l⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one c m
  refine eq_univ_of_forall fun g => l ?_
  classical
  have := class_mem (H := H ⧸ N.toSubgroup) (V := (ContinuousMap.evalCLM ℂ (g : H ⧸ N.toSubgroup) - ContinuousMap.evalCLM ℂ (1 : H ⧸ N.toSubgroup) : _ →L[ℂ] ℂ).ker)
    (ContinuousLinearMap.isClosed_ker _) (fun n π f i t => ?_) ⟨fun x => if x = 1 then 0 else 1, continuous_of_discreteTopology⟩ (by simp)
  · simpa using! this
  have : π g = 1 := h n (π.comp ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩) ⟨i.1, fun V s => i.2 V (QuotientGroup.mk_surjective.forall.2 s)⟩
    ((finite_range π).subset (range_comp_subset_range _ π)) g
  simp [t, this]

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

def integralMap : C(H, ℂ) →L[ℂ] ℂ := (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

@[simp] theorem integralMap_apply (f) : integralMap μ f = ∫ x, f x ∂μ :=
  ((L1.integral_eq' ℂ _).symm.trans (L1.integral_eq_integral _)).trans (integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f))

theorem integral_eq_zero {I : Type} [Fintype I] [DecidableEq I] (T : H →ₜ* Matrix I I ℂ) (π : H →ₜ* Mat n)
    (h : ∀ A : Matrix I (Fin n) ℂ, (∀ g, T g * A = A * π g) → A = 0) (a b i j) : ∫ x, T x a b * π x⁻¹ i j ∂μ = 0 := by
  have k (a j) : Integrable (fun x => T x a b * π x⁻¹ i j) μ :=
    (((map_continuous T).matrix_elem a b).mul (((map_continuous π).comp continuous_inv).matrix_elem i j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine congr($(h (.of fun a j => ∫ x, T x a b * π x⁻¹ i j ∂μ) fun g => ?_) a j)
  ext a j
  simp only [mul_apply, of_apply, ← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ fun _ _ => (k ..).const_mul _, ← integral_finsetSum _ fun _ _ => (k ..).mul_const _, eq_comm, ← integral_mul_left_eq_self _ g]
  congr 1 with x
  conv_lhs => simp only [mul_assoc, ← Finset.mul_sum, ← mul_apply, ← map_mul]
  simp only [← mul_assoc, ← Finset.sum_mul, ← mul_apply, ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

end

def tensor {R : Type*} [CommRing R] (d : ℕ) : Matrix (Fin n) (Fin n) R →* Matrix (Fin d → Fin n) (Fin d → Fin n) R where
  toFun x := .of fun a b => ∏ i, x (a i) (b i)
  map_one' := by ext; simp [one_apply, Finset.prod_boole, funext_iff]
  map_mul' x y := by ext; simp [mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem tensor_apply {R : Type*} [CommRing R] (x : Matrix (Fin n) (Fin n) R) (a b) : tensor d x a b = ∏ i, x (a i) (b i) := rfl

theorem isPoly_tensor : IsPoly (tensor d : Mat n → _) := .of_entries fun a b => .prod .univ fun i => IsPoly.id.entry (a i) (b i)

theorem tensor_smul (t : ℂ) (x : Mat n) : tensor d (t • x) = t ^ d • tensor d x := by ext; simp [tensor_apply, Finset.prod_mul_distrib]

@[elab_as_elim] theorem polynomials.monomials {P : (Mat n → ℂ) → Prop} {f} (m : f ∈ polynomials (Mat n))
    (entry : ∀ (d) (a b), P (tensor d · a b)) (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (c : ℂ) f, P f → P (c • f)) : P f := by
  let M : Submonoid (Mat n → ℂ) :=
    { carrier := {f | ∃ d a b, f = (tensor d · a b)}
      one_mem' := ⟨0, ![], ![], by ext; simp [tensor_apply]⟩
      mul_mem' := fun ⟨_, a, b, e⟩ ⟨_, a', b', f⟩ => ⟨_, Fin.append a a', Fin.append b b', by ext; simp [e, f, tensor_apply, Fin.prod_univ_add]⟩ }
  have : f ∈ Algebra.adjoin ℂ (M : Set (Mat n → ℂ)) := Algebra.adjoin_le (range_subset_iff.2 fun L => by
    have : ⇑L = ∑ i, ∑ j, L (single i j 1) • fun x : Mat n => x i j := funext fun x => by
      conv_lhs => rw [x.matrix_eq_sum_single]
      simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (L _)]
      simp only [← smul_eq_mul, ← map_smul]; simp
    rw [this]
    exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨1, ![i], ![j], by simp [tensor_apply]⟩)) _) m
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, M.closure_eq] at this
  exact Submodule.span_induction (p := fun f _ => P f) (by rintro _ ⟨d, a, b, rfl⟩; apply entry) (by simpa using smul 0 _ (entry 0 ![] ![]))
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) this

theorem IsForm.exists_tensor {G : Submonoid (Mat n)} {H} (f : IsForm G (mats H)) {m} (π : H →ₜ* Mat m) (i : Fin m) :
    ∃ (d : ℕ) (A : Matrix (Fin d → Fin n) (Fin m) ℂ), (∀ h : H, tensor d h.1.1 * A = A * π h) ∧ A ≠ 0 := by
  have := f.compactSpace
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  obtain ⟨μ, _, _⟩ := Galois.exists_haar H
  have v : Continuous fun h : H => h.1.1 := by fun_prop
  let P : StarSubalgebra ℂ C(H, ℂ) :=
    { __ := ((polynomials (Mat n)).map (AlgHom.pi fun h : H => Pi.evalAlgHom ℂ _ h.1.1)).comap (ContinuousMap.coeFnAlgHom ℂ)
      star_mem' := by
        rintro x ⟨p, m, e⟩
        suffices ∃ q : Mat n → ℂ, IsPoly q ∧ ∀ h ∈ mats H, conj (p h) = q h from
          this.imp fun q k => ⟨k.1.mem, funext fun h => (k.2 _ (val_mem_mats.2 h.2)).symm.trans congr(conj ($e h))⟩
        refine polynomials.induction (motive := fun p _ => ∃ q : Mat n → ℂ, IsPoly q ∧ ∀ h ∈ mats H, conj (p h) = q h) f.real
          (fun c => ⟨_, .const _, fun _ _ => rfl⟩) ?_ ?_ m
        · exact fun _ _ _ _ ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, a.add b, fun h m => by simp [e h m, f h m]⟩
        · exact fun _ _ _ _ ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, a.mul b, fun h m => by simp [e h m, f h m]⟩ }
  have dense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints P fun x y e => by
    obtain ⟨a, b, e⟩ : ∃ a b, x.1.1 a b ≠ y.1.1 a b := by contrapose! e; ext; apply e
    exact ⟨_, ⟨⟨_, v.matrix_elem a b⟩, ⟨_, (IsPoly.id.entry a b).mem, rfl⟩, rfl⟩, e⟩
  by_contra! z
  let c : C(H, ℂ) := ⟨fun x => π x⁻¹ i i, ((map_continuous π).comp continuous_inv).matrix_elem i i⟩
  let L := (integralMap μ).comp ((ContinuousLinearMap.mul ℂ _).flip c)
  have : L (star c) = 0 := closure_minimal (s := (P : Set C(H, ℂ))) (t := L.ker) (by
    rintro x ⟨p, m, e⟩
    suffices ∃ y, L y = 0 ∧ ∀ h, y h = p h.1.1 by obtain ⟨y, a, b⟩ := this; rwa [show x = y by ext h; rw [b]; exact congr($e h).symm]
    refine polynomials.monomials m (fun d a b => ?_) (fun _ _ ⟨x, a, e⟩ ⟨y, b, f⟩ => ⟨x + y, by simp [a, b, e, f]⟩) fun c _ ⟨x, a, e⟩ => ⟨c • x, by simp [a, e]⟩
    have t (a b) : Continuous fun h : H => tensor d h.1.1 a b := (polynomials.continuous (isPoly_tensor.entry a b).mem).comp v
    exact ⟨⟨_, t a b⟩, (integralMap_apply ..).trans
      (integral_eq_zero μ ⟨(tensor d).comp ((Units.coeHom _).comp H.subtype), continuous_matrix t⟩ π (z d) a b i i), fun _ => rfl⟩) L.isClosed_ker (dense.ge trivial)
  have pos : 0 < ∫ x, ‖c x‖ ^ 2 ∂μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _) (fun _ => sq_nonneg _) (by simp [c])
  simp [L, Complex.mul_conj'] at this
  exact pos.ne' (Complex.ofReal_eq_zero.1 (by simpa [← integral_complex_ofReal]))

end GaussianFoundations.SlidingFunctions.SatoTate
