import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.SemisimpleRepresentations

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Module Function Representation TensorProduct
open scoped Quaternion

variable {k G V W I : Type} [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Fintype I]

theorem mem_span_baseChange {L : Type} [Field L] [Algebra k L] (ρ : Representation k G V) {x : End L (L ⊗[k] V)}
    (h : ∀ g, Commute ((ρ g).baseChange L) x) :
    x ∈ Submodule.span L (LinearMap.baseChange L '' {f : End k V | ∀ g, Commute (ρ g) f}) := by
  classical
  let b := finBasis k V
  let c := Free.chooseBasis k L
  let m := LinearMap.toMatrix (Algebra.TensorProduct.basis L b) (Algebra.TensorProduct.basis L b)
  have : x = ∑ t ∈ Finset.univ.biUnion fun i : _ × _ => (c.repr (m x i.1 i.2)).support,
      c t • (Matrix.toLin b b ((m x).map (c.coord t))).baseChange L := m.injective <| by
    ext i j
    rw [← c.linearCombination_repr (m x i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i : _ × _ => (c.repr (m x i.1 i.2)).support) (Finset.mem_univ (i, j))) _ (by simp)]
    simp only [map_sum, map_smul, m, LinearMap.toMatrix_baseChange, LinearMap.toMatrix_toLin, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.map_apply, Basis.coord_apply]
    simp [Algebra.smul_def, mul_comm]
  rw [this]
  refine sum_mem fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun g => ?_, rfl⟩)
  refine (LinearMap.toMatrix b b).injective (Matrix.ext fun i j => ?_)
  have := congrArg (fun y => c.coord t (m y i j)) (h g).eq
  simp only [m, LinearMap.toMatrix_mul, LinearMap.toMatrix_baseChange, Matrix.mul_apply, Matrix.map_apply,
    ← Algebra.commutes _ (LinearMap.toMatrix _ _ x _ _), ← Algebra.smul_def, map_sum, map_smul] at this
  simpa only [LinearMap.toMatrix_mul, LinearMap.toMatrix_toLin, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul,
    mul_comm (c.coord t _)] using this

theorem exists_projector {ρ : Representation k G V} (h : ρ.IsSemisimpleRepresentation) (N : Subrepresentation ρ) :
    ∃ p : End k V, p * p = p ∧ (∀ g, Commute (ρ g) p) ∧ ∀ g, LinearMap.trace k V (p * ρ g) = N.toRepresentation.character g := by
  obtain ⟨r, hr⟩ := AutomorphicGLn.Factors.exists_retract h (f := AutomorphicGLn.Factors.incl N) Subtype.val_injective
  refine ⟨N.toSubmodule.subtype ∘ₗ r.toLinearMap, LinearMap.ext fun v => congrArg Subtype.val (hr (r v)),
    fun g => (((AutomorphicGLn.Factors.incl N).comp r).isIntertwining' g).symm, fun g => ?_⟩
  exact (LinearMap.trace_comp_comm' (r.toLinearMap ∘ₗ ρ g) N.toSubmodule.subtype).trans
    (congrArg _ (LinearMap.ext fun v => hr (N.toRepresentation g v)))

theorem schur [IsAlgClosed k] {ρ : Representation k G W} (h : ρ.IsIrreducible) {f : End k W}
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) : ∃ c : k, ∀ x, f x = c • x := by
  obtain ⟨c, e⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2
    ⟨f, fun g => LinearMap.ext (hf g)⟩
  exact ⟨c, fun x => (DFunLike.congr_fun e x).symm⟩

variable (k I W) in
def mix (n : ℕ) : (I → Matrix (Fin n) (Fin n) k) →ₐ[k] End k (I × Fin n → W) :=
  .ofLinearMap (LinearMap.mk₂ k (fun u x i => ∑ b, u i.1 i.2 b • x (i.1, b))
    (by intros; ext; simp [add_smul, Finset.sum_add_distrib]) (by intros; ext; simp [Finset.smul_sum, mul_smul])
    (by intros; ext; simp [Finset.sum_add_distrib]) (by intro c u x; ext; simp [Finset.smul_sum, smul_comm c]))
    (LinearMap.ext fun x => funext fun i => by simp [Matrix.one_apply])
    fun u v => LinearMap.ext fun x => funext fun i => by
      simpa [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm

theorem mix_apply {n : ℕ} (u x i) : mix k W I n u x i = ∑ b, u i.1 i.2 b • x (i.1, b) := rfl

section Mix
variable {n : ℕ} {ρ : I → Representation k G W}

theorem mix_injective [Nontrivial W] : Injective (mix k W I n) := by
  classical
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  refine (injective_iff_map_eq_zero _).2 fun u h => funext fun i => Matrix.ext fun a b => ?_
  simpa [mix_apply, Pi.single_apply, hw] using congrFun (LinearMap.congr_fun h (Pi.single (i, b) w)) (i, a)

theorem mix_commute (u g) : Commute (piRep (fun i : I × Fin n => ρ i.1) g) (mix k W I n u) :=
  LinearMap.ext fun x => funext fun i => by simp [mix_apply]

theorem mix_trace (u g) : LinearMap.trace k _ (mix k W I n u * piRep (fun i : I × Fin n => ρ i.1) g) =
    ∑ i, (u i).trace * (ρ i).character g := by
  classical
  simp only [trace_pi (U := fun _ : I × Fin n => W), Fintype.sum_prod_type, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [character, ← smul_eq_mul _ (LinearMap.trace _ _ _), ← map_smul]
  exact congrArg _ (LinearMap.ext fun x => by simp [mix_apply, Pi.single_apply, apply_ite])

variable [IsAlgClosed k] (irr : ∀ i, (ρ i).IsIrreducible) (inj : Injective fun i => (ρ i).character)
include irr inj

theorem exists_mix {f} (h : ∀ g, Commute (piRep (fun i : I × Fin n => ρ i.1) g) f) : ∃ u, mix k W I n u = f := by
  classical
  let B (i j : I × Fin n) : (ρ j.1).IntertwiningMap (ρ i.1) :=
    ⟨LinearMap.proj i ∘ₗ f ∘ₗ LinearMap.single k (fun _ => W) j, fun g => LinearMap.ext fun x =>
      (congrArg (f · i) (funext fun l => by by_cases e : l = j <;> simp [e])).trans
        (congrFun (LinearMap.congr_fun (h g) (Pi.single j x)) i).symm⟩
  choose u hu using fun i a b => schur (irr i) (f := (B (i, a) (i, b)).toLinearMap) ((B (i, a) (i, b)).isIntertwining)
  refine ⟨fun i => .of (u i), LinearMap.pi_ext fun ⟨j, b⟩ x => funext fun ⟨i, a⟩ => ?_⟩
  change _ = (B (i, a) (j, b)).toLinearMap x
  by_cases e : i = j
  · subst e
    rw [hu]
    simp [mix_apply, Pi.single_apply]
  rw [(IsIrreducible.bijective_or_eq_zero (B (i, a) (j, b))).resolve_left fun bij =>
    e (inj (char_iso ((B (i, a) (j, b)).ofBijective bij)).symm)]
  simp [mix_apply, e]

theorem characters_independent [Nontrivial W] {c : I → k} (h : ∀ g, ∑ i, c i * (ρ i).character g = 0) (i) : c i = 0 := by
  have ss := semisimple_pi (fun i : I × Fin 1 => ρ i.1) fun _ => inferInstance
  obtain ⟨μ, e⟩ := exists_of_commute ss (x := mix k W I 1 fun i => c i • 1) fun f hf => by
    obtain ⟨u, rfl⟩ := exists_mix irr inj hf
    exact Commute.map (funext fun i => by simp) _
  have := semisimple_iff_trace.1 ss μ fun g => by rw [LinearMap.trace_mul_comm, e, mix_trace]; simpa using h g
  rw [e, map_eq_zero_iff _ mix_injective] at this
  simpa using congrFun this i

end Mix

theorem antisymm [IsAlgClosed k] {ρ : Representation k G (Fin 2 → k)} (irr : ρ.IsIrreducible)
    (β : LinearMap.BilinForm k (Fin 2 → k)) (h : ∀ g x y, β (ρ g x) (ρ g y) = LinearMap.det (ρ g) * β x y) (x y) :
    β x y = -β y x := by
  let ω (x y : Fin 2 → k) := x 0 * y 1 - x 1 * y 0
  have det (f : End k (Fin 2 → k)) (x y) : ω (f x) (f y) = LinearMap.det f * ω x y := by
    obtain ⟨f, rfl⟩ := Matrix.toLin'.surjective f
    simp [ω, Matrix.det_fin_two]; ring
  obtain ⟨T, hT⟩ : ∃ T : End k (Fin 2 → k), ∀ x y, β x y = ω (T x) y := by
    obtain ⟨b, rfl⟩ := Matrix.toBilin'.surjective β
    exact ⟨Matrix.toLin' !![b 0 1, b 1 1; -b 0 0, -b 1 0], fun x y => by
      simp [ω, Matrix.toBilin'_apply, dotProduct]; ring⟩
  obtain ⟨c, hc⟩ := schur irr (f := T) fun g x => by
    have e (y) : ω (T (ρ g x)) y = ω (ρ g (T x)) y := by rw [← ρ.self_inv_apply g y, ← hT, h, det, hT]
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [ω] using e ![0, 1], by simpa [ω] using e ![1, 0]⟩)
  simp [hT, hc, ω]; ring

section Order
variable {M : Type} [Field M] [NumberField M] [IsAlgClosed k] {n : ℕ}

variable (k n) in
def scalars : M →+* (M →+* k) → Matrix (Fin n) (Fin n) k := RingHom.pi fun ι => (algebraMap k _).comp ι

theorem scalars_apply (x : M) (ι : M →+* k) : scalars k n x ι = ι x • (1 : Matrix (Fin n) (Fin n) k) :=
  Algebra.algebraMap_eq_smul_one (A := Matrix (Fin n) (Fin n) k) (ι x)

structure IsForm (D : Subring ((M →+* k) → Matrix (Fin n) (Fin n) k)) : Prop where
  smul (q : ℚ) : ∀ u ∈ D, (q : k) • u ∈ D
  span (u) : u ∈ Submodule.span k (D : Set ((M →+* k) → Matrix (Fin n) (Fin n) k))
  trace : ∀ u ∈ D, ∃ x : M, ∀ ι, (u ι).trace = ι x

theorem isRat_sum (x : M) : IsRat (∑ ι : M →+* k, ι x) :=
  ⟨Algebra.trace ℚ M x, by
    rw [← eq_ratCast (algebraMap ℚ k), trace_eq_sum_embeddings k]
    exact Fintype.sum_bijective RingHom.toRatAlgHom (RingHom.equivRatAlgHom M k).bijective _ _ fun _ => rfl⟩

theorem IsForm.scalars_mem {D : Subring ((M →+* k) → Matrix (Fin n) (Fin n) k)} (h : IsForm D) (x : M) :
    scalars k n x ∈ D := by
  classical
  let T : ((M →+* k) → Matrix (Fin n) (Fin n) k) →ₗ[k] k := ∑ ι, Matrix.traceLinearMap _ k k ∘ₗ LinearMap.proj ι
  have hT (u) : T u = ∑ ι, (u ι).trace := by simp [T]
  obtain ⟨w, hw, s, hs, key⟩ := exists_rational D.toAddSubmonoid h.smul (h.span (scalars k n x))
  have eq (u) : T (w * u) = T (scalars k n x * u) := by
    refine LinearMap.eqOn_span (f := T ∘ₗ LinearMap.mulLeft k w) (g := T ∘ₗ LinearMap.mulLeft k _) (fun d hd => ?_) (h.span u)
    refine key (T ∘ₗ LinearMap.mulRight k d) (fun y hy => ?_) ?_
    · obtain ⟨t, ht⟩ := h.trace _ (D.mul_mem (hs y hy) hd)
      simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, hT, ht] using isRat_sum t
    · obtain ⟨t, ht⟩ := h.trace _ hd
      simpa [hT, ht, scalars_apply] using isRat_sum (k := k) (x * t)
  obtain rfl : w = scalars k n x := funext fun ι => Matrix.ext_iff_trace_mul_right.2 fun u => by
    simpa [hT, Pi.single_apply, apply_ite] using eq (Pi.single ι u)
  exact hw

variable {D : Subring ((M →+* k) → Matrix (Fin 2) (Fin 2) k)}

theorem IsForm.sq (h : IsForm D) {u} (hu : u ∈ D) (tr : ∀ ι, (u ι).trace = 0) : ∃ a, u * u = scalars k 2 a := by
  obtain ⟨t, ht⟩ := h.trace _ (D.mul_mem hu hu)
  refine ⟨t / 2, funext fun ι => ?_⟩
  have : u ι 1 1 = -u ι 0 0 := eq_neg_of_add_eq_zero_right ((Matrix.trace_fin_two _).symm.trans (tr ι))
  rw [scalars_apply, map_div₀, ← ht, map_ofNat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two, Matrix.mul_apply, this] <;> ring

theorem IsForm.exists_sq (h : IsForm D) (L : End k ((M →+* k) → Matrix (Fin 2) (Fin 2) k)) (mem : ∀ u ∈ D, L u ∈ D)
    (tr : ∀ u ι, (L u ι).trace = 0) (ne : ¬ ∀ u, L u * L u = 0) : ∃ u ∈ D, ∃ a ≠ 0, L u * L u = scalars k 2 a := by
  contrapose! ne
  have zero (u) (hu : u ∈ D) : L u * L u = 0 := by
    obtain ⟨a, e⟩ := h.sq (mem u hu) (tr u)
    rw [e, not_not.1 fun n => ne u hu a n e, map_zero]
  let B (u) := (LinearMap.mulLeft k (L u) + LinearMap.mulRight k (L u)) ∘ₗ L
  have ext (u) (H : ∀ v ∈ D, L u * L v + L v * L u = 0) (v) : L u * L v + L v * L u = 0 :=
    LinearMap.eqOn_span (f := B u) (g := 0) H (h.span v)
  intro u
  have := ext u (fun v hv => (add_comm _ _).trans <| ext v (fun w hw => by
    simpa [mul_add, add_mul, zero v hv, zero w hw] using zero _ (D.add_mem hw hv)) u) u
  rwa [← two_smul k, smul_eq_zero_iff_right two_ne_zero] at this

theorem IsForm.exists_first (h : IsForm D) : ∃ i ∈ D, (∀ ι, (i ι).trace = 0) ∧ ∃ a ≠ 0, i * i = scalars k 2 a := by
  let L : End k ((M →+* k) → Matrix (Fin 2) (Fin 2) k) :=
    LinearMap.compLeft ((2 : k) • LinearMap.id - (Matrix.traceLinearMap (Fin 2) k k).smulRight (1 : Matrix (Fin 2) (Fin 2) k)) _
  have hL (u ι) : L u ι = (2 : k) • u ι - (u ι).trace • 1 := rfl
  have tr (u ι) : (L u ι).trace = 0 := by simp [hL, mul_comm]
  obtain ⟨ι⟩ : Nonempty (M →+* k) := inferInstance
  have mem (u) (hu : u ∈ D) : L u ∈ D := by
    obtain ⟨t, ht⟩ := h.trace u hu
    convert D.sub_mem (h.smul 2 u hu) (h.scalars_mem t)
    funext ι
    simp [hL, ht, scalars_apply]
  obtain ⟨u, hu, e⟩ := h.exists_sq L mem tr fun z => by
    simpa [hL, Matrix.mul_apply] using congrArg (· ι 0 0) (z fun _ => !![0, 1; 1, 0])
  exact ⟨_, mem u hu, tr u, e⟩

theorem IsForm.exists_second (h : IsForm D) {i} (hi : i ∈ D) (tr : ∀ ι, (i ι).trace = 0) {a : M} (ha : a ≠ 0)
    (sq : i * i = scalars k 2 a) : ∃ j ∈ D, j * i = -(i * j) ∧ ∃ b ≠ 0, j * j = scalars k 2 b := by
  have mem (u) (hu : u ∈ D) := D.sub_mem (D.mul_mem hi hu) (D.mul_mem hu hi)
  obtain ⟨ι⟩ : Nonempty (M →+* k) := inferInstance
  obtain ⟨u, hu, e⟩ := h.exists_sq (LinearMap.mulLeft k i - LinearMap.mulRight k i) mem
    (fun u ι => by simp [Matrix.trace_mul_comm (i ι)]) fun z => by
      have t : i ι 1 1 = -i ι 0 0 := eq_neg_of_add_eq_zero_right ((Matrix.trace_fin_two _).symm.trans (tr ι))
      have z (u : Matrix (Fin 2) (Fin 2) k) : ((i ι * u - u * i ι) * (i ι * u - u * i ι)) 0 0 = 0 :=
        congrArg (· ι 0 0) (z fun _ => u)
      simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two] at z
      have r : i ι 1 0 = 0 := by simpa using z !![0, 1; 0, 0]
      have q : i ι 0 1 = 0 := by simpa using z !![0, 0; 1, 0]
      have p : i ι 0 0 = 0 := by simpa [r, q, t, ← neg_add', -neg_add_rev] using z !![0, 1; 1, 0]
      simpa [Matrix.mul_apply, scalars_apply, p, q, ha] using congrArg (· ι 0 0) sq.symm
  refine ⟨_, mem u hu, ?_, e⟩
  have : i * i * u = u * (i * i) := by rw [sq]; funext ι; simp [scalars_apply]
  simp only [sub_mul, mul_sub, neg_sub, mul_assoc] at this ⊢
  rw [this]

end Order

theorem exists_quaternion {M R : Type} [Field M] [Ring R] [Algebra M R] (D : Subring R) (hM : ∀ x, algebraMap M R x ∈ D)
    {a b : M} {i j : R} (hi : i ∈ D) (hj : j ∈ D) (ii : i * i = algebraMap M R a) (jj : j * j = algebraMap M R b)
    (ji : j * i = -(i * j)) : ∃ r : ℍ[M, a, b] →ₐ[M] R, ∀ x, r x ∈ D := by
  refine ⟨QuaternionAlgebra.Basis.liftHom ⟨i, j, i * j, by simp [ii, Algebra.smul_def], by simp [jj, Algebra.smul_def],
    rfl, by simpa using ji⟩, fun x => ?_⟩
  simp only [QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift, Algebra.smul_def]
  exact add_mem (add_mem (add_mem (hM _) (mul_mem (hM _) hi)) (mul_mem (hM _) hj)) (mul_mem (hM _) (mul_mem hi hj))

theorem exists_unitsRep {R : Type} [Ring R] [Algebra k R] (r : R →ₐ[k] End k V) :
    ∃ ρ : Representation k Rˣ V, ∀ g, ρ g = r g.1 := ⟨r.toMonoidHom.comp (Units.coeHom _), fun _ => rfl⟩

theorem exists_preimage {R : Type} [Ring R] [Algebra k R] (r : R →ₐ[k] End k V) {ρ : Representation k G V}
    (h : ∀ g, ∃ x, r x = ρ g) (μ) : ∃ x, r x = ρ.asAlgebraHom μ :=
  (Submodule.span_le (p := r.toLinearMap.range)).2 (Set.range_subset_iff.2 h) (asAlgebraHom_mem ρ μ)

set_option maxHeartbeats 800000 in
theorem quaternion_commutant {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (r : ℍ[k, a, b] →ₐ[k] End k V) (dim : finrank k V = 4) :
    ∃ θ : ℍ[k, a, b] →ₐ[k] End k V, Injective θ ∧ ∀ f, (∀ x, Commute f (r x)) → f ∈ θ.range := by
  let i : ℍ[k, a, b]ˣ := ⟨⟨0, 1, 0, 0⟩, ⟨0, a⁻¹, 0, 0⟩, by ext <;> simp [ha], by ext <;> simp [ha]⟩
  let j : ℍ[k, a, b]ˣ := ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, b⁻¹, 0⟩, by ext <;> simp [hb], by ext <;> simp [hb]⟩
  have dec (x : ℍ[k, a, b]) : x = x.re • 1 + x.imI • i.1 + x.imJ • j.1 + x.imK • (i * j).1 := by ext <;> simp [i, j]
  have key {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (r : ℍ[k, a, b] →ₐ[k] End k V)
      (dim : finrank k V = 4) : ∃ ρ : Representation k ℍ[k, a, b]ˣ V, (∀ g, ρ g = r g.1) ∧ ρ.IsSemisimpleRepresentation ∧
      ρ.character = fun g => 4 * g.1.re := by
    have zero (g : ℍ[k, a, b]ˣ) (x) (h : g.1 * x = -(x * g.1)) : LinearMap.trace k V (r x) = 0 := by
      have := LinearMap.trace_mul_comm k (r g⁻¹.1) (r (g.1 * x))
      rw [← map_mul, ← map_mul, g.inv_mul_cancel_left, h, neg_mul, g.mul_inv_cancel_right, map_neg, map_neg] at this
      exact CharZero.eq_neg_self_iff.1 this
    have tr (x) : LinearMap.trace k V (r x) = 4 * x.re := by
      conv_lhs => rw [dec x]
      simp only [map_add, map_smul, zero j i (by ext <;> simp [i, j]), zero i j (by ext <;> simp [i, j]),
        zero i (i * j).1 (by ext <;> simp [i, j])]
      simp [dim, mul_comm]
    obtain ⟨ρ, hρ⟩ := exists_unitsRep r
    refine ⟨ρ, hρ, semisimple_iff_trace.2 fun μ h => ?_, funext fun g => by rw [character, hρ, tr]⟩
    obtain ⟨x, e⟩ : ∃ x, r x = ρ.asAlgebraHom μ := exists_preimage r (fun g => ⟨_, (hρ g).symm⟩) μ
    have z (g : ℍ[k, a, b]ˣ) : 4 * (g.1 * x).re = 0 := by rw [← tr, map_mul, e, ← hρ]; exact h g
    obtain rfl : x = 0 := QuaternionAlgebra.ext (by simpa using z 1) (by simpa [i, ha] using z i)
      (by simpa [j, hb] using z j) (by simpa [i, j, ha, hb] using z (i * j))
    rw [← e, map_zero]
  obtain ⟨ρ, hρ, ss, c⟩ := key (Algebra.lmul k ℍ[k, a, b]) (QuaternionAlgebra.finrank_eq_four _ _ _)
  obtain ⟨τ, hτ, ss', c'⟩ := key r dim
  obtain ⟨e, he⟩ : ∃ e : ℍ[k, a, b] ≃ₗ[k] V, ∀ x y, e (x * y) = r x (e y) := by
    obtain ⟨e⟩ := nonempty_equiv ss ss' (c.trans c'.symm)
    have u (g : ℍ[k, a, b]ˣ) (y) : e.toLinearEquiv (g.1 * y) = r g (e.toLinearEquiv y) := by
      have := e.isIntertwining _ _ g y
      rwa [hρ, hτ] at this
    refine ⟨e.toLinearEquiv, fun x y => ?_⟩
    rw [dec x]
    simp only [add_mul, smul_mul_assoc, map_add, map_smul, u, one_mul, map_one, LinearMap.add_apply,
      LinearMap.smul_apply, End.one_apply]
  let m : ℍ[k, a, b] →ₐ[k] End k ℍ[k, a, b] := (Algebra.lsmul k k _).comp QuaternionAlgebra.starAe.toAlgHom
  let θ := (e.conjAlgEquiv k).toAlgHom.comp m
  have hθ (x y) : θ x (e y) = e (y * star x) := congrArg (fun y => e (y * star x)) (e.symm_apply_apply y)
  refine ⟨θ, fun x y h => ?_, fun f hf => ⟨star (e.symm (f (e 1))), LinearMap.ext fun y => ?_⟩⟩
  · simpa [hθ] using LinearMap.congr_fun h (e 1)
  · obtain ⟨y, rfl⟩ := e.surjective y
    refine (hθ _ y).trans ?_
    rw [star_star, he, e.apply_symm_apply, ← End.mul_apply, ← hf y, End.mul_apply, ← he, mul_one]

end ShtukaTheory.Abelian.TateModuleRepresentations
