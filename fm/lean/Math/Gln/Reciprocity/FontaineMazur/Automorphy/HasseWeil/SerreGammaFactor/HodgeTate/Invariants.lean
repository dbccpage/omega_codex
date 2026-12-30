import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.FontaineExteriorWeights

open TensorProduct Matrix FontaineMazurTheory.DeRham.Kummer FontaineMazurTheory.Local.Hodge

namespace FontaineMazurTheory.Automorphy.Serre.Tate

variable {k L B G : Type} [Field k] [Field L] [Algebra k L] [Field B] [Algebra k B] [Group G] {α : G →* B ≃ₐ[k] B} {r : ℕ}

theorem mem_span_fixed {W ι : Type} [AddCommGroup W] [Module B W] [Fintype ι] (T : G → W →+ W) (f : G → W) (b : ι → B) (w : ι → W)
    (semilinear : ∀ g (b : B) w, T g (b • w) = α g b • T g w) (orbit : ∀ g g', T g (f g') = f (g * g')) (eq : ∀ g, f g = ∑ i, α g (b i) • w i) :
    f 1 ∈ Submodule.span B {w | ∀ g, T g w = w} := by
  obtain ⟨κ, a, inj, span, independent⟩ := exists_linearIndependent' B fun i g => α g (b i)
  have := Fintype.ofInjective a inj
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun B).1 (span.ge (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨v, hv⟩ : ∃ v : κ → W, ∀ g, f g = ∑ x, α g (b (a x)) • v x := ⟨fun x => ∑ i, c i x • w i, fun g => by
    simp only [eq, Finset.smul_sum, smul_smul]
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_comm
    rw [← Finset.sum_smul]
    exact congrArg (· • w i) (by simpa [mul_comm] using (congrFun (hc i) g).symm)⟩
  rw [hv]
  refine sum_mem fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span fun g => Module.eval_apply_injective B (LinearMap.ext fun φ => ?_))
  refine Fintype.linearIndependent_iffₛ.1 independent (fun x => φ (T g (v x))) (fun x => φ (v x)) (funext fun g' => ?_) x
  simpa [hv, semilinear, mul_comm] using congrArg φ (orbit g (g⁻¹ * g'))

theorem span_fixedPeriods (ρ : G →* Matrix (Fin r) (Fin r) L) (V : Submodule k (Matrix (Fin r) (Fin r) L)) [FiniteDimensional k V]
    (mem : ∀ g, ρ g ∈ V) (admissible : IsAdmissible α ρ ⊤) : Submodule.span B (fixedPeriods α ρ) = ⊤ := by
  obtain ⟨m, X, φ, expand⟩ : ∃ (m : ℕ) (X : Fin m → Matrix (Fin r) (Fin r) L) (φ : Fin m → Matrix (Fin r) (Fin r) L →ₗ[k] k),
      ∀ g, ρ g = ∑ x, φ x (ρ g) • X x := by
    have X := Module.finBasis k V
    choose φ eq using fun x => LinearMap.dualMap_surjective_of_injective V.subtype_injective (X.coord x)
    refine ⟨_, (X ·), φ, fun g => ?_⟩
    have := congrArg V.subtype (X.sum_repr ⟨ρ g, mem g⟩).symm
    simp only [map_sum, map_smul, ← Module.Basis.coord_apply, ← eq] at this
    exact this
  choose n a b _ eq using fun x => mem_admissible.1 (admissible (φ x))
  have coord x g : algebraMap k B (φ x (ρ g)) = ∑ i, α g (b x i) * a x i := by simpa using congrArg (α g) (eq x g)
  refine Submodule.eq_top_iff'.2 fun d => d.induction_on (zero_mem _) (fun c v => ?_) fun _ _ => add_mem
  rw [show c ⊗ₜ[k] v = α 1 c ⊗ₜ (ρ 1 *ᵥ v) by simp]
  refine mem_span_fixed (α := α) (fun g => (TensorProduct.map (α g).toAlgHom.toLinearMap ((ρ g).mulVecLin.restrictScalars k)).toAddMonoidHom)
    (fun g => α g c ⊗ₜ (ρ g *ᵥ v)) (fun p : Σ x, Fin (n x) => c * b p.1 p.2) (fun p => a p.1 p.2 ⊗ₜ (X p.1 *ᵥ v))
    (fun g b w => ?_) (fun g g' => by simp) fun g => ?_
  · induction w with
    | zero => simp
    | tmul c v => simp [smul_tmul']
    | add x y a b => simp only [smul_add, map_add, a, b]
  · rw [expand g, sum_mulVec, tmul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_mulVec, ← smul_tmul, Algebra.smul_def, coord, mul_comm, Finset.mul_sum, sum_tmul]
    simp only [smul_tmul', map_mul, smul_eq_mul, mul_assoc]

end FontaineMazurTheory.Automorphy.Serre.Tate
