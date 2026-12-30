import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Approximation.KneserFactor
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Approximation.WeakApproximation
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.Basic
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces

noncomputable section

namespace SteinbergRankThree

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology Function
open scoped MatrixGroups Pointwise

variable [Datum]

def Split.directFactor {K : Type} [NormedField K] (s : Split K) : DirectFactor (G × SL(3, ℚ_[ℓ])) SL(3, K) where
  incl := (MonoidHom.inl ..).comp s.sl
  proj := s.slAt.comp (.fst ..)
  proj_incl := s.slAt_sl
  conj g m := Prod.ext (s.conj_sl g.1 m) (by simp)
  continuous_incl := s.continuous_sl.prodMk continuous_const
  continuous_proj := s.continuous_slAt.fst'

def lamFactor : DirectFactor (G × SL(3, ℚ_[ℓ])) SL(3, ℚ_[ℓ]) :=
  ⟨.inr .., .snd .., fun _ => rfl, fun _ _ => Prod.ext (by simp) rfl, .prodMk_right 1, continuous_snd⟩

namespace Approximation

theorem isInducing_val : IsInducing fun g : G => g.1.1 := by
  refine .of_comp (g := fun x : Addr => (x, MulOpposite.op (x ^ 2 - trd x • x + reducedMiddleCoeff x • 1))) (by fun_prop) (by fun_prop) ?_
  convert Units.isInducing_embedProduct.comp (IsInducing.subtypeVal (t := (G : Set Addrˣ))) using 1
  refine funext fun g => Prod.ext rfl (congrArg MulOpposite.op (Units.eq_inv_of_mul_eq_one_left ?_))
  rw [mul_add, mul_sub, ← pow_succ', Alg.cube, mul_smul_comm, mul_smul_comm, mul_one, sq, G.reducedNorm₂, map_one]; abel

theorem eventually_algEquiv : ∀ᶠ v : Place E in cofinite, Nonempty (Alg (v.adicCompletion E) ≃ₐ[v.adicCompletion E] M3 (v.adicCompletion E)) := by
  filter_upwards [eventually_split, eventually_cofinite_ne lam] with v ⟨s, e, _⟩ h
  replace e (r) : Away.fin v h r = s.val r := (e r).symm
  refine Alg.nonempty_algEquiv (x := Addr.fin v h (s.single (.diagonal ![1, 0, 0]))) (fun z => ?_) ?_
  · have := congrArg trd z
    rw [Addr.reducedTrace_fin, e, ← s.trace_mat, s.mat_single] at this
    simp [Fin.sum_univ_three] at this
  · rw [Addr.reducedNorm_fin, e, ← s.det_mat, s.mat_single]; simp [Fin.prod_univ_three]

theorem exists_near {S : Set (Place E)} (fin : S.Finite) (x : G) {N : ℕ} (n : N ≠ 0) :
    ∃ γ : Γ, ∀ v ∈ S, ∀ h, ‖Alg.coords (Addr.fin v h (addr γ.1 - x.1.1))‖ ≤ ‖(N : v.adicCompletion E)‖ := by
  classical
  have := (fin.sdiff (t := {lam})).fintype
  obtain ⟨γ, a⟩ := Γ.exists_near_pi (K := fun v : ↥(S \ {lam}) => v.1.adicCompletion E) (fun v => (Scal.factor v.1 v.2.2).val)
    (fun v => Scal.Factor.continuous_val _) (fun a => ⟨∑ v, Addr.single v.1 v.2.2 (a v), fun v => by
      show Addr.fin v.1 v.2.2 _ = _
      rw [map_sum, Fintype.sum_eq_single v fun w n => Addr.fin_single_ne v.2.2 w.2.2 (Subtype.val_injective.ne n.symm) (a w)]
      exact Addr.fin_single v.2.2 (a v)⟩) x (ε := fun v => ‖(N : v.1.adicCompletion E)‖) fun v => norm_pos_iff.2 (Nat.cast_ne_zero.2 n)
  exact ⟨γ, fun v m h => (a ⟨v, m, h⟩).le⟩

variable {H : Subgroup G} (mem : ∀ (K : Type) [NontriviallyNormedField K] (s : Split K) m, s.sl m ∈ H)
include mem

theorem exists_correction {g : G} (m : g ∈ H) (x : G) (T : Finset (Place E))
    (split : ∀ v ∈ T, Nonempty (Alg (v.adicCompletion E) ≃ₐ[v.adicCompletion E] M3 (v.adicCompletion E))) :
    ∃ y ∈ H, ∀ v h, (v ∈ T → Addr.fin v h y.1.1 = Addr.fin v h x.1.1) ∧ (v ∉ T → Addr.fin v h y.1.1 = Addr.fin v h g.1.1) := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨g, m, by simp⟩
  | insert w T _ ih =>
    obtain ⟨⟨ρ⟩, split⟩ := (Finset.forall_mem_insert ..).1 split
    obtain ⟨y, m, e⟩ := ih split
    obtain rfl | k := eq_or_ne w lam
    · exact ⟨y, m, fun v h => by simpa only [Finset.mem_insert, h, false_or] using e v h⟩
    let : NontriviallyNormedField (w.adicCompletion E) :=
      ⟨(algebraMap E _ (uniformiser w))⁻¹, by rw [norm_inv, norm_uniformiser, inv_inv]; exact one_lt_pnorm' w⟩
    let s := Split.ofAlgEquiv k ρ
    have q : (y * s.sl (s.slAt (y⁻¹ * x))).1.1 = y.1.1 * (1 + Addr.single w k (Addr.fin w k (y.1⁻¹.1 * x.1.1) - 1)) := by
      show y.1.1 * (1 + s.single (s.mat (y.1⁻¹.1 * x.1.1) - 1)) = _
      rw [Split.ofAlgEquiv_single, Split.ofAlgEquiv_mat, map_sub ρ.symm, ρ.symm_apply_apply, map_one]
    refine ⟨_, mul_mem m (mem _ s (s.slAt (y⁻¹ * x))), fun v h => ?_⟩
    rw [q, map_mul, map_add, map_one]
    obtain rfl | n := eq_or_ne v w
    · rw [Addr.fin_single, add_sub_cancel, ← map_mul]; simp
    · simpa only [Addr.fin_single_ne h k n, add_zero, mul_one, Finset.mem_insert, n, false_or] using e v h

theorem exists_real_correction {g : G} (m : g ∈ H) (x : G) : ∃ y ∈ H, y.1.1 - x.1.1 ∈ Addr.finite ∧ ∀ v h, Addr.fin v h y.1.1 = Addr.fin v h g.1.1 := by
  classical
  refine ⟨g * G.real (G.realPart (g⁻¹ * x)), mul_mem m ?_, ?_, fun v h => ?_⟩
  · exact Subgroup.pi_mem_of_mulSingle_mem (H := H.comap G.real) _ fun w => by rw [Subgroup.mem_comap, G.real_mulSingle]; exact mem ..
  · have : G.realPart (g * G.real (G.realPart (g⁻¹ * x))) = G.realPart x := by simp
    rw [← realMat_eq_zero, map_sub, sub_eq_zero]; exact funext fun w => congrArg (· w |>.1) this
  · have (a : InfinitePlace E → M3 ℝ) : Addr.fin v h (realAddr a) = 0 := by rw [← realMat_realAddr a, realAddr_realMat]; simp
    rw [Subgroup.coe_mul, Units.val_mul, G.val_real, map_mul, map_add, this]; simp

theorem eq_top (c : IsClosed (H : Set G)) (rat : ∀ γ, Γ.toG γ ∈ H) (x : G) : x ∈ H := by
  refine c.closure_subset ?_
  rw [isInducing_val.closure_eq_preimage_closure_image]
  refine (mem_closure_iff_nhds_basis (Addr.hasBasis_small.nhds_of_zero x.1.1)).2 fun N n => ?_
  obtain ⟨γ, near⟩ := exists_near eventually_algEquiv x n
  have far := (Addr.eventually_integral (addr γ.1 - x.1.1)).and (eventually_norm_nat E n)
  obtain ⟨T, t⟩ := (Set.Finite.inter_of_left far {v | Nonempty (Alg (v.adicCompletion E) ≃ₐ[v.adicCompletion E] M3 (v.adicCompletion E))}).exists_finset
  obtain ⟨y, m, e⟩ := exists_correction mem (rat γ) x T fun v m => ((t v).1 m).2
  obtain ⟨z, m, f, q⟩ := exists_real_correction mem m x
  have : z.1.1 - x.1.1 ∈ Addr.multiples N := Addr.mem_multiples_iff_fin.2 fun v h => by
    rw [map_sub, q]
    refine (em (v ∈ T)).elim (fun m => by simp [(e v h).1 m]) fun m => ?_
    rw [(e v h).2 m, ← map_sub]
    rw [t] at m
    by_contra b
    exact m ⟨fun p => b (p.2 ▸ p.1 h), by_contra fun s => b (near v s h)⟩
  refine ⟨_, ⟨z, m, rfl⟩, fun i => ⟨?_, this i⟩⟩
  rw [← Away.inf_apply, Addr.realUnit_smul_eq_iff.1 ((Addr.mem_finite.1 f).trans (smul_zero _).symm)]
  classical simp

end Approximation

theorem DirectFactor.mem_of_isClosed {K : Type} [NontriviallyNormedField K] (F : DirectFactor (G × SL(3, ℚ_[ℓ])) SL(3, K)) {H : Subgroup (G × SL(3, ℚ_[ℓ]))}
    (c : IsClosed (H : Set (G × SL(3, ℚ_[ℓ])))) (rat : ∀ γ, (Γ.toG γ, Γ.toSL γ) ∈ H) (h : ∀ m, F.incl m ∈ H) (x) : x ∈ H := by
  obtain ⟨C, C', k, k', co⟩ := Γ.cocompact
  have : LocallyCompactSpace (M3 ℚ_[ℓ]) := inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℚ_[ℓ]))
  have : LocallyCompactSpace SL(3, ℚ_[ℓ]) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have A {L : Type} [NontriviallyNormedField L] (F' : DirectFactor (G × SL(3, ℚ_[ℓ])) SL(3, L)) (φ : D →+* M3 L)
      (e : ∀ γ, (F'.proj (Γ.toG γ, Γ.toSL γ)).1 = φ γ.1) (d : DenseRange fun γ => F'.proj (Γ.toG γ, Γ.toSL γ)) (m) : F'.incl m ∈ H :=
    F'.incl_mem_of_incl_mem F c (Γ.toG.prod Γ.toSL) rat (fun a b q => Subtype.ext <| Units.ext <| φ.injective <| by rw [← e, ← e]; exact congrArg (·.1) q)
      d (k.prod k') (fun g => co g.1 g.2) h m
  have l (m) : (1, m) ∈ H := A lamFactor matL (fun _ => rfl) (Γ.denseRange_of_mat denseRange_matL fun _ => rfl) m
  have : (x.1, 1) ∈ H := Approximation.eq_top (H := H.comap (MonoidHom.inl G SL(3, ℚ_[ℓ]))) (fun L _ s => A s.directFactor (s.mat.comp addr) (fun _ => rfl) s.denseRange_slAt)
    (c.preimage (.prodMk_left 1)) (fun γ => by simpa using mul_mem (rat γ) (l (Γ.toSL γ)⁻¹)) x.1
  simpa using mul_mem this (l x.2)

theorem DirectFactor.denseRange {K : Type} [NontriviallyNormedField K] (F : DirectFactor (G × SL(3, ℚ_[ℓ])) SL(3, K)) :
    DenseRange fun p : Γ × SL(3, K) => (Γ.toG p.1, Γ.toSL p.1) * F.incl p.2 := fun x => by
  have : F.incl.range.Normal := ⟨by rintro _ ⟨m, rfl⟩ g; exact ⟨_, (F.conj g m).symm⟩⟩
  refine closure_mono ?_ <| F.mem_of_isClosed (H := ((Γ.toG.prod Γ.toSL).range ⊔ F.incl.range).topologicalClosure) isClosed_closure
    (fun γ => subset_closure (Subgroup.mem_sup_left ⟨γ, rfl⟩)) (fun m => subset_closure (Subgroup.mem_sup_right ⟨m, rfl⟩)) x
  rw [Subgroup.mul_normal]
  rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
  exact ⟨(γ, m), rfl⟩

omit [Datum] in
theorem exists_compact_of_denseRange {Λ A B : Type*} [Group Λ] [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A]
    [IsTopologicalGroup B] {f : Λ →* A} {g : Λ →* B} (d : DenseRange g) {C C'} (k : IsCompact C) (k' : IsCompact C')
    (co : ∀ a b, ∃ γ, f γ * a ∈ C ∧ g γ * b ∈ C') {V} (h : V ∈ 𝓝 (1 : B)) : ∃ C, IsCompact C ∧ ∀ a b, ∃ γ, f γ * a ∈ C ∧ g γ * b ∈ V := by
  obtain ⟨T, t⟩ := k'.elim_finite_subcover (fun γ => (g γ * ·) ⁻¹' interior V) (fun _ => isOpen_interior.preimage (by fun_prop)) fun b _ =>
    Set.mem_iUnion.2 (d.exists_mem_open (isOpen_interior.preimage (continuous_mul_const b)) ⟨b⁻¹, by simpa [mem_interior_iff_mem_nhds]⟩)
  refine ⟨_, (T.finite_toSet.image f).isCompact.mul k, fun a b => ?_⟩
  obtain ⟨γ, p, q⟩ := co a b
  obtain ⟨δ, m, q⟩ := Set.mem_iUnion₂.1 (t q)
  refine ⟨δ * γ, ?_⟩
  simp only [map_mul, mul_assoc]
  exact ⟨Set.mul_mem_mul ⟨δ, m, rfl⟩ p, interior_subset q⟩

end SteinbergRankThree
