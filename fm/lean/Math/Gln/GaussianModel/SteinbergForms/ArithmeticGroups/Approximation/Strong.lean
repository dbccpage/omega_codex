import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximation.KneserFactor
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximation.Weak
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Basic
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.CocompactLattice
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.InfinitePlaces

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology Function
open scoped MatrixGroups Pointwise

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)}

def Split.directFactor {K : Type} [NormedField K] (s : Split B (Away S) K) : DirectFactor (NormOneGroup B (Away S)) SL(n, K) :=
  ⟨s.sl, s.slAt, s.slAt_sl, s.conj_sl, s.continuous_sl, s.continuous_slAt⟩

namespace Approximation

theorem isInducing_val : IsInducing fun g : NormOneGroup B (Away S) => g.1.1 := by
  refine .of_comp (g := fun x : (Alg B (Away S)) => (x, MulOpposite.op x.adj)) (by fun_prop) (by fun_prop) ?_
  convert Units.isInducing_embedProduct.comp (IsInducing.subtypeVal (t := (NormOneGroup B (Away S) : Set (Alg B (Away S))ˣ))) using 1
  refine funext fun g => Prod.ext rfl (congrArg MulOpposite.op (Units.eq_inv_of_mul_eq_one_left ?_))
  rw [Alg.mul_adj, G.reducedNorm₂, map_one]

variable {H : Subgroup (NormOneGroup B (Away S))} (mem : ∀ (K : Type) [NontriviallyNormedField K] (s : Split B (Away S) K) m, s.sl m ∈ H)
include mem

theorem exists_correction {g : NormOneGroup B (Away S)} (m : g ∈ H) (x : NormOneGroup B (Away S)) (T : Finset (Place F))
    (split : ∀ v ∈ T, Nonempty (Alg B (v.adicCompletion F) ≃ₐ[v.adicCompletion F] Mat (v.adicCompletion F))) :
    ∃ y ∈ H, ∀ v h, (v ∈ T → Addr.fin v h y.1.1 = Addr.fin v h x.1.1) ∧ (v ∉ T → Addr.fin v h y.1.1 = Addr.fin v h g.1.1) := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨g, m, by simp⟩
  | insert w T _ ih =>
    obtain ⟨⟨ρ⟩, split⟩ := (Finset.forall_mem_insert ..).1 split
    obtain ⟨y, m, e⟩ := ih split
    by_cases k : w ∈ S
    · exact ⟨y, m, fun v h => by simpa only [Finset.mem_insert, (ne_of_mem_of_not_mem k h).symm, false_or] using e v h⟩
    let s := Split.ofAlgEquiv k ρ
    have q : (y * s.sl (s.slAt (y⁻¹ * x))).1.1 = y.1.1 * (1 + Addr.single w k (Addr.fin w k (y.1⁻¹.1 * x.1.1) - 1)) := by
      show y.1.1 * (1 + s.single (s.mat (y.1⁻¹.1 * x.1.1) - 1)) = _
      rw [Split.ofAlgEquiv_single, Split.ofAlgEquiv_mat, map_sub ρ.symm, ρ.symm_apply_apply, map_one]
    refine ⟨_, mul_mem m (mem _ s (s.slAt (y⁻¹ * x))), fun v h => ?_⟩
    rw [q, map_mul, map_add, map_one]
    obtain rfl | n := eq_or_ne v w
    · rw [Addr.fin_single, add_sub_cancel, ← map_mul]; simp
    · simpa only [Addr.fin_single_ne h k n, add_zero, mul_one, Finset.mem_insert, n, false_or] using e v h

theorem exists_real_correction {g : NormOneGroup B (Away S)} (m : g ∈ H) (x : NormOneGroup B (Away S)) : ∃ y ∈ H, y.1.1 - x.1.1 ∈ Adelic.finite B S ∧ ∀ v h, Addr.fin v h y.1.1 = Addr.fin v h g.1.1 := by
  classical
  refine ⟨g * NormOneGroup.real B S (G.realPart (g⁻¹ * x)), mul_mem m ?_, ?_, fun v h => ?_⟩
  · exact Subgroup.pi_mem_of_mulSingle_mem (H := H.comap (NormOneGroup.real B S)) _ fun w => by rw [Subgroup.mem_comap, G.real_mulSingle]; exact mem ..
  · have : G.realPart (g * NormOneGroup.real B S (G.realPart (g⁻¹ * x))) = G.realPart x := by simp
    rw [← realMat_eq_zero, map_sub, sub_eq_zero]; exact funext fun w => congrArg (· w |>.1) this
  · rw [Subgroup.coe_mul, Units.val_mul, map_mul, G.fin_real, mul_one]

theorem eq_top (c : IsClosed (H : Set (NormOneGroup B (Away S)))) (rat : ∀ γ, NormOneGroup.of _ γ ∈ H) (x : NormOneGroup B (Away S)) : x ∈ H := by
  refine c.closure_subset ?_
  rw [isInducing_val.closure_eq_preimage_closure_image]
  refine (mem_closure_iff_nhds_basis (Addr.hasBasis_small.nhds_of_zero x.1.1)).2 fun N n => ?_
  obtain ⟨γ, near⟩ := Γ.exists_near ((eventually_algEquiv B).mono fun _ => Exists.nonempty) x (ε := fun v => ‖(N : v.adicCompletion F)‖) fun v => norm_pos_iff.2 (Nat.cast_ne_zero.2 n)
  have far := (Addr.eventually_integral (Alg.of _ γ.1.1 - x.1.1)).and (eventually_norm_nat F n)
  obtain ⟨T, t⟩ := (Set.Finite.inter_of_left far {v | Nonempty (Alg B (v.adicCompletion F) ≃ₐ[v.adicCompletion F] Mat (v.adicCompletion F))}).exists_finset
  obtain ⟨y, m, e⟩ := exists_correction mem (rat γ) x T fun v m => ((t v).1 m).2
  obtain ⟨z, m, f, q⟩ := exists_real_correction mem m x
  have : z.1.1 - x.1.1 ∈ Adelic.multiples B S N := Addr.mem_multiples_iff_fin.2 fun v h => by
    rw [map_sub, q]
    refine (em (v ∈ T)).elim (fun m => by simp [(e v h).1 m]) fun m => ?_
    rw [(e v h).2 m, ← map_sub]
    rw [t] at m
    by_contra b
    exact m ⟨fun p => b (p.2 ▸ p.1 h), by_contra fun s => b (near v s h).le⟩
  refine ⟨_, ⟨z, m, rfl⟩, fun i => ⟨?_, this i⟩⟩
  rw [← Away.inf_apply, Addr.realUnit_smul_eq_iff.1 ((Addr.mem_finite.1 f).trans (smul_zero _).symm)]
  classical simp

end Approximation

theorem DirectFactor.denseRange {K X : Type} [NontriviallyNormedField K] [Group X] [TopologicalSpace X] (P : DirectFactor X SL(n, K)) (d : Gamma B →* X)
    [a : IsArith d] : DenseRange fun p : Gamma B × SL(n, K) => d p.1 * P.incl p.2 := by
  obtain ⟨e, k⟩ := a
  suffices h : ∀ P : DirectFactor (NormOneGroup B FullAdeleRing) SL(n, K), DenseRange fun p : Gamma B × SL(n, K) => NormOneGroup.of FullAdeleRing p.1 * P.incl p.2 by
    convert e.surjective.denseRange.comp (h ((ofEquiv e).trans P)) (map_continuous e) using 2
    simp [k, trans, ofEquiv]
  intro P x
  have : P.incl.range.Normal := ⟨by rintro _ ⟨m, rfl⟩ g; exact ⟨_, (P.conj g m).symm⟩⟩
  let H := ((NormOneGroup.of FullAdeleRing).range ⊔ P.incl.range).topologicalClosure
  have rat (γ) : NormOneGroup.of FullAdeleRing γ ∈ H := subset_closure (Subgroup.mem_sup_left ⟨γ, rfl⟩)
  obtain ⟨C, c, co⟩ := (Full.isLattice (B := B)).cocompact
  refine closure_mono ?_ <| Approximation.eq_top (H := H) (fun L _ s => s.directFactor.incl_mem_of_incl_mem P isClosed_closure _ rat
    (fun a b q => Subtype.ext (Units.ext ((s.mat.comp (Alg.of _)).injective congr(($q).1)))) s.denseRange_slAt c co
      fun m => subset_closure (Subgroup.mem_sup_right ⟨m, rfl⟩)) isClosed_closure rat x
  rw [Subgroup.mul_normal]
  rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
  exact ⟨(γ, m), rfl⟩

omit [Base] in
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

end SteinbergForms
