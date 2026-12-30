import Gln.Results.AllFields.Rationality.Steps
import Gln.Results.AllFields.Rationality.SemilinearDescent
import Gln.Reciprocity.LocalLanglands.Conjugates.Main
import Gln.Reciprocity.LocalLanglands.Conjugates.Parameters
import Gln.Reciprocity.LocalLanglands.Conjugates.ParabolicInduction
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.ShalikaGenericity
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct Classical

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open WeilDeligneTheory (Pt)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (IsAutC rationalityField)
open LocalLanglandsTheory.ConjugatesUnderAutComplex (IsDefinedOver recTateNormalised IsConjParameter)

namespace Model

theorem exists_fixed {V A C : Type} [AddCommGroup V] [Module ℂ V] (l : A → V →ₗ[ℂ] ℂ) (sep : ∀ z, (∀ a, l a z = 0) → z = 0)
    (γ : C → ℂ ≃+* ℂ) (e : C → V → V) (he : ∀ c a z, l a (e c z) = γ c (l a z)) (d : ℕ) :
    ∀ U : Submodule ℂ V, FiniteDimensional ℂ U → Module.finrank ℂ U = d → U ≠ ⊥ → (∀ c, ∀ z ∈ U, e c z ∈ U) → ∃ y ≠ 0, ∀ c, e c y = y := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rintro U _ rfl U0 st
    obtain ⟨z, zU, z0⟩ := (Submodule.ne_bot_iff _).1 U0
    obtain ⟨a, ha⟩ := not_forall.1 (mt (sep z) z0)
    by_cases k : U ⊓ LinearMap.ker (l a) = ⊥
    · have m := U.smul_mem (l a z)⁻¹ zU
      refine ⟨(l a z)⁻¹ • z, smul_ne_zero (inv_ne_zero ha) z0, fun c => sub_eq_zero.1 ((Submodule.eq_bot_iff _).1 k _ ⟨sub_mem (st c _ m) m, ?_⟩)⟩
      simp [he, ha]
    · refine ih _ (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun q => ha (q.ge zU).2)) _ (Submodule.finiteDimensional_of_le inf_le_left) rfl k
        fun c w hw => ⟨st c w hw.1, ?_⟩
      have : l a w = 0 := hw.2
      simp [he, this]

theorem of_forms {H J : Type} [Group H] [TopologicalSpace H] {ρ : Rp H} (irr : SymplecticTransfer.Irred ρ.π) (adm : SymplecticTransfer.Admis ρ.π) (l : J → ρ.Y →ₗ[ℂ] ℂ)
    (sep : ∀ z, (∀ g j, l j (ρ.π g z) = 0) → z = 0) (Γ : Set (ℂ ≃+* ℂ)) (E : IntermediateField ℚ ℂ) (fix : ∀ a, (∀ γ ∈ Γ, γ a = a) → a ∈ E)
    (h : ∀ γ : Γ, ∀ z, ∃ z', ∀ g j, l j (ρ.π g z') = γ.1 (l j (ρ.π g z))) : IsDefinedOver ρ E := by
  choose e he using h
  have ext {z z'} (k : ∀ g j, l j (ρ.π g z) = l j (ρ.π g z')) : z = z' := sub_eq_zero.1 (sep _ fun g j => by simp [k])
  have eq γ g z : e γ (ρ.π g z) = ρ.π g (e γ z) := ext fun g' j => by simpa [he] using (he γ z (g' * g) j).symm
  obtain ⟨z, z0⟩ := @exists_ne _ irr.1 0
  obtain ⟨W, _, hW⟩ := adm.2 (AutomorphicComparison.stab ρ.π z) (adm.1 z)
  obtain ⟨y, y0, hy⟩ := exists_fixed (fun a : H × J => l a.2 ∘ₗ ρ.π a.1) (fun w k => sep w fun g j => k (g, j)) (fun γ : Γ => γ.1) e (fun γ a w => he γ w a.1 a.2) _
    (SymplecticTransfer.LB.fx ρ.π (AutomorphicComparison.stab ρ.π z)) (Submodule.finiteDimensional_of_le (S₂ := W) hW) rfl ((Submodule.ne_bot_iff _).2 ⟨z, fun _ k => k, z0⟩)
    fun γ w hw k hk => (eq γ k w).symm.trans (congrArg _ (hw k hk))
  exact definedOver_of_fixed irr y0 Γ E fix fun γ m => ⟨AddMonoidHom.mk' (e ⟨γ, m⟩) fun a b => ext (by simp [he]),
    fun c w => ext (z := e _ _) (z' := _ • e _ _) (by simp [he]), eq _, hy _⟩

theorem coordinates {X J : Type} [AddCommGroup X] [Module ℂ X] (B : Module.Basis J ℂ X) (γ : ℂ ≃+* ℂ) : ∃ E : X ≃+ X, (∀ x j, B.repr (E x) j = γ (B.repr x j)) ∧
    (∀ (c : ℂ) x, E (c • x) = γ c • E x) ∧ ∀ A : X →ₗ[ℂ] X, (∀ i j, γ (B.repr (A (B i)) j) = B.repr (A (B i)) j) → ∀ x, E (A x) = A (E x) := by
  obtain ⟨E, hE⟩ : ∃ E : X ≃+ X, ∀ x j, B.repr (E x) j = γ (B.repr x j) :=
    ⟨B.repr.toAddEquiv.trans ((Finsupp.mapRange.addEquiv γ.toAddEquiv).trans B.repr.toAddEquiv.symm), fun x j => by simp⟩
  have sm (c : ℂ) x : E (c • x) = γ c • E x := B.ext_elem fun j => by simp [hE]
  refine ⟨E, hE, sm, fun A hA x => ?_⟩
  have a i : E (B i) = B i := B.ext_elem fun j => by by_cases q : i = j <;> simp [hE, q]
  have b i : E (A (B i)) = A (B i) := B.ext_elem fun j => by rw [hE, hA]
  obtain ⟨c, rfl⟩ := B.repr.symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single i c => simp [sm, a, b]

theorem of_embedding {H X J : Type} [Group H] [TopologicalSpace H] [AddCommGroup X] [Module ℂ X] {P : Submodule ℂ (H → X)} {ρ : Rp H} (irr : SymplecticTransfer.Irred ρ.π) (adm : SymplecticTransfer.Admis ρ.π)
    {T : ρ.Y →ₗ[ℂ] (H → X)} (hT : IsEmbedding P ρ T) (un : ∀ T', IsEmbedding P ρ T' → T'.range = T.range) (B : Module.Basis J ℂ X)
    (h : ∀ γ, IsAutC γ ρ ρ → ∀ E : X → X, E.Injective → (∀ A : X →ₗ[ℂ] X, (∀ i j, γ (B.repr (A (B i)) j) = B.repr (A (B i)) j) → ∀ x, E (A x) = A (E x)) → ∀ f ∈ P, E ∘ f ∈ P) :
    IsDefinedOver ρ (rationalityField ρ) := by
  obtain ⟨T0, T1, T2⟩ := hT
  have ev k z : T (ρ.π k z) 1 = T z k := by rw [T2, SymplecticTransfer.rt, one_mul]
  refine of_forms irr adm (fun j => B.coord j ∘ₗ LinearMap.proj 1 ∘ₗ T) (fun z k => T0 (funext fun u => ?_)) {γ | IsAutC γ ρ ρ} _
    (fun a k => IntermediateField.subset_adjoin _ _ k) fun ⟨γ, a⟩ z => ?_
  · rw [map_zero, ← ev]
    exact B.forall_coord_eq_zero_iff.1 (k u)
  obtain ⟨E, E1, E2, E3⟩ := coordinates B γ
  have mem := h γ a E E.injective E3
  obtain ⟨d, d1, d2⟩ := a
  let T' : ρ.Y →ₗ[ℂ] (H → X) :=
    { toFun := fun y => E ∘ T (d.symm y)
      map_add' := fun u w => funext fun k => by simp
      map_smul' := fun c w => funext fun k => by
        obtain ⟨c, rfl⟩ := γ.surjective c
        obtain ⟨w, rfl⟩ := d.surjective w
        simp [← d1, E2] }
  have e := un T' ⟨fun u w k => d.symm.injective (T0 (E.injective.comp_left k)), fun y => mem _ (T1 _), fun k y => ?_⟩
  · obtain ⟨z', hz⟩ := e.le ⟨d z, rfl⟩
    refine ⟨z', fun k j => (?_ : B.repr (T (ρ.π k z') 1) j = γ (B.repr (T (ρ.π k z) 1) j))⟩
    rw [ev, ev, hz, ← E1]
    exact congrArg (fun w => B.repr (E (T w k)) j) (d.symm_apply_apply z)
  · obtain ⟨y, rfl⟩ := d.surjective y
    show E ∘ T (d.symm (ρ.π k (d y))) = SymplecticTransfer.rt k (E ∘ T (d.symm (d y)))
    rw [← d2, d.symm_apply_apply, d.symm_apply_apply, T2]
    rfl

theorem shift_filter {x : Pt} (s t : ℝ) (φ : WeilDeligneTheory.Par x) :
    SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) s (Multiset.filter (fun a : WeilDeligneTheory.IrrF x × ℝ => a.2 = t) φ) =
      Multiset.filter (fun a : WeilDeligneTheory.IrrF x × ℝ => a.2 = t + s) (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) s φ) := by
  refine Eq.symm ((Multiset.filter_map ..).trans (congrArg _ (Multiset.filter_congr fun a _ => ?_)))
  exact add_left_inj s

theorem block (all : LocalLanglandsTheory.ConjugatesUnderAutComplex.St_all) (loc : LocalLanglandsTheory.ConjugatesUnderAutComplex.Local) {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {τ : Rp (GLv ι x.v)} (g : τ.Good)
    (gen : AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.reindexToFin τ) (WeilDeligneTheory.psi x)) (r s : ℝ) (m : ℕ) (e : r + (1 - (Fintype.card ι : ℝ)) / 2 = s + m) :
    ∃ (I : Type) (b : Module.Basis I ℂ τ.Y), ∀ γ, IsConjParameter (x := x) γ (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) s (AutomorphicRepresentationsGL.rec' x ι τ)) (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) s (AutomorphicRepresentationsGL.rec' x ι τ)) →
      ∀ (k : GLv ι x.v) i j, γ (b.repr (((‖k.val.det‖ : ℂ) ^ (r : ℂ) • τ.π k) (b i)) j) = b.repr (((‖k.val.det‖ : ℂ) ^ (r : ℂ) • τ.π k) (b i)) j := by
  have S := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have g₁ : (AutomorphicRepresentationsGL.reindexToFin τ).Good := AutomorphicRepresentationsGL.Lc.good_reidx _ g
  have g₂ := AutomorphicRepresentationsGL.Lc.good_tw g₁ r
  obtain ⟨I, b, hb⟩ := (loc x _ _ Fintype.card_pos g₂).model (AutomorphicRepresentationsGL.Red.gen_tw.2 gen)
  refine ⟨I, b, fun γ h k i j => ?_⟩
  have p : recTateNormalised x ((AutomorphicRepresentationsGL.reindexToFin τ).tw r) = SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) m (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) s (AutomorphicRepresentationsGL.rec' x ι τ)) := by
    rw [LocalLanglandsTheory.ConjugatesUnderAutComplex.recTateNormalised_eq_shift S g₂, AutomorphicRepresentationsGL.Lc.rec_tw LocalCoefficients.wlf (LocalCoefficients.Det.locP S) g₁, AutomorphicRepresentationsGL.Red.twistParameter_real_eq_shift, AutomorphicRepresentationsGL.reindexToFin, AutomorphicRepresentationsGL.Lc.rec_reidx (LocalCoefficients.Det.locP S) _ g]
    exact (SymmetricPowerDeduction.Loc.shift_shift ..).trans (e ▸ (SymmetricPowerDeduction.Loc.shift_shift ..).symm)
  have a := (LocalLanglandsTheory.ConjugatesUnderAutComplex.aut_iff S LocalLanglandsTheory.ConjugatesUnderAutComplex.parameters all Fintype.card_pos g₂ g₂).2 (by rw [p]; exact h.shift m)
  have q : ((AutomorphicRepresentationsGL.reindexToFin τ).tw r).π (AutomorphicRepresentationsGL.Lc.rx (Fintype.equivFin ι) k) = (‖k.val.det‖ : ℂ) ^ (r : ℂ) • τ.π k := by
    show (‖(AutomorphicRepresentationsGL.Lc.rx (Fintype.equivFin ι) k).val.det‖ : ℂ) ^ (r : ℂ) • τ.π (AutomorphicRepresentationsGL.Lc.rx (Fintype.equivFin ι).symm (AutomorphicRepresentationsGL.Lc.rx (Fintype.equivFin ι).symm.symm k)) = _
    rw [AutomorphicRepresentationsGL.Lc.det_reindexGL₂, AutomorphicRepresentationsGL.Lc.rx_rx_symm]
  have := LocalLanglandsTheory.ConjugatesUnderAutComplex.fixes_rationalityField a _ (hb (AutomorphicRepresentationsGL.Lc.rx (Fintype.equivFin ι) k) i j)
  rw [q] at this
  exact this

end Model

open Model in
theorem model (all : LocalLanglandsTheory.ConjugatesUnderAutComplex.St_all) (loc : LocalLanglandsTheory.ConjugatesUnderAutComplex.Local) (s : St_socle) : St_model := fun x n ρ pos g h => by
  obtain ⟨adm, β, τ, t, T, hτ, hT, un⟩ := s x n ρ pos g
  have (i : Fin β.r) : ∃ (I : Type) (b : Module.Basis I ℂ (τ i).Y), ∀ γ, IsAutC γ ρ ρ → ∀ (k : GLv (β.B i) x.v) p q,
      γ (b.repr (((‖k.val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) • (τ i).π k) (b p)) q) =
        b.repr (((‖k.val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) • (τ i).π k) (b p)) q := by
    have : Nonempty (β.B i) := let ⟨a, ha⟩ := β.surj i; ⟨⟨a, ha⟩⟩
    obtain ⟨r, hr, e⟩ : ∃ r : ℝ, (0 : Fin β.r → ℂ) i + β.rho i = r ∧
        r + (1 - (Fintype.card (β.B i) : ℝ)) / 2 = (1 - (n : ℝ)) / 2 + (Finset.univ.filter fun a => i < β.blk a).card := by
      refine ⟨(((Finset.univ.filter fun a => i < β.blk a).card : ℝ) - (Finset.univ.filter fun a => β.blk a < i).card) / 2, by simp [SymplecticTransfer.Blocks.rho], Complex.ofReal_injective ?_⟩
      have := LocalLanglandsTheory.ConjugatesUnderAutComplex.rho_eq β i 0
      rw [SymplecticTransfer.Blocks.rho] at this
      push_cast
      linear_combination -this
    obtain ⟨I, b, hb⟩ := block all loc (hτ i).1 (hτ i).2.1 r _ _ e
    refine ⟨I, b, fun γ a => hr ▸ hb γ ?_⟩
    have k := h γ a (t i + (1 - (n : ℝ)) / 2)
    rw [(loc x n ρ pos g).shift] at k
    rw [(congrArg _ (hτ i).2.2).trans (shift_filter ((1 - (n : ℝ)) / 2) (t i) (AutomorphicRepresentationsGL.rec' x (Fin n) ρ))]
    exact k
  choose I b hb using this
  refine of_embedding g.2 adm hT un (Basis.piTensorProduct b) fun γ a E E0 E3 f hf => ?_
  have act l y : E (AutomorphicRepresentationsGL.Lc.act β τ 0 l y) = AutomorphicRepresentationsGL.Lc.act β τ 0 l (E y) := E3 _ (fun p q => by
    rw [AutomorphicRepresentationsGL.Lc.act, ← AutomorphicRepresentationsGL.Lc.map_smul', Basis.piTensorProduct_apply, PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply, map_prod]
    exact Finset.prod_congr rfl fun i _ => hb i γ a _ _ _) y
  obtain ⟨f1, f2⟩ := AutomorphicRepresentationsGL.Lc.mem_I.1 hf
  have e : {k | SymplecticTransfer.rt k f = f} = {k | SymplecticTransfer.rt k (E ∘ f) = E ∘ f} := Set.ext fun k => ⟨congrArg (E ∘ ·), fun q => E0.comp_left q⟩
  exact AutomorphicRepresentationsGL.Lc.mem_I.2 ⟨(congrArg IsOpen e).mp f1, fun l p k q => (congrArg E (f2 l p k q)).trans (act l _)⟩

end SectionsAndComplements.Close.RationalityOfParameters
