import Gln.Results.Clauses.AutomorphicForms.Eigenforms.GL2Steps
import Gln.Results.AllFields.RankTwo.MatrixCalculus
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.CuspidalBijection
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.FiniteVectors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open NumberField.mixedEmbedding (mixedSpace)

namespace MainClauses.ArithmeticGeometry.Eigen
open GeneralLinearForms.MainStatements₂.Spectrum

theorem map_emb {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ} (ι : A →ₙ+* B) (f : B →+* C) (p : A →+* C) (h : ∀ x, f (ι x) = p x)
    (g : GL (Fin n) A) : (GeneralLinearGroup.map f (RamanujanSelberg.emb ι g)).val = g.val.map p := by
  ext a b
  show f ((1 : Matrix (Fin n) (Fin n) B) a b + ι (g.val a b - (1 : Matrix (Fin n) (Fin n) A) a b)) = p (g.val a b)
  rw [map_add, h, map_sub]
  by_cases e : a = b <;> simp [Matrix.one_apply, e]

theorem unitary_map {A C : Type} [CommRing A] [StarRing A] [CommRing C] [StarRing C] {n : ℕ} (p : A →+* C) (h : ∀ x, p (star x) = star (p x))
    (κ : unitary (Matrix (Fin n) (Fin n) A)) : (κ.val.map p)ᴴ * κ.val.map p = 1 := by
  rw [← Matrix.conjTranspose_map p h, ← Matrix.map_mul, ← Matrix.star_eq_conjTranspose, κ.2.1, Matrix.map_one _ (map_zero p) (map_one p)]

theorem unitary_mem_adelicMaximalCompact {k : Type} [Field k] [NumberField k] {n : ℕ} {e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n} (he : RamanujanSelberg.IsAdelicModelComparison e) (κ : unitary (Lie k n)) :
    e (atK κ) ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic k n := by
  obtain ⟨r, c, f⟩ := he (atK κ)
  refine Subgroup.subset_closure ⟨fun w => Subgroup.subset_closure ?_, fun w => Subgroup.subset_closure ?_, fun v => ?_⟩
  · let p : mixedSpace k →+* ℝ := (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
    have q : ((e (atK κ)).1.1 w).val = κ.val.map p := by
      rw [r w]
      refine map_emb _ _ p (fun x => ?_) (Unitary.toUnits κ)
      exact congrArg p ((InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply x)
    show ((e (atK κ)).1.1 w).valᴴ * ((e (atK κ)).1.1 w).val = 1
    rw [q]
    exact unitary_map p (fun _ => rfl) κ
  · let p : mixedSpace k →+* ℂ := (Pi.evalRingHom _ w).comp (RingHom.snd _ _)
    have q : ((e (atK κ)).1.2 w).val = κ.val.map p := by
      rw [c w]
      refine map_emb _ _ p (fun x => ?_) (Unitary.toUnits κ)
      exact congrArg p ((InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply x)
    show ((e (atK κ)).1.2 w).valᴴ * ((e (atK κ)).1.2 w).val = 1
    rw [q]
    exact unitary_map p (fun _ => rfl) κ
  · have q : (e (atK κ)).2 = 1 := f.trans (Dict.map_eq_one _ fun a b => by
      show (RingHom.snd _ _) ((1 + _ - 1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) a b) = 0
      rw [add_sub_cancel_left]
      rfl)
    rw [q, map_one]
    exact one_mem _

theorem s_smooth : St_smooth := fun fr k _ n σ e O pos u he ψ mem => by
  rcases eq_or_ne ψ 0 with rfl | ne
  · exact fun g => ⟨fun _ => 0, zero_smooth _, fun _ => rfl⟩
  obtain ⟨V, a, b, ⟨self, -, lev⟩, -⟩ := Dict.generate O (Dict.s_vector k) pos u he mem ne
  obtain ⟨η, ⟨un, cen⟩, -⟩ := fr.character k ⟨n, pos, V, a, b⟩
  obtain ⟨-, S, m⟩ := fr.borelJacquet k n η pos un
  refine ((m.directSum.2 _).2 (Submodule.mem_iSup_of_mem ⟨V, ⟨a, b⟩, cen⟩ ((m.vectors _ _).2 (.inr ⟨self, ⟨_, lev, fun y hy one => funext (hy fun i j => ?_)⟩, ?_⟩)))).smooth
  · refine (InfiniteAdeleRing.ringEquiv_mixedSpace k).map_eq_zero_iff.1 ?_
    let f : RamanujanSelberg.Ad k →+* mixedSpace k := (InfiniteAdeleRing.ringEquiv_mixedSpace k).toRingHom.comp (RingHom.fst _ _)
    have q : f (y.val i j) = (1 : Lie k n) i j := congrArg (fun z : (Lie k n)ˣ => z.val i j) one
    show f (y.val i j - (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) i j) = 0
    rw [map_sub, q]
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  · have fin : FiniteDimensional ℂ (Submodule.span ℂ ((fun x => SymplecticTransfer.rt x ψ) '' (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic k n))) := mem.2
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun x => SymplecticTransfer.rt x ψ) '' (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic k n))).map (LinearMap.funLeft ℂ ℂ e)) (Submodule.span_le.2 ?_)
    rintro _ ⟨κ, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, unitary_mem_adelicMaximalCompact he κ, rfl⟩, funext fun g => congrArg ψ (map_mul e g _).symm⟩

end MainClauses.ArithmeticGeometry.Eigen
