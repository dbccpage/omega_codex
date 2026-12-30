import Gln.Results.AllFields.Descent.Reduction
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.GaloisIsomorphismOfPairs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BaseField

set_option autoImplicit false

open FontaineMazurTheory.Automorphy.CMFields ReciprocityAllWeights.LocalGlobalCompatibility ReciprocityAllWeights.WeightMonodromy₂ IsNilpotent

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open Field.Galois (mem_plE absNorm_plE natCast_mem_plE)

theorem exists_conj {E n : Type} [Field E] [CharZero E] [Fintype n] [DecidableEq n] {Φ N : Matrix n n E} {Q : ℕ} (nil : IsNilpotent N) (hQ : 1 < Q)
    (rel : Φ * N = (Q : E)⁻¹ • (N * Φ)) (c : E) : ∃ T : GL n E, T.val * Φ * T⁻¹.val = Φ * exp (c • N) ∧ T.val * N * T⁻¹.val = N := by
  have Q0 : (Q : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have Q1 : (Q : E) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast hQ.ne')
  obtain ⟨T, hT⟩ := (nil.smul (c / (Q - 1))).isUnit_exp
  refine ⟨T, ?_, by rw [Units.mul_inv_eq_iff_eq_mul, hT, exp_smul_comm nil]⟩
  rw [Units.mul_inv_eq_iff_eq_mul, hT, mul_assoc, ← exp_add_of_commute (((Commute.refl N).smul_left _).smul_right _) (nil.smul _) (nil.smul _), ← add_smul]
  refine exp_mul (nil.smul _) (nil.smul _) ?_
  rw [mul_smul_comm, rel, smul_smul, smul_mul_assoc]
  congr 1; field_simp; ring

theorem st_away : St_away := by
  rintro F _ _ k _ σ θ c ℓ r _ ρ C - conj all v away 𝔓 max lies
  have t : Field.Galois.Along σ θ := c
  obtain ⟨𝔔, max', lies', pair⟩ := t.prime (mem_plE σ v) max lies
  let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, AutomorphicRepresentationsGL.plE σ v, 𝔔, max', lies'.over.symm⟩
  obtain ⟨⟨V, hV⟩, ⟨Φ, deg⟩, each⟩ := all x rfl
  have awd := (hV.resolve_right fun h => away ((natCast_mem_plE σ v ℓ).1 h.1)).2.awd
  have size : GaloisComparison.qq k 𝔔 = Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi x).2.2.2.trans (absNorm_plE σ v)
  have frob (s) : IsFrobenius v 𝔓 (θ s) ↔ CharactersWithLocalConditions.IsFrob k 𝔔 (s.restrictScalars ℚ) :=
    (pair s _).trans (by rw [← size]; exact (and_iff_right (restrict_mem s)).symm)
  have inertia (s) : θ s ∈ 𝔓.inertia _ ↔ s.restrictScalars ℚ ∈ WeilDeligneTheory.LocalInertiaGroup k 𝔔 := (pair.inertia s).trans (and_iff_left (restrict_mem s)).symm
  have val (s) : (ρ (θ s)).val = matrixOf (ρ.comp θ.toMonoidHom) (s.restrictScalars ℚ) := (matrixOf_restrict (R := ρ.comp θ.toMonoidHom) s).symm
  obtain ⟨τ, N, fin, near, ne⟩ := awd.t
  refine ⟨?_, V.N, ⟨V.nil, ?_, ?_⟩, θ.surjective.forall.2 fun s hs => ?_⟩
  · have f := (WeilDeligneTheory.weil.ker x _ (Φ⁻¹).2).2.1 ((WeilDeligneTheory.deg_inv (k := k) (P := 𝔔) Φ.2).trans (neg_eq_iff_eq_neg.2 deg))
    obtain ⟨s, hs⟩ := exists_restrict (F := k) f.1
    exact ⟨θ s, (frob s).2 (by rw [hs]; exact f)⟩
  · obtain ⟨a, mem, small, ne⟩ := ne N fin
    obtain ⟨s, rfl⟩ := exists_restrict (F := k) mem.2
    exact ⟨θ s, (inertia s).2 mem, _, ne, (val s).trans (near _ mem small)⟩
  · have cont := (FontaineMazurTheory.Traces.Galois.isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb k).continuous.comp t.symm.continuous
    filter_upwards [(N.fixingSubgroup_isOpen.preimage cont).mem_nhds (x := 1) (by simp)] with g small mem
    obtain ⟨s, rfl⟩ := θ.surjective g
    rw [Set.mem_preimage, Function.comp_apply, θ.symm_apply_apply] at small
    exact ⟨_, (val s).trans (near _ ((inertia s).1 mem) small)⟩
  · have f := (frob s).1 hs
    let w : x.W := ⟨_, inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob f)⟩
    have deg : WeilDeligneTheory.deg k 𝔔 w = -1 := (WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob f)).trans (congrArg _ (WeilDeligneTheory.deg_frob f))
    obtain ⟨c, hc⟩ := awd.w w
    have rel : V.ρ w * V.N = (Ideal.absNorm v.asIdeal : PadicAlgCl ℓ)⁻¹ • (V.N * V.ρ w) :=
      (V.rel w).trans (congrArg (· • (V.N * V.ρ w)) ((congrArg₂ (fun (q : ℕ) (m : ℤ) => (q : PadicAlgCl ℓ) ^ m) size deg).trans (zpow_neg_one _)))
    have one : 1 < Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi x).2.2.1.trans_eq size
    obtain ⟨T, a, b⟩ := exists_conj V.nil one rel c
    have := conj T _ _ _ (each V hV w deg)
    rw [a, b] at this
    rw [← map_inv θ, (val s⁻¹).trans hc, mul_exp_rel V.nil rel, smul_inv_smul₀ (Nat.cast_ne_zero.2 (by omega))]
    exact ⟨rfl, absNorm_plE σ v ▸ this⟩

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
