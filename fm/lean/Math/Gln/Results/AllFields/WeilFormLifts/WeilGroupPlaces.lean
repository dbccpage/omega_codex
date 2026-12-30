import Gln.Results.AllFields.WeilFormLifts.TateMapsInfinite
import Gln.Results.AllFields.WeilForm.Main
import Gln.Results.AllFields.Lifts.LocalFields

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Complex

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts ArchimedeanWeilGroup.WeilGroupStructure Weil Arch
open CharactersWithLocalConditions (Fld Qb Gal)
open WeilDeligneDictionary (ptOf)
open LocalCorrespondence (lf)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)

theorem weil_unique {𝒲 𝒲' : Candidate} (H' : 𝒲'.IsWeil) {θ : 𝒲.W ≃ₜ* 𝒲'.W} (keep : 𝒲.Keeps 𝒲' θ) {F : Type} [Field F] (J J' : Qb ≃+* AlgebraicClosure F) :
    ∃ Θ : Weil 𝒲 J ≃ₜ* Weil 𝒲' J', ∀ w, gal (Θ w) = gal w ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] (t : Emb F K), act (gal w) t = t → artin t (Θ w) = artin t w := by
  obtain ⟨y, hy⟩ := H'.onto (J.trans J'.symm).toRatAlgEquiv
  replace hy (z) : J' (𝒲'.gal y z) = J z := (congrArg J' (DFunLike.congr_fun hy z)).trans (J'.apply_symm_apply _)
  let φ : 𝒲.W ≃* 𝒲'.W := θ.toMulEquiv.trans (MulAut.conj y)
  have val (w) : φ w = y * θ w * y⁻¹ := rfl
  have mem (g w) : (g, φ w) ∈ Weil 𝒲' J' ↔ (g, w) ∈ Weil 𝒲 J := (𝒲'.gal y).surjective.forall.trans (forall_congr' fun z => by
    show g (J' _) = J' ((𝒲'.gal (φ w) * 𝒲'.gal y) z) ↔ g (J z) = J (𝒲.gal w z)
    rw [← map_mul, val, inv_mul_cancel_right, map_mul, AlgEquiv.mul_apply, hy, hy, keep.1])
  have c : Continuous φ := (continuous_const.mul θ.continuous).mul continuous_const
  have c' : Continuous φ.symm := θ.symm.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)
  refine ⟨⟨⟨⟨fun p => ⟨(p.1.1, φ p.1.2), (mem _ _).2 p.2⟩, fun p => ⟨(p.1.1, φ.symm p.1.2), (mem _ _).1 ((φ.apply_symm_apply p.1.2).symm ▸ p.2)⟩,
    fun p => Subtype.ext (Prod.ext rfl (φ.symm_apply_apply _)), fun p => Subtype.ext (Prod.ext rfl (φ.apply_symm_apply _))⟩, fun p q => Subtype.ext (Prod.ext rfl (map_mul φ _ _))⟩,
    ((continuous_id.prodMap c).comp continuous_subtype_val).subtype_mk _, ((continuous_id.prodMap c').comp continuous_subtype_val).subtype_mk _⟩, fun w => ⟨rfl, fun K _ _ _ t f => ?_⟩⟩
  have m := mem_sub (AlgHom.congr_fun f)
  have e : J'.symm.toRingHom.comp t.toRingHom = 𝒲'.act y (J.symm.toRingHom.comp t.toRingHom) :=
    RingHom.ext fun z => J'.symm_apply_eq.2 ((hy _).trans (J.apply_symm_apply _)).symm
  exact congrArg (·⁻¹) ((congrArg (𝒲'.artin · _) e).trans
    (((H'.abelian K _).move y _ (Subgroup.mem_comap.2 ((congrArg (· ∈ _) (keep.1 w.1.2)).mpr (Subgroup.mem_comap.1 m)))).trans (keep.2 K _ _ m)))

theorem a_places (_ : St_move) (C : St_chart) (Fi : St_finMap) (In : St_infMap) : A_places := fun a ε rec L 𝒲 H F _ _ J => by
  obtain ⟨⟨k, _, σ, h⟩, ln⟩ := C a ε rec L 𝒲 H F J 0 (fun _ => F) fun _ => 0
  replace ln := (ln k σ h).1
  obtain ⟨uni, P⟩ := WeilForm.result.1.2 𝒲 H
  obtain ⟨onto, cont, add, fin, inf⟩ := P k
  let e := eqv 𝒲 h
  have ln' (w) : logNorm w = WeilForm.logNorm (e.symm w) := by rw [← ln, ContinuousMulEquiv.apply_symm_apply]
  replace add (w w' : Weil 𝒲 J) : logNorm (w * w') = logNorm w + logNorm w' := by rw [ln', ln', ln', map_mul, add]
  refine ⟨fun g => ?_, ⟨(cont.comp e.symm.continuous).congr fun w => (ln' w).symm, add⟩, fun v c o => ?_, fun θ => ?_, fun 𝒲' J' H' => (uni 𝒲' H').elim fun _ q => weil_unique H' q J J'⟩
  · obtain ⟨w, q⟩ := onto ((galOf h).symm g)
    exact ⟨e w, (congrArg (galOf h) q).trans ((galOf h).apply_symm_apply g)⟩
  · obtain ⟨c₀, ι, p, -, alg⟩ := FinitePlaceParameters.pre σ v
    obtain ⟨g₀, hg⟩ := LocalCorrespondence.emb (lf v) ι (c.comp J.toRingHom)
    replace hg (z) : ι z = c (J (g₀ z)) := hg z
    lift g₀ to Gal k using mem_gal.2 fun y => J.injective (c.injective (by rw [← hg, alg, h y, o])) with g
    obtain ⟨y, rfl⟩ := onto g
    have hy (z) : c (gal (e y) z) = ι.comp J.symm.toRingHom z := (hg (J.symm z)).symm
    let M := p.toModel₂ LocalCorrespondence.Fin0.dw3
    obtain ⟨cj, two⟩ := Fi a ε rec L 𝒲 H F J v
    replace two := two k σ h c₀ ι p M.θ alg M.eq M.deg
    obtain ⟨⟨μ₀, m₀⟩, nr⟩ := fin _ (ptOf σ v).max
    refine ⟨⟨_, cj _ c _ _ hy ((two μ₀ (e.toMonoidHom.comp (μ₀.comp M.θ.toMonoidHom)) fun _ => rfl).1 m₀)⟩, fun μ m w z => ?_⟩
    have m' := cj c _ μ (e y)⁻¹ (fun z => (hy _).symm.trans (congrArg c ((gal (e y)).apply_symm_apply z))) m
    let ν := (MulAut.conj (e y)⁻¹).toMonoidHom.comp μ
    let ν₀ := e.symm.toMonoidHom.comp (ν.comp M.θ.symm.toMonoidHom)
    have q (w) : ν w = e (ν₀ (M.θ w)) := ((e.apply_symm_apply _).trans (congrArg ν (M.θ.symm_apply_apply w))).symm
    have n : logNorm (μ w) = logNorm (ν w) := add_left_cancel (a := logNorm (e y)⁻¹) (by
      rw [add_comm _ (logNorm (ν w)), ← add, ← add]
      exact congrArg logNorm (inv_mul_cancel_right _ _).symm)
    rw [n, q, ln]
    exact (nr ν₀ ((two ν₀ ν q).2 m') _ z).trans (WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M z w)
  · have In := In a ε rec L 𝒲 H F J k σ h θ
    obtain ⟨⟨ι, i, -⟩, nr⟩ := inf (θ.comp J.toRingHom)
    refine ⟨?_, fun μ m w => ?_⟩
    · obtain ⟨j, r⟩ : ∃ j, ArchimedeanWeilGroup.IsRealEmbedding (θ.comp (algebraMap F _)) → WeilForm.IsRealMap _ ι j :=
        (em _).elim (fun re => ((nr ι i).2.1 ((real_iff θ (t := Algebra.ofId F _) fun y => (h y).symm).1 re)).imp fun _ r _ => r) fun no => ⟨1, fun re => (no re).elim⟩
      obtain ⟨l, p, q⟩ := exists_hom ι j fun re => ⟨(r re).sq, fun u => (r re).move u _ rfl⟩
      refine ⟨e.toMonoidHom.comp l, (In _).2 ⟨ι, i, fun w u z => congrArg e (p w u z), fun w z => ?_⟩⟩
      have : e.symm (e (l w)) = j := by rw [e.symm_apply_apply, q w 1 (by rw [z, map_one, mul_one]), map_one, mul_one]
      exact (congrArg _ this).mpr (r (j_not _ (z ▸ w.2)))
    · obtain ⟨ι, i, p, r⟩ := (In μ).1 m
      have c (w u) (z : w.1 = complexUnitToQuat u) : logNorm (μ w) = 2 * Real.log ‖(u : ℂ)‖ := by rw [p w u z, ln, (nr ι i).1]
      obtain ⟨u, z⟩ | ⟨u, z⟩ := split w
      · rw [c w u z, z, norm_complexUnitToQuat]
      · rw [z, Units.val_mul, norm_mul, norm_j, one_mul, norm_complexUnitToQuat, show w = ⟨_, j_mem _ (real z)⟩ * toW _ u from Subtype.ext z, map_mul, add, c (toW _ u) u rfl, ln',
          (nr ι i).2.2 _ (r _ rfl), zero_add]

end SectionsAndComplements.Close.Gr
