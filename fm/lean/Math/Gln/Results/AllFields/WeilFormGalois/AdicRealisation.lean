import Gln.Results.AllFields.WeilFormGalois.WeilFactorTwist
import Gln.Results.Clauses.AutomorphicForms.Functoriality.RegularFunctions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open SemidirectProduct (inr)

theorem s_realise (pl : A_places) (_ : St_alg) (ad : St_adic) (ker : St_kernel) : St_realise := fun a ε rec L 𝒲 W F _ _ J s E _ _ _ n m ℓ _ ι r rep A => by
  obtain ⟨con, quo⟩ := ker a ε rec L 𝒲 W F J
  obtain ⟨T, V, Q, d, ss, one, op, fx, cd, dg, cp⟩ := Realise.twisted W rep (pl a ε rec L 𝒲 W F J) ad A ι
  let S := (GeneralLinearGroup.map ι.symm.toRingHom).comp T
  let Q' := GeneralLinearGroup.map ι.symm.toRingHom Q
  replace dg (w) (k : gal w ∈ V) : (Q'⁻¹ * S (inr w) * Q').val = diagonal fun p => ι.symm (d w p) := by
    rw [← map_inv, MonoidHom.comp_apply, ← map_mul, ← map_mul]
    exact (congrArg (Matrix.map · ι.symm) (dg w k)).trans (diagonal_map (map_zero _))
  have c : Continuous fun w => (S (inr w)).val := continuous_of_continuousAt_one ((Units.coeHom _).comp (S.comp inr)) (((continuousAt_const (y := Q'.val)).mul
    ((continuous_id.matrix_diagonal.continuousAt.comp (continuousAt_pi.2 cd)).mul (continuousAt_const (y := Q'⁻¹.val)))).congr (mem_of_superset (op.mem_nhds (one_mem V)) fun w k => by
      show Q'.val * ((diagonal fun p => ι.symm (d w p)) * Q'⁻¹.val) = (S (inr w)).val
      rw [← dg w k, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_right, mul_inv_cancel_left]))
  have kill (w) (k : gal w = 1) : S (inr w) = 1 := .trans (Units.ext (Matrix.ext fun p q =>
    (con.image _ (c.matrix_elem p q).continuousOn).subsingleton ⟨w, k, rfl⟩ ⟨1, rfl, rfl⟩)) (map_one S)
  let π : Form 𝒲 J E n →* LGroup (PadicAlgCl ℓ) F E n := .mk' (fun g => ⟨fun i t => GeneralLinearGroup.map ι.symm.toRingHom (g.left i t), gal g.right⟩) fun _ _ =>
    SemidirectProduct.ext (funext₂ fun _ _ => map_mul (GeneralLinearGroup.map ι.symm.toRingHom) _ _) rfl
  have val (b : Dual (PadicAlgCl ℓ) F E n) (w) : π ⟨fun i t => GeneralLinearGroup.map ι.toRingHom (b i t), w⟩ = ⟨b, gal w⟩ :=
    SemidirectProduct.ext (funext₂ fun _ _ => Units.ext (Matrix.ext fun _ _ => ι.symm_apply_apply _)) rfl
  have onto : Function.Surjective π := fun ⟨b, g⟩ => (quo.surjective g).elim fun w e => ⟨_, e ▸ val b w⟩
  have unit (w) : π (inr w) = ⟨1, gal w⟩ := SemidirectProduct.ext (funext₂ fun _ _ => map_one (GeneralLinearGroup.map ι.symm.toRingHom)) rfl
  obtain ⟨R, e⟩ : ∃ R : _ →* _, ∀ g, R (π g) = S g := ⟨_, π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv onto) ⟨S, fun g k => by
    have k' : gal g.right = 1 := congrArg SemidirectProduct.right k
    have : g = inr g.right := SemidirectProduct.ext (funext₂ fun i t => Units.ext (Matrix.ext fun p q => ι.symm.injective
      (congrArg (fun y : LGroup (PadicAlgCl ℓ) F E n => (y.left i t).val p q) (k.trans (map_one π).symm)))) rfl
    exact (congrArg S this).trans (kill _ k')⟩⟩
  have back (b w) : (R ⟨b, gal w⟩).val.map ι = (T ⟨fun i t => GeneralLinearGroup.map ι.toRingHom (b i t), w⟩).val := by
    rw [← val, e]
    exact Matrix.ext fun _ _ => ι.apply_symm_apply _
  refine ⟨R, ⟨fun U st => ?_, quo.continuous_iff.2 (.congr (f := S.comp inr) (Units.continuous_iff.2 ⟨c, ?_⟩) fun w => (e _).symm.trans (congrArg R (unit w))),
    cp.mono fun v h c μ w b o f => back b _ ▸ h c μ w _ o f⟩, fun b => (back b 1).trans (congrArg _ (one _)), V, Q', quo.isOpen_preimage.1 op, quo.surjective.forall.2 fun w k => ⟨fx _ k, ?_⟩⟩
  · exact (FunctorialOperations.Galois.semisimple_map ι.symm (τ' := S) (fun _ => rfl) ss U fun g => e g ▸ st (π g)).imp fun _ x => ⟨onto.forall.2 fun g => (e g).symm ▸ x.1 g, x.2⟩
  · exact (c.comp continuous_inv).congr fun w => congrArg Units.val (map_inv (S.comp inr) w)
  · rw [← unit, e, dg w k]
    exact isDiag_diagonal _

end SectionsAndComplements.Close.Gr
