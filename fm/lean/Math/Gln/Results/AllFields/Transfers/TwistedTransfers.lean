import Gln.Results.AllFields.Transfers.TwistedSteps
import Gln.Results.AllFields.Transfers.Uniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)

namespace Twisted
variable {F : Type} [Field F] {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] [∀ j, Field (E' j)] [∀ j, Algebra F (E' j)]
  {n : Fin s → ℕ} {n' : Fin s' → ℕ} {u : LGroup ℂ F E n →* LGroup ℂ F E' n'} {z z' : Dual ℂ F E fun _ => 1}

variable (n) in
def scalars : Dual ℂ F E (fun _ => 1) →* LGroup ℂ F E n :=
  .mk' (fun z => ⟨fun i t => .scalar _ (z i t).det, 1⟩) fun _ _ =>
    SemidirectProduct.ext (funext₂ fun _ _ => map_mul ((GeneralLinearGroup.scalar _).comp GeneralLinearGroup.det) _ _) (mul_one _).symm

theorem isScalar (z) : IsScalar z (scalars (F := F) (E := E) n z).left := fun _ _ => (smul_one_eq_diagonal _).symm

theorem eq_scalars {a : LGroup ℂ F E n} (o : a.right = 1) (h : IsScalar z a.left) : a = scalars n z :=
  SemidirectProduct.ext (funext₂ fun i t => Units.ext ((h i t).trans (isScalar z i t).symm)) o

theorem mul_scalars (a : LGroup ℂ F E n) (z) : a * scalars n z = scalars n (permute ℂ F E _ a.right z) * a :=
  SemidirectProduct.ext (funext₂ fun _ _ => (GeneralLinearGroup.scalar_commute ..).symm) ((mul_one _).trans (one_mul _).symm)

theorem scalars_mul (a : LGroup ℂ F E n) (i t) : ((scalars n z * a).left i t).val = (z i t).val.det • (a.left i t).val := by
  show ((scalars n z).left i t).val * (a.left i t).val = _
  rw [isScalar, smul_mul_assoc, one_mul]

theorem entry (z i t) (k : Fin (n i)) (p q) : (z i t).val p q = ((scalars (F := F) (E := E) n z).left i t).val k k := by
  simp [isScalar z i t, Subsingleton.elim p 0, Subsingleton.elim q 0]

theorem scalars_iff : scalars n z = scalars n z' ↔ ∀ i t, n i ≠ 0 → z i t = z' i t := by
  refine ⟨fun h i t o => Units.ext (ext fun p q => ?_), fun h => eq_scalars rfl fun i t => ext fun p q => ?_⟩
  · rw [entry z i t ⟨0, o.bot_lt⟩, h, ← entry]
  · rw [isScalar, h i t p.pos.ne']

theorem continuous_scalars : Continuous fun z => (scalars (F := F) (E := E) n z).left :=
  continuous_pi fun i => continuous_pi fun t => (Continuous.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal).comp
    (GeneralLinearGroup.continuous_det.comp ((continuous_apply t).comp (continuous_apply i)))

theorem centre {c} (o : ∀ a, (u a).right = a.right) (h : IsCentre u c) (b) : u (scalars n b.left) = scalars n' (c b).left := eq_scalars (o _) (h b _ (isScalar _))

def untwist {W : Type} [Group W] (m : W →* LGroup ℂ F E fun _ => 1) (l : W →* LGroup ℂ F E n) (o : ∀ w, (m w).right = (l w).right) : W →* LGroup ℂ F E n :=
  .mk' (fun w => scalars n (m w).left⁻¹ * l w) fun a b => by
    rw [map_mul l, map_mul m, SemidirectProduct.mul_left, _root_.mul_inv_rev, map_mul, mul_scalars, mul_assoc _ (l a), ← mul_assoc (l a), mul_scalars (l a), o, ← map_inv, mul_assoc, mul_assoc]
    rfl

theorem scaled {k : ℕ} {a b c : LocalCorrespondence.Mat k} {x : ℂ} {X Y : GL (Fin k) ℂ} (o : x ≠ 0) (h : b * Y.val = x • (Y.val * a)) :
    a * X.val = X.val * c ↔ b * (Y * X).val = (Y * X).val * x • c := by
  rw [Units.val_mul, ← mul_assoc, h, smul_mul_assoc, mul_smul_comm, smul_right_inj o, mul_assoc, mul_assoc, Units.mul_right_inj]

variable [NumberField F] [∀ i, NumberField (E i)]

theorem exists_centre (hu : IsLHom u) (h : ∀ z a, IsScalar z a → ∃ z', IsScalar z' (u ⟨a, 1⟩).left) : ∃ c, IsLHom c ∧ IsCentre u c := by
  have ex (z) : ∃ y, scalars n' y = u (scalars n z) ∧ ∀ j t, n' j = 0 → y j t = 1 := (h z _ (isScalar z)).elim fun y p =>
    ⟨fun j t => if n' j = 0 then 1 else y j t, (scalars_iff.2 fun _ _ o => ite_eq_right o).trans (eq_scalars (hu.1 _) p).symm, fun _ _ o => ite_eq_left o⟩
  choose d p q using ex
  have one (z y) (a : u (scalars n z) = scalars n' y) (b : ∀ j t, n' j = 0 → y j t = 1) : d z = y := funext₂ fun j t =>
    if o : n' j = 0 then (q z j t o).trans (b j t o).symm else scalars_iff.1 ((p z).trans a) j t o
  let D := MonoidHom.mk' d fun a b => one _ _ (by simp only [map_mul, p]) fun j t o => by simp [q _ j t o]
  have eqv (g z) : d (permute ℂ F E _ g z) = permute ℂ F E' _ g (d z) := one _ _ (mul_right_cancel (b := u ⟨1, g⟩) (by
    rw [← map_mul, ← mul_scalars ⟨1, g⟩, map_mul, ← p, mul_scalars, hu.1])) fun j _ o => q z j _ o
  have val (z j t) (o : n' j ≠ 0) (a b) : (d z j t).val a b = ((u ⟨(scalars n z).left, 1⟩).left j t).val ⟨0, o.bot_lt⟩ ⟨0, o.bot_lt⟩ := by
    rw [entry, p]; rfl
  have cont (j t) : Continuous fun z => (d z j t).val := by
    by_cases o : n' j = 0
    · simpa only [q _ j t o] using continuous_const
    · refine continuous_matrix fun a b => ?_
      simp only [val _ j t o]
      exact (Units.continuous_val.comp ((continuous_apply t).comp ((continuous_apply j).comp (hu.2.1.comp (continuous_scalars.prodMk continuous_const))))).matrix_elem _ _
  refine ⟨.mk' (fun b => ⟨d b.left, b.right⟩) fun a b => SemidirectProduct.ext ((map_mul D ..).trans (congrArg (d a.left * ·) (eqv ..))) rfl,
    ⟨fun _ => rfl, continuous_pi fun j => continuous_pi fun t => (Units.continuous_iff.2 ⟨cont j t, ((cont j t).comp continuous_inv).congr fun z =>
      congrArg (fun y : Dual ℂ F E' fun _ => 1 => (y j t).val) (map_inv D z)⟩).comp continuous_fst, fun j t a b => ?_⟩, fun b a e => ?_⟩
  · by_cases o : n' j = 0
    · exact ⟨fun _ => (1 : LocalCorrespondence.Mat 1) a b, fun z => ⟨differentiableAt_const _, congrArg (·.val a b) (q z j t o)⟩⟩
    obtain ⟨φ, f⟩ := hu.2.2 j t ⟨0, Ne.bot_lt o⟩ ⟨0, Ne.bot_lt o⟩
    refine ⟨φ ∘ fun x i t a b => x i t 0 0 * (1 : LocalCorrespondence.Mat (n i)) a b, fun z => ?_⟩
    have e : (fun i t => ((scalars n z).left i t).val) = fun i t a b => (z i t).val 0 0 * (1 : LocalCorrespondence.Mat (n i)) a b := funext₂ fun i t => by
      rw [isScalar, det_fin_one]; rfl
    exact ⟨(e ▸ (f _).1 :).comp _ (by fun_prop), (val z j t o a b).trans ((f _).2.trans (congrArg φ e))⟩
  · rw [eq_scalars (a := ⟨a, 1⟩) rfl e, ← p]
    exact isScalar _

variable {ψ ψ' : ∀ i, Fam (E i) (n i)} {η : ∀ i, Fam (E i) 1} {v : Pl F}

theorem isFin_iff {ι m M l l' N} (tw : ∀ i, IsTwisted ![η i] 1 (ψ i) (ψ' i)) (h : IsFin η v ι m M) (e : ∀ w, l' w = scalars n (m w).left * l w) :
    IsFin ψ v ι l N ↔ IsFin ψ' v ι l' N := by
  have r (w) : (l' w).right = (l w).right := by rw [e]; exact one_mul _
  have ne (w i t) : ((m w).left i t).val.det ≠ 0 := GeneralLinearGroup.det_ne_zero _
  have mon (w i t) (x : ℂ) (A B : LocalCorrespondence.Mat (n i)) : ((l' w).left i t).val * A = x • (B * ((l' w).left i t).val) ↔ ((l w).left i t).val * A = x • (B * ((l w).left i t).val) := by
    rw [e, scalars_mul, smul_mul_assoc, mul_smul_comm, smul_comm x, smul_right_inj (ne w i t)]
  have ent (i t y x th) := (h.entry i t y x th).elim fun Z c => ((tw i).fin y).elim fun Y a => (Equiv.mulLeft Y).exists_congr
    (p := fun X => ((ψ i).fin y).N * X.val = X.val * N i t ∧ ∀ w' w, x.Im w' w → ((ψ i).fin y).ρ w' * X.val = X.val * ((l w).left i t).val)
    (q := fun X => ((ψ' i).fin y).N * X.val = X.val * N i t ∧ ∀ w' w, x.Im w' w → ((ψ' i).fin y).ρ w' * X.val = X.val * ((l' w).left i t).val)
    fun X => and_congr (by simpa only [one_smul, Equiv.coe_mulLeft] using scaled one_ne_zero (a.1.trans (one_smul ℂ _).symm)) (forall₃_congr fun w' w k => by
      have tr : ((η i).fin y).tr w' = ((m w).left i t).val.det := by
        rw [LocalCorrespondence.WD.tr, (Units.eq_mul_inv_iff_mul_eq Z).2 (c.2 w' w k), trace_units_conj, trace_fin_one, det_fin_one]
      rw [e, scalars_mul]
      exact scaled (ne w i t) (by simpa [tr] using a.2 w'))
  exact ⟨fun f => ⟨fun w z => r w ▸ f.galois w z, fun w i t => (mon ..).2 (r w ▸ f.monodromy w i t), fun i t y x th => (ent i t y x th).1 (f.entry i t y x th)⟩,
    fun f => ⟨fun w z => r w ▸ f.galois w z, fun w i t => (mon ..).1 (r w ▸ f.monodromy w i t), fun i t y x th => (ent i t y x th).2 (f.entry i t y x th)⟩⟩

theorem transferAt [∀ j, NumberField (E' j)] {c} {φ φ' : ∀ j, Fam (E' j) (n' j)} {ξ : ∀ j, Fam (E' j) 1} (o : ∀ a, (u a).right = a.right) (h : IsCentre u c) (P : Parameters F η) (tw : ∀ i, IsTwisted ![η i] 1 (ψ i) (ψ' i))
    (tw' : ∀ j, IsTwisted ![ξ j] 1 (φ j) (φ' j)) (p : IsTransferAt u ψ φ v) (q : IsTransferAt c η ξ v) : IsTransferAt u ψ' φ' v := fun ι l N k f => by
  obtain ⟨m, M, g⟩ := ((P.fin v).2 ι k).1
  have r (w) : (m w).right = (l w).right := AlgEquiv.ext fun z => ι.injective ((g.galois w z).trans (f.galois w z).symm)
  have e (w) : l w = scalars n (m w).left * untwist m l r w := by
    rw [untwist, MonoidHom.mk'_apply, map_inv, mul_inv_cancel_left]
  obtain ⟨_, g', -⟩ := q ι m M k g
  obtain ⟨N', a, b⟩ := p ι _ N k ((isFin_iff tw g e).2 f)
  refine ⟨N', (isFin_iff tw' g' fun w => ?_).1 a, b⟩
  simp only [MonoidHom.comp_apply, ← centre o h, ← map_mul, ← e]
end Twisted

theorem a_twisted (R : Result) : A_twisted := fun x ε rec L F _ _ s E _ _ _ n ψ i s' E' _ _ _ n' u hu => by
  refine ⟨⟨Twisted.exists_centre hu, fun ⟨c, _, h⟩ z a e => ⟨_, h ⟨z, 1⟩ a e⟩⟩, fun c φ η ξ ψ' φ' hc h p tw q => ?_⟩
  have T (m) (χ : ∀ i, Fam (E i) (m i)) (k) := (((R x ε rec L F).2.2.2.2.2.2 s E m).2.2 χ k).1 s' E'
  have i' (j) := ((R x ε rec L (E j)).1.exist _ ![η j] 1 _ _ (Fin.forall_fin_one.2 (tw j).1) (i j)).2 _ (tw j).2
  have W (j) := (R x ε rec L (E' j)).1.exist _ ![ξ j] 1 _ _ (Fin.forall_fin_one.2 ((((T _ η (fun j => (tw j).1) _ c hc).weak ξ).1 q).1 j)) ((((T n ψ i _ u hu).weak φ).1 p).1 j)
  have back (χ) (t : ∀ j, IsTwisted ![ξ j] 1 (φ j) (χ j)) : IsTransfer u ψ' χ := ((T n ψ' i' _ u hu).weak χ).2 ⟨fun j => (W j).2 _ (t j), .of_forall fun v =>
    Twisted.transferAt hu.1 h (parameters L fun j => (tw j).1) (fun j => (tw j).2) t (p.1 v) (q.1 v)⟩
  choose χ one using fun j => (W j).1
  exact ⟨fun t j => (one j _).2 ((back χ fun j => (one j _).2 (LiftsAlongModels.iso_refl _)).iso (parameters L i') t j), back φ'⟩

end SectionsAndComplements.Close.Gq
