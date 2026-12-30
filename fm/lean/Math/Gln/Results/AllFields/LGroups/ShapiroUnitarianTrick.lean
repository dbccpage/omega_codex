import Gln.Results.AllFields.LHomomorphisms.ChartLemmas
import Gln.Results.AllFields.LGroups.FormsStatement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gq.Other
open MainClauses.ArithmeticGeometry FunctorialLifts
open FunctorialOperations.Trick (IsHolomorphicInEntries IsHolomorphicAlongEntireCurves incl)
open SatoTateMaximalCompact.SelfAdj (dg diagonalExp_val diagonalExp_add₂ diagonalExp_zero₂ star_dg_eq)
open SemidirectProduct (inl inr)

variable {F : Type} [Field F] {s m : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {G : Type} [Group G]

theorem subrepresentation {d : ℕ} {τ : G →* GL (Fin m) ℂ} {R : G →* GL (Fin d) ℂ} (X : Matrix (Fin m) (Fin d) ℂ) (inj : Function.Injective X.mulVecLin)
    (e : ∀ g, (τ g).val * X = X * (R g).val) (h : IsSemisimple τ) : IsSemisimple R := fun W st => by
  have e' (g v) : (τ g).val *ᵥ X *ᵥ v = X *ᵥ (R g).val *ᵥ v := by rw [mulVec_mulVec, e, mulVec_mulVec]
  obtain ⟨W', st', c⟩ := h (W.map X.mulVecLin) fun g _ ⟨v, w, q⟩ => ⟨_, st g v w, q ▸ (e' g v).symm⟩
  refine ⟨W'.comap X.mulVecLin, fun g v w => (congrArg (· ∈ W') (e' g v)).mp (st' g _ w), Submodule.disjoint_def.2 fun v a b => ?_, Submodule.codisjoint_iff_exists_add_eq.2 fun v => ?_⟩
  · exact inj ((Submodule.disjoint_def.1 c.1 _ ⟨v, a, rfl⟩ b).trans (map_zero _).symm)
  · obtain ⟨_, b, ⟨a, p, rfl⟩, q, r⟩ := Submodule.codisjoint_iff_exists_add_eq.1 c.2 (X.mulVecLin v)
    exact ⟨a, v - a, p, by rwa [Submodule.mem_comap, map_sub, ← r, add_sub_cancel_left], add_sub_cancel a v⟩

theorem adjoint {U X : Matrix (Fin m) (Fin m) ℂ} (u : U ∈ unitaryGroup (Fin m) ℂ) (e : Commute X U) : Commute X (star U) ∧ Commute (star X) U :=
  have a : Commute X (star U) := Commute.units_inv_right (u := Unitary.toUnits ⟨U, u⟩) e
  ⟨a, by simpa only [star_star] using a.star_star⟩

theorem entry (a b c : LGroup ℂ F E n) (i) (t : Emb F (E i)) :
    (a⁻¹ * b * c).left i t = (a.left i (act a.right t))⁻¹ * b.left i (act a.right t) * c.left i (act b.right⁻¹ (act a.right t)) := rfl

theorem conj_left (a : Dual ℂ F E n) (b : LGroup ℂ F E n) (i t) : (⟨a, 1⟩ * b * ⟨a, 1⟩⁻¹ : LGroup ℂ F E n).left i t = a i t * b.left i t * (a i (act b.right⁻¹ t))⁻¹ := rfl

theorem cocycle (φ : G →* LGroup ℂ F E n) {i t₀} {y : Emb F (E i) → G} (hy : ∀ t, act (φ (y t)).right t₀ = t) (z t) : act (φ ((y t)⁻¹ * z * y (act (φ z).right⁻¹ t))).right t₀ = t₀ ∧
    (φ z).left i t = (φ (y t)).left i t * (φ ((y t)⁻¹ * z * y (act (φ z).right⁻¹ t))).left i t₀ * ((φ (y (act (φ z).right⁻¹ t))).left i (act (φ z).right⁻¹ t))⁻¹ := by
  rw [map_mul, map_mul, map_inv, entry, hy]
  refine ⟨?_, by group⟩
  show act (φ (y t)).right⁻¹ (act (φ z).right (act (φ (y _)).right t₀)) = t₀
  rw [hy]
  exact AlgHom.ext fun x => (φ (y t)).right.symm_apply_eq.2 (((φ z).right.apply_symm_apply _).trans (AlgHom.congr_fun (hy t) x).symm)

def IsPolar {d : ℕ} (x : Fin d → ℝ) (c : ℂ) (A : GL (Fin d) ℂ) : Prop := ∃ U, U.val ∈ unitaryGroup (Fin d) ℂ ∧ (∀ c, dg x c * U = U * dg x c) ∧ A = dg x c * U

section
variable {φ φ' : G →* LGroup ℂ F E n} (onto : ∀ g, ∃ z, (φ z).right = g) (t₀ : ∀ i, Emb F (E i)) (T : ∀ i, GL (Fin (n i)) ℂ)
include onto

theorem transitive (i t) : ∃ z, act (φ z).right (t₀ i) = t := (exists_act (t₀ i) t).elim fun g e => (onto g).imp fun _ q => (congrArg (act · (t₀ i)) q).trans e

theorem conjugate (e : ∀ z, (φ' z).right = (φ z).right) (h : ∀ i z, act (φ z).right (t₀ i) = t₀ i → (φ' z).left i (t₀ i) = T i * (φ z).left i (t₀ i) * (T i)⁻¹) : IsConjugate φ φ' := by
  choose y hy using transitive onto t₀
  refine ⟨⟨fun i t => (φ' (y i t)).left i t * T i * ((φ (y i t)).left i t)⁻¹, 1⟩, rfl, fun z => SemidirectProduct.ext (funext₂ fun i t => ?_) (by simp [e])⟩
  obtain ⟨a, b⟩ := cocycle φ (hy i) z t
  rw [conj_left, b, (cocycle φ' (y := y i) (fun t => e _ ▸ hy i t) z t).2, e, h i _ a]
  group

theorem normal {pos : G → ℝ} (add : ∀ a b, pos (a * b) = pos a + pos b) (x : ∀ i, Fin (n i) → ℝ)
    (h : ∀ i z, act (φ z).right (t₀ i) = t₀ i → IsPolar (x i) (pos z) ((T i)⁻¹ * (φ z).left i (t₀ i) * T i)) :
    ∃ φ' : G →* LGroup ℂ F E n, IsConjugate φ φ' ∧ ∀ z i t, IsPolar (x i) (pos z) ((φ' z).left i t) := by
  choose y hy using transitive onto t₀
  let a : LGroup ℂ F E n := ⟨fun i t => dg (x i) (pos (y i t)) * (T i)⁻¹ * ((φ (y i t)).left i t)⁻¹, 1⟩
  refine ⟨(MulAut.conj a).toMonoidHom.comp φ, ⟨a, rfl, fun _ => rfl⟩, fun z i t => ?_⟩
  obtain ⟨p, q⟩ := cocycle φ (hy i) z t
  obtain ⟨U, u, c, e⟩ := h i _ p
  refine ⟨U, u, c, (conj_left _ (φ z) i t).trans ?_⟩
  have d : dg (x i) (pos (y i t)) * dg (x i) (pos ((y i t)⁻¹ * z * y i (act (φ z).right⁻¹ t))) = dg (x i) (pos z) * dg (x i) (pos (y i (act (φ z).right⁻¹ t))) := by
    rw [← diagonalExp_add₂, ← diagonalExp_add₂, ← ofReal_add, ← ofReal_add, ← add, ← add, mul_assoc, mul_inv_cancel_left]
  rw [q, eq_mul_inv_of_mul_eq d.symm, mul_assoc _ _ U, (Commute.inv_left (c _)).eq, ← mul_assoc _ U, mul_assoc _ _ U, ← e]
  group
end

variable [NumberField F] [∀ i, NumberField (E i)] {H : Type} [Group H] [TopologicalSpace H] {p : H →* Γ F}

theorem semisimple {r : Form E n p →* GL (Fin m) ℂ} (h : IsUnitaryRep r) {Φ : G →* Form E n p} (x : ∀ i, Fin (n i) → ℝ) (q : ∀ z, ∃ c, ∀ i t, IsPolar (x i) c ((Φ z).left i t)) :
    IsSemisimple (r.comp Φ) := by
  let γ (c : ℂ) : Form E n p := inl fun i _ => dg (x i) c
  have com {a b : Form E n p} (e : a * b = b * a) : (r a).val * (r b).val = (r b).val * (r a).val := by rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, e]
  have d := IsHolomorphicInEntries.ent (F := fun a => (r ⟨a, 1⟩).val) h.2.1 (fun c i _ => dg (x i) c) fun i _ a b => by
    simp only [diagonalExp_val, diagonal_apply]
    split_ifs <;> fun_prop
  refine Normal.semisimple 1 fun z => ⟨(r (Φ z)).val, (mul_one _).trans (one_mul _).symm, ?_⟩
  obtain ⟨c, q⟩ := q z
  choose U u cU e using q
  have f : Φ z = ⟨U, (Φ z).right⟩ * γ c := SemidirectProduct.ext (funext₂ fun i t => (e i t).trans (cU i t c)) (mul_one _).symm
  have u' := h.2.2 ⟨U, (Φ z).right⟩ u
  have a := adjoint u' (com (a := γ c) (Eq.trans (b := Φ z) (SemidirectProduct.ext
    ((congrArg (fun g => (γ c).left * permute ℂ F E n g U) (map_one p)).trans (funext₂ e).symm) (one_mul _)) f))
  rw [f, map_mul, Units.val_mul, conjTranspose_mul]
  refine (a.2.symm.mul_right (u'.2.trans u'.1.symm)).mul_left (Commute.mul_right (Eq.symm ?_) a.1)
  refine FunctorialOperations.Blocks.comm (h := fun c => (r (γ c)).val) d (fun t => (adjoint (h.2.2 _ fun i _ => mem_unitaryGroup_iff'.2 ?_) (com ?_)).2) c
  · show (star (dg (x i) (t * I)) * dg (x i) (t * I)).val = 1
    rw [star_dg_eq, ← diagonalExp_add₂, show star ((t : ℂ) * I) + t * I = 0 by simp, diagonalExp_zero₂, Units.val_one]
  · rw [← map_mul, ← map_mul]
    exact congrArg inl (funext₂ fun i _ => (diagonalExp_add₂ ..).symm.trans ((congrArg _ (add_comm _ _)).trans (diagonalExp_add₂ ..)))

theorem trick (r₀ : compactForm E n p →* unitaryGroup (Fin m) ℂ) (c : Continuous fun b : {b : Dual ℂ F E n × H // ⟨b.1, b.2⟩ ∈ compactForm E n p} => r₀ ⟨_, b.2⟩) :
    ∃! r : Form E n p →* GL (Fin m) ℂ, IsUnitaryRep r ∧ ∀ b, (r b.1).val = r₀ b := by
  let i₁ : FunctorialOperations.Trick.K (fun i => Emb F (E i)) n →* compactForm E n p := (inl.comp incl).codRestrict _ fun u i t => (u i t).2
  let i₂ : H →* compactForm E n p := inr.codRestrict _ fun _ _ _ => one_mem _
  let r₁ : _ →* GL (Fin m) ℂ := Unitary.toUnits.comp r₀
  have ci : Continuous (incl : FunctorialOperations.Trick.K (fun i => Emb F (E i)) n → _) :=
    continuous_pi fun i => continuous_pi fun t => FunctorialOperations.Trick.continuous_toUnits.comp ((continuous_apply t).comp (continuous_apply i))
  obtain ⟨R, cR, hol, e⟩ := FunctorialOperations.Trick.extend ((Units.coeHom _).comp (r₁.comp i₁))
    (continuous_subtype_val.comp (c.comp ((ci.prodMk continuous_const).subtype_mk fun u => (i₁ u).2)))
  have e' (u) : R.toHomUnits (incl u) = r₁ (i₁ u) := Units.ext (e u)
  have cj (w : H) : R.toHomUnits.comp ((permute ℂ F E n).comp p w).toMonoidHom = (MulAut.conj ((r₁.comp i₂) w)).toMonoidHom.comp R.toHomUnits := by
    refine MonoidHom.ext fun a => Units.ext ?_
    refine IsHolomorphicAlongEntireCurves.unique (F := fun a => R (permute ℂ F E n (p w) a)) (fun γ d => hol.ent (fun z => permute ℂ F E n (p w) (γ z)) fun i t => d i _)
      (hol.ent.mul (r₁ (i₂ w)).val (r₁ (i₂ w))⁻¹.val) (fun u => ?_) a
    refine (e fun i t => u i (act (p w)⁻¹ t)).trans ?_
    show (r₁ (i₁ _)).val = _
    rw [show (i₁ fun i t => u i (act (p w)⁻¹ t)) = i₂ w * i₁ u * i₂ w⁻¹ from Subtype.ext (SemidirectProduct.inl_aut w (incl u)),
      map_mul, map_mul, show r₁ (i₂ w⁻¹) = (r₁ (i₂ w))⁻¹ from map_inv (r₁.comp i₂) w, Units.val_mul, Units.val_mul, ← e']
    rfl
  let ρ : Form E n p →* GL (Fin m) ℂ := SemidirectProduct.lift R.toHomUnits (r₁.comp i₂) cj
  have h : IsHolomorphicInEntries fun a : Dual ℂ F E n => (ρ ⟨a, 1⟩).val := fun a b => (hol a b).imp fun φ h y =>
    ⟨(h y).1, .trans (congrArg (fun g : GL (Fin m) ℂ => g.val a b) (SemidirectProduct.lift_inl _ _ cj y)) (h y).2⟩
  have on (b) : (ρ b.1).val = r₀ b := by
    obtain ⟨u, hu⟩ : ∃ u, incl u = b.1.left := ⟨fun i t => ⟨_, b.2 i t⟩, funext₂ fun _ _ => Units.ext rfl⟩
    show (R.toHomUnits b.1.left * r₁ (i₂ b.1.right)).val = (r₁ b).val
    rw [← hu, e', ← map_mul, show i₁ u * i₂ b.1.right = b from Subtype.ext ((congrArg (inl · * inr b.1.right) hu).trans (SemidirectProduct.inl_left_mul_inr_right b.1))]
  refine ⟨ρ, ⟨⟨?_, h, fun b k => on ⟨b, k⟩ ▸ (r₀ _).2⟩, on⟩, fun r k => SemidirectProduct.hom_ext (MonoidHom.ext fun a => Units.ext ?_)
    (MonoidHom.ext fun w => Units.ext ((k.2 (i₂ w)).trans (on (i₂ w)).symm))⟩
  · exact ((FunctorialOperations.Trick.continuous_toHomUnits cR).comp continuous_fst).mul
      (FunctorialOperations.Trick.continuous_toUnits.comp (c.comp ((continuous_const.prodMk continuous_snd).subtype_mk fun b => (i₂ b.2).2)))
  · exact (IsHolomorphicInEntries.ent (F := fun a => (r ⟨a, 1⟩).val) k.1.2.1).unique h.ent (fun u => (k.2 (i₁ u)).trans (on (i₁ u)).symm) a

end SectionsAndComplements.Close.Gq.Other
