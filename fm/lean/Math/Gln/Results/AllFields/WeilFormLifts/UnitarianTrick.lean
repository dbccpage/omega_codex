import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.AllFields.WeilFormLifts.UnitarySimilitudes
import Gln.Results.AllFields.Lifts.NormalMatrices
import Gln.Results.Clauses.AutomorphicForms.Functoriality.UnitaryTrickProducts
import Gln.Results.Clauses.AutomorphicForms.Functoriality.BlockDiagonalEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Qb)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass)
open FunctorialOperations.Trick (IsHolomorphicInEntries IsHolomorphicAlongEntireCurves incl)
open SemidirectProduct (inl inr)
open WeilForm (IsContinuous)

theorem semisimple_of_subgroup {G : Type} [Group G] {m : ℕ} {r : G →* GL (Fin m) ℂ} (H : Subgroup G)
    (h : ∀ X : Matrix (Fin m) (Fin m) ℂ, (∀ b ∈ H, X * (r b).val = (r b).val * X) → ∀ b, X * (r b).val = (r b).val * X) (T : GL (Fin m) ℂ)
    (u : ∀ b ∈ H, IsSimilitude (T⁻¹ * r b * T).val) : IsSemisimple r := fun W st => by
  obtain ⟨W', st', c⟩ := Normal.semisimple (τ := r.comp H.subtype) T (fun g => ⟨(T⁻¹ * r g * T).val, by
    rw [mul_assoc, Units.val_mul, Units.mul_inv_cancel_left]; rfl, (u g g.2).elim fun _ e => e.2.1.trans e.2.2.symm⟩) W fun g => st g
  obtain ⟨q, a, b, e⟩ := IsobaricReciprocityDirectSums.SemiLin.exists_proj (T := fun g : H => (r g).val) st' (fun g => st g) c.symm
  refine ⟨W', fun g v w => ?_, c⟩
  rw [← b v w, mulVec_mulVec, ← h q fun g m => e ⟨g, m⟩, ← mulVec_mulVec]
  exact a _

variable {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {J : Qb ≃+* AlgebraicClosure F} {s m : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]
  {n : Fin s → ℕ} {r : Form 𝒲 J E n →* GL (Fin m) ℂ}

theorem commute_of_compact (h : IsHolomorphicInEntries fun a : Dual ℂ F E n => (r ⟨a, 1⟩).val) {X} (c : ∀ b, galois b ∈ compact F E n → X * (r b).val = (r b).val * X) (b) :
    X * (r b).val = (r b).val * X := by
  have a := (h.ent.mul X 1).unique (h.ent.mul 1 X) (fun u => by rw [mul_one, one_mul]; exact c _ fun i t => (u i t).2) b.left
  rw [mul_one, one_mul] at a
  rw [← SemidirectProduct.inl_left_mul_inr_right b, map_mul]
  exact Commute.mul_right a (c (inr b.right) fun _ _ => one_mem _)

theorem semisimple_of_compact (h : IsHolomorphicInEntries fun a : Dual ℂ F E n => (r ⟨a, 1⟩).val) (T : GL (Fin m) ℂ) (u : ∀ b, galois b ∈ compact F E n → IsSimilitude (T⁻¹ * r b * T).val) :
    IsSemisimple r := semisimple_of_subgroup ((compact F E n).comap galois) (fun _ => commute_of_compact h) T u

theorem trick (r₀ : (compact F E n).comap (Gr.galois : Form 𝒲 J E n →* _) →* unitaryGroup (Fin m) ℂ)
    (c : Continuous fun b : {b : Dual ℂ F E n × Weil 𝒲 J // ⟨b.1, gal b.2⟩ ∈ compact F E n} => r₀ ⟨⟨b.1.1, b.1.2⟩, b.2⟩) :
    ∃! r : Form 𝒲 J E n →* GL (Fin m) ℂ, IsRep r ∧ ∀ b, (r b.1).val = r₀ b := by
  let i₁ : FunctorialOperations.Trick.K (fun i => Emb F (E i)) n →* (compact F E n).comap (Gr.galois : Form 𝒲 J E n →* _) := (inl.comp incl).codRestrict _ fun u i t => (u i t).2
  let i₂ : Weil 𝒲 J →* (compact F E n).comap (Gr.galois : Form 𝒲 J E n →* _) := inr.codRestrict _ fun _ _ _ => one_mem _
  let r₁ : _ →* GL (Fin m) ℂ := Unitary.toUnits.comp r₀
  have ci : Continuous (incl : FunctorialOperations.Trick.K (fun i => Emb F (E i)) n → _) :=
    continuous_pi fun i => continuous_pi fun t => FunctorialOperations.Trick.continuous_toUnits.comp ((continuous_apply t).comp (continuous_apply i))
  obtain ⟨R, cR, hol, e⟩ := FunctorialOperations.Trick.extend ((Units.coeHom _).comp (r₁.comp i₁))
    (continuous_subtype_val.comp (c.comp ((ci.prodMk continuous_const).subtype_mk fun u => (i₁ u).2)))
  have e' (u) : R.toHomUnits (incl u) = r₁ (i₁ u) := Units.ext (e u)
  have cj (w : Weil 𝒲 J) : R.toHomUnits.comp ((permute ℂ F E n).comp gal w).toMonoidHom = (MulAut.conj ((r₁.comp i₂) w)).toMonoidHom.comp R.toHomUnits := by
    refine MonoidHom.ext fun a => Units.ext ?_
    refine IsHolomorphicAlongEntireCurves.unique (F := fun a => R (permute ℂ F E n (gal w) a)) (fun γ d => hol.ent (fun z => permute ℂ F E n (gal w) (γ z)) fun i t => d i _)
      (hol.ent.mul (r₁ (i₂ w)).val (r₁ (i₂ w))⁻¹.val) (fun u => ?_) a
    refine (e fun i t => u i (act (gal w)⁻¹ t)).trans ?_
    show (r₁ (i₁ _)).val = _
    rw [show (i₁ fun i t => u i (act (gal w)⁻¹ t)) = i₂ w * i₁ u * i₂ w⁻¹ from Subtype.ext (SemidirectProduct.inl_aut w (incl u)),
      r₁.map_mul, r₁.map_mul, show r₁ (i₂ w⁻¹) = (r₁ (i₂ w))⁻¹ from (r₁.comp i₂).map_inv w, Units.val_mul, Units.val_mul, ← e']
    rfl
  let ρ : Form 𝒲 J E n →* GL (Fin m) ℂ := SemidirectProduct.lift R.toHomUnits (r₁.comp i₂) cj
  have h : IsHolomorphicInEntries fun a : Dual ℂ F E n => (ρ ⟨a, 1⟩).val := fun p q => (hol p q).imp fun φ h a =>
    ⟨(h a).1, .trans (congrArg (fun g : GL (Fin m) ℂ => g.val p q) (SemidirectProduct.lift_inl _ _ cj a)) (h a).2⟩
  have on (b) : (ρ b.1).val = r₀ b := by
    obtain ⟨u, hu⟩ : ∃ u, incl u = b.1.left := ⟨fun i t => ⟨_, b.2 i t⟩, funext₂ fun _ _ => Units.ext rfl⟩
    show (R.toHomUnits b.1.left * r₁ (i₂ b.1.right)).val = (r₁ b).val
    rw [← hu, e', ← map_mul, show i₁ u * i₂ b.1.right = b from Subtype.ext ((congrArg (inl · * inr b.1.right) hu).trans (SemidirectProduct.inl_left_mul_inr_right b.1))]
  refine ⟨ρ, ⟨⟨?_, h, semisimple_of_compact h 1 fun b k => similitude one_ne_zero ?_⟩, on⟩, fun r k => SemidirectProduct.hom_ext (MonoidHom.ext fun a => Units.ext ?_)
    (MonoidHom.ext fun w => Units.ext ((k.2 (i₂ w)).trans (on (i₂ w)).symm))⟩
  · exact ((FunctorialOperations.Trick.continuous_toHomUnits cR).comp continuous_fst).mul
      (FunctorialOperations.Trick.continuous_toUnits.comp (c.comp ((continuous_const.prodMk continuous_snd).subtype_mk fun b => (i₂ b.2).2)))
  · rw [one_smul, inv_one, one_mul, mul_one, on ⟨b, k⟩]
    exact (r₀ _).2
  · exact (IsHolomorphicInEntries.ent (F := fun a => (r ⟨a, 1⟩).val) k.1.2.1).unique h.ent (fun u => (k.2 (i₁ u)).trans (on (i₁ u)).symm) a

omit [NumberField F] [∀ i, NumberField (E i)] in
theorem exists_twist (h : IsRep r) (χ : Weil 𝒲 J →* ℂˣ) (c : Continuous χ) : ∃ r' : Form 𝒲 J E n →* GL (Fin m) ℂ, IsRep r' ∧ ∀ b, (r' b).val = (χ b.right : ℂ) • (r b).val := by
  let R : Form 𝒲 J E n →* Matrix (Fin m) (Fin m) ℂ := ⟨⟨fun b => (χ b.right : ℂ) • (r b).val, by simp⟩, fun a b => by
    simp only [SemidirectProduct.mul_right, map_mul, Units.val_mul, smul_mul_smul_comm]⟩
  have st (W : Submodule ℂ (Fin m → ℂ)) (g v) : (R.toHomUnits g).val *ᵥ v ∈ W ↔ (r g).val *ᵥ v ∈ W :=
    (congrArg (· ∈ W) (smul_mulVec (χ g.right : ℂ) (r g).val v)).to_iff.trans (W.smul_mem_iff (χ g.right).ne_zero)
  refine ⟨R.toHomUnits, ⟨FunctorialOperations.Std.continuous_of_val ((Units.continuous_val.comp (c.comp continuous_snd)).smul (Units.continuous_val.comp h.1)),
    fun p q => (h.2.1 p q).imp fun φ e a => ⟨(e a).1, .trans ?_ (e a).2⟩, ?_⟩, fun _ => rfl⟩
  · show ((χ 1 : ℂ) • (r ⟨a, 1⟩).val) p q = _
    rw [map_one, Units.val_one, one_smul]
  · simpa only [IsSemisimple, st] using h.2.2

theorem exists_artin (h : 𝒲.IsWeil) : ∃ α : Weil 𝒲 J →* IdeleClass F, Continuous α ∧ ∀ w, α w = artin (Algebra.ofId F _) w := by
  have A := h.abelian F (J.symm.toRingHom.comp (Algebra.ofId F (AlgebraicClosure F)).toRingHom)
  have mem (w : Weil 𝒲 J) : w.1.2 ∈ 𝒲.sub (J.symm.toRingHom.comp (Algebra.ofId F (AlgebraicClosure F)).toRingHom) :=
    Subgroup.mem_comap.2 (Subgroup.mem_iInf.2 fun a => J.injective ((w.2 (J.symm (algebraMap F _ a))).symm.trans (by
      rw [J.apply_symm_apply, AlgEquiv.commutes]
      exact (J.apply_symm_apply _).symm)))
  exact ⟨.mk' (artin (Algebra.ofId F _)) fun w w' => (congrArg (·⁻¹) (A.mul _ (mem w) _ (mem w'))).trans (mul_inv _ _),
    (A.proper.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk mem)).inv, fun _ => rfl⟩

end SectionsAndComplements.Close.Gr
