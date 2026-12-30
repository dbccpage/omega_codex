import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement
import Gln.Reciprocity.LocalLanglands.Consequences.ShapiroCocycle
import Mathlib.FieldTheory.Galois.Profinite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
namespace ShapiroLemma₂

theorem continuous_gal {F : Fld} (c : Qb ≃ₐ[F] AlgebraicClosure F) : Continuous (gal c) := by
  refine continuous_induced_rng.2 (continuous_of_continuousAt_one ((Gal F).subtype.comp (gal c).toMonoidHom) fun U hU => ?_)
  rw [map_one] at hU
  obtain ⟨N, fin, sub⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  let b := Module.finBasis ℚ N
  have o : ∀ᶠ g : Gal(AlgebraicClosure F/F) in 𝓝 1, ∀ i, g (c (b i)) = c (b i) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := F) (c (b i))).mem_nhds (one_mem (MulAction.stabilizer Gal(AlgebraicClosure F/F) (c (b i))))
  refine mem_map.2 (mem_of_superset o fun g hg => sub ((IntermediateField.mem_fixingSubgroup_iff N _).2 fun x hx => ?_))
  exact LinearMap.congr_fun (b.ext (f₁ := (gal c g : GQ).toLinearMap.comp N.val.toLinearMap) (f₂ := N.val.toLinearMap) fun i =>
    (congrArg c.symm (hg i)).trans (c.symm_apply_apply _)) ⟨x, hx⟩

theorem continuous_gal_symm {F : Fld} (c : Qb ≃ₐ[F] AlgebraicClosure F) : Continuous (gal c).symm :=
  Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (gal c).toEquiv) (continuous_gal c)

theorem gal_le {k K : Fld} (h : k ≤ K) : Gal K ≤ Gal k := IntermediateField.fixingSubgroup_le h

variable {R : Type} [Field R] {k : Fld} {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ} (ρ : Admissible R k E n) (i : Fin s)

theorem left_mul (g h a b : Gal k) (e : (a : GQ)⁻¹ * g * b ∈ Gal (E i)) : (ρ.1 (g * h)).left i a = (ρ.1 g).left i a * (ρ.1 h).left i b := by
  rw [map_mul, ← (FunctorialityConsequences.fix_iff g a b).2 e, SemidirectProduct.mul_left, ρ.2]
  rfl

theorem left_eq (g a b : Gal k) (e : (a : GQ)⁻¹ * g * b ∈ Gal (E i)) :
    (ρ.1 g).left i a = (ρ.1 a).left i a * (ρ.1 (a⁻¹ * g * b)).left i (1 : Gal k) * ((ρ.1 b).left i b)⁻¹ := by
  rw [← left_mul ρ i a _ a 1 (by simp), eq_mul_inv_iff_mul_eq, ← left_mul ρ i g b a b e, mul_assoc, mul_inv_cancel_left]

theorem out_mem (K : Fld) (g : Gal k) (t : Emb k K) : (t.out : GQ)⁻¹ * g * (g⁻¹ • t).out ∈ Gal K :=
  (FunctorialityConsequences.fix_iff g _ _).1 (by rw [QuotientGroup.out_eq', QuotientGroup.out_eq'])

theorem left_out (g : Gal k) (t : Emb k (E i)) :
    (ρ.1 g).left i t = (ρ.1 t.out).left i t * (ρ.1 (t.out⁻¹ * g * (g⁻¹ • t).out)).left i (1 : Gal k) * ((ρ.1 (g⁻¹ • t).out).left i (g⁻¹ • t))⁻¹ := by
  simpa only [QuotientGroup.out_eq'] using left_eq ρ i g _ _ (out_mem _ g t)

theorem conj_left {a : LGroupOver R k E n} (ha : a.right = 1) (g : LGroupOver R k E n) (t) :
    (a * g * a⁻¹).left i t = a.left i t * g.left i t * (a.left i (g.right⁻¹ • t))⁻¹ := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left, ha, inv_one, map_one, one_mul]
  rfl

theorem exists_hom (τ : ∀ i, Gal (E i) →* GL (Fin (n i)) R) :
    ∃ ρ : Admissible R k E n, ∀ i (g : Gal (E i)) (γ : Gal k), (γ : GQ) = g → τ i g = (ρ.1 γ).left i (1 : Gal k) := by
  obtain ⟨y, one, hy⟩ : ∃ y : ∀ i, Emb k (E i) → Gal k, (∀ i, y i (1 : Gal k) = 1) ∧ ∀ i t, (y i t : Emb k (E i)) = t :=
    ⟨fun _ t => if t = (1 : Gal k) then 1 else t.out, fun _ => if_pos rfl, fun _ t => by
      dsimp only
      split_ifs with h
      exacts [h.symm, QuotientGroup.out_eq' t]⟩
  have mem (i) (g : Gal k) (t) : (y i t : GQ)⁻¹ * g * y i (g⁻¹ • t) ∈ Gal (E i) := (FunctorialityConsequences.fix_iff g _ _).1 (by rw [hy, hy])
  refine ⟨⟨MonoidHom.mk' (fun g => ⟨fun i t => τ i ⟨_, mem i g t⟩, g⟩) fun g h => SemidirectProduct.ext (funext₂ fun i t => ?_) rfl, fun _ => rfl⟩,
    fun i g γ e => congrArg (τ i) (Subtype.ext ?_)⟩
  · refine (congrArg (τ i) (Subtype.ext ?_)).trans (map_mul (τ i) ⟨_, mem i g t⟩ ⟨_, mem i h (g⁻¹ • t)⟩)
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, mul_smul, mul_assoc, mul_inv_cancel_left]
  · have := (FunctorialityConsequences.fix_iff (Δ := Gal (E i)) γ 1 1).2 (by simp [e])
    simp only [this, one, e, OneMemClass.coe_one, inv_one, one_mul, mul_one]

end ShapiroLemma₂
open ShapiroLemma₂

theorem shapiro : Shapiro := fun k _ s E _ h ℓ _ c j σ n => by
  let u (i) : Gal(AlgebraicClosure (E i)/E i) →* Gal k := (Subgroup.inclusion (gal_le (h i))).comp (gal (j i)).toMonoidHom
  have mem (i g) : ((1 : Gal k) : GQ)⁻¹ * u i g * (1 : Gal k) ∈ Gal (E i) := by
    rw [OneMemClass.coe_one, inv_one, one_mul, mul_one]
    exact (gal (j i) g).2
  have at' {ρ : Admissible (PadicAlgCl ℓ) k E n} {τ} (e : HasEntries j ρ τ) (i) (γ : Gal k) (m : (γ : GQ) ∈ Gal (E i)) :
      (ρ.1 γ).left i (1 : Gal k) = τ i ((gal (j i)).symm ⟨γ, m⟩) := (e i _ γ (by rw [MulEquiv.apply_symm_apply])).symm
  refine ⟨fun τ => ?_, fun ρ => ⟨⟨fun i => MonoidHom.mk' (fun g => (ρ.1 (u i g)).left i (1 : Gal k)) fun g g' => ?_, fun i g γ e => ?_,
    fun τ e => funext fun i => MonoidHom.ext fun g => e i g _ rfl⟩, fun τ e => ⟨⟨fun ct i => ?_, fun ct => ?_⟩, fun ρ' τ' e' => ⟨fun ⟨a, one, ha⟩ i => ⟨a.left i (1 : Gal k), fun g => ?_⟩, fun iso => ?_⟩⟩⟩⟩
  · obtain ⟨ρ, e⟩ := exists_hom (k := k) fun i => (τ i).comp (gal (j i)).symm.toMonoidHom
    exact ⟨ρ, fun i g γ q => (congrArg (τ i) ((gal (j i)).symm_apply_apply g).symm).trans (e i _ γ q)⟩
  · rw [map_mul (u i), left_mul ρ i _ _ 1 1 (mem i g)]
  · rw [show γ = u i g from Subtype.ext e]
    rfl
  · exact ((continuous_apply _).comp ((continuous_apply i).comp (ct.comp
      (show Continuous (u i) from (continuous_subtype_val.comp (continuous_gal (j i))).subtype_mk _)))).congr fun g => (e i g _ rfl).symm
  · refine continuous_pi fun i => continuous_pi fun t => ?_
    have : DiscreteTopology (Emb k (E i)) := QuotientGroup.discreteTopology ((IntermediateField.fixingSubgroup_isOpen (E i)).preimage continuous_subtype_val)
    have mv : Continuous fun g : Gal k => g⁻¹ • t := continuous_inv.smul continuous_const
    refine Continuous.congr ?_ fun g => ((left_out ρ i g t).trans (by rw [at' e i _ (out_mem _ g t)])).symm
    refine (continuous_const.mul ((ct i).comp ((continuous_gal_symm _).comp (Continuous.subtype_mk (continuous_subtype_val.comp ?_) _)))).mul
      ((continuous_of_discreteTopology (f := fun t : Emb k (E i) => ((ρ.1 t.out).left i t)⁻¹)).comp mv)
    exact (continuous_const.mul continuous_id).mul ((continuous_of_discreteTopology (f := fun t : Emb k (E i) => t.out)).comp mv)
  · rw [e i g (u i g) rfl, e' i g (u i g) rfl, ha, conj_left i one, ρ.2, (FunctorialityConsequences.fix_iff _ 1 1).2 (mem i g)]
  · choose X hX using iso
    refine ⟨⟨fun i t => (ρ'.1 t.out).left i t * X i * ((ρ.1 t.out).left i t)⁻¹, 1⟩, rfl, fun g => SemidirectProduct.ext (funext₂ fun i t => ?_) (by simp [ρ.2, ρ'.2])⟩
    rw [conj_left i rfl, ρ.2, left_out ρ' i g t, left_out ρ i g t, at' e i _ (out_mem _ g t), at' e' i _ (out_mem _ g t), hX]
    group

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
