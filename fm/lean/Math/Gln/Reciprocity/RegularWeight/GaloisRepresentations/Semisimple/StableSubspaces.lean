import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime]

def IsStableUnder₂ (S : Set AbsGaloisRat) (ρ : Rep p n) (V : Submodule (Ql p) (Fin n → Ql p)) : Prop :=
  ∀ g ∈ S, ∀ v ∈ V, (ρ g).val *ᵥ v ∈ V
def IsIrreducibleOn₂ (S : Set AbsGaloisRat) (ρ : Rep p n) : Prop := ∀ V, IsStableUnder₂ S ρ V → V = ⊥ ∨ V = ⊤
def IsSemisimpleOn (S : Set AbsGaloisRat) (ρ : Rep p n) : Prop := ∀ V, IsStableUnder₂ S ρ V → ∃ W, IsStableUnder₂ S ρ W ∧ IsCompl V W

theorem irr_iff {F : Fld} {ρ : Rep p n} : Irr F ρ ↔ IsIrreducibleOn₂ (Gal F : Set AbsGaloisRat) ρ := Iff.rfl
theorem semisimple_iff₂ {F : Fld} {ρ : Rep p n} : IsSemisimpleOver F ρ ↔ IsSemisimpleOn (Gal F : Set AbsGaloisRat) ρ := Iff.rfl
theorem irrInf_iff {F : Fld} {ρ : Rep p n} : IrrInf F ρ ↔ IsIrreducibleOn₂ {g | g ∈ Gal F ∧ eps p g = 1} ρ := by
  constructor
  · intro h V hV; exact h V fun g hg he v hv => hV g ⟨hg, he⟩ v hv
  · intro h V hV; exact h V fun g hg v hv => hV g hg.1 hg.2 v hv

theorem rep_one {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) : ρ 1 = 1 := by
  have h1 := h.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h1
  have : ρ 1 * ρ 1 = ρ 1 * 1 := by rw [mul_one, ← h1]
  exact mul_left_cancel this

theorem rep_inv {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) {g : AbsGaloisRat} (hg : g ∈ Gal k) : ρ g⁻¹ = (ρ g)⁻¹ := by
  have h1 := h.1 g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, rep_one h] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

theorem mem_comap_eqv (e : (Fin n → Ql p) ≃ₗ[Ql p] (Fin n → Ql p)) (V : Submodule (Ql p) (Fin n → Ql p)) (v) :
    v ∈ V.comap (e : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p)) ↔ e v ∈ V := Iff.rfl

theorem comap_bot_top (e : (Fin n → Ql p) ≃ₗ[Ql p] (Fin n → Ql p)) (V : Submodule (Ql p) (Fin n → Ql p))
    (h : V.comap (e : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p)) = ⊥ ∨
      V.comap (e : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p)) = ⊤) : V = ⊥ ∨ V = ⊤ := by
  rcases h with h | h
  · left; rw [eq_bot_iff]; intro v hv
    have : e.symm v ∈ V.comap (e : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p)) := by
      rw [mem_comap_eqv, LinearEquiv.apply_symm_apply]; exact hv
    rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at this
    simp [this]
  · right; rw [eq_top_iff]; intro v _
    have : e.symm v ∈ V.comap (e : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p)) := by rw [h]; trivial
    rwa [mem_comap_eqv, LinearEquiv.apply_symm_apply] at this

section tr
variable {S : Set AbsGaloisRat} {ρ ρ' : Rep p n} (e : (Fin n → Ql p) ≃ₗ[Ql p] (Fin n → Ql p))
  (he : ∀ g ∈ S, ∀ v, e ((ρ g).val *ᵥ v) = (ρ' g).val *ᵥ e v)
include he

theorem stab_tr {V} (hV : IsStableUnder₂ S ρ' V) : IsStableUnder₂ S ρ (V.comap (e : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p))) := by
  intro g hg v hv
  rw [mem_comap_eqv] at hv ⊢
  rw [he g hg]; exact hV g hg _ hv

theorem stab_tr' {W} (hW : IsStableUnder₂ S ρ W) : IsStableUnder₂ S ρ' (W.comap (e.symm : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p))) := by
  intro g hg v hv
  rw [mem_comap_eqv] at hv ⊢
  have := he g hg (e.symm v)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [← this, LinearEquiv.symm_apply_apply]; exact hW g hg _ hv

theorem irr_tr (h : IsIrreducibleOn₂ S ρ) : IsIrreducibleOn₂ S ρ' := fun V hV => comap_bot_top e V (h _ (stab_tr e he hV))

omit he in
theorem compl_tr {A B : Submodule (Ql p) (Fin n → Ql p)} (h : IsCompl A B) :
    IsCompl (A.comap (e.symm : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p)))
      (B.comap (e.symm : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p))) := by
  have := (Submodule.orderIsoMapComap e).isCompl h
  simpa [Submodule.orderIsoMapComap_apply, Submodule.comap_equiv_eq_map_symm] using this

theorem isSemisimpleOn_transfer (h : IsSemisimpleOn S ρ) : IsSemisimpleOn S ρ' := by
  intro V hV
  obtain ⟨W, hW, hc⟩ := h _ (stab_tr e he hV)
  refine ⟨_, stab_tr' e he hW, ?_⟩
  have hV' : (V.comap (e : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p))).comap
      (e.symm : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p)) = V := by
    ext v; rw [mem_comap_eqv, mem_comap_eqv, LinearEquiv.apply_symm_apply]
  have := compl_tr e hc
  rwa [hV'] at this
end tr

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime]

theorem sc_val (u : (Ql p)ˣ) : ((Matrix.GeneralLinearGroup.scalar (Fin n) u : GL (Fin n) (Ql p)) :
    Matrix (Fin n) (Fin n) (Ql p)) = (u : Ql p) • (1 : Matrix (Fin n) (Fin n) (Ql p)) := by
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.smul_one_eq_diagonal]

theorem tw_val (χ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) (g : AbsGaloisRat) :
    (twRep χ ρ g).val = (χ g : Ql p) • (ρ g).val := by
  simp only [twRep, Units.val_mul, sc_val, smul_mul_assoc, one_mul]

theorem chRep_val₂ (χ : AbsGaloisRat → (Ql p)ˣ) (g : AbsGaloisRat) : (chRep χ g).val 0 0 = (χ g : Ql p) := by
  simp [chRep]

theorem eq_one_of_chRep_eq_one {χ : AbsGaloisRat → (Ql p)ˣ} {g : AbsGaloisRat} (h : chRep χ g = 1) : χ g = 1 := by
  have := chRep_val₂ χ g; rw [h] at this; exact Units.ext (by simpa using this.symm)

theorem character_mul_of_isRep {k : Fld} {χ : AbsGaloisRat → (Ql p)ˣ} (h : IsRep k (chRep χ)) {a b : AbsGaloisRat} (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    χ (a * b) = χ a * χ b := by
  have h1 := congrArg (fun M : GL (Fin 1) (Ql p) => M.val 0 0) (h.1 a ha b hb)
  simp only [Units.val_mul] at h1
  rw [chRep_val₂] at h1
  apply Units.ext
  rw [h1, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, chRep_val₂, chRep_val₂]

theorem character_continuousOn_of_isRep₂ {k : Fld} {χ : AbsGaloisRat → (Ql p)ˣ} (h : IsRep k (chRep χ)) : ContinuousOn (fun g => (χ g : Ql p)) (Gal k) := by
  have := (continuous_id.matrix_elem (0 : Fin 1) (0 : Fin 1)).comp_continuousOn h.2
  exact this.congr fun g _ => (chRep_val₂ χ g).symm

theorem stab_tw (χ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) (S : Set AbsGaloisRat) (V) : IsStableUnder₂ S (twRep χ ρ) V ↔ IsStableUnder₂ S ρ V := by
  constructor
  · intro h g hg v hv
    have := V.smul_mem ((χ g)⁻¹ : Ql p) (h g hg v hv)
    rwa [tw_val, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul] at this
  · intro h g hg v hv
    rw [tw_val, Matrix.smul_mulVec]; exact V.smul_mem _ (h g hg v hv)

theorem isIrreducibleOn_twist_iff (χ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) (S : Set AbsGaloisRat) : IsIrreducibleOn₂ S (twRep χ ρ) ↔ IsIrreducibleOn₂ S ρ := by
  simp only [IsIrreducibleOn₂, stab_tw]
theorem isSemisimpleOn_twist_iff (χ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) (S : Set AbsGaloisRat) : IsSemisimpleOn S (twRep χ ρ) ↔ IsSemisimpleOn S ρ := by
  simp only [IsSemisimpleOn, stab_tw]

theorem off_union {B B' : Finset ℕ} {P : Ideal Zb} (h : Off (B ∪ B') P) : Off B P ∧ Off B' P :=
  ⟨fun q hq => h q (Finset.mem_union_left _ hq), fun q hq => h q (Finset.mem_union_right _ hq)⟩

theorem tw_part (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (χ : AbsGaloisRat → (Ql p)ˣ) (hχ : IsRep k (chRep χ)) :
    IsRep k (twRep χ ρ) ∧ IsRep k (chRep χ⁻¹) ∧ (∀ g, trc (twRep χ ρ) g = χ g * trc ρ g) ∧
    (Irr k ρ → Irr k (twRep χ ρ)) ∧ (IrrInf k ρ → IrrInf k (twRep χ ρ)) ∧ (IsSemisimpleOver k ρ → IsSemisimpleOver k (twRep χ ρ)) ∧
    (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k (chRep χ) → IsUnramifiedAlmostEverywhere k (twRep χ ρ)) := by
  refine ⟨⟨fun a ha b hb => ?_, ?_⟩, ⟨fun a ha b hb => ?_, ?_⟩, fun g => ?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · apply Units.ext
    simp only [tw_val, Units.val_mul, character_mul_of_isRep hχ ha hb, hρ.1 a ha b hb]
    rw [smul_mul_smul_comm]
  · have hc := (character_continuousOn_of_isRep₂ hχ).smul hρ.2
    exact hc.congr fun g _ => tw_val χ ρ g
  · simp only [chRep, Pi.inv_apply, character_mul_of_isRep hχ ha hb, mul_inv, map_mul]
  · have hc := ((character_continuousOn_of_isRep₂ hχ).inv₀ fun g _ => Units.ne_zero (χ g)).smul
      (continuousOn_const (c := (1 : Matrix (Fin 1) (Fin 1) (Ql p))))
    exact hc.congr fun g _ => by simp [chRep, Matrix.smul_one_eq_diagonal]
  · simp [trc, tw_val, Matrix.trace_smul]
  · exact (isIrreducibleOn_twist_iff χ ρ _).2 h
  · rw [irrInf_iff] at h ⊢; exact (isIrreducibleOn_twist_iff χ ρ _).2 h
  · exact (isSemisimpleOn_twist_iff χ ρ _).2 h
  · rintro ⟨B, hB⟩ ⟨B', hB'⟩
    refine ⟨B ∪ B', fun P hP hoff g hg => ?_⟩
    have h1 := hB P hP (off_union hoff).1 g hg
    have h2 := eq_one_of_chRep_eq_one (hB' P hP (off_union hoff).2 g hg)
    simp [twRep, h1, h2]

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime]

def eqv (X : GL (Fin n) (Ql p)) : (Fin n → Ql p) ≃ₗ[Ql p] (Fin n → Ql p) where
  toFun v := X.val *ᵥ v
  invFun v := X⁻¹.val *ᵥ v
  map_add' := Matrix.mulVec_add _
  map_smul' c v := by simp [Matrix.mulVec_smul]
  left_inv v := by simp [Matrix.mulVec_mulVec]
  right_inv v := by simp [Matrix.mulVec_mulVec]

theorem eqv_apply (X : GL (Fin n) (Ql p)) (v) : eqv X v = X.val *ᵥ v := rfl

theorem iso_part (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (ρ' : Rep p n) (h : Iso k ρ ρ') :
    IsRep k ρ' ∧ Iso k ρ' ρ ∧ (Irr k ρ → Irr k ρ') ∧ (IrrInf k ρ → IrrInf k ρ') ∧ (IsSemisimpleOver k ρ → IsSemisimpleOver k ρ') ∧
    (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k ρ') ∧ ∀ g ∈ Gal k, trc ρ' g = trc ρ g ∧ (ρ' g).val.charpoly = (ρ g).val.charpoly := by
  obtain ⟨X, hX⟩ := h
  have he : ∀ g ∈ (Gal k : Set AbsGaloisRat), ∀ v, eqv X ((ρ g).val *ᵥ v) = (ρ' g).val *ᵥ eqv X v := by
    intro g hg v
    rw [eqv_apply, eqv_apply, hX g hg]
    simp [Matrix.mulVec_mulVec, mul_assoc]
  refine ⟨⟨fun a ha b hb => ?_, ?_⟩, ⟨X⁻¹, fun g hg => ?_⟩, fun h => irr_tr (eqv X) he h, fun h => ?_,
    fun h => isSemisimpleOn_transfer (eqv X) he h, ?_, fun g hg => ⟨?_, ?_⟩⟩
  · rw [hX _ (mul_mem ha hb), hX a ha, hX b hb, hρ.1 a ha b hb]; group
  · refine (((continuousOn_const (c := X.val)).mul hρ.2).mul (continuousOn_const (c := X⁻¹.val))).congr fun g hg => ?_
    show (ρ' g).val = X.val * (ρ g).val * X⁻¹.val
    rw [hX g hg, Units.val_mul, Units.val_mul]
  · rw [hX g hg]; group
  · rw [irrInf_iff] at h ⊢; exact irr_tr (eqv X) (fun g hg => he g hg.1) h
  · rintro ⟨B, hB⟩
    exact ⟨B, fun P hP ho g hg => by rw [hX g (Subgroup.mem_inf.1 hg).2, hB P hP ho g hg]; group⟩
  · simp only [trc, hX g hg, Units.val_mul]; exact Matrix.trace_units_conj X _
  · rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj X _

theorem res_part (hG : GaloisCorrespondenceLaws) (hF : ResidueDegreeFrobeniusLaws) (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (K : Fld) (hK : IsFiniteOverRat K)
    (hkK : k ≤ K) : IsRep K ρ ∧ (Irr K ρ → Irr k ρ) ∧ (IrrInf K ρ → IrrInf k ρ) ∧ (IsUnramifiedAlmostEverywhere k ρ ↔ IsUnramifiedAlmostEverywhere K ρ) := by
  have hle : Gal K ≤ Gal k := ((hG.1 k K).1).2 hkK
  refine ⟨⟨fun a ha b hb => hρ.1 a (hle ha) b (hle hb), hρ.2.mono fun g hg => hle hg⟩,
    fun h V hV => h V fun g hg => hV g (hle hg), fun h V hV => h V fun g hg he => hV g (hle hg) he, ⟨?_, ?_⟩⟩
  · rintro ⟨B, hB⟩
    exact ⟨B, fun P hP ho g hg => hB P hP ho g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1,
      hle (Subgroup.mem_inf.1 hg).2⟩)⟩
  · rintro ⟨B, hB⟩
    obtain ⟨B', hB'⟩ := (hF K hK).2.1
    refine ⟨B ∪ B', fun P hP ho g hg => ?_⟩
    have hgK : g ∈ Gal K := ((hB' P hP (off_union ho).2).1) (Subgroup.mem_inf.1 hg).1
    exact hB P hP (off_union ho).1 g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hgK⟩)

theorem eps_one (hA : FAb) : eps p 1 = 1 := by
  obtain ⟨hm, hne⟩ := ((hA.2 p).2.2.2.1 1 1)
  rw [mul_one] at hm
  have : eps p 1 * eps p 1 = eps p 1 * 1 := by rw [mul_one, ← hm]
  exact mul_left_cancel₀ hne this

theorem eps_conj (hA : FAb) (s g : AbsGaloisRat) : eps p (s⁻¹ * g * s) = eps p g := by
  have hm := fun a b => ((hA.2 p).2.2.2.1 a b).1
  rw [hm, hm, mul_comm (eps p s⁻¹), mul_assoc, ← hm, inv_mul_cancel, eps_one hA, mul_one]

theorem isStableUnder_conjugateRep_iff (s : AbsGaloisRat) (ρ : Rep p n) {S S' : Set AbsGaloisRat} (h1 : ∀ g ∈ S', s⁻¹ * g * s ∈ S)
    (h2 : ∀ g ∈ S, s * g * s⁻¹ ∈ S') (V) : IsStableUnder₂ S' (conjugateRep s ρ) V ↔ IsStableUnder₂ S ρ V := by
  constructor
  · intro h g hg v hv
    have := h _ (h2 g hg) v hv
    have e : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    simpa [conjugateRep, e] using this
  · intro h g hg v hv; exact h _ (h1 g hg) v hv

theorem natCast_smul (s : AbsGaloisRat) (q : ℕ) : s • (q : Zb) = q := by
  exact map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb s) q

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime]

theorem conjugateRep_properties (hG : GaloisCorrespondenceLaws) (hF : ResidueDegreeFrobeniusLaws) (hA : FAb) (k : Fld) (ρ : Rep p n) (hk : IsFiniteOverRat k) (hρ : IsRep k ρ)
    (s : AbsGaloisRat) (k' : Fld) (hs : Moves s k k') :
    IsRep k' (conjugateRep s ρ) ∧ (Irr k ρ → Irr k' (conjugateRep s ρ)) ∧ (IrrInf k ρ → IrrInf k' (conjugateRep s ρ)) ∧
    (IsSemisimpleOver k ρ → IsSemisimpleOver k' (conjugateRep s ρ)) ∧ (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k' (conjugateRep s ρ)) := by
  have m1 : ∀ g ∈ (Gal k' : Set AbsGaloisRat), s⁻¹ * g * s ∈ (Gal k : Set AbsGaloisRat) := fun g hg => (hs g).1 hg
  have m2 : ∀ g ∈ (Gal k : Set AbsGaloisRat), s * g * s⁻¹ ∈ (Gal k' : Set AbsGaloisRat) := fun g hg => (hs _).2 (by
    have e : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    rw [e]; exact hg)
  have n1 : ∀ g ∈ {g | g ∈ Gal k' ∧ eps p g = 1}, s⁻¹ * g * s ∈ {g | g ∈ Gal k ∧ eps p g = 1} :=
    fun g hg => ⟨m1 g hg.1, by rw [eps_conj hA]; exact hg.2⟩
  have n2 : ∀ g ∈ {g | g ∈ Gal k ∧ eps p g = 1}, s * g * s⁻¹ ∈ {g | g ∈ Gal k' ∧ eps p g = 1} :=
    fun g hg => ⟨m2 g hg.1, by have := eps_conj (p := p) hA s⁻¹ g; rw [inv_inv] at this; rw [this]; exact hg.2⟩
  refine ⟨⟨fun a ha b hb => ?_, ?_⟩, fun h V hV => h V ((isStableUnder_conjugateRep_iff s ρ m1 m2 V).1 hV), fun h => ?_,
    fun h V hV => ?_, ?_⟩
  · have e : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
    simp only [conjugateRep]; rw [e]; exact hρ.1 _ (m1 a ha) _ (m1 b hb)
  · exact hρ.2.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn m1
  · rw [irrInf_iff] at h ⊢; exact fun V hV => h V ((isStableUnder_conjugateRep_iff s ρ n1 n2 V).1 hV)
  · obtain ⟨W, hW, hc⟩ := h V ((isStableUnder_conjugateRep_iff s ρ m1 m2 V).1 hV)
    exact ⟨W, (isStableUnder_conjugateRep_iff s ρ m1 m2 W).2 hW, hc⟩
  · rintro ⟨B, hB⟩
    refine ⟨B, fun P hP ho g hg => ?_⟩
    obtain ⟨k'', -, hk''⟩ := (hG.2.1 k hk).2 s⁻¹
    have hQ : (s⁻¹ • P).IsMaximal := (((hF k hk).1 P hP).2.2.2.2.2.1 s⁻¹ k'' hk''.1).1
    have hoQ : Off B (s⁻¹ • P) := fun q hq hq' hmem => ho q hq hq' (by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, natCast_smul] at hmem; exact hmem)
    have hI := (((hF k hk).1 _ hQ).2.2.2.2.2.1 s k' hs).2.2.2.2 g
    rw [smul_inv_smul] at hI
    exact hB _ hQ hoQ _ (Subgroup.mem_inf.2 ⟨hI.1 (Subgroup.mem_inf.1 hg).1, m1 g (Subgroup.mem_inf.1 hg).2⟩)

theorem tr_reindex {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (M : Matrix α α (Ql p)) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun j => M j j)

def kr (A : GL (Fin n) (Ql p)) (B : GL (Fin m) (Ql p)) : Matrix (Fin (n * m)) (Fin (n * m)) (Ql p) :=
  Matrix.reindexAlgEquiv (Ql p) (Ql p) finProdFinEquiv (A.val ⊗ₖ B.val)

theorem kroneckerGL_mul₂ (A A' : GL (Fin n) (Ql p)) (B B' : GL (Fin m) (Ql p)) : kr (A * A') (B * B') = kr A B * kr A' B' := by
  simp only [kr, Units.val_mul, Matrix.mul_kronecker_mul, map_mul]

theorem kroneckerGL_one : kr (1 : GL (Fin n) (Ql p)) (1 : GL (Fin m) (Ql p)) = 1 := by
  simp only [kr, Units.val_one, Matrix.one_kronecker_one, map_one]

def krU (A : GL (Fin n) (Ql p)) (B : GL (Fin m) (Ql p)) : GL (Fin (n * m)) (Ql p) :=
  ⟨kr A B, kr A⁻¹ B⁻¹, by rw [← kroneckerGL_mul₂, mul_inv_cancel, mul_inv_cancel, kroneckerGL_one],
    by rw [← kroneckerGL_mul₂, inv_mul_cancel, inv_mul_cancel, kroneckerGL_one]⟩

theorem tens_part (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (σ : Rep p m) (hσ : IsRep k σ) :
    (∃ τ, IsTens (Gal k) ρ σ τ) ∧ ∀ τ, IsTens (Gal k) ρ σ τ →
    IsRep k τ ∧ (∀ g ∈ Gal k, trc τ g = trc ρ g * trc σ g) ∧ (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k σ → IsUnramifiedAlmostEverywhere k τ) := by
  refine ⟨⟨fun g => krU (ρ g) (σ g), fun g _ => rfl⟩, fun τ hτ => ?_⟩
  have hv : ∀ g ∈ Gal k, (τ g).val = kr (ρ g) (σ g) := fun g hg => hτ g hg
  refine ⟨⟨fun a ha b hb => ?_, ?_⟩, fun g hg => ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, hv _ (mul_mem ha hb), hv a ha, hv b hb, hρ.1 a ha b hb, hσ.1 a ha b hb, kroneckerGL_mul₂]
  · have h1 := hρ.2; have h2 := hσ.2
    rw [continuousOn_iff_continuous_domRestrict] at h1 h2 ⊢
    refine Continuous.congr ?_ fun g => (hv g g.2).symm
    refine continuous_matrix fun a b => ?_
    simp only [kr, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact (h1.matrix_elem _ _).mul (h2.matrix_elem _ _)
  · simp only [trc, hv g hg, kr, Matrix.coe_reindexAlgEquiv, tr_reindex, Matrix.trace_kronecker]
  · rintro ⟨B, hB⟩ ⟨B', hB'⟩
    refine ⟨B ∪ B', fun P hP ho g hg => ?_⟩
    apply Units.ext
    rw [hv g (Subgroup.mem_inf.1 hg).2, hB P hP (off_union ho).1 g hg, hB' P hP (off_union ho).2 g hg, kroneckerGL_one,
      Units.val_one]

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime]

def orth (V : Submodule (Ql p) (Fin n → Ql p)) : Submodule (Ql p) (Fin n → Ql p) where
  carrier := {w | ∀ v ∈ V, w ⬝ᵥ v = 0}
  add_mem' ha hb v hv := by simp [add_dotProduct, ha v hv, hb v hv]
  zero_mem' v _ := by simp
  smul_mem' c w hw v hv := by simp [smul_dotProduct, hw v hv]

theorem orth_top {V : Submodule (Ql p) (Fin n → Ql p)} (h : orth V = ⊤) : V = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  rw [Submodule.mem_bot]; funext i
  have := (show Pi.single i 1 ∈ orth V by rw [h]; trivial) v hv
  simpa [single_dotProduct] using this

theorem orth_bot {V : Submodule (Ql p) (Fin n → Ql p)} (h : orth V = ⊥) : V = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 hne)
  set w : Fin n → Ql p := fun i => f fun j => if i = j then 1 else 0 with hw
  have hfw : ∀ v, f v = w ⬝ᵥ v := by
    intro v; rw [LinearMap.pi_apply_eq_sum_univ f v]; simp [dotProduct, hw, mul_comm]
  have hw0 : w ∈ orth V := fun v hv => by rw [← hfw]; exact hle hv
  rw [h, Submodule.mem_bot] at hw0
  exact hf (LinearMap.ext fun v => by rw [hfw, hw0, zero_dotProduct]; rfl)

theorem dual_part (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) :
    (∃ τ, IsDual (Gal k) ρ τ) ∧ ∀ τ, IsDual (Gal k) ρ τ → IsRep k τ ∧ (∀ g ∈ Gal k, trc τ g = trc ρ g⁻¹) ∧
    (Irr k ρ → Irr k τ) ∧ (IsUnramifiedAlmostEverywhere k ρ → IsUnramifiedAlmostEverywhere k τ) := by
  refine ⟨⟨fun g => ⟨(ρ g)⁻¹.valᵀ, (ρ g).valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩, fun g _ => rfl⟩, fun τ hτ => ?_⟩
  have hv : ∀ g ∈ Gal k, (τ g).val = (ρ g⁻¹).valᵀ := fun g hg => by rw [hτ g hg, rep_inv hρ hg]
  refine ⟨⟨fun a ha b hb => ?_, ?_⟩, fun g hg => ?_, fun h V hV => ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, hτ _ (mul_mem ha hb), hτ a ha, hτ b hb, hρ.1 a ha b hb, mul_inv_rev, Units.val_mul,
      Matrix.transpose_mul]
  · have := (continuous_id.matrix_transpose).comp_continuousOn
      (hρ.2.comp continuous_inv.continuousOn fun g hg => inv_mem hg)
    exact this.congr fun g hg => hv g hg
  · simp only [trc, hv g hg, Matrix.trace_transpose]
  · have hs : Stab k ρ (orth V) := by
      intro g hg w hw u hu
      have h1 : (ρ g).valᵀ *ᵥ u ∈ V := by
        have := hV g⁻¹ (inv_mem hg) u hu
        rwa [hv g⁻¹ (inv_mem hg), inv_inv] at this
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]; exact hw _ h1
    rcases h _ hs with h0 | h0
    · exact Or.inr (orth_bot h0)
    · exact Or.inl (orth_top h0)
  · rintro ⟨B, hB⟩
    refine ⟨B, fun P hP ho g hg => ?_⟩
    apply Units.ext
    rw [hτ g (Subgroup.mem_inf.1 hg).2, hB P hP ho g hg, inv_one, Units.val_one, Matrix.transpose_one]

theorem aOps_of (hG : GaloisCorrespondenceLaws) (hF : ResidueDegreeFrobeniusLaws) (hA : FAb) : RepresentationOperations := by
  intro p _ n k ρ hk hρ
  exact ⟨fun m σ hσ => tens_part k ρ hρ σ hσ, dual_part k ρ hρ, fun χ hχ => tw_part k ρ hρ χ hχ,
    fun s k' hs => conjugateRep_properties hG hF hA k ρ hk hρ s k' hs, fun ρ' h => iso_part k ρ hρ ρ' h,
    fun K hK hkK => res_part hG hF k ρ hρ K hK hkK⟩

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime] {k K : Fld} {I : Type} [Fintype I] {x : I → AbsGaloisRat}

theorem partner (hx : Reps k K x) {g : AbsGaloisRat} (hg : g ∈ Gal k) (i : I) : ∃! i', (x i)⁻¹ * g * x i' ∈ Gal K := by
  obtain ⟨j, hj, hju⟩ := hx.2 (g⁻¹ * x i) (mul_mem (inv_mem hg) (hx.1 i))
  have e : ∀ j, (x i)⁻¹ * g * x j = ((x j)⁻¹ * (g⁻¹ * x i))⁻¹ := fun j => by group
  refine ⟨j, show _ ∈ Gal K by rw [e]; exact inv_mem hj, fun j' hj' => hju j' ?_⟩
  have h2 : (x i)⁻¹ * g * x j' ∈ Gal K := hj'
  show _ ∈ Gal K
  rw [e] at h2; simpa using inv_mem h2

theorem reps_eq (hx : Reps k K x) {i i' : I} (h : (x i)⁻¹ * x i' ∈ Gal K) : i = i' := by
  obtain ⟨j, -, hju⟩ := hx.2 (x i') (hx.1 i')
  exact (hju i h).trans (hju i' (show (x i')⁻¹ * x i' ∈ Gal K by rw [inv_mul_cancel]; exact one_mem _)).symm

def inducedBlocks (x : I → AbsGaloisRat) (K : Fld) (σ : Rep p m) (g : AbsGaloisRat) : Matrix I I (Matrix (Fin m) (Fin m) (Ql p)) :=
  Matrix.of fun i i' => if (x i)⁻¹ * g * x i' ∈ Gal K then (σ ((x i)⁻¹ * g * x i')).val else 0

theorem inducedBlocks_mul {σ : Rep p m} (hx : Reps k K x) (hσ : IsRep K σ) {g h : AbsGaloisRat} (hg : g ∈ Gal k) (hh : h ∈ Gal k) :
    inducedBlocks x K σ (g * h) = inducedBlocks x K σ g * inducedBlocks x K σ h := by
  ext1 i i'
  rw [Matrix.mul_apply]
  obtain ⟨j, hj, hju⟩ := partner hx hg i
  rw [Finset.sum_eq_single j (fun j' _ hne => by
    simp [inducedBlocks, show (x i)⁻¹ * g * x j' ∉ Gal K from fun h => hne (hju j' h)]) (by simp)]
  simp only [inducedBlocks, Matrix.of_apply, if_pos hj]
  have e : (x i)⁻¹ * (g * h) * x i' = ((x i)⁻¹ * g * x j) * ((x j)⁻¹ * h * x i') := by group
  by_cases h2 : (x j)⁻¹ * h * x i' ∈ Gal K
  · have h3 : (x i)⁻¹ * (g * h) * x i' ∈ Gal K := by rw [e]; exact mul_mem hj h2
    rw [if_pos h3, if_pos h2, ← Units.val_mul, ← hσ.1 _ hj _ h2, e]
  · have h3 : (x i)⁻¹ * (g * h) * x i' ∉ Gal K := fun h3 => h2 (by
      have e' : (x j)⁻¹ * h * x i' = ((x i)⁻¹ * g * x j)⁻¹ * ((x i)⁻¹ * (g * h) * x i') := by group
      rw [e']; exact mul_mem (inv_mem hj) h3)
    rw [if_neg h3, if_neg h2, mul_zero]

theorem inducedBlocks_one {σ : Rep p m} (hx : Reps k K x) (hσ : IsRep K σ) : inducedBlocks x K σ 1 = 1 := by
  ext1 i i'
  simp only [inducedBlocks, Matrix.of_apply, mul_one, Matrix.one_apply]
  by_cases h : i = i'
  · subst h; rw [if_pos (by rw [inv_mul_cancel]; exact one_mem _), if_pos rfl, inv_mul_cancel, rep_one hσ, Units.val_one]
  · rw [if_neg h, if_neg fun h' => h (reps_eq hx h')]

def eI (I : Type) [Fintype I] (m : ℕ) : Fin (Fintype.card I * m) ≃ I × Fin m :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFin I).symm (Equiv.refl _))

def bM (I : Type) [Fintype I] (m : ℕ) :
    Matrix I I (Matrix (Fin m) (Fin m) (Ql p)) →+* Matrix (Fin (Fintype.card I * m)) (Fin (Fintype.card I * m)) (Ql p) :=
  (Matrix.reindexAlgEquiv (Ql p) (Ql p) (eI I m).symm).toRingEquiv.toRingHom.comp
    (Matrix.compRingEquiv I (Fin m) (Ql p)).toRingHom

theorem blockMatrix_apply (M : Matrix I I (Matrix (Fin m) (Fin m) (Ql p))) (u v) :
    bM (p := p) I m M u v = M (eI I m u).1 (eI I m v).1 (eI I m u).2 (eI I m v).2 := by
  simp [bM, Matrix.reindex_apply, Matrix.compRingEquiv]

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime] {k K : Fld} {I : Type} [Fintype I] {x : I → AbsGaloisRat} {σ : Rep p m}

def rI (hx : Reps k K x) (hσ : IsRep K σ) : Rep p (Fintype.card I * m) := fun g =>
  if hg : g ∈ Gal k then ⟨bM I m (inducedBlocks x K σ g), bM I m (inducedBlocks x K σ g⁻¹),
    by rw [← map_mul, ← inducedBlocks_mul hx hσ hg (inv_mem hg), mul_inv_cancel, inducedBlocks_one hx hσ, map_one],
    by rw [← map_mul, ← inducedBlocks_mul hx hσ (inv_mem hg) hg, inv_mul_cancel, inducedBlocks_one hx hσ, map_one]⟩ else 1

theorem inducedRep_val (hx : Reps k K x) (hσ : IsRep K σ) {g : AbsGaloisRat} (hg : g ∈ Gal k) :
    (rI hx hσ g).val = bM I m (inducedBlocks x K σ g) := by simp [rI, hg]

theorem blk_cont (hG : GaloisCorrespondenceLaws) (hK : IsFiniteOverRat K) (hσ : IsRep K σ) (i i' : I) (a b : Fin m) :
    ContinuousOn (fun g => inducedBlocks x K σ g i i' a b) (Gal k) := by
  have hO : IsOpen (Gal K : Set AbsGaloisRat) := (hG.2.1 K hK).1
  have hC : IsClosed (Gal K : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen _ hO
  have hc : Continuous fun g : AbsGaloisRat => (x i)⁻¹ * g * x i' := (continuous_const.mul continuous_id).mul continuous_const
  have hO' : IsOpen {g : AbsGaloisRat | (x i)⁻¹ * g * x i' ∈ Gal K} := hO.preimage hc
  have hC' : IsClosed {g : AbsGaloisRat | (x i)⁻¹ * g * x i' ∈ Gal K} := hC.preimage hc
  have e : (fun g => inducedBlocks x K σ g i i' a b) =
      fun g => if (x i)⁻¹ * g * x i' ∈ Gal K then (σ ((x i)⁻¹ * g * x i')).val a b else 0 := by
    funext g; simp only [inducedBlocks, Matrix.of_apply]; split_ifs <;> rfl
  rw [e]
  apply ContinuousOn.if
  · intro g hg
    rw [IsClopen.frontier_eq (⟨hC', hO'⟩ : IsClopen {g : AbsGaloisRat | (x i)⁻¹ * g * x i' ∈ Gal K})] at hg
    simp at hg
  · rw [hC'.closure_eq]
    exact (continuous_id.matrix_elem a b).comp_continuousOn (hσ.2.comp hc.continuousOn fun g hg => hg.2)
  · exact continuousOn_const

theorem isRep_rI (hG : GaloisCorrespondenceLaws) (hK : IsFiniteOverRat K) (hx : Reps k K x) (hσ : IsRep K σ) : IsRep k (rI hx hσ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, inducedRep_val hx hσ (mul_mem ha hb), inducedRep_val hx hσ ha, inducedRep_val hx hσ hb, inducedBlocks_mul hx hσ ha hb, map_mul]
  · refine ContinuousOn.congr ?_ fun g hg => inducedRep_val hx hσ hg
    refine continuousOn_pi.2 fun u => continuousOn_pi.2 fun v => ?_
    simp only [blockMatrix_apply]
    exact blk_cont hG hK hσ _ _ _ _

def eInd (I : Type) [Fintype I] (m : ℕ) : (Fin (Fintype.card I * m) → Ql p) ≃ₗ[Ql p] (I → Fin m → Ql p) :=
  (LinearEquiv.funCongrLeft (Ql p) (Ql p) (eI I m).symm).trans (LinearEquiv.curry (Ql p) (Ql p) I (Fin m))

theorem eInd_apply (v : Fin (Fintype.card I * m) → Ql p) (i a) : eInd (p := p) I m v i a = v ((eI I m).symm (i, a)) := rfl

theorem isInd_rI (hx : Reps k K x) (hσ : IsRep K σ) : IsInd k K x σ (rI hx hσ) := by
  refine ⟨hx, eInd I m, fun g hg v i i' hii => ?_⟩
  obtain ⟨j, -, hju⟩ := partner hx hg i
  funext a
  rw [inducedRep_val hx hσ hg, eInd_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (eI I m).symm, Fintype.sum_prod_type, Finset.sum_eq_single i']
  · simp [blockMatrix_apply, inducedBlocks, hii, eInd_apply]
  · intro j' _ hne
    simp [blockMatrix_apply, inducedBlocks, show (x i)⁻¹ * g * x j' ∉ Gal K from fun h => hne ((hju j' h).trans (hju i' hii).symm)]
  · simp

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime] {k K : Fld} {I : Type} [Fintype I] {x : I → AbsGaloisRat} {σ : Rep p m}

theorem dim_eq {r : Rep p n} (h : IsInd k K x σ r) : n = Fintype.card I * m := by
  obtain ⟨-, e, -⟩ := h
  have := e.finrank_eq
  simpa [Module.finrank_pi_fintype] using this

theorem eq_one_of_mulVec {M : Matrix (Fin n) (Fin n) (Ql p)} (h : ∀ w, M *ᵥ w = w) : M = 1 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this

theorem mat_ext {M M' : Matrix (Fin n) (Fin n) (Ql p)} (h : ∀ w, M *ᵥ w = M' *ᵥ w) : M = M' := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem ind_iso (hx : Reps k K x) (hσ : IsRep K σ) {r : Rep p (Fintype.card I * m)} (h : IsInd k K x σ r) :
    Iso k (rI hx hσ) r := by
  obtain ⟨-, e, he⟩ := h
  obtain ⟨-, e0, he0⟩ := isInd_rI hx hσ
  set Q := e.trans e0.symm with hQ
  have hQr : ∀ g ∈ Gal k, ∀ v, Q ((r g).val *ᵥ v) = (rI hx hσ g).val *ᵥ Q v := by
    intro g hg v
    apply e0.injective
    funext i
    obtain ⟨j, hj, -⟩ := partner hx hg i
    rw [he0 g hg _ i j hj]
    simp only [hQ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [he g hg v i j hj]
  let X : GL (Fin (Fintype.card I * m)) (Ql p) := ⟨LinearMap.toMatrix' (Q.symm : _ →ₗ[Ql p] _),
    LinearMap.toMatrix' (Q : _ →ₗ[Ql p] _), mat_ext fun w => by simp [← Matrix.mulVec_mulVec],
    mat_ext fun w => by simp [← Matrix.mulVec_mulVec]⟩
  refine ⟨X, fun g hg => Units.ext (mat_ext fun w => ?_)⟩
  simp only [X, Units.val_mul, Units.inv_mk, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  rw [← hQr g hg, LinearEquiv.symm_apply_apply]

theorem trace_induced_rep_eq_sum (hx : Reps k K x) (hσ : IsRep K σ) {g : AbsGaloisRat} (hg : g ∈ Gal k) :
    trc (rI hx hσ) g = ∑ i, if (x i)⁻¹ * g * x i ∈ Gal K then trc σ ((x i)⁻¹ * g * x i) else 0 := by
  rw [trc, inducedRep_val hx hσ hg, Matrix.trace]
  simp only [Matrix.diag_apply, blockMatrix_apply]
  rw [← Equiv.sum_comp (eI I m).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.apply_symm_apply, inducedBlocks, Matrix.of_apply]
  split_ifs <;> simp [trc, Matrix.trace]

theorem ind_sum {n : ℕ} {r : Rep p n} (h : IsInd k K x σ r) (H : Subgroup AbsGaloisRat)
    (hH : ∀ i, ∀ g ∈ H, g ∈ Gal k ∧ (x i)⁻¹ * g * x i ∈ Gal K) : IsSum H r fun i => conjugateRep (x i) σ := by
  obtain ⟨-, e, he⟩ := h
  exact ⟨e, fun g hg v i => he g (hH i g hg).1 v i i (hH i g hg).2⟩

theorem ind_irr {n : ℕ} {r : Rep p n} (h : IsInd k K x σ r) (hr : Irr k r) : Irr K σ := by
  obtain ⟨hx, e, he⟩ := h
  obtain ⟨i0, -, -⟩ := hx.2 1 (one_mem _)
  intro W hW
  let V : Submodule (Ql p) (Fin n → Ql p) :=
    (Submodule.pi Set.univ fun _ : I => W).comap (e : (Fin n → Ql p) →ₗ[Ql p] (I → Fin m → Ql p))
  have hV : Stab k r V := by
    intro g hg v hv
    simp only [V, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies, LinearEquiv.coe_coe] at hv ⊢
    intro i
    obtain ⟨j, hj, -⟩ := partner hx hg i
    rw [he g hg v i j hj]; exact hW _ hj _ (hv j)
  rcases hr V hV with h0 | h0
  · left; rw [eq_bot_iff]; intro w hw
    have : e.symm (fun _ => w) ∈ V := by
      simp only [V, Submodule.mem_comap, Submodule.mem_pi, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact fun _ _ => hw
    rw [h0, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at this
    rw [Submodule.mem_bot]; exact congrFun this i0
  · right; rw [eq_top_iff]; intro w _
    have : e.symm (fun _ => w) ∈ V := by rw [h0]; trivial
    simp only [V, Submodule.mem_comap, Submodule.mem_pi, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    exact this i0 (Set.mem_univ _)

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime] {k K : Fld} {I : Type} [Fintype I] {x : I → AbsGaloisRat} {σ : Rep p m}

theorem conj_mem_inertia_smul₆ {P : Ideal Zb} {g : AbsGaloisRat} (hg : g ∈ Ine P) (s : AbsGaloisRat) : s⁻¹ * g * s ∈ Ine (s⁻¹ • P) := by
  rw [Ine, Ideal.inertia, AddSubgroup.mem_inertia] at hg ⊢
  intro y
  show _ ∈ s⁻¹ • P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, ← mul_smul]
  have e : s * (s⁻¹ * g * s) = g * s := by group
  rw [e, mul_smul]
  exact hg (s • y)

theorem unr_to (hF : ResidueDegreeFrobeniusLaws) (hK : IsFiniteOverRat K) {r : Rep p n} (h : IsInd k K x σ r) (hu : IsUnramifiedAlmostEverywhere K σ) : IsUnramifiedAlmostEverywhere k r := by
  obtain ⟨hx, e, he⟩ := h
  obtain ⟨B1, hB1⟩ := ((hF K hK).2.2 _ (hF K hK).2.1).2
  obtain ⟨B2, hB2⟩ := ((hF K hK).2.2 _ hu).2
  refine ⟨B1 ∪ B2, fun P hP ho g hg => ?_⟩
  obtain ⟨hgI, hgk⟩ := Subgroup.mem_inf.1 hg
  have hin : ∀ i, (x i)⁻¹ * g * x i ∈ Ine ((x i)⁻¹ • P) := fun i => conj_mem_inertia_smul₆ hgI (x i)
  have hK' : ∀ i, (x i)⁻¹ * g * x i ∈ Gal K := fun i => (hB1 P hP (off_union ho).1 (x i)⁻¹).1 (hin i)
  have hs1 : ∀ i, σ ((x i)⁻¹ * g * x i) = 1 := fun i =>
    hB2 P hP (off_union ho).2 (x i)⁻¹ _ (Subgroup.mem_inf.2 ⟨hin i, hK' i⟩)
  apply Units.ext
  apply eq_one_of_mulVec
  intro v
  apply e.injective
  funext i
  rw [he g hgk v i i (hK' i), hs1 i, Units.val_one, Matrix.one_mulVec]

theorem unr_from (hG : GaloisCorrespondenceLaws) (hkK : k ≤ K) (hσ : IsRep K σ) {r : Rep p n} (h : IsInd k K x σ r)
    (hu : IsUnramifiedAlmostEverywhere k r) : IsUnramifiedAlmostEverywhere K σ := by
  obtain ⟨B, hB⟩ := hu
  obtain ⟨hx, e, he⟩ := h
  have hle : Gal K ≤ Gal k := ((hG.1 k K).1).2 hkK
  obtain ⟨i0, hi0, -⟩ := hx.2 1 (one_mem _)
  have hxi : x i0 ∈ Gal K := by
    have : (x i0)⁻¹ * 1 ∈ Gal K := hi0
    simpa using this
  refine ⟨B, fun P hP ho g hg => ?_⟩
  obtain ⟨hgI, hgK⟩ := Subgroup.mem_inf.1 hg
  have hr := hB P hP ho g (Subgroup.mem_inf.2 ⟨hgI, hle hgK⟩)
  have hc : (x i0)⁻¹ * g * x i0 ∈ Gal K := mul_mem (mul_mem (inv_mem hxi) hgK) hxi
  have h1 : σ ((x i0)⁻¹ * g * x i0) = 1 := by
    apply Units.ext; apply eq_one_of_mulVec; intro w
    have := he g (hle hgK) (e.symm fun _ => w) i0 i0 hc
    simp only [hr, Units.val_one, Matrix.one_mulVec, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have e1 : g = x i0 * ((x i0)⁻¹ * g * x i0) * (x i0)⁻¹ := by group
  rw [e1, hσ.1 _ (mul_mem hxi hc) _ (inv_mem hxi), hσ.1 _ hxi _ hc, h1, mul_one, ← hσ.1 _ hxi _ (inv_mem hxi),
    mul_inv_cancel, rep_one hσ]

theorem ind_change (hG : GaloisCorrespondenceLaws) (hσ : IsRep K σ) {r : Rep p n} (h : IsInd k K x σ r) (L : Fld) (y : I → AbsGaloisRat)
    (hkL : k ≤ L) (hy : ∀ i, y i ∈ Gal L ∧ (x i)⁻¹ * y i ∈ Gal K) : IsInd L (L ⊔ K) y σ r := by
  obtain ⟨hx, e, he⟩ := h
  have hLk : Gal L ≤ Gal k := ((hG.1 k L).1).2 hkL
  have hLK : Gal (L ⊔ K) = Gal L ⊓ Gal K := (hG.1 L K).2.1
  have key : ∀ i g, (y i)⁻¹ * g ∈ Gal K ↔ (x i)⁻¹ * g ∈ Gal K := by
    intro i g
    have e1 : (y i)⁻¹ * g = ((x i)⁻¹ * y i)⁻¹ * ((x i)⁻¹ * g) := by group
    have e2 : (x i)⁻¹ * g = ((x i)⁻¹ * y i) * ((y i)⁻¹ * g) := by group
    constructor
    · intro h1; rw [e2]; exact mul_mem (hy i).2 h1
    · intro h1; rw [e1]; exact mul_mem (inv_mem (hy i).2) h1
  refine ⟨⟨fun i => (hy i).1, fun g hg => ?_⟩,
    e.trans (LinearEquiv.piCongrRight fun i => eqv (σ ((x i)⁻¹ * y i))⁻¹), fun g hg v i i' hii => ?_⟩
  · obtain ⟨j, hj, hju⟩ := hx.2 g (hLk hg)
    refine ⟨j, ?_, fun j' hj' => hju j' ?_⟩
    · show _ ∈ Gal (L ⊔ K)
      rw [hLK]; exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (hy j).1) hg, (key j g).2 hj⟩
    · have : (y j')⁻¹ * g ∈ Gal (L ⊔ K) := hj'
      rw [hLK] at this; exact (key j' g).1 (Subgroup.mem_inf.1 this).2
  · rw [hLK] at hii
    have hK2 := (Subgroup.mem_inf.1 hii).2
    have hc : (x i)⁻¹ * g * x i' ∈ Gal K := by
      have e3 : (x i)⁻¹ * g * x i' = ((x i)⁻¹ * y i) * ((y i)⁻¹ * g * y i') * ((x i')⁻¹ * y i')⁻¹ := by group
      rw [e3]; exact mul_mem (mul_mem (hy i).2 hK2) (inv_mem (hy i').2)
    have hgrp : (σ ((x i)⁻¹ * y i))⁻¹ * σ ((x i)⁻¹ * g * x i') =
        σ ((y i)⁻¹ * g * y i') * (σ ((x i')⁻¹ * y i'))⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, ← hσ.1 _ (hy i).2 _ hK2, ← hσ.1 _ hc _ (hy i').2]
      congr 1; group
    simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, eqv_apply]
    rw [he g (hLk hg) v i i' hc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, hgrp]

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

theorem iso_of_equiv (F : Fld) (ρ ρ' : Rep p m) (φ : (Fin m → Ql p) ≃ₗ[Ql p] (Fin m → Ql p))
    (h : ∀ g ∈ Gal F, ∀ w, φ ((ρ g).val *ᵥ w) = (ρ' g).val *ᵥ φ w) : Iso F ρ ρ' := by
  let X : GL (Fin m) (Ql p) := ⟨LinearMap.toMatrix' (φ : _ →ₗ[Ql p] _), LinearMap.toMatrix' (φ.symm : _ →ₗ[Ql p] _),
    mat_ext fun w => by simp [← Matrix.mulVec_mulVec], mat_ext fun w => by simp [← Matrix.mulVec_mulVec]⟩
  refine ⟨X, fun g hg => Units.ext (mat_ext fun w => ?_)⟩
  simp only [X, Units.val_mul, Units.inv_mk, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  rw [h g hg, LinearEquiv.apply_symm_apply]

def supp (f : I → Fin m → Ql p) : Finset I := Finset.univ.filter fun l => f l ≠ 0

section L3
variable {τ : I → Rep p m} (F : Fld) (hirr : ∀ i, Irr F (τ i)) (hdist : ∀ i j, Iso F (τ i) (τ j) → i = j)
  (U : Submodule (Ql p) (I → Fin m → Ql p)) (hU : ∀ h ∈ Gal F, ∀ f ∈ U, (fun i => (τ i h).val *ᵥ f i) ∈ U)
  (hB : ∀ i w, Pi.single i w ∈ U → w = 0)
include hirr hdist hU hB

theorem blocks_zero : U = ⊥ := by
  by_contra hne
  have hex : ∃ N, ∃ f ∈ U, f ≠ 0 ∧ (supp f).card = N := by
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨_, f, hf, hf0, rfl⟩
  obtain ⟨f0, hf0U, hf0, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ f ∈ U, f ≠ 0 → Nat.find hex ≤ (supp f).card := fun f hf h0 => Nat.find_min' hex ⟨f, hf, h0, rfl⟩
  let U2 : Submodule (Ql p) (I → Fin m → Ql p) :=
    { carrier := {f | f ∈ U ∧ ∀ l, f0 l = 0 → f l = 0}
      add_mem' := fun ha hb => ⟨U.add_mem ha.1 hb.1, fun l hl => by simp [ha.2 l hl, hb.2 l hl]⟩
      zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
      smul_mem' := fun c f hf => ⟨U.smul_mem c hf.1, fun l hl => by simp [hf.2 l hl]⟩ }
  have hU2 : ∀ h ∈ Gal F, ∀ f ∈ U2, (fun i => (τ i h).val *ᵥ f i) ∈ U2 := fun h hh f hf =>
    ⟨hU h hh f hf.1, fun l hl => by simp [hf.2 l hl]⟩
  have hinj : ∀ l, f0 l ≠ 0 → ∀ f ∈ U2, f l = 0 → f = 0 := by
    intro l hl f hf hfl
    by_contra hfne
    have hsub : supp f ⊂ supp f0 := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun he => ?_⟩
      · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact fun h0 => ha (hf.2 a h0)
      · have : l ∈ supp f0 := by simp [supp, hl]
        rw [← he] at this; simp [supp, hfl] at this
    have := Finset.card_lt_card hsub
    have := hmin f hf.1 hfne
    omega
  have hbij : ∀ l, f0 l ≠ 0 → Function.Bijective ((LinearMap.proj l).comp U2.subtype) := by
    intro l hl
    refine ⟨fun a b hab => ?_, ?_⟩
    · have := hinj l hl (a.1 - b.1) (U2.sub_mem a.2 b.2) (by
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.coe_proj,
          Function.eval] at hab
        simp [hab])
      exact Subtype.ext (sub_eq_zero.1 this)
    · let Im : Submodule (Ql p) (Fin m → Ql p) := U2.map (LinearMap.proj l)
      have hIm : Im = ⊤ := by
        rcases hirr l Im (fun h hh w hw => by
          obtain ⟨f, hf, rfl⟩ := hw
          exact ⟨_, hU2 h hh f hf, rfl⟩) with h0 | h0
        · exfalso; apply hl
          have : f0 l ∈ Im := ⟨f0, ⟨hf0U, fun _ h => h⟩, rfl⟩
          rw [h0] at this; exact this
        · exact h0
      intro w
      have : w ∈ Im := by rw [hIm]; trivial
      obtain ⟨f, hf, hfw⟩ := this
      exact ⟨⟨f, hf⟩, hfw⟩
  obtain ⟨i, hi⟩ : ∃ i, f0 i ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (funext h)
  obtain ⟨j, hj, hji⟩ : ∃ j, f0 j ≠ 0 ∧ j ≠ i := by
    by_contra h; push Not at h
    have e : f0 = Pi.single i (f0 i) := by
      funext l; by_cases hl : l = i
      · subst hl; simp
      · rw [Pi.single_eq_of_ne hl]; by_contra h'; exact hl (h l h')
    exact hi (hB i (f0 i) (e ▸ hf0U))
  let pI := LinearEquiv.ofBijective _ (hbij i hi)
  let pJ := LinearEquiv.ofBijective _ (hbij j hj)
  have hpI : ∀ u : U2, pI u = u.1 i := fun u => rfl
  have hpJ : ∀ u : U2, pJ u = u.1 j := fun u => rfl
  have key : ∀ h ∈ Gal F, ∀ w, (pI.symm.trans pJ) ((τ i h).val *ᵥ w) = (τ j h).val *ᵥ (pI.symm.trans pJ) w := by
    intro h hh w
    set u := pI.symm w with hu
    have hw : w = u.1 i := by rw [← hpI, hu, LinearEquiv.apply_symm_apply]
    let u' : U2 := ⟨_, hU2 h hh u.1 u.2⟩
    have h1 : pI.symm ((τ i h).val *ᵥ w) = u' := by
      rw [LinearEquiv.symm_apply_eq, hpI, hw]
    simp only [LinearEquiv.trans_apply]
    rw [h1, hpJ, hpJ]
  exact hji (hdist i j (iso_of_equiv F (τ i) (τ j) _ key)).symm

end L3

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime] {k K : Fld} {I : Type} [Fintype I] {x : I → AbsGaloisRat} {σ : Rep p m}

theorem irr_of_distinct (hle : Gal K ≤ Gal k) (hN : ∀ s ∈ Gal k, ∀ u ∈ Gal K, s⁻¹ * u * s ∈ Gal K)
    (hσ : IsRep K σ) (hirr : ∀ i, Irr K (conjugateRep (x i) σ))
    (hdist : ∀ i j, Iso K (conjugateRep (x i) σ) (conjugateRep (x j) σ) → i = j) {r : Rep p n} (h : IsInd k K x σ r) :
    Irr k r := by
  obtain ⟨hx, e, he⟩ := h
  intro V hV
  let U : Submodule (Ql p) (I → Fin m → Ql p) := V.comap (e.symm : (I → Fin m → Ql p) →ₗ[Ql p] (Fin n → Ql p))
  have memU : ∀ f, f ∈ U ↔ e.symm f ∈ V := fun f => Iff.rfl
  have hGU : ∀ g ∈ Gal k, ∀ f ∈ U, e ((r g).val *ᵥ e.symm f) ∈ U := by
    intro g hg f hf
    rw [memU, LinearEquiv.symm_apply_apply]; exact hV g hg _ hf
  have hUH : ∀ h ∈ Gal K, ∀ f ∈ U, (fun i => (conjugateRep (x i) σ h).val *ᵥ f i) ∈ U := by
    intro h hh f hf
    have := hGU h (hle hh) f hf
    convert this using 1
    funext i
    rw [he h (hle hh) _ i i (hN _ (hx.1 i) h hh), LinearEquiv.apply_symm_apply]; rfl
  have hsingle : ∀ i w, Pi.single i w ∈ U → ∀ h ∈ Gal K, Pi.single i ((conjugateRep (x i) σ h).val *ᵥ w) ∈ U := by
    intro i w hw h hh
    convert hUH h hh _ hw using 1
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [Pi.single_eq_of_ne hl]
  have hBi : ∀ i, (∀ w, Pi.single i w ∈ U → w = 0) ∨ (∀ w, Pi.single i w ∈ U) := by
    intro i
    let Bi : Submodule (Ql p) (Fin m → Ql p) := U.comap (LinearMap.single (Ql p) (fun _ : I => Fin m → Ql p) i)
    rcases hirr i Bi (fun h hh w hw => hsingle i w hw h hh) with h0 | h0
    · left; intro w hw
      have : w ∈ Bi := hw
      rw [h0] at this; exact this
    · right; intro w
      have : w ∈ Bi := by rw [h0]; trivial
      exact this
  by_cases hall : ∀ i, ∀ w, Pi.single i w ∈ U → w = 0
  · left
    have hU0 := blocks_zero K hirr hdist U hUH hall
    rw [eq_bot_iff]; intro v hv
    have : e v ∈ U := by rw [memU, LinearEquiv.symm_apply_apply]; exact hv
    rw [hU0, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at this
    rw [this]; exact Submodule.zero_mem _
  · right
    push Not at hall
    obtain ⟨i0, w0, hw0, hw0ne⟩ := hall
    have hi0 : ∀ w, Pi.single i0 w ∈ U := by
      rcases hBi i0 with h0 | h0
      · exact absurd (h0 w0 hw0) hw0ne
      · exact h0
    have hall' : ∀ j w, Pi.single j w ∈ U := by
      intro j w
      have hg : x j * (x i0)⁻¹ ∈ Gal k := mul_mem (hx.1 j) (inv_mem (hx.1 i0))
      have := hGU _ hg _ (hi0 w)
      convert this using 1
      funext l
      obtain ⟨q, hq, -⟩ := partner hx hg l
      rw [he _ hg _ l q hq, LinearEquiv.apply_symm_apply]
      by_cases hl : l = j
      · subst hl
        have hq' : q = i0 := by
          by_contra hne
          have e1 : (x l)⁻¹ * (x l * (x i0)⁻¹) * x q = ((x i0)⁻¹ * x q) := by group
          rw [e1] at hq; exact hne (reps_eq hx hq).symm
        subst hq'
        have e1 : (x l)⁻¹ * (x l * (x q)⁻¹) * x q = 1 := by group
        rw [e1, rep_one hσ]; simp
      · have hq' : q ≠ i0 := by
          rintro rfl
          have e1 : (x l)⁻¹ * (x j * (x q)⁻¹) * x q = (x l)⁻¹ * x j := by group
          rw [e1] at hq; exact hl (reps_eq hx hq)
        simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hq']
    rw [eq_top_iff]; intro v _
    have : e v ∈ U := by
      rw [← Finset.univ_sum_single (e v)]
      exact Submodule.sum_mem _ fun j _ => hall' j _
    rwa [memU, LinearEquiv.symm_apply_apply] at this

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St
variable {p n m : ℕ} [Fact p.Prime] {k K : Fld} {I : Type} [Fintype I] {x : I → AbsGaloisRat} {σ : Rep p m}

theorem not_irr_of_iso (hN : ∀ s ∈ Gal k, ∀ u ∈ Gal K, s⁻¹ * u * s ∈ Gal K) (hσ : IsRep K σ) (hm : 0 < m)
    {a b : I} (hab : a ≠ b) (X : GL (Fin m) (Ql p))
    (hX : ∀ h ∈ Gal K, σ ((x b)⁻¹ * h * x b) = X * σ ((x a)⁻¹ * h * x a) * X⁻¹)
    {r : Rep p n} (h : IsInd k K x σ r) : ¬ Irr k r := by
  obtain ⟨hx, e, he⟩ := h
  intro hirr
  set c := (x a)⁻¹ * x b with hc
  have hck : c ∈ Gal k := mul_mem (inv_mem (hx.1 a)) (hx.1 b)
  have hcK : c ∉ Gal K := fun h' => hab (reps_eq hx h')
  have hint : ∀ u ∈ Gal K, σ u * X⁻¹ = X⁻¹ * σ (c⁻¹ * u * c) := by
    intro u hu
    have hh : x a * u * (x a)⁻¹ ∈ Gal K := by
      have := hN _ (inv_mem (hx.1 a)) u hu; rwa [inv_inv] at this
    have h1 := hX _ hh
    have e1 : (x b)⁻¹ * (x a * u * (x a)⁻¹) * x b = c⁻¹ * u * c := by rw [hc]; group
    have e2 : (x a)⁻¹ * (x a * u * (x a)⁻¹) * x a = u := by group
    rw [e1, e2] at h1
    rw [h1]; group
  have hτ : ∀ i, ∃ t, (x t)⁻¹ * (x i * c) ∈ Gal K := fun i =>
    (hx.2 _ (mul_mem (hx.1 i) hck)).exists
  choose τ hτK using hτ
  have hτne : ∀ i, τ i ≠ i := by
    intro i he'
    have := hτK i; rw [he'] at this
    apply hcK; simpa using this
  let M : I → GL (Fin m) (Ql p) := fun i => X⁻¹ * (σ ((x (τ i))⁻¹ * (x i * c)))⁻¹
  let T : Module.End (Ql p) (I → Fin m → Ql p) :=
    LinearMap.pi fun i => (Matrix.toLin' (M i).val).comp (LinearMap.proj (τ i))
  have hT : ∀ f i, T f i = (M i).val *ᵥ f (τ i) := fun f i => rfl
  have hcomm : ∀ g ∈ Gal k, ∀ f, T (e ((r g).val *ᵥ e.symm f)) = e ((r g).val *ᵥ e.symm (T f)) := by
    intro g hg f
    funext i
    obtain ⟨q, hq, -⟩ := partner hx hg i
    have hy : (x (τ i))⁻¹ * g * x (τ q) ∈ Gal K := by
      have e1 : (x (τ i))⁻¹ * g * x (τ q) = ((x (τ i))⁻¹ * (x i * c)) * (c⁻¹ * ((x i)⁻¹ * g * x q) * c) *
          ((x (τ q))⁻¹ * (x q * c))⁻¹ := by group
      rw [e1]; exact mul_mem (mul_mem (hτK i) (hN c hck _ hq)) (inv_mem (hτK q))
    rw [hT, he g hg _ (τ i) (τ q) hy, he g hg _ i q hq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      hT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    have hgl : M i * σ ((x (τ i))⁻¹ * g * x (τ q)) = σ ((x i)⁻¹ * g * x q) * M q := by
      simp only [M]
      rw [← mul_assoc (σ _), hint _ hq]
      rw [mul_assoc X⁻¹, mul_assoc X⁻¹]
      congr 1
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc (σ ((x (τ i))⁻¹ * (x i * c))), eq_mul_inv_iff_mul_eq, ← hσ.1 _ hy _ (hτK q),
        ← hσ.1 _ (hτK i) _ (hN c hck _ hq)]
      congr 1; group
    rw [hgl]
  obtain ⟨i0, -, -⟩ := hx.2 1 (one_mem _)
  have : Nonempty I := ⟨i0⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  let E := Module.End.eigenspace T μ
  let V : Submodule (Ql p) (Fin n → Ql p) := E.comap (e : (Fin n → Ql p) →ₗ[Ql p] (I → Fin m → Ql p))
  have hV : Stab k r V := by
    intro g hg v hv
    have hv' : T (e v) = μ • e v := Module.End.mem_eigenspace_iff.1 (show e v ∈ E from hv)
    show e ((r g).val *ᵥ v) ∈ E
    rw [Module.End.mem_eigenspace_iff]
    have := hcomm g hg (e v)
    rw [hv', map_smul, LinearEquiv.symm_apply_apply, Matrix.mulVec_smul, map_smul] at this
    exact this
  rcases hirr V hV with h0 | h0
  · apply Module.End.hasEigenvalue_iff.1 hμ
    rw [eq_bot_iff]; intro f hf
    have : e.symm f ∈ V := by show e (e.symm f) ∈ E; rw [LinearEquiv.apply_symm_apply]; exact hf
    rw [h0, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at this
    rw [this]; exact Submodule.zero_mem _
  · let w : Fin m → Ql p := fun _ => 1
    have hw : w ≠ 0 := fun h' => by simpa [w] using congrFun h' ⟨0, hm⟩
    have hf : e.symm (Pi.single (τ i0) w) ∈ V := by rw [h0]; trivial
    have h1 : T (Pi.single (τ i0) w) = μ • Pi.single (τ i0) w := by
      have := Module.End.mem_eigenspace_iff.1 (show e (e.symm (Pi.single (τ i0) w)) ∈ E from hf)
      rwa [LinearEquiv.apply_symm_apply] at this
    have h2 := congrFun h1 i0
    rw [hT, Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_of_ne (hτne i0).symm, smul_zero] at h2
    apply hw
    have := congrArg (fun v => (M i0)⁻¹.val *ᵥ v) h2
    simpa [Matrix.mulVec_mulVec] using this

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Kronecker Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.StableSubspaceTransfer
open St

theorem aInd_of (hG : GaloisCorrespondenceLaws) (hF : ResidueDegreeFrobeniusLaws) (hA : FAb) (hB : ABn) : RepresentationInduction := by
  intro p _ m k K I _ x σ hK hkK hσ
  have hle : Gal K ≤ Gal k := ((hG.1 k K).1).2 hkK
  refine ⟨fun hx => ⟨rI hx hσ, isRep_rI hG hK hx hσ, isInd_rI hx hσ⟩, fun n r _ h => ?_⟩
  have hx := h.1
  obtain rfl := dim_eq h
  have hip := iso_part k _ (isRep_rI hG hK hx hσ) r (ind_iso hx hσ h)
  refine ⟨rfl, fun g hg => ?_, fun H hH => ind_sum h H hH, ⟨unr_to hF hK h, unr_from hG hkK hσ h⟩, ind_irr h,
    fun hm hst hirr => ?_, fun L y hkL hy => ind_change hG hσ h L y hkL hy⟩
  · rw [(hip.2.2.2.2.2.2 g hg).1, trace_induced_rep_eq_sum hx hσ hg]
  · have hMv : ∀ s ∈ Gal k, Moves s K K := ((hG.1 k K).2.2.2 hK hkK).2.2.1.1 hst
    have hN : ∀ s ∈ Gal k, ∀ u ∈ Gal K, s⁻¹ * u * s ∈ Gal K := fun s hs u hu => (hMv s hs u).1 hu
    have hcj : ∀ i, IsRep K (conjugateRep (x i) σ) ∧ Irr K (conjugateRep (x i) σ) := fun i => by
      have := conjugateRep_properties hG hF hA K σ hK hσ (x i) K (hMv (x i) (hx.1 i))
      exact ⟨this.1, this.2.1 hirr⟩
    constructor
    · intro hr' i j htr
      by_contra hij
      obtain ⟨X, hX⟩ := (hB p m K (conjugateRep (x i) σ) hK (hcj i).1).2.1 (conjugateRep (x j) σ) (hcj j).1 (hcj i).2 htr
      exact not_irr_of_iso hN hσ hm hij X (fun g hg => hX g hg) h hr'
    · intro hd
      exact irr_of_distinct hle hN hσ (fun i => (hcj i).2)
        (fun i j hij => hd i j fun g hg => ((iso_part K _ (hcj i).1 _ hij).2.2.2.2.2.2 g hg).1.symm) h

end RegularReciprocity.StableSubspaceTransfer
end
end
section
open DworkFamily.St
namespace RegularReciprocity

theorem aOps (hG : GaloisCorrespondenceLaws) (hF : ResidueDegreeFrobeniusLaws) (hA : FAb) : RepresentationOperations := StableSubspaceTransfer.aOps_of hG hF hA

theorem aInd (hG : GaloisCorrespondenceLaws) (hF : ResidueDegreeFrobeniusLaws) (hA : FAb) (hB : ABn) : RepresentationInduction := StableSubspaceTransfer.aInd_of hG hF hA hB

end RegularReciprocity

end
section
open scoped Matrix Kronecker
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace SchurPolarization
variable {p n : ℕ} [Fact p.Prime]

theorem schur {F : Fld} {ρ : Rep p n} (hn : 0 < n) (hi : Irr F ρ) (M : Matrix (Fin n) (Fin n) (Ql p))
    (hM : ∀ g ∈ Gal F, (ρ g).val * M = M * (ρ g).val) : ∃ t : Ql p, M = t • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨t, ?_⟩
  have hst : Stab F ρ (LinearMap.ker (Matrix.toLin' (M - t • 1))) := by
    intro g hg v hv
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    have hc : (M - t • 1) * (ρ g).val = (ρ g).val * (M - t • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hM g hg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rcases hi _ hst with h | h
  · exfalso
    obtain ⟨v, hv⟩ := ht.exists_hasEigenvector
    apply hv.2
    have hv' : v ∈ LinearMap.ker (Matrix.toLin' (M - t • 1)) := by
      have e1 := hv.apply_eq_smul
      simp only [Matrix.toLin'_apply] at e1
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, e1]
      first
        | rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec, sub_self]
        | rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    rw [h] at hv'
    exact hv'
  · have h0 : Matrix.toLin' (M - t • 1) = 0 := LinearMap.ker_eq_top.mp h
    have h1 : M - t • 1 = 0 := by
      have := congrArg LinearMap.toMatrix' h0
      simpa using this
    exact sub_eq_zero.mp h1



def PEq (F : Fld) (ρ : Rep p n) (c : AbsGaloisRat) (χ : AbsGaloisRat → Ql p) (X : Matrix (Fin n) (Fin n) (Ql p)) : Prop :=
  ∀ g ∈ Gal F, (ρ g).valᵀ * X * (ρ (c * g * c)).val = χ g • X

theorem involution_conj_mul {c : AbsGaloisRat} (hc : c * c = 1) (a b : AbsGaloisRat) : c * (a * b) * c = (c * a * c) * (c * b * c) := by
  rw [show c * a * c * (c * b * c) = c * a * (c * c) * b * c by simp only [mul_assoc], hc, mul_one]
  simp only [mul_assoc]

theorem conj_conj_of_involution {c : AbsGaloisRat} (hc : c * c = 1) (g : AbsGaloisRat) : c * (c * g * c) * c = g := by
  rw [show c * (c * g * c) * c = (c * c) * g * (c * c) by simp only [mul_assoc], hc, one_mul, mul_one]

theorem tr_unit (A : GL (Fin n) (Ql p)) : IsUnit A.valᵀ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit)

theorem isUnit_transpose_mul_mul (A B X : GL (Fin n) (Ql p)) : IsUnit (A.valᵀ * X.val * B.val) :=
  ((tr_unit A).mul X.isUnit).mul B.isUnit

theorem gl_ne (hn : 0 < n) (X : GL (Fin n) (Ql p)) : X.val ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact X.ne_zero

theorem chi_ne {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X : GL (Fin n) (Ql p)} (hn : 0 < n)
    (hE : PEq F ρ c χ X.val) {g : AbsGaloisRat} (hg : g ∈ Gal F) : χ g ≠ 0 := by
  intro h0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := hE g hg
  rw [h0, zero_smul] at h1
  have h2 := isUnit_transpose_mul_mul (ρ g) (ρ (c * g * c)) X
  rw [h1] at h2
  exact not_isUnit_zero h2

theorem smul_cancel (hn : 0 < n) (X : GL (Fin n) (Ql p)) {a b : Ql p} (h : a • X.val = b • X.val) : a = b :=
  smul_left_injective (Ql p) (gl_ne hn X) h

theorem chi_mul {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X : GL (Fin n) (Ql p)} (hn : 0 < n)
    (hρ : IsRep F ρ) (hc : c * c = 1) (hcF : ∀ g ∈ Gal F, c * g * c ∈ Gal F)
    (hE : PEq F ρ c χ X.val) {a b : AbsGaloisRat} (ha : a ∈ Gal F) (hb : b ∈ Gal F) : χ (a * b) = χ a * χ b := by
  apply smul_cancel hn X
  rw [← hE _ ((Gal F).mul_mem ha hb), involution_conj_mul hc, hρ.1 _ (hcF a ha) _ (hcF b hb), hρ.1 a ha b hb, Units.val_mul,
    Units.val_mul, Matrix.transpose_mul, mul_smul,
    show (ρ b).valᵀ * (ρ a).valᵀ * X.val * ((ρ (c * a * c)).val * (ρ (c * b * c)).val) =
      (ρ b).valᵀ * ((ρ a).valᵀ * X.val * (ρ (c * a * c)).val) * (ρ (c * b * c)).val by simp only [Matrix.mul_assoc],
    hE a ha, Matrix.mul_smul, Matrix.smul_mul, hE b hb]

theorem multiplier_conj_eq {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X : GL (Fin n) (Ql p)} (hn : 0 < n)
    (hc : c * c = 1) (hcF : ∀ g ∈ Gal F, c * g * c ∈ Gal F) (hs : X.valᵀ = X.val)
    (hE : PEq F ρ c χ X.val) {g : AbsGaloisRat} (hg : g ∈ Gal F) : χ (c * g * c) = χ g := by
  apply smul_cancel hn X
  rw [← hE _ (hcF g hg), conj_conj_of_involution hc]
  have h1 := congrArg Matrix.transpose (hE g hg)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.transpose_smul, hs] at h1
  rw [← h1, Matrix.mul_assoc]

theorem chi_cont {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X : GL (Fin n) (Ql p)} (hn : 0 < n)
    (hρ : IsRep F ρ) (hcF : ∀ g ∈ Gal F, c * g * c ∈ Gal F)
    (hE : PEq F ρ c χ X.val) : ContinuousOn χ (Gal F) := by
  obtain ⟨i, j, hij⟩ : ∃ i j, X.val i j ≠ 0 := by
    by_contra h
    push Not at h
    exact gl_ne hn X (Matrix.ext h)
  have h2 : ContinuousOn (fun g => (ρ (c * g * c)).val) (Gal F) :=
    hρ.2.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn fun g hg => hcF g hg
  have hcont : Continuous fun q : Matrix (Fin n) (Fin n) (Ql p) × Matrix (Fin n) (Fin n) (Ql p) =>
      (q.1ᵀ * X.val * q.2) i j / X.val i j :=
    ((((continuous_fst.matrix_transpose).matrix_mul continuous_const).matrix_mul continuous_snd).matrix_elem i j).div_const _
  refine (hcont.comp_continuousOn (hρ.2.prodMk h2)).congr fun g hg => ?_
  simp only [Function.comp_apply]
  rw [hE g hg, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, div_self hij, mul_one]



theorem prop {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X : GL (Fin n) (Ql p)} {Y : Matrix (Fin n) (Fin n) (Ql p)}
    (hn : 0 < n) (hi : Irr F ρ) (hc : c * c = 1) (hcF : ∀ g ∈ Gal F, c * g * c ∈ Gal F)
    (hE : PEq F ρ c χ X.val) (hY : PEq F ρ c χ Y) : ∃ t : Ql p, Y = t • X.val := by
  obtain ⟨t, ht⟩ := schur hn hi ((X⁻¹).val * Y) fun h hh => by
    have hg := hcF h hh
    have e1 := hE _ hg
    have e2 := hY _ hg
    rw [conj_conj_of_involution hc] at e1 e2
    have hu : IsUnit ((ρ (c * h * c)).valᵀ * X.val) := (tr_unit _).mul X.isUnit
    apply hu.mul_right_injective
    simp only
    have hXY : X.val * ((X⁻¹).val * Y) = Y := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    calc (ρ (c * h * c)).valᵀ * X.val * ((ρ h).val * ((X⁻¹).val * Y))
        = ((ρ (c * h * c)).valᵀ * X.val * (ρ h).val) * ((X⁻¹).val * Y) := by simp only [Matrix.mul_assoc]
      _ = χ (c * h * c) • (X.val * ((X⁻¹).val * Y)) := by rw [e1, Matrix.smul_mul]
      _ = (ρ (c * h * c)).valᵀ * Y * (ρ h).val := by rw [hXY, e2]
      _ = (ρ (c * h * c)).valᵀ * X.val * ((X⁻¹).val * Y * (ρ h).val) := by
        nth_rewrite 1 [← hXY]; simp only [Matrix.mul_assoc]
  refine ⟨t, ?_⟩
  have : Y = X.val * ((X⁻¹).val * Y) := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  rw [this, ht, Matrix.mul_smul, Matrix.mul_one]

theorem rho_one {F : Fld} {ρ : Rep p n} (hρ : IsRep F ρ) : ρ 1 = 1 := by
  have h := hρ.1 1 (Gal F).one_mem 1 (Gal F).one_mem
  rw [mul_one] at h
  exact (mul_eq_left.mp h.symm)

theorem sym_of_odd {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X : GL (Fin n) (Ql p)}
    (hn : 0 < n) (hi : Irr F ρ) (hc : c * c = 1) (hcF : ∀ g ∈ Gal F, c * g * c ∈ Gal F) (hodd : Odd n)
    (hE : PEq F ρ c χ X.val) (hχ : ∀ g ∈ Gal F, χ (c * g * c) = χ g) :
    ∃ X' : GL (Fin n) (Ql p), X'.valᵀ = X'.val ∧ PEq F ρ c χ X'.val := by
  have hT : PEq F ρ c χ X.valᵀ := fun g hg => by
    have h1 := congrArg Matrix.transpose (hE _ (hcF g hg))
    rw [conj_conj_of_involution hc, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      hχ g hg] at h1
    rw [← h1, Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := prop hn hi hc hcF hE hT
  have ht2 : t * t = 1 := by
    apply smul_cancel hn X
    have h3 := congrArg Matrix.transpose ht
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, ht, smul_smul] at h3
    rw [one_smul]
    exact h3.symm
  rcases mul_self_eq_one_iff.mp ht2 with h | h
  · exact ⟨X, by rw [ht, h, one_smul], hE⟩
  · exfalso
    have hd := congrArg Matrix.det ht
    rw [Matrix.det_transpose, h, Matrix.det_smul, Fintype.card_fin, hodd.neg_one_pow] at hd
    have hu : IsUnit X.val.det := (Matrix.isUnit_iff_isUnit_det _).mp X.isUnit
    have h2 : (2 : Ql p) * X.val.det = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact two_ne_zero h3
    · exact hu.ne_zero h3

theorem chi_cross {F : Fld} {ρ : Rep p n} {c c' : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X X' : GL (Fin n) (Ql p)}
    (hn : 0 < n) (hi : Irr F ρ) (hρ : IsRep F ρ) (hc : c * c = 1) (hc' : c' * c' = 1)
    (hcF : ∀ g ∈ Gal F, c * g * c ∈ Gal F) (hu : c' * c ∈ Gal F) (hw : c * c' ∈ Gal F)
    (hs : X.valᵀ = X.val) (hs' : X'.valᵀ = X'.val)
    (hE : PEq F ρ c χ X.val) (hE' : PEq F ρ c' χ X'.val) : χ (c' * c) = 1 := by
  have h1 := rho_one hρ
  have hwu : (ρ (c * c')).val * (ρ (c' * c)).val = 1 := by
    rw [← Units.val_mul, ← hρ.1 _ hw _ hu,
      show c * c' * (c' * c) = c * (c' * c') * c by simp only [mul_assoc], hc', mul_one, hc, h1, Units.val_one]
  have huw : (ρ (c' * c)).val * (ρ (c * c')).val = 1 := by
    rw [← Units.val_mul, ← hρ.1 _ hu _ hw,
      show c' * c * (c * c') = c' * (c * c) * c' by simp only [mul_assoc], hc, mul_one, hc', h1, Units.val_one]
  have hY : PEq F ρ c χ (X'.val * (ρ (c' * c)).val) := fun g hg => by
    have e := hE' g hg
    have hsplit : ρ (c' * g * c') = ρ (c' * c) * ρ (c * g * c) * ρ (c * c') := by
      rw [← hρ.1 _ hu _ (hcF g hg), ← hρ.1 _ ((Gal F).mul_mem hu (hcF g hg)) _ hw]
      congr 1
      rw [show c' * c * (c * g * c) * (c * c') = c' * (c * c) * g * (c * c) * c' by simp only [mul_assoc], hc,
        mul_one, mul_one]
    rw [hsplit, Units.val_mul, Units.val_mul] at e
    calc (ρ g).valᵀ * (X'.val * (ρ (c' * c)).val) * (ρ (c * g * c)).val
        = (ρ g).valᵀ * X'.val * ((ρ (c' * c)).val * (ρ (c * g * c)).val * ((ρ (c * c')).val * (ρ (c' * c)).val)) := by
          rw [hwu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((ρ g).valᵀ * X'.val * ((ρ (c' * c)).val * (ρ (c * g * c)).val * (ρ (c * c')).val)) * (ρ (c' * c)).val := by
          simp only [Matrix.mul_assoc]
      _ = χ g • (X'.val * (ρ (c' * c)).val) := by rw [e, Matrix.smul_mul]
  obtain ⟨t, ht⟩ := prop hn hi hc hcF hE hY
  have ht0 : t ≠ 0 := by
    rintro rfl
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [zero_smul] at ht
    have hU : IsUnit (X'.val * (ρ (c' * c)).val) := X'.isUnit.mul (ρ _).isUnit
    rw [ht] at hU
    exact not_isUnit_zero hU
  have hT : (ρ (c' * c)).valᵀ * X'.val = t • X.val := by
    have h3 := congrArg Matrix.transpose ht
    rwa [Matrix.transpose_mul, hs', Matrix.transpose_smul, hs] at h3
  have hEu := hE _ hu
  rw [show c * (c' * c) * c = c * c' * (c * c) by simp only [mul_assoc], hc, mul_one] at hEu
  have key : (t * χ (c' * c)) • X.val = (t * 1) • X.val := by
    rw [mul_smul, ← hEu, mul_one, ← hT, ← Matrix.smul_mul, ← Matrix.mul_smul, ← ht]
    simp only [Matrix.mul_assoc]
    rw [huw, Matrix.mul_one]
  exact mul_left_cancel₀ ht0 (smul_cancel hn X key)

end SchurPolarization
end RegularReciprocity
end
end
section
open scoped Matrix Kronecker
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace SchurPolarization
variable {p n : ℕ} [Fact p.Prime]

section split
variable {N : ℕ} (φ : (Fin N → Ql p) →ₗ[Ql p] Ql p) (v0 : Fin N → Ql p)

def prj (h1 : φ v0 = 1) : (Fin N → Ql p) →ₗ[Ql p] LinearMap.ker φ :=
  (LinearMap.id - φ.smulRight v0).codRestrict (LinearMap.ker φ) fun v => by
    simp [h1]

theorem prj_val (h1 : φ v0 = 1) (v : Fin N → Ql p) : (prj φ v0 h1 v : Fin N → Ql p) = v - φ v • v0 := rfl

theorem rank_ker (h1 : φ v0 = 1) : Module.finrank (Ql p) (LinearMap.ker φ) = N - 1 := by
  have hs : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    exact ⟨a • v0, by simp [h1]⟩
  have := LinearMap.finrank_range_add_finrank_ker φ
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this
  omega

def blk (h1 : φ v0 = 1) (b : Module.Basis (Fin (N - 1)) (Ql p) (LinearMap.ker φ)) (T : Matrix (Fin N) (Fin N) (Ql p)) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) (Ql p) :=
  LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ prj φ v0 h1 ∘ₗ Matrix.toLin' T ∘ₗ (LinearMap.ker φ).subtype ∘ₗ
    b.equivFun.symm.toLinearMap)

def spl (h1 : φ v0 = 1) (b : Module.Basis (Fin (N - 1)) (Ql p) (LinearMap.ker φ)) :
    (Fin N → Ql p) →ₗ[Ql p] ∀ i : Bool, Fin (cond i 1 (N - 1)) → Ql p :=
  LinearMap.pi fun i => Bool.rec (motive := fun i => (Fin N → Ql p) →ₗ[Ql p] (Fin (cond i 1 (N - 1)) → Ql p))
    (b.equivFun.toLinearMap ∘ₗ prj φ v0 h1) (LinearMap.pi fun _ => φ) i

theorem spl_inj (h1 : φ v0 = 1) (b : Module.Basis (Fin (N - 1)) (Ql p) (LinearMap.ker φ)) :
    Function.Injective (spl φ v0 h1 b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have ht := congrFun (congrFun hv true) (0 : Fin 1)
  have hf := congrFun hv false
  simp only [spl, LinearMap.pi_apply, Pi.zero_apply] at ht hf
  have hφ : φ v = 0 := by simpa using ht
  have hp : prj φ v0 h1 v = 0 := by simpa using hf
  have h2 := congrArg Subtype.val hp
  rw [prj_val, hφ, zero_smul, sub_zero] at h2
  exact h2

theorem spl_rank (hN : 0 < N) :
    Module.finrank (Ql p) (Fin N → Ql p) = Module.finrank (Ql p) (∀ i : Bool, Fin (cond i 1 (N - 1)) → Ql p) := by
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype, Fintype.sum_bool]
  simp only [cond_true, cond_false, Module.finrank_fin_fun]
  omega

theorem blk_mulVec (h1 : φ v0 = 1) (b : Module.Basis (Fin (N - 1)) (Ql p) (LinearMap.ker φ))
    (T : Matrix (Fin N) (Fin N) (Ql p)) (w : Fin (N - 1) → Ql p) :
    blk φ v0 h1 b T *ᵥ w = b.equivFun (prj φ v0 h1 (T *ᵥ (b.equivFun.symm w : Fin N → Ql p))) := by
  rw [blk, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

theorem split_sum (hN : 0 < N) (h1 : φ v0 = 1) {H : Subgroup AbsGaloisRat} (τ : Rep p N) (χ : AbsGaloisRat → (Ql p)ˣ)
    (hv : ∀ g ∈ H, (τ g).val *ᵥ v0 = (χ g : Ql p) • v0) (hφ : ∀ g ∈ H, ∀ v, φ ((τ g).val *ᵥ v) = χ g * φ v) :
    ∃ τ' : Rep p (N - 1), IsSum (I := Bool) (d := fun b => cond b 1 (N - 1)) H τ
      fun b => match b with | true => chRep χ | false => τ' := by
  classical
  set b := Module.finBasisOfFinrankEq (Ql p) (LinearMap.ker φ) (rank_ker φ v0 h1)
  have hu : ∀ g ∈ H, IsUnit (blk φ v0 h1 b (τ g).val) := fun g hg => by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [blk_mulVec] at hw
    set u := b.equivFun.symm w
    have hp : prj φ v0 h1 ((τ g).val *ᵥ (u : Fin N → Ql p)) = 0 := by simpa using hw
    have h2 := congrArg Subtype.val hp
    have hu0 : φ (u : Fin N → Ql p) = 0 := u.2
    rw [prj_val, hφ g hg, hu0, mul_zero, zero_smul, sub_zero, Submodule.coe_zero] at h2
    have h3 : (u : Fin N → Ql p) = 0 := by
      have h4 := congrArg (fun x => (τ g)⁻¹.val *ᵥ x) h2
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h4
      rwa [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at h4
    apply hw0
    have h5 : u = 0 := Subtype.ext h3
    have h6 : w = b.equivFun u := by simp only [u, LinearEquiv.apply_symm_apply]
    rw [h6, h5, map_zero]
  refine ⟨fun g => if h : IsUnit (blk φ v0 h1 b (τ g).val) then h.unit else 1,
    (spl φ v0 h1 b).linearEquivOfInjective (spl_inj φ v0 h1 b) (spl_rank hN), fun g hg v i => ?_⟩
  rw [LinearMap.linearEquivOfInjective_apply, LinearMap.linearEquivOfInjective_apply]
  cases i
  · simp only [dif_pos (hu g hg), IsUnit.unit_spec]
    rw [blk_mulVec]
    simp only [spl, LinearMap.pi_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    congr 1
    have hp0 : prj φ v0 h1 v0 = 0 := Subtype.ext (by rw [prj_val, h1, one_smul, sub_self]; rfl)
    rw [prj_val, Matrix.mulVec_sub, Matrix.mulVec_smul, hv g hg, map_sub, map_smul, map_smul, hp0, smul_zero,
      smul_zero, sub_zero]
  · funext j
    simp only [spl, LinearMap.pi_apply]
    simp [chRep, hφ g hg, Matrix.mulVec, dotProduct]
    have key : ∀ (d : DecidableEq (Fin 1)) (k : Fin 1) (a c : Ql p),
        a * c = ∑ i : Fin 1, Matrix.diagonal (fun _ => a) k i * c := by
      intro d k a c; fin_cases k; simp
    exact key _ j _ _

end split



def mat (v : Fin (n * n) → Ql p) : Matrix (Fin n) (Fin n) (Ql p) := fun i j => v (finProdFinEquiv (i, j))

theorem mat_kron (A B : Matrix (Fin n) (Fin n) (Ql p)) (v : Fin (n * n) → Ql p) :
    mat (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) *ᵥ v) = A * mat v * Bᵀ := by
  ext i j
  simp only [mat, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

theorem sum_tr (X M : Matrix (Fin n) (Fin n) (Ql p)) : ∑ i, ∑ j, X i j * M i j = (Xᵀ * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

def phX (X : Matrix (Fin n) (Fin n) (Ql p)) : (Fin (n * n) → Ql p) →ₗ[Ql p] Ql p where
  toFun v := (n : Ql p)⁻¹ * ∑ i, ∑ j, X i j * mat v i j
  map_add' v w := by simp only [mat, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [mat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem normalisedTraceForm_apply (X : Matrix (Fin n) (Fin n) (Ql p)) (v : Fin (n * n) → Ql p) :
    phX X v = (n : Ql p)⁻¹ * (Xᵀ * mat v).trace := by
  rw [← sum_tr]; rfl

theorem mat_inj {v w : Fin (n * n) → Ql p} (h : mat v = mat w) : v = w := by
  funext k
  have := congrFun (congrFun h (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
  simpa only [mat, Prod.mk.eta, Equiv.apply_symm_apply] using this

theorem inv_eq {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → Ql p} {X : GL (Fin n) (Ql p)}
    (hE : PEq F ρ c χ X.val) {g : AbsGaloisRat} (hg : g ∈ Gal F) :
    (ρ g).val * (X⁻¹).valᵀ * (ρ (c * g * c)).valᵀ = χ g • (X⁻¹).valᵀ := by
  have hX : X.val * (X⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : (ρ (c * g * c)).val * (X⁻¹).val * (ρ g).valᵀ = χ g • (X⁻¹).val := by
    have hu : IsUnit ((ρ g).valᵀ * X.val) := (tr_unit _).mul X.isUnit
    apply hu.mul_right_injective
    simp only
    calc (ρ g).valᵀ * X.val * ((ρ (c * g * c)).val * (X⁻¹).val * (ρ g).valᵀ)
        = ((ρ g).valᵀ * X.val * (ρ (c * g * c)).val) * (X⁻¹).val * (ρ g).valᵀ := by simp only [Matrix.mul_assoc]
      _ = χ g • (ρ g).valᵀ := by rw [hE g hg, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X.val, hX, Matrix.one_mul]
      _ = (ρ g).valᵀ * X.val * (χ g • (X⁻¹).val) := by rw [Matrix.mul_smul, Matrix.mul_assoc, hX, Matrix.mul_one]
  have h3 := congrArg Matrix.transpose h2
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
    ← Matrix.mul_assoc] at h3

theorem tens_split {F : Fld} {ρ : Rep p n} {c : AbsGaloisRat} {χ : AbsGaloisRat → (Ql p)ˣ} {X : GL (Fin n) (Ql p)}
    (hn : 0 < n) (hc : c * c = 1) (hE : PEq F ρ c (fun g => (χ g : Ql p)) X.val)
    (τ : Rep p (n * n)) (hτ : IsTens (Gal F) ρ (conjugateRep c ρ) τ) :
    ∃ τ' : Rep p (n * n - 1), IsSum (I := Bool) (d := fun b => cond b 1 (n * n - 1)) (Gal F) τ
      fun b => match b with | true => chRep χ | false => τ' := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hτ' : ∀ g ∈ Gal F, (τ g).val =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (ρ (c * g * c)).val) := by
    intro g hg
    rw [hτ g hg]
    simp only [conjugateRep, hci]
  set v0 : Fin (n * n) → Ql p := fun k => (X⁻¹).valᵀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hm0 : mat v0 = (X⁻¹).valᵀ := by ext i j; simp only [mat, v0, Equiv.symm_apply_apply]
  have hN : 0 < n * n := Nat.mul_pos hn hn
  have h1 : phX X.val v0 = 1 := by
    rw [normalisedTraceForm_apply, hm0, ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  refine split_sum (phX X.val) v0 hN h1 τ χ (fun g hg => mat_inj ?_) fun g hg v => ?_
  · rw [hτ' g hg, mat_kron, hm0, inv_eq hE hg, ← hm0]
    ext i j
    simp only [mat, Pi.smul_apply, Matrix.smul_apply]
  · rw [normalisedTraceForm_apply, normalisedTraceForm_apply, hτ' g hg, mat_kron]
    have key : ((X.val)ᵀ * ((ρ g).val * mat v * (ρ (c * g * c)).valᵀ)).trace = (χ g : Ql p) * ((X.val)ᵀ * mat v).trace := by
      calc ((X.val)ᵀ * ((ρ g).val * mat v * (ρ (c * g * c)).valᵀ)).trace
          = (((X.val)ᵀ * (ρ g).val * mat v) * (ρ (c * g * c)).valᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = ((ρ (c * g * c)).valᵀ * ((X.val)ᵀ * (ρ g).val * mat v)).trace := Matrix.trace_mul_comm _ _
        _ = (((ρ g).valᵀ * X.val * (ρ (c * g * c)).val)ᵀ * mat v).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = (χ g : Ql p) * ((X.val)ᵀ * mat v).trace := by
          rw [hE g hg, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [key]
    ring

end SchurPolarization
end RegularReciprocity
end
end
