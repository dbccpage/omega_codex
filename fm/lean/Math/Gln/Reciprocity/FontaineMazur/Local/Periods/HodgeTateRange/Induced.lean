import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic
import Gln.ForMathlib.RepresentationTheory.Reductivity.Theorems

noncomputable section

open Matrix FontaineMazurTheory.Character FontaineMazurTheory.Character.Linear Science.ChevalleyTensorSemisimple

namespace FontaineMazurTheory.Local.Periods.Range

variable {k A A' V W n : Type} [Field k] [Group A] [Group A'] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [Fintype n] [DecidableEq n]

@[simp] theorem ofMatrix_apply_eq (ρ : A →* Matrix n n k) (a : A) (v : n → k) : ofMatrix ρ a v = ρ a *ᵥ v := rfl

theorem character_ofMatrix (ρ : A →* Matrix n n k) : (ofMatrix ρ).character = fun a => (ρ a).trace :=
  funext fun a => Matrix.trace_toLin'_eq (ρ a)

section

variable {ρ : Representation k A V} {U : Submodule k V}

variable (ρ U) in
def IsMinimal : Prop := Minimal (fun U : Submodule k V => (∀ g, U ≤ U.comap (ρ g)) ∧ U ≠ ⊥) U

theorem IsMinimal.isSimple (h : IsMinimal ρ U) : IsSimple (ρ.subrepresentation U h.1.1) := fun X st => by
  have inj := Submodule.map_injective_of_injective U.injective_subtype
  refine or_iff_not_imp_left.2 fun ne => inj ?_
  rw [Submodule.map_subtype_top]
  refine Minimal.eq_of_le h ⟨?_, by simpa using inj.ne ne⟩ (U.map_subtype_le X)
  rintro g _ ⟨v, hv, rfl⟩
  exact ⟨_, st g v hv, rfl⟩

theorem semisimple_of_isSimple (h : IsSimple ρ) : ρ.IsSemisimpleRepresentation := semisimple_iff.2 fun U st => by
  obtain rfl | rfl := h U st
  · exact ⟨⊤, by simp, isCompl_bot_top⟩
  · exact ⟨⊥, by simp, isCompl_top_bot⟩

theorem semisimple_of_equiv {ρ' : Representation k A' W} (ss : ρ.IsSemisimpleRepresentation) (e : V ≃ₗ[k] W)
    {f : A' → A} (onto : f.Surjective) (c : A' →* k) (h : ∀ a v, ρ' a (e v) = c a • e (ρ (f a) v)) :
    ρ'.IsSemisimpleRepresentation := semisimple_iff.2 fun U st => by
  obtain ⟨U', st', compl⟩ := semisimple_iff.1 ss ((Submodule.orderIsoMapComap e).symm U) <|
    onto.forall.2 fun a v hv => (U.smul_mem_iff ((Group.isUnit a).map c).ne_zero).1 (h a v ▸ st a _ hv)
  refine ⟨Submodule.orderIsoMapComap e U', ?_, by
    simpa only [OrderIso.apply_symm_apply] using (Submodule.orderIsoMapComap e).isCompl compl⟩
  rintro a _ ⟨v, hv, rfl⟩
  exact ⟨c a • ρ (f a) v, U'.smul_mem _ (st' _ v hv), by simp [h]⟩

variable [FiniteDimensional k V]

theorem exists_isMinimal (st : ∀ g, U ≤ U.comap (ρ g)) (ne : U ≠ ⊥) : ∃ U' ≤ U, IsMinimal ρ U' :=
  exists_minimal_le_of_wellFoundedLT _ U ⟨st, ne⟩

theorem semisimple_induction (ss : ρ.IsSemisimpleRepresentation) {P : V → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (mem : ∀ U, IsMinimal ρ U → ∀ x ∈ U, P x) (x : V) : P x := by
  let X := ⨆ U : {U // IsMinimal ρ U}, U.1
  have le {U} (h : IsMinimal ρ U) : U ≤ X := le_iSup (fun U : {U // IsMinimal ρ U} => U.1) ⟨U, h⟩
  obtain ⟨Y, st, compl⟩ := semisimple_iff.1 ss X fun g =>
    show X ≤ X.comap (ρ g) from iSup_le fun U => (U.2.1.1 g).trans (Submodule.comap_mono (le U.2))
  obtain rfl : Y = ⊥ := by
    by_contra ne
    obtain ⟨U, hU, min⟩ := exists_isMinimal (ρ := ρ) st ne
    exact min.1.2 (le_bot_iff.1 (compl.disjoint (le min) hU))
  have : x ∈ X := by rw [eq_top_of_isCompl_bot compl]; trivial
  exact Submodule.iSup_induction _ (motive := P) this (fun U => mem U.1 U.2) zero add

variable (ρ) in
theorem isTrace_character : IsTrace ⊤ ρ.character :=
  ⟨by simp, _, ((LinearMap.toMatrixAlgEquiv (Module.finBasis k V)).toMonoidHom.comp ρ).comp (Subgroup.subtype _),
    fun h => LinearMap.trace_eq_matrix_trace k (Module.finBasis k V) (ρ h)⟩

theorem isSummand_character (st : ∀ g, U ≤ U.comap (ρ g)) :
    IsSummand ⊤ (ρ.subrepresentation U st).character ρ.character := by
  refine ⟨isTrace_character _, ?_⟩
  convert isTrace_character (ρ.quotient U st)
  ext g
  simp [character_eq_add ρ U st]

end

variable {H : Subgroup A} (ρ : H →* Matrix n n k) {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → A}
  (hx : IsTransversal H ⊤ x)

def up : A →* Matrix (ι × n) (ι × n) k := (inducedMatrix ρ hx).comp Subgroup.topEquiv.symm.toMonoidHom

theorem up_apply (g : A) (p q : ι × n) : up ρ hx g p q = Linear.extend ρ ((x p.1)⁻¹ * g * x q.1) p.2 q.2 := rfl

variable (x) in
def value (y : A) : Matrix n (ι × n) k := .of fun a q => Linear.extend ρ (y * x q.1) a q.2

theorem value_mul_up (y g : A) : value ρ x y * up ρ hx g = value ρ x (y * g) := by
  ext a q
  simpa [value, up_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, mul_assoc] using
    congr($(sum_extend_mul ρ hx y (Subgroup.mem_top (g * x q.1))) a q.2)

theorem value_one_mul (h : H) : value ρ x 1 * up ρ hx h = ρ h * value ρ x 1 := by
  ext a q
  simp [value_mul_up, Matrix.mul_apply (M := ρ h)]
  simp [value, Linear.extend_mul ρ (.inl h.2), Matrix.mul_apply]

theorem IsMinimal.exists_onto {U : Submodule k (n → k)} (h : IsMinimal (ofMatrix ρ) U) :
    ∃ X, IsMinimal (ofMatrix (up ρ hx)) X ∧ U ≤ X.map (value ρ x 1).mulVecLin := by
  obtain ⟨v, hv, ne⟩ := U.ne_bot_iff.1 h.1.2
  have e y : (value ρ x y *ᵥ fun q => (Linear.extend ρ (x q.1)⁻¹ *ᵥ v) q.2) = Linear.extend ρ y *ᵥ v := by
    have := sum_extend_mul ρ hx y (Subgroup.mem_top 1)
    simp only [mul_one] at this
    ext a
    simp only [← this, Matrix.sum_mulVec, ← mulVec_mulVec, Finset.sum_apply]
    exact Fintype.sum_prod_type _
  obtain ⟨X, le, min⟩ := exists_isMinimal (ρ := ofMatrix (up ρ hx)) (U := ⨅ y, U.comap (value ρ x y).mulVecLin)
    (fun g F hF => by simp_all [value_mul_up]) <| (Submodule.ne_bot_iff _).2
    ⟨fun q => (Linear.extend ρ (x q.1)⁻¹ *ᵥ v) q.2, (Submodule.mem_iInf _).2 fun y => by
      rw [Submodule.mem_comap, mulVecLin_apply, e, Linear.extend]
      split_ifs
      exacts [h.1.1 _ hv, by simp], fun zero => ne (by simpa [zero] using (e 1).symm)⟩
  refine ⟨X, min, h.2 ⟨?_, fun zero => min.1.2 (X.eq_bot_iff.2 fun F hF => funext fun p => ?_)⟩
    (Submodule.map_le_iff_le_comap.2 (le.trans (iInf_le _ 1)))⟩
  · rintro g _ ⟨F, hF, rfl⟩
    exact ⟨_, min.1.1 g hF, by simp [value_one_mul]⟩
  · have : value ρ x 1 *ᵥ up ρ hx (x p.1)⁻¹ *ᵥ F = 0 := zero.le ⟨_, min.1.1 (x p.1)⁻¹ hF, rfl⟩
    rw [mulVec_mulVec, value_mul_up, one_mul, ← mul_one (x p.1)⁻¹] at this
    simpa using show (up ρ hx 1 *ᵥ F) p = 0 from congrFun this p.2

end FontaineMazurTheory.Local.Periods.Range
