import Gln.Results.AllFields.WeilForm.NormTwists
import Gln.Results.Clauses.AutomorphicForms.Functoriality.UnitaryTrickProducts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open MainClauses.ArithmeticGeometry.Lift (U)
open SemidirectProduct (rightHom inl inr)
open MainClauses.ArithmeticGeometry.FunctorialOperations (galoisPermuteComplexDual)
open MainClauses.ArithmeticGeometry.FunctorialOperations.Trick

section
variable {F : Candidate} {k : Fld} [NumberField k] {s m : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ}

theorem twist_zero (a : Form F k E n) : twist 0 a = ⟨incl a.left, a.right⟩ := by
  refine SemidirectProduct.ext (funext₂ fun i t => Units.ext ((twist_val 0 a i t).trans ?_)) rfl
  rw [Pi.zero_apply, ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  rfl

theorem twist_comm (x : Fin s → ℝ) {w : Weil F k} (g : F.gal w = 1) (c : ∀ w', w * w' = w' * w) (b : ComplexWeilForm F k E n) : twist x ⟨1, w⟩ * b = b * twist x ⟨1, w⟩ := by
  have o : galois (⟨1, w⟩ : Form F k E n) = 1 := SemidirectProduct.ext rfl (Subtype.ext g)
  have e : complexWeilFormToGalois (twist x ⟨1, w⟩ * b) = complexWeilFormToGalois (b * twist x ⟨1, w⟩) := by
    rw [map_mul complexWeilFormToGalois, map_mul complexWeilFormToGalois, galoisC_twist, o, map_one, one_mul, FunctorialOperations.central_comm]
  exact SemidirectProduct.ext (congrArg (·.left) e) (c b.right)

omit [NumberField k] in
theorem holomorphic_galoisC {r : FunctorialOperations.ComplexLGroup k E n →* GL (Fin m) ℂ} (h : FunctorialOperations.IsHolomorphic r) : IsHolomorphic (r.comp complexWeilFormToGalois : ComplexWeilForm F k E n →* _) := by
  have c : Continuous (toGal F k) := (F.gal.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨h.1.comp (continuous_fst.prodMk (c.comp continuous_snd)), fun p q => (h.2 p q).imp fun φ e a => ⟨(e a).1, .trans ?_ (e a).2⟩⟩
  exact congrArg (fun σ => (r ⟨a, σ⟩).val p q) (map_one (toGal F k))

variable [∀ i, NumberField (E i)]

theorem unitaryTrick (r₀ : Form F k E n →* U m) (c : IsContinuous r₀) :
    ∃! r : ComplexWeilForm F k E n →* GL (Fin m) ℂ, IsHolomorphic r ∧ ∀ a, r (twist 0 a) = Unitary.toUnits (r₀ a) := by
  simp only [twist_zero]
  have : IsTopologicalRing ℂ := NonUnitalSeminormedRing.toIsTopologicalRing
  let r₁ : Form F k E n →* GL (Fin m) ℂ := Unitary.toUnits.comp r₀
  obtain ⟨R, cR, hol, e⟩ := extend (τ := fun i => Emb k (E i)) (n := n) ((Units.coeHom _).comp (r₁.comp inl))
    (continuous_subtype_val.comp (c.comp (continuous_id.prodMk continuous_const)))
  have e' (u) : R.toHomUnits (incl u) = r₁ (inl u) := Units.ext (e u)
  have cj (σ : Weil F k) : R.toHomUnits.comp ((galoisPermuteComplexDual k E n).comp (toGal F k) σ).toMonoidHom = (MulAut.conj ((r₁.comp inr) σ)).toMonoidHom.comp R.toHomUnits := by
    refine MonoidHom.ext fun a => Units.ext ?_
    refine IsHolomorphicAlongEntireCurves.unique (F := fun a => R (galoisPermuteComplexDual k E n (toGal F k σ) a)) (fun γ d => hol.ent (fun z => galoisPermuteComplexDual k E n (toGal F k σ) (γ z)) fun i t => d i _)
      (hol.ent.mul (r₁ (inr σ)).val (r₁ (inr σ))⁻¹.val) (fun u => ?_) a
    refine (e (permute k E n (toGal F k σ) u)).trans ?_
    show (r₁ (inl ((permute k E n).comp (toGal F k) σ u))).val = _
    rw [SemidirectProduct.inl_aut, map_mul, map_mul, map_inv, map_inv, Units.val_mul, Units.val_mul, ← e']
    rfl
  refine ⟨SemidirectProduct.lift R.toHomUnits (r₁.comp inr) cj, ⟨⟨?_, fun p q => ?_⟩, fun a => ?_⟩, fun r h => ?_⟩
  · exact ((continuous_toHomUnits cR).comp continuous_fst).mul (continuous_toUnits.comp (c.comp (continuous_const.prodMk continuous_snd)))
  · refine (hol p q).imp fun φ h a => ⟨(h a).1, .trans ?_ (h a).2⟩
    exact congrArg (fun g : GL (Fin m) ℂ => g.val p q) (SemidirectProduct.lift_inl _ _ cj a)
  · show R.toHomUnits (incl a.left) * r₁ (inr a.right) = r₁ a
    rw [e', ← map_mul, SemidirectProduct.inl_left_mul_inr_right]
  · refine SemidirectProduct.hom_ext ?_ ?_
    · rw [SemidirectProduct.lift_comp_inl]
      refine MonoidHom.ext fun a => Units.ext ?_
      exact (IsHolomorphicInEntries.ent (F := fun a => (r ⟨a, 1⟩).val) h.1.2).unique hol.ent (fun u => (congrArg Units.val (h.2 (inl u))).trans (e u).symm) a
    · rw [SemidirectProduct.lift_comp_inr]
      refine MonoidHom.ext fun σ => .trans (congrArg r ?_) (h.2 (inr σ))
      exact SemidirectProduct.ext (map_one FunctorialOperations.Trick.incl).symm rfl
end

theorem eq_of_exp {a b : ℝ} {d : ℤ} (h : exp ((1 : ℝ) * a) = exp (d * b * (1 : ℝ))) : (a : ℂ) = d * b := by
  have : Real.exp a = Real.exp (d * b) := ofReal_injective (by
    rw [ofReal_exp, ofReal_exp, ofReal_mul, ofReal_intCast]
    simpa only [ofReal_one, one_mul, mul_one] using h)
  rw [Real.exp_injective this, ofReal_mul, ofReal_intCast]

theorem twist_local (N : St_norm) {F : Candidate} (hF : F.IsWeil) {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)}
    (x : Fin s → ℝ) (l : Parameters F k f) : (∀ v g, complexWeilFormToGalois (twist x (l.fin v g)) = FunctorialOperations.normTwistFinite x l.toGalois v g) ∧
    (∀ w u, complexWeilFormToGalois (twist x (l.inf w u)) = FunctorialOperations.normTwistComplex x l.toGalois w u) ∧ ∀ w u, complexWeilFormToGalois (twist x (l.J w * l.inf w.1 u)) = FunctorialOperations.normTwistReal x l.toGalois w u := by
  refine ⟨fun v g => ?_, fun w u => ?_, fun w u => ?_⟩
  · rw [galoisC_twist, eq_of_exp (((l.isFin v).norm N hF (ptV k v).max g (1 : ℝ)).trans (FunctorialOperations.exp_deg (ptV k v) _ 1).symm)]
    rfl
  · rw [galoisC_twist, (l.isInf w).norm N hF]
    rfl
  · rw [galoisC_twist, (l.isReal w).norm N hF, map_mul galois, FunctorialOperations.twistR_eq]
    rfl

theorem complexLifts (H : Inputs) (N : St_norm) (P : St_pieces) (K : St_core) (T : St_twist) (G : GrandRiemann) : ComplexLifts := fun F hF k _ s E _ f hf => by
  obtain ⟨-, ⟨l⟩, un, -⟩ := K F hF k s E f hf
  obtain ⟨tw, sum⟩ := T F hF k s E f hf
  have lift (m) (r : L F k f →* U m) (c : IsContinuous r) : ∃ Y, IsLift (fun a => (r a).val) Y ∧ AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m := by
    obtain ⟨-, Y, -, -, -, -, -, -, -, -, -, -, -, u, n, -, -, -, -, -, a⟩ := (G F hF k s E f hf).2.2.1 m r c
    exact ⟨Y, (a Y).2 rfl, u, n⟩
  refine ⟨fun m => unitaryTrick, fun x => ?_⟩
  have pieces (m) (r : LC F k f →* GL (Fin m) ℂ) (c : IsContinuous r) :=
    P F hF k s E _ m (r.comp (.mk' (twist x) (tw x).1)) (c.comp ((tw x).2.prodMk continuous_snd))
  have ex (m) (r : LC F k f →* GL (Fin m) ℂ) (c : IsContinuous r) : ∃ Y, AutomorphicTensorProduct.rank Y = m ∧ ∀ Y', IsLift (fun a => (r (twist x a)).val) Y' ↔ Y' = Y := by
    obtain ⟨c, d, y, t, ct, hd, e⟩ := (pieces m r c).1
    choose X a _ n using fun j => lift _ (t j) (ct j)
    have b := sum m c d y (fun a => (r (twist x a)).val) _ X a e
    refine ⟨_, ?_, fun Y' => ⟨fun h => un _ _ _ _ h b, fun h => h ▸ b⟩⟩
    rw [FunctorialOperations.rank_sum, ← hd]
    exact Finset.sum_congr rfl fun j _ => (FunctorialOperations.rank_twist ..).trans (n j)
  refine ⟨(tw x).1, (tw x).2, twist_local N hF x, fun m r c => ?_, fun m r h => ⟨holomorphic_galoisC h, fun Z => ?_⟩⟩
  · obtain ⟨Y, n, a⟩ := ex m r c
    refine ⟨Y, n, a, fun i => (pieces m r c).2 i.1 fun w g z => FunctorialOperations.schur i _ fun b => ?_, fun r₀ y ⟨c₀, M, e⟩ => ?_⟩
    · show (r (twist x ⟨1, w⟩)).val * _ = _ * (r (twist x ⟨1, w⟩)).val
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, twist_comm x g z]
    · obtain ⟨Y₀, a₀, u, -⟩ := lift m r₀ c₀
      obtain rfl : Y = Y₀.map (normTwist y) := by
        refine ((a _).1 (sum m 1 (fun _ => m) (fun _ => y) _ _ (fun _ => Y₀) (fun _ => a₀) fun b => ?_)).symm.trans (Fin.sum_univ_one _)
        rw [Fin.sum_univ_one, ← smul_eq_mul, ← trace_smul, ← e, Units.val_mul, Units.val_mul, trace_units_conj']
      exact ⟨Y₀, a₀, rfl, (H.grand.2.2.2.1 k Y₀ u).2.2.2 y⟩
  · obtain ⟨Y, -, a⟩ := ex m (r.comp complexWeilFormToGalois) (holomorphic_galoisC h).1
    obtain ⟨Y', b, b'⟩ := (((H.complex k s E f hf).2.2.2 x).2 m r h).1
    obtain rfl : Y = Y' := FunctorialOperations.eq_of_characterAt fun v σ p c => (((a Y).2 rfl).fin _ (l.fin v) (⟨σ, p⟩, c) (ptV k v).max (l.isFin v)).symm.trans
      ((congrArg (fun g => (r g).val.trace) ((twist_local N hF x l).1 v (⟨σ, p⟩, c))).trans ((b l.toGalois).1 v (⟨σ, p⟩, c)))
    exact (a Z).trans ⟨fun z => z ▸ b, b' Z⟩

end SectionsAndComplements.Close.WeilForm
