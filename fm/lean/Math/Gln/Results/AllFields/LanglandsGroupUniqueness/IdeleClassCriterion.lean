import Gln.Results.AllFields.WeilForm.LanglandsToWeilGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.Gr.Two.Tied
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace)
open MainClauses.ArithmeticGeometry.Transfer (Grp)
open MainClauses.ArithmeticGeometry.Transfer.Global (mem)
open WeilForm (Weil Values St_values Same IsFinMap IsInfMap IsRealMap)

variable {F : Candidate} {D : Datum}
variable {k : Fld} {w : Grp D k →* Weil F k} (V : St_values) (B : Base D) (M : Param.LocalMaps D k) (cont : Continuous w) (gal : ∀ z, F.gal (w z) = D.gal z)
  (cl : ∀ (K : Fld) [NumberField K] (z : Grp D k) (c : IdeleClass K), k ≤ K → D.H (inc K) z → Values D z c → (F.artin (inc K) (w z))⁻¹ = c)
include V B M cont gal cl

theorem tied_fin (S : ∀ w w' : Weil F k, Same w w' → F.gal w = 1 → w = w') (p x) :
    ∃ ι, IsFinMap (D.prime p x) ι ∧ ∀ (σ : WW k (D.prime p x)) c (z : Grp D k), z = D.loc p x σ c → w z = ι σ := by
  obtain ⟨mx, l, lc, le⟩ := M.1 p x
  have g (a) : F.gal (w (l a)) = a.1 := (gal _).trans (le a).2
  have art (y : Pt) (up : k ≤ y.k) (a : WW k (D.prime p x) × SU2) (σ : y.W) (hP : y.P = D.prime p x) (e : (a.1 : GQ) = σ) : (F.artin (inc y.k) (w (l a)))⁻¹ = atPlace y.v (weilReciprocityMap y σ) := by
    refine cl y.k (l a) _ up ((mem B _).2 ?_) fun ξ χ n R t c => ?_
    · rw [Subgroup.mem_comap, (le a).2, e]
      exact (Subgroup.closure_le _).2 (fun _ f => f.1) σ.2
    · have m : (a.1 : GQ) ∈ WW y.k (D.prime p x) := by
        rw [e, ← hP]
        exact σ.2
      exact (congrArg (fun z => (R z).trace) (le a).1).trans ((c.fin p x a.2 _ m).trans
        ((congrArg₂ (fun P τ => finiteParameterCharacter (isobaricOfHecke χ) P τ a.2) hP.symm e).trans (V.1 y ξ χ t σ a.2).symm))
  have kill (c) : w (l (1, c)) = w (l (1, 1)) := S _ _ ⟨(g _).trans (g (1, 1)).symm, fun K _ up _ => inv_injective
    ((art (ptP K inferInstance _ mx) up (1, c) 1 rfl rfl).trans (art (ptP K inferInstance _ mx) up (1, 1) 1 rfl rfl).symm)⟩ (g _)
  refine ⟨w.comp (l.comp (MonoidHom.inl _ _)), ⟨cont.comp_continuousOn (lc.comp (Continuous.prodMk_left 1).continuousOn fun _ m => m), fun σ => g (σ, 1),
    fun y σ σ' up hP e => art y up (σ, 1) σ' hP e⟩, fun σ c z e => ?_⟩
  obtain rfl : z = l (σ, 1) * l (1, c) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    exact Subtype.ext (e.trans (le (σ, c)).1.symm)
  rw [map_mul, kill, ← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, mul_one]
  rfl

theorem tied_inf (x) : ∃ ι, IsInfMap (D.e.comp (D.gal x : Qb →+* Qb)) ι ∧ (∀ u (z : Grp D k), z = x⁻¹ * D.ι u * x → w z = ι u) ∧
    ∀ z : Grp D k, z = x⁻¹ * D.j * x → IsRealMap (D.e.comp (D.gal x : Qb →+* Qb)) ι (w z) := by
  have one := (M.2.2.2 x).1
  have m (K : Fld) (u) : x⁻¹ * D.ι u * x ∈ (Gal K).comap D.gal := by
    rw [Subgroup.mem_comap, one]
    exact one_mem _
  let l : ℂˣ →* Grp D k := .mk' (fun u => ⟨_, m k u⟩) fun u v => Subtype.ext (by
    show x⁻¹ * D.ι (u * v) * x = x⁻¹ * D.ι u * x * (x⁻¹ * D.ι v * x)
    rw [map_mul]
    group)
  have emb (K : Fld) : along (D.e.comp (D.gal x : Qb →+* Qb)) 1 K = D.emb (inc K) x := RingHom.ext fun _ => rfl
  have I : IsInfMap (D.e.comp (D.gal x : Qb →+* Qb)) (w.comp l) := by
    refine ⟨cont.comp (((continuous_const.mul D.ι_cont).mul continuous_const).subtype_mk _), fun u => (gal _).trans (one u), fun K _ u up => ?_⟩
    obtain ⟨c, a, val⟩ := (V.2 K (D.emb (inc K) x)).1 u
    rw [emb, MonoidHom.comp_apply, cl K (l u) c up ((mem B _).2 (m K u)) fun ξ χ n R t c => (c.complex x u).trans (val ξ χ t).symm]
    exact a
  refine ⟨w.comp l, I, fun u z e => congrArg w (Subtype.ext e), fun z e => ⟨I, fun a => ?_, ?_, fun u u' c => ?_, fun K _ up r => ?_⟩⟩
  · refine .trans ?_ (D.j_gal (D.gal x a))
    rw [gal, e]
    refine congrArg D.e ?_
    show (D.gal x * D.gal (x⁻¹ * D.j * x)) a = (D.gal D.j * D.gal x) a
    rw [← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
  · refine (map_mul w z z).symm.trans (congrArg w (Subtype.ext ?_))
    show (z : D.Z) * z = x⁻¹ * D.ι (-1) * x
    rw [e, ← D.j_sq]
    group
  · refine (map_mul w z (l u)).symm.trans ((congrArg w (Subtype.ext ?_)).trans (map_mul w (l u') z))
    show (z : D.Z) * (x⁻¹ * D.ι u * x) = x⁻¹ * D.ι u' * x * z
    rw [e]
    calc _ = x⁻¹ * (D.j * D.ι u) * x := by group
      _ = _ := by rw [D.j_conj u u' c]; group
  · rw [emb] at r ⊢
    obtain ⟨c, a, val⟩ := (V.2 K (D.emb (inc K) x)).2 r
    have h := (B.weil.real K (inc K) x).2 r
    rw [cl K z c up (by rw [e]; exact h) fun ξ χ n R t c => (by rw [e, map_one, mul_one] : (R z).trace = _).trans ((c.real x 1 h).trans (val ξ χ t).symm)]
    exact a

end SectionsAndComplements.Close.Gr.Two.Tied
