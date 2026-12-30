import Gln.Results.AllFields.WeilForm.Ideles
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.DualParameters
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.ImageClosureGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.HeckeCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open BaseChangeAndInduction (UH)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)
open MainClauses.ArithmeticGeometry.Lift (U)
open MainClauses.ArithmeticGeometry.Transfer (Grp)
open MainClauses.ArithmeticGeometry.Transfer.Global (mem)

theorem exists_agree (H : Inputs) {K : Fld} [NumberField K] (ξ : IdeleClass K →ₜ* Circle) :
    ∃ χ π, Agree ξ χ ∧ GeneralLinearForms.MainStatements₂.Weil2.IsCharacter ξ π ∧ Dict.Same {π} (isobaricOfHecke χ) := by
  have C := H.more.free.weil.characters K
  obtain ⟨π, c, -⟩ := C.1 ξ
  obtain ⟨χ, u, s⟩ := Joint.exists_character (H.two.2.1.2 K) c.1
  obtain ⟨ξ', π', a, c', s'⟩ := exists_class (H.result.fields K).foundations u
  have e : π' = π := Multiset.singleton_inj.1 (((H.two.2.1.2 K).bijection.2 _ s.1).unique s' s)
  rw [e] at c'
  rw [(C.2 π c.1).unique c' c] at a
  exact ⟨χ, π, ⟨u, a⟩, c, s⟩

variable {F : Candidate} {D : Datum}

def Values (D : Datum) {K : Fld} [NumberField K] (z : D.Z) (c : IdeleClass K) : Prop :=
  ∀ (ξ : IdeleClass K →ₜ* Circle) χ n (R : D.Z → LocalLanglandsTheory.Mat n), Agree ξ χ → Compatible (isobaricOfHecke χ) D R → (R z).trace = ξ c

theorem class_eq (H : Inputs) {Λ θ q} (h : ∀ (K : Type) [Field K] [NumberField K], Λ.Laws K) (J : Param.Identifies Λ D θ) (Q : F.IsQuotient Λ q) (hD : D.IsLanglands)
    {K : Fld} [NumberField K] {z : D.Z} {c : IdeleClass K} (hz : D.H (inc K) z) (val : Values D z c) : (F.artin (inc K) (q (θ.symm z)))⁻¹ = c := by
  obtain ⟨z, rfl⟩ := θ.surjective z
  rw [θ.symm_apply_apply]
  have sep {c c' : IdeleClass K} (h : ∀ ξ : IdeleClass K →ₜ* Circle, (ξ c : ℂ) = ξ c') : c = c' := GeneralLinearForms.WeilForms.WeilFormLifts.sep GeneralLinearForms.WeilForms.s_hecke h
  refine sep fun ξ => ?_
  obtain ⟨χ, π, a, i, s⟩ := exists_agree H ξ
  obtain ⟨R, d, f⟩ := Param.exists_param J H.more.free.spectrum H.result.fields h {π}
  have e := (Q.characters z).2 K (inc K) ξ π i (Subgroup.mem_comap.2 (Subgroup.mem_iInf.2 fun a => by
    show F.gal (q z) (inc K a) = inc K a
    rw [(Q.characters z).1, ← J.gal]
    exact hz a))
  rw [← val ξ χ _ R a ((localGlobal.2 D hD).1 K _ _ R (f _ s)), d z ((J.H_iff z).1 hz), ← e, map_inv, Circle.coe_inv_eq_conj]

variable {k : Fld} {w : Grp D k →* Weil F k} (V : St_values) (B : Base D) (M : Param.LocalMaps D k) (cont : Continuous w) (gal : ∀ z, F.gal (w z) = D.gal z)
  (cl : ∀ (K : Fld) [NumberField K] (z : Grp D k) (c : IdeleClass K), D.H (inc K) z → Values D z c → (F.artin (inc K) (w z))⁻¹ = c)
include V B M cont gal cl

theorem tied_fin (S : ∀ w w' : Weil F k, Same w w' → F.gal w = 1 → w = w') (p x) :
    ∃ ι, IsFinMap (D.prime p x) ι ∧ ∀ (σ : WW k (D.prime p x)) c (z : Grp D k), z = D.loc p x σ c → w z = ι σ := by
  obtain ⟨mx, l, lc, le⟩ := M.1 p x
  have g (a) : F.gal (w (l a)) = a.1 := (gal _).trans (le a).2
  have art (y : Pt) (a : WW k (D.prime p x) × SU2) (σ : y.W) (hP : y.P = D.prime p x) (e : (a.1 : GQ) = σ) : (F.artin (inc y.k) (w (l a)))⁻¹ = atPlace y.v (weilReciprocityMap y σ) := by
    refine cl y.k (l a) _ ((mem B _).2 ?_) fun ξ χ n R t c => ?_
    · rw [Subgroup.mem_comap, (le a).2, e]
      exact (Subgroup.closure_le _).2 (fun _ f => f.1) σ.2
    · have m : (a.1 : GQ) ∈ WW y.k (D.prime p x) := by
        rw [e, ← hP]
        exact σ.2
      exact (congrArg (fun z => (R z).trace) (le a).1).trans ((c.fin p x a.2 _ m).trans
        ((congrArg₂ (fun P τ => finiteParameterCharacter (isobaricOfHecke χ) P τ a.2) hP.symm e).trans (V.1 y ξ χ t σ a.2).symm))
  have kill (c) : w (l (1, c)) = w (l (1, 1)) := S _ _ ⟨(g _).trans (g (1, 1)).symm, fun K _ _ _ => inv_injective
    ((art (ptP K inferInstance _ mx) (1, c) 1 rfl rfl).trans (art (ptP K inferInstance _ mx) (1, 1) 1 rfl rfl).symm)⟩ (g _)
  refine ⟨w.comp (l.comp (MonoidHom.inl _ _)), ⟨cont.comp_continuousOn (lc.comp (Continuous.prodMk_left 1).continuousOn fun _ m => m), fun σ => g (σ, 1),
    fun y σ σ' _ hP e => art y (σ, 1) σ' hP e⟩, fun σ c z e => ?_⟩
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
    refine ⟨cont.comp (((continuous_const.mul D.ι_cont).mul continuous_const).subtype_mk _), fun u => (gal _).trans (one u), fun K _ u _ => ?_⟩
    obtain ⟨c, a, val⟩ := (V.2 K (D.emb (inc K) x)).1 u
    rw [emb, MonoidHom.comp_apply, cl K (l u) c ((mem B _).2 (m K u)) fun ξ χ n R t c => (c.complex x u).trans (val ξ χ t).symm]
    exact a
  refine ⟨w.comp l, I, fun u z e => congrArg w (Subtype.ext e), fun z e => ⟨I, fun a => ?_, ?_, fun u u' c => ?_, fun K _ _ r => ?_⟩⟩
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
    rw [cl K z c (by rw [e]; exact h) fun ξ χ n R t c => (by rw [e, map_one, mul_one] : (R z).trace = _).trans ((c.real x 1 h).trans (val ξ χ t).symm)]
    exact a

omit V B M cont gal cl in
theorem langlandsGroupOverWeilGroup_of_inputs (H : Inputs) (V : St_values) (S : LocalWeilMapsAgree) : LanglandsGroupOverWeilGroup := fun F hF => by
  refine ⟨?_, fun Λ D θ q h J Q => ?_⟩
  · obtain ⟨Λ, D, θ, J, s, -, h, -⟩ := H.two.2.2.2
    obtain ⟨q, Q⟩ := s.weil.quotient F hF
    exact ⟨Λ, D, θ, q, fun K _ _ => (h K).1, J, Q⟩
  have hD := (((H.two.2.2.1 Λ).2 h).2 D θ J).1
  refine ⟨hD, fun k _ => ?_⟩
  have g (z) : F.gal (q (θ.symm z)) = D.gal z := (Q.characters _).1.trans ((J.gal _).symm.trans (congrArg _ (θ.apply_symm_apply z)))
  have m (z) : q (θ.symm z) ∈ (Gal k).comap F.gal.toMonoidHom ↔ z ∈ (Gal k).comap D.gal := Iff.of_eq (congrArg (· ∈ Gal k) (g z))
  let w : Grp D k →* Weil F k := .mk' (fun z => ⟨q (θ.symm z), (m _).2 z.2⟩) fun a b => Subtype.ext ((congrArg q (map_mul θ.symm a.1 b.1)).trans (map_mul ..))
  have c : Continuous w := (q.continuous.comp (θ.continuous_invFun.comp continuous_subtype_val)).subtype_mk _
  have M := (H.global.2.2 D hD k).localMaps
  have cl (K : Fld) [NumberField K] (z : Grp D k) (c : IdeleClass K) : D.H (inc K) z → Values D z c → (F.artin (inc K) (w z))⁻¹ = c := class_eq H h J Q hD
  refine ⟨w, fun _ => rfl, fun u => ?_, c, fun z => g z, tied_fin V (Pairs.base hD) M c (fun z => g z) cl (S F hF k).1, tied_inf V (Pairs.base hD) M c (fun z => g z) cl⟩
  obtain ⟨z, e⟩ := (Q.onto.comp θ.symm.surjective) u
  exact ⟨⟨z, (m z).1 (Eq.mpr (congrArg (· ∈ _) e) u.2)⟩, Subtype.ext e⟩

end SectionsAndComplements.Close.WeilForm
