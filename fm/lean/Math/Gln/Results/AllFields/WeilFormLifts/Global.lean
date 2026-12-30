import Gln.Results.AllFields.WeilFormLifts.GlobalParameterTwisted
import Gln.Results.AllFields.Lifts.Main
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gr.Glob
open MainClauses.ArithmeticGeometry FunctorialLifts Lin
open Model (Has)
open CharactersWithLocalConditions (Fld Gal Qb)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)
open LocalLanglandsTheory (Datum inc)
open WeilDeligneTheory (WW ptV)
open Transfer (Grp)
open AllSums (Rep Given mat)
open AllSums.Core (mat_coe)
open FunctorialOperations (characterAt)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {𝒲 : Candidate} (W : 𝒲.IsWeil) {D : Datum} {pos : D.Z → ℝ} (g : Given D pos) {F : Type} [Field F] [NumberField F]
  {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} (C : Chart F E n)

omit [∀ i, NumberField (E i)] in
theorem exists_over {φ : Grp D C.k →* LGroup ℂ F E n} (h : ∀ z y, (φ z).right (C.J y) = C.J (D.gal z y)) {w : Grp D C.k →* WeilForm.Weil 𝒲 C.k} (t : ∀ z, 𝒲.gal (w z) = D.gal z) :
    ∃ Φ : Grp D C.k →* Form 𝒲 C.J E n, ∀ z, galois (Φ z) = φ z ∧ (Φ z).right = eqv 𝒲 C.lies (w z) := by
  have e (z) : gal (eqv 𝒲 C.lies (w z)) = (φ z).right := ((C.eq_gal_iff (WeilForm.toGal 𝒲 C.k (w z)) _).1 fun y => (h z y).trans (congrArg (fun γ => C.J (γ y)) (t z).symm)).symm
  refine ⟨.mk' (fun z => ⟨(φ z).left, eqv 𝒲 C.lies (w z)⟩) fun z z' => SemidirectProduct.ext ?_ ((congrArg _ (map_mul w z z')).trans (map_mul _ _ _)),
    fun z => ⟨SemidirectProduct.ext rfl (e z), rfl⟩⟩
  exact (congrArg SemidirectProduct.left (map_mul φ z z')).trans (congrArg (fun γ => (φ z).left * permute ℂ F E n γ (φ z').left) (e z).symm)

include L W g in
theorem global_chart (N : ∀ w, logNorm (eqv 𝒲 C.lies w) = WeilForm.logNorm w) (pu : St_pull) (key : St_key) : Global a rec 𝒲 C.J E n D C.σ := fun ψ iso => by
  choose A hA _ using fun i => LiftsAlongModels.has_of L (C.τ i) (iso i)
  have rk (i) := LiftsAlongModels.has_rank L (hA i)
  obtain ⟨S⟩ := (((BlockLifts.result.2.1 C.k s C.K C.le).2 A).1 n).2 rk
  have hf (j) : C.k ≤ C.K (S.p j) ∧ AutomorphicTensorProduct.Unit (S.f j) := ⟨C.le _, S.isSplitting.1 j⟩
  obtain ⟨φ₁, h₁⟩ := Transfer.Global.exists_global (Pairs.base g.2.2.1) (LocalLanglandsTheory.localGlobal.2 D g.2.2.1).1 hf
  let φ₀ : Grp D C.k →* LGroup ℂ F E n := C.Φ.toMonoidHom.comp (S.β.comp (twisted g S.x φ₁))
  have h₀ : IsGlobal C.J ψ φ₀ := .of_base L g
    (((continuous_reindex fun i => (C.emb i).symm).comp (continuous_base g S h₁)).congr fun z => (congrArg SemidirectProduct.left (C.Φ_eq _)).symm)
    (fun z y => (C.right _ y).trans (congrArg (fun γ => C.J (γ y)) (right_base g S h₁ z))) fun i =>
      let ⟨R, p, e⟩ := entry_base g S h₁ C.le i
      ⟨R, ⟨R, rfl, _, hA i, p⟩, fun z' z j => (e z' z j).trans (C.Φ_left ..).symm⟩
  refine ⟨⟨φ₀, h₀⟩, fun φ h => ⟨fun φ' => ⟨h.unique L g, h.conj L g⟩, fun m χ => ?_⟩⟩
  obtain ⟨b, one, c⟩ := h₀.unique L g h
  have last {Y} {ρ : Rep D C.k m} (p : AllSums.IsParameter Y ρ) {R} (T) (e : ∀ z, R z = T * ρ z * T⁻¹) : Has C.σ χ Y ↔ IsParameter C.σ R χ :=
    (parameter_iff g p).symm.trans ⟨fun q => (q.conj_iff L g _).2 ⟨T, e⟩, fun q => (q.conj_iff L g _).2 ⟨T⁻¹, fun z => by rw [e]; group⟩⟩
  refine ⟨fun r hol => ?_, fun w t => ?_⟩
  · have hol' := (C.holomorphic_iff r).1 hol
    obtain ⟨Y, -, y⟩ := (BlockLifts.result.2.2.1 C.k s C.K C.le A n).2 m _ hol' rk
    have p := galois_lift g hf S.x h₁ (ρ := ⟨r.comp φ₀, hol.1.comp (h₀.cont.prodMk (continuous_right g h₀.galois))⟩) ((LGroupGaloisRepresentations.algebraic C.k _ _ (fun _ => C.le _) _ m _).1
      (S.isBlockEmbedding.algebraic ((LGroupGaloisRepresentations.algebraic C.k s C.K C.le n m _).2 hol'))) ((y S Y).2 rfl) fun _ => rfl
    refine ((((FunctorialLifts.result a ε rec L F).2.2.2.2.2.2 s E n).2.2.1.2 C m r).2 ψ A S χ hol hA).trans
      (.trans ⟨fun ⟨_, q, l⟩ => (y S _).1 l ▸ q, fun q => ⟨Y, q, (y S Y).2 rfl⟩⟩ (last p (r b) fun z => ?_))
    rw [MonoidHom.comp_apply, c, map_mul, map_mul, map_inv]
    rfl
  obtain ⟨-, cN, aN, fN, -⟩ := (WeilForm.result.1.2 𝒲 W).2 C.k
  have norm (u : ℂ) : IsNorm u fun z => exp (u * WeilForm.logNorm (w z)) :=
    ⟨continuous_exp_mul u (cN.comp t.cont), fun z z' => by simp only [map_mul, aN, ofReal_add, mul_add, exp_add], fun p y d z σ j e =>
      let ⟨ι, i, v⟩ := t.fin p y
      (congrArg (fun x => exp (u * WeilForm.logNorm x)) (v ⟨σ, j⟩ d z e)).trans ((fN _ ((Pairs.base g.2.2.1).weil.max p y).1).2 ι i ⟨σ, j⟩ u)⟩
  have log (z) : WeilForm.logNorm (w z) = pos z := by
    have := congrFun (norm_eq g (norm 1)) z
    simp only [one_mul, ← ofReal_exp, ofReal_inj, Real.exp_eq_exp] at this
    exact this
  obtain ⟨Φ, e⟩ := exists_over C h.galois t.gal
  refine ⟨Φ, fun z => ⟨(e z).1, by rw [(e z).2]; rfl⟩, fun u => by simpa only [(e _).2, N] using norm u, fun r rep => ?_⟩
  obtain ⟨Φ₀, e₀⟩ := exists_over C h₀.galois t.gal
  obtain ⟨Φ₁, l₁, r₁⟩ := WeilForm.Core.exists_over φ₁ w fun z => Subtype.ext ((t.gal z).trans (h₁.galois z).symm)
  have val (z) : Φ₀ z = embed 𝒲 C S (WeilForm.twist S.x (Φ₁ z)) := by
    have r₁ : (Φ₁ z).right = w z := DFunLike.congr_fun r₁ z
    have l₁ : WeilForm.galois (Φ₁ z) = φ₁ z := DFunLike.congr_fun l₁ z
    refine SemidirectProduct.ext ((congrArg SemidirectProduct.left (e₀ z).1).trans (congrArg (fun x => (C.Φ (S.β x)).left) ?_)) ((e₀ z).2.trans (congrArg (eqv 𝒲 C.lies) r₁.symm))
    show FunctorialOperations.compact (φ₁ z) * FunctorialOperations.central S.x (pos z) = _
    rw [← log, ← r₁, ← l₁]
    exact SemidirectProduct.ext rfl (mul_one _)
  obtain ⟨Y, -, y, k⟩ := key a ε rec L 𝒲 W F s E n C ψ A S m r hA rep
  obtain ⟨-, T, nm⟩ := pu a ε rec L 𝒲 W F s E n C ψ A S m r hA rep
  have cont : Continuous fun z => ((Φ₀ z).left, (Φ₀ z).right) := (h₀.cont.congr fun z => (congrArg SemidirectProduct.left (e₀ z).1).symm).prodMk
    (((eqv 𝒲 C.lies).continuous.comp t.cont).congr fun z => (e₀ z).2.symm)
  have p := weil_lift g (ρ := ⟨r.comp Φ₀, (Continuous.comp rep.1 cont :)⟩) (Φ := Φ₁) ⟨l₁ ▸ h₁, r₁ ▸ t⟩ ((y Y).2 rfl)
    (Normal.semisimple T fun z => (nm (Φ₁ z)).imp fun M q => ⟨(congrArg (fun x => (r x).val * T.val) (val z)).trans q.1, q.2⟩) fun z => congrArg (fun x => (r x).val) (val z)
  refine (k χ).trans (last p (r (.inl b.left)) fun z => ?_)
  have i : galois (.inl b.left : Form 𝒲 C.J E n) = b := SemidirectProduct.ext rfl one.symm
  have j : galois (Φ z) = galois (.inl b.left * Φ₀ z * (.inl b.left)⁻¹) := by rw [map_mul, map_mul, map_inv, i, (e z).1, (e₀ z).1, c]
  rw [MonoidHom.comp_apply, show Φ z = .inl b.left * Φ₀ z * (.inl b.left)⁻¹ from SemidirectProduct.ext (congrArg SemidirectProduct.left j :)
    ((e z).2.trans ((e₀ z).2.symm.trans (eq_mul_inv_of_mul_eq ((mul_one _).trans (one_mul _).symm)))), map_mul, map_mul, map_inv]
  rfl

theorem _root_.SectionsAndComplements.Close.Gr.a_global : A_places → A_representations → St_chart → St_pull → St_key → A_global := fun _ _ ch pu key a ε rec L 𝒲 W F _ _ J s E _ _ _ n D d cp k _ σ h => by
  obtain ⟨pos, g⟩ := AllSums.given D d cp
  obtain ⟨N, K, _, le, τ, comm, Φ, right, left, -⟩ := (ch a ε rec L 𝒲 W F J s E n).2 k σ h
  exact global_chart L W g ⟨k, σ, J, h, K, le, τ, comm, Φ, right, left⟩ N pu key

end SectionsAndComplements.Close.Gr.Glob
