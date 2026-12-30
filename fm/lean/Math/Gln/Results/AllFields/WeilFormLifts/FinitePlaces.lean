import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.AllFields.WeilFormLifts.FinitePlacesModel
import Gln.Results.AllFields.WeilForm.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts FunctorialLifts.FinitePlaceParameters
open FunctorialOperations (su2ToGL2 IsAlgebraic)
open LocalLanglandsTheory (SU2)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open WeilDeligneDictionary (ptOf)
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (nrm)
open CharactersWithLocalConditions (Qb)
open AutomorphicRepresentationsGL (plE)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open WeilForm (complexWeilFormToGalois twist)

namespace AtFinite
variable {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}

theorem ones {G : Type} [Group G] (x : G) : x = 1 * (1 * x) * 1⁻¹ := by group
theorem back {G : Type} [Group G] (x y : G) : x = y * (y⁻¹ * x * y⁻¹⁻¹) * y⁻¹ := by group

omit [NumberField F] [∀ i, NumberField (E i)] in
theorem galois_mk {J : Qb ≃+* AlgebraicClosure F} {x : LGroup ℂ F E n} {w : Weil 𝒲 J} (h : x.right = gal w) : galois (⟨x.left, w⟩ : Form 𝒲 J E n) = x := SemidirectProduct.ext rfl h.symm

omit [∀ i, NumberField (E i)] in
theorem galois_embed (C : Chart F E n) {A : ∀ i, AutomorphicTensorProduct.Isob (C.K i)} (S : BlockLifts.Splitting C.k A n) (b) : galois (embed 𝒲 C S b) = C.Φ (S.β (complexWeilFormToGalois b)) := by
  have e : (C.Φ (S.β (complexWeilFormToGalois b))).right = gal (eqv 𝒲 C.lies b.right) := (C.Φ_right _).trans (congrArg C.gal (S.isBlockEmbedding.choose_spec _).1)
  rw [embed, MonoidHom.mk'_apply]
  exact galois_mk e

variable {J : Qb ≃+* AlgebraicClosure F} {ψ : ∀ i, Fam (E i) (n i)} {v : Pl F} {ι : AlgebraicClosure F →+* (lf v).Kb} {Λ : (lf v).W × SU2 →* LGroup ℂ F E n}
  {a : ∀ i, Emb F (E i) → GL (Fin 2) ℂ →* GL (Fin (n i)) ℂ}

theorem lift {l N} (P : FinitePlaceParameters.Places E ι) (B : Built ψ ι Λ a l N) {m : ℕ} {r : Form 𝒲 J E n →* GL (Fin m) ℂ}
    (hr : ∀ p q, (fun b : Dual ℂ F E n => (r ⟨b, 1⟩).val p q) ∈ Algebra.adjoin ℂ {φ | ∃ i t c d, (φ = fun b : Dual ℂ F E n => (b i t).val c d) ∨ φ = fun b => (b i t)⁻¹.val c d})
    {μ : (lf v).W →* Weil 𝒲 J} (hμ : ∀ w z, ι (gal (μ w) z) = w.1.1 (ι z)) {V : LocalCorrespondence.WD (lf v) m}
    (j : IsJacobsonMorozovForm (nrm (1 / 2)) V.ρ V.N fun p => r ⟨(Λ p).left, μ p.1⟩) {l' N'} (h : IsFin ψ v ι l' N') : ∃ X : GL (Fin m) ℂ, (∀ w, V.ρ w * X.val = X.val * (r ⟨(l' w).left, μ w⟩).val) ∧
      ∀ (c : ℂ) (b : Dual ℂ F E n), (∀ i t, (b i t).val = NormedSpace.exp (c • N' i t)) → NormedSpace.exp (c • V.N) * X.val = X.val * (r ⟨b, 1⟩).val := by
  let I : GL (Fin 2) ℂ →* Form 𝒲 J E n :=
    .mk' (fun c => ⟨fun i t => a i t c, 1⟩) fun c d => SemidirectProduct.ext (funext₂ fun i t => map_mul (a i t) c d) (mul_one _).symm
  have alg : IsAlgebraic (r.comp I) := fun p q => by
    refine Algebra.adjoin_induction (p := fun f _ => (fun c => f fun i t => a i t c) ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin 2)) ?_ SatoTateMaximalCompact.ZariskiClosure.const_mem
      (fun _ _ _ _ => SatoTateMaximalCompact.ZariskiClosure.add_mem') (fun _ _ _ _ => SatoTateMaximalCompact.ZariskiClosure.mul_mem') (hr p q)
    rintro _ ⟨i, t, b, c, rfl | rfl⟩
    · exact B.alg i t b c
    · simpa only [map_inv] using SatoTateMaximalCompact.ZariskiClosure.inv _ (B.alg i t b c)
  obtain ⟨⟨g, _⟩, rfl, hl, hN⟩ := unique P B.isFin h
  obtain ⟨-, X, hX⟩ := j
  obtain ⟨p, q⟩ := hX _ alg fun c => congrArg r (SemidirectProduct.ext (congrArg SemidirectProduct.left (B.su c) :) (map_one μ).symm)
  let G : Form 𝒲 J E n := ⟨g, 1⟩
  refine ⟨X * (r G)⁻¹, fun w => ?_, fun c b hb => ?_⟩
  · have up : galois (⟨(Λ (w, 1)).left, μ w⟩ : Form 𝒲 J E n) = Λ (w, 1) := SemidirectProduct.ext rfl (AlgEquiv.ext fun z => ι.injective
      ((hμ w z).trans ((B.isFin.galois w z).symm.trans (congrArg (fun b : LGroup ℂ F E n => ι (b.right z)) (B.eq w) :))))
    have e' : l' w = galois (G * (I (dg (half _ w)) * ⟨(Λ (w, 1)).left, μ w⟩) * G⁻¹) := by
      rw [map_mul, map_mul, map_mul, map_inv, up, hl, B.eq]
      rfl
    have e : ⟨(l' w).left, μ w⟩ = G * (I (dg (half _ w)) * ⟨(Λ (w, 1)).left, μ w⟩) * G⁻¹ :=
      SemidirectProduct.ext (congrArg SemidirectProduct.left e' :) (ones (μ w))
    rw [e, map_mul, map_mul, map_inv]
    refine shift ?_
    rw [map_mul]
    exact p w _ rfl
  · have e : ⟨b, 1⟩ = G * I (un c) * G⁻¹ := eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext₂ fun i t => Units.ext (by
      show (b i t).val * (g i t).val = (g i t).val * (a i t (un c)).val
      rw [hb, B.exp]
      exact exp_comm (hN i t) c)) rfl)
    rw [e, map_mul, map_mul, map_inv]
    exact shift (q c)
end AtFinite
open AtFinite

theorem s_fin (_ : St_chart) (fm : St_finMap) (pu : St_pull) (al : St_alg) : St_fin := fun a ε rec L 𝒲 W F _ _ s E _ _ _ n C ψ A S m r H hr χ Y hY li v ι l' N' μ o h hμ => by
  obtain ⟨l⟩ := parameters C S
  obtain ⟨θ, g, Λ, ⟨c, ι₀, pr, alg, hg, eq⟩, hΛ, dg, P, ⟨_, l₁, N₁, B⟩, j⟩ := AtFinite.bridge C S l H o
  have no := WeilForm.s_norm WeilForm.inputs
  obtain ⟨y₀, rfl⟩ := (no 𝒲 W C.k).1 g
  obtain ⟨cj, two⟩ := fm a ε rec L 𝒲 W F C.J v
  let y := eqv 𝒲 C.lies y₀
  let μ₁ := (MulAut.conj y⁻¹).toMonoidHom.comp μ
  let μ₀ : WeilDeligneTheory.WW C.k (ptOf C.σ v).P →* WeilForm.Weil 𝒲 C.k := (eqv 𝒲 C.lies).symm.toMulEquiv.toMonoidHom.comp (μ₁.comp θ.symm.toMonoidHom)
  have e₀ (w) : μ₁ w = eqv 𝒲 C.lies (μ₀ (θ w)) := (congrArg μ₁ (θ.symm_apply_apply w)).symm.trans ((eqv 𝒲 C.lies).apply_symm_apply _).symm
  have f₀ : WeilForm.IsFinMap _ μ₀ := (two C.k C.σ C.lies c ι₀ pr θ alg eq dg μ₀ μ₁ e₀).2 (cj ι _ μ y⁻¹ (fun z => (hg _).trans (congrArg ι
    ((y.2 _).symm.trans ((congrArg (gal y) (C.J.apply_symm_apply _)).trans ((gal y).apply_symm_apply z))))) hμ)
  obtain ⟨l₀, e₁, e₂⟩ := WeilForm.Core.exists_over (l.fin (plE C.σ v)) (μ₀.comp (MonoidHom.fst _ _)) fun p => Subtype.ext ((f₀.gal p.1).trans (l.isFin _ p).1.symm)
  replace e₂ (p) : (l₀ p).right = μ₀ p.1 := DFunLike.congr_fun e₂ p
  have f : WeilForm.IsFin (f := S.f) (ptOf C.σ v).P l₀ := ⟨(congrArg (Lift.IsFin C.k S.f _) e₁).mpr (l.isFin _), μ₀, f₀, e₂⟩
  have tw (p) : complexWeilFormToGalois (twist S.x (l₀ p)) = FunctorialOperations.normTwistFinite S.x l (plE C.σ v) p := by
    rw [WeilForm.galoisC_twist, WeilForm.eq_of_exp ((f.norm no W (ptOf C.σ v).max p (1 : ℝ)).trans (FunctorialOperations.exp_deg (ptOf C.σ v) _ 1).symm),
      show WeilForm.galois (l₀ p) = _ from DFunLike.congr_fun e₁ p]
    rfl
  obtain ⟨-, T, hT⟩ := pu a ε rec L 𝒲 W F s E n C ψ A S m r H hr
  have ss : IsSemisimple ((r.comp (embed 𝒲 C S)).comp ((MonoidHom.mk' (twist S.x) (WeilForm.twist_mul S.x (no 𝒲 W C.k).2.2.1)).comp l₀)) := Normal.semisimple T fun p => hT (l₀ p)
  let b : Form 𝒲 C.J E n := ⟨1, y⟩
  have j' := j m (χ.fin v) _ _ (hY.1 v) (semisimple_conj (r b) ss) fun p =>
    (trace_units_conj (r b) _).trans ((li.fin _ l₀ p (ptOf C.σ v).max f).trans (FunctorialOperations.characterAt_ptV Y _ _ _))
  refine AtFinite.lift P B (al a ε rec L 𝒲 W F C.J s E n m r hr).1 hμ.galois ((congrArg (IsJacobsonMorozovForm _ _ _) (funext fun p => ?_)).mpr j') h
  have e' : Λ p = galois (b * embed 𝒲 C S (twist S.x (l₀ (θ p.1, p.2))) * b⁻¹) := by
    rw [hΛ, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, galois_embed, tw, C.Φ_eq ⟨1, _⟩]
    rfl
  have e : ⟨(Λ p).left, μ p.1⟩ = b * embed 𝒲 C S (twist S.x (l₀ (θ p.1, p.2))) * b⁻¹ := SemidirectProduct.ext (congrArg SemidirectProduct.left e' :) (by
    show μ p.1 = y * eqv 𝒲 C.lies (l₀ (θ p.1, p.2)).right * y⁻¹
    rw [e₂, ← e₀]
    exact back (μ p.1) y)
  rw [e, map_mul, map_mul, map_inv]
  rfl

end SectionsAndComplements.Close.Gr
