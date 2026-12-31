import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts FunctorialLifts.FinitePlaceParameters
open FunctorialOperations (su2ToGL2 IsAlgebraic st_alg)
open LocalLanglandsTheory (SU2)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open WeilDeligneDictionary (ptOf)
open LocalCorrespondence (lf)
open CharactersWithLocalConditions (Gal mem_Gal)
open AutomorphicRepresentationsGL (plE)
open WeilDeligneTheory (weil)

namespace CoreFin
variable {F : Type} [Field F] [NumberField F] {s s' : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]
  [∀ j, Field (E' j)] [∀ j, NumberField (E' j)] [∀ j, Algebra F (E' j)] {n : Fin s → ℕ} {n' : Fin s' → ℕ}
  {ψ : ∀ i, Fam (E i) (n i)} {φ : ∀ j, Fam (E' j) (n' j)} {v : Pl F} {ι : AlgebraicClosure F →+* (lf v).Kb}

theorem built (C : Chart F E n) {A : ∀ i, AutomorphicTensorProduct.Isob (C.K i)} (S : BlockLifts.Splitting C.k A n) (l : Lift.Parameters C.k S.f) (H : ∀ i, Has (C.τ i) (ψ i) (A i)) (P : Places E ι)
    {c ι₀} (h : LocalCorrespondence.Pre (lf v) (ptOf C.σ v) c ι₀) (g : Gal C.k) (hg : ∀ z, ι₀ z = ι (C.J (g.1 z))) : ∃ Λ : (lf v).W × SU2 →* LGroup ℂ F E n,
      (∀ p, Λ p = C.Φ (⟨1, g⟩ * S.β (FunctorialOperations.normTwistFinite S.x l (plE C.σ v) ((h.toModel₂ LocalCorrespondence.Fin0.dw3).θ p.1, p.2)) * (⟨1, g⟩ : FunctorialOperations.ComplexLGroup C.k C.K n)⁻¹)) ∧ ∃ a l N, Built ψ ι Λ a l N := by
  let M := h.toModel₂ LocalCorrespondence.Fin0.dw3
  let b : FunctorialOperations.ComplexLGroup C.k C.K n := ⟨1, g⟩
  refine ⟨C.Φ.toMonoidHom.comp ((MulAut.conj b).toMonoidHom.comp ((S.β.comp (BlockLifts.twisted S l (plE C.σ v))).comp (M.θ.toMonoidHom.prodMap (.id _)))), fun _ => rfl,
    build P (fun i t u e th => ?_) fun p => C.J.surjective.forall.2 fun z => (congrArg ι (C.right _ z)).trans ?_⟩
  · obtain ⟨c', ι', h', ext', alg'⟩ := pre (C.τ i) u
    obtain ⟨s', hs⟩ := LocalCorrespondence.emb (lf u) (e.up ι₀) ι'
    obtain ⟨u₀, rfl⟩ := inv_surjective s'
    replace hs (z) : e.b (ι₀ z) = ι' (u₀⁻¹ z) := hs z
    have key (y : C.K i) : t (C.τ i y) = C.J (g.1 (u₀ y)) := ι.injective (e.b.injective (by
      rw [th, ← hg, hs, ← alg']
      exact congrArg ι' (u₀.symm_apply_apply y).symm))
    lift u₀ to Gal C.k using mem_Gal.2 fun a ha => g.1.injective (C.J.injective ((key (AutomorphicRepresentationsGL.incl (C.le i) ⟨a, ha⟩)).symm.trans (by
      rw [C.comm, t.commutes, mem_Gal.1 g.2 a ha, C.lies ⟨a, ha⟩]))) with u₁
    let M' := h'.toModel₂ LocalCorrespondence.Fin0.dw3
    obtain ⟨ov, -, im⟩ := WeilDeligneDictionary.Fin1.ovFact _ _ e M M' _ ⟨C.le i, inv_mem u₁.2, hs⟩
    obtain ⟨μ, ss, tr, val⟩ := entry_model S l ((BlockLifts.result.2.2.1 C.k s C.K C.le A n).1 S l).1 (plE C.σ v) i u₁ (plE (C.τ i) u) ov
    have fp : M'.par ((ψ i).fin u) = LocalLanglandsTheory.finiteParameter (ptOf (C.τ i) u) (A i) := (H i).1 u M' rfl ext'
    refine ⟨_, jm_model_of_trace_eq M' _ μ ss fun p => (tr p).trans (congrArg (FunctorialOperations.character _ · _ _) fp.symm), fun w' w m => ⟨?_, fun d => (val _ _ d ((im w' w).1 m)).trans ?_⟩⟩
    · refine (WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M _ w).symm.trans (.trans ?_ (((WeilDeligneDictionary.WeilDeligneTransport.nrm_eq M' _ w').symm.trans (ov.nrm weil _ (M'.θ w').2)).symm))
      rw [(im w' w).1 m]
      exact congrArg _ (by group)
    · refine .trans ?_ (C.left _ i (g * u₁) t key).symm
      show _ = 1 * (S.β (FunctorialOperations.normTwistFinite S.x l (plE C.σ v) (M.θ w, d))).left i (g⁻¹ * (g * u₁) : Gal C.k) * 1⁻¹
      rw [inv_mul_cancel_left, inv_one, mul_one, one_mul]
  · show ι (C.J (g.1 ((S.β (FunctorialOperations.normTwistFinite S.x l (plE C.σ v) (M.θ p.1, p.2))).right.1 (g.1⁻¹ z)))) = _
    rw [right_twist, ← hg]
    exact (M.eq _ _).trans (congrArg p.1.1.1 ((hg _).trans (congrArg (fun y => ι (C.J y)) (g.1.apply_symm_apply z))))

theorem transfer {Λ Λ' a a' l l' N N'} (P : Places E ι) (B : Built ψ ι Λ a l N) (B' : Built φ ι Λ' a' l' N') {u : LGroup ℂ F E n →* LGroup ℂ F E' n'} (o : ∀ b, (u b).right = b.right)
    (alg : ∀ j t p q, (fun c => ((u (inc a c)).left j t).val p q) ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin 2)) {d} (d1 : d.right = 1) (e : ∀ p, u (Λ p) = d * Λ' p * d⁻¹) {l₁ N₁} (h : IsFin ψ v ι l₁ N₁) :
    ∃ N', IsFin φ v ι (u.comp l₁) N' ∧ ∀ c b, IsExp c N₁ b → IsExp c N' (u ⟨b, 1⟩).left := by
  obtain ⟨d, _⟩ := d
  subst d1
  have sl {c : GL (Fin 2) ℂ} (hc : c.val.det = 1) : u (inc a c) = ⟨d, 1⟩ * inc a' c * (⟨d, 1⟩ : LGroup ℂ F E' n')⁻¹ := SemidirectProduct.ext (funext₂ fun j t =>
    dense (a := .mk' (fun c => (u (inc a c)).left j t) fun x y => by rw [map_mul, map_mul, SemidirectProduct.mul_left, o]; rfl) (alg j t) (st_alg.comp _ _ _ _ _ (B'.alg j t) (alg_conj (d j t)))
      (fun x => congrArg (fun b : LGroup ℂ F E' n' => b.left j t) (show u (inc a (su2ToGL2 x)) = ⟨d, 1⟩ * inc a' (su2ToGL2 x) * (⟨d, 1⟩ : LGroup ℂ F E' n')⁻¹ by rw [B.su, B'.su, e])) hc) (o _)
  obtain ⟨g, one, hl, hN⟩ := unique P B.isFin h
  obtain ⟨y, hy⟩ : ∃ y, u g * ⟨d, 1⟩ = ⟨y, 1⟩ := ⟨_, SemidirectProduct.ext rfl ((mul_one _).trans ((o g).trans one))⟩
  refine ⟨_, (congrArg (IsFin φ v ι · _) (MonoidHom.ext fun w => ?_)).mpr (isFin_conj y B'.isFin), fun c b hb j t => ?_⟩
  · show u (l₁ w) = ⟨y, 1⟩ * l' w * (⟨y, 1⟩ : LGroup ℂ F E' n')⁻¹
    rw [hl, ← hy, B.eq, B'.eq, map_mul, map_mul, map_mul, map_inv, sl (det_diagonalTorus_eq_one _), e]
    group
  · have e : ⟨b, 1⟩ = g * inc a (un c) * g⁻¹ := eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext₂ fun i t => Units.ext (by
      show (b i t).val * (g.left i t).val = (g.left i t).val * (a i (act g.right⁻¹ t) (un c)).val
      rw [one, hb, B.exp]
      exact exp_comm (hN i t) c)) ((one_mul _).trans (mul_one _).symm))
    have e' : u ⟨b, 1⟩ = ⟨y, 1⟩ * inc a' (un c) * (⟨y, 1⟩ : LGroup ℂ F E' n')⁻¹ := by
      rw [e, ← hy, map_mul, map_mul, map_inv, sl (det_unipotent_eq_one₃ c)]
      group
    rw [e', ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_units_conj, ← B'.exp]
    rfl
end CoreFin
open CoreFin

theorem st_coreFin : St_coreFin := fun x ε rec L F _ _ s E _ _ _ n s' E' _ _ _ n' k _ σ J K _ τ Φ K' _ τ' Φ' u u₀ ψ A φ B C C' hu H H' hom tr v ι l₁ N₁ o h₁ => by
  obtain ⟨S⟩ := LawsOfLifts.Tr.split C.le tr.1
  obtain ⟨S'⟩ := LawsOfLifts.Tr.split C'.le fun j => LiftsAlongModels.has_rank L (H' j)
  obtain ⟨l⟩ := FinitePlaceParameters.parameters C.chart S
  obtain ⟨l'⟩ := FinitePlaceParameters.parameters C'.chart S'
  obtain ⟨c, ι₀, h, -, alg⟩ := pre σ v
  obtain ⟨g₀, hg⟩ := LocalCorrespondence.emb (lf v) ι₀ (ι.comp J.toRingHom)
  replace hg (z) : ι₀ z = ι (J (g₀ z)) := hg z
  lift g₀ to Gal k using mem_Gal.2 fun a ha => J.injective (ι.injective (by rw [← hg, alg ⟨a, ha⟩, C.lies ⟨a, ha⟩, o])) with g
  have P := places L (fun i => LiftsAlongModels.isobaric_univ L (H i)) o
  obtain ⟨Λ, hΛ, a, _, _, b⟩ := built C.chart S l H P h g hg
  obtain ⟨Λ', hΛ', _, _, _, b'⟩ := built C'.chart S' l' H' (places L (fun j => LiftsAlongModels.isobaric_univ L (H' j)) o) h g hg
  obtain ⟨d, d1, e⟩ := ((((Rest.Hom.conjugacy k s' K' C'.le n' _ _ (fun _ => C'.le _) S'.f S'.x S'.β B S'.isSplitting.1 (LawsOfLifts.Tr.lHom S') (LawsOfLifts.Tr.transfer C'.le S')
    _ _ (fun _ => C.le _) S.f S.x _ B S.isSplitting.1 (LawsOfLifts.Tr.comp hom (LawsOfLifts.Tr.lHom S)) (tr.2 S)).1 l').2 l).1 rfl).1 (plE σ v)
  replace e (p) : u₀ (S.β (FunctorialOperations.normTwistFinite S.x l (plE σ v) p)) = d * S'.β (FunctorialOperations.normTwistFinite S'.x l' (plE σ v) p) * d⁻¹ := e p
  have right (y) : (Φ' y).right = galOf C.lies y.right := C'.chart.Φ_right y
  refine transfer P b b' (Φ.surjective.forall.2 fun y => ?_) (fun j => (C'.chart.emb j).surjective.forall.2 fun t p q => ?_)
    (d := Φ' (u₀ ⟨1, g⟩ * d * (⟨1, g⟩ : FunctorialOperations.ComplexLGroup k K' n')⁻¹)) ?_ (fun p => ?_) h₁
  · rw [hu, right, hom.1]
    exact (C.chart.Φ_right y).symm
  · have eq (c) : (u (inc a c)).left j (C'.chart.emb j t) = (u₀ ⟨fun i y => a i (C.chart.emb i y) c, 1⟩).left j t := by
      rw [← Φ.apply_symm_apply (inc a c), hu]
      exact (C'.chart.Φ_left _ j t).trans (congrArg (fun y => (u₀ y).left j t) ((C.chart.Φ_symm_eq _).trans (SemidirectProduct.ext rfl (map_one _))))
    simp only [eq]
    refine Algebra.adjoin_induction (p := fun f _ => (fun c => f fun i y => a i (C.chart.emb i y) c) ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin 2)) ?_ SatoTateMaximalCompact.ZariskiClosure.const_mem
      (fun _ _ _ _ => SatoTateMaximalCompact.ZariskiClosure.add_mem') (fun _ _ _ _ => SatoTateMaximalCompact.ZariskiClosure.mul_mem') (((Rest.Hom.criterion k s K C.le s' K' C'.le n n' u₀).1.1 hom).2.2 j t p q)
    rintro _ ⟨i, y, p, q, rfl | rfl⟩
    · exact b.alg i _ p q
    · simpa only [map_inv] using SatoTateMaximalCompact.ZariskiClosure.inv _ (b.alg i _ p q)
  · rw [right, SemidirectProduct.mul_right, SemidirectProduct.mul_right, hom.1, d1, mul_one]
    exact (congrArg _ (mul_inv_cancel g)).trans (map_one _)
  · refine (congrArg u (hΛ p)).trans ((hu _).trans (.trans ?_ (congrArg (_ * · * _) (hΛ' p)).symm))
    refine .trans (congrArg Φ' ?_) ((map_mul Φ' _ _).trans (congrArg₂ _ (map_mul Φ' _ _) (map_inv Φ' _)))
    rw [map_mul, map_mul, map_inv]
    refine (congrArg (_ * · * _) (e _)).trans ?_
    group
    rfl

end SectionsAndComplements.Close.Gq
