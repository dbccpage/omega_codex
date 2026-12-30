import Gln.Reciprocity.RegularWeight.Families.WeightFlag.PieceOrder
section

noncomputable section
namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb) (A : Type)
  [CommRing A] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B] (β : Type)

def PieceD (Wc : L.IwahoriTorusMonoid → Pt L s S → Matrix β β B) :=
  Σ' (X : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → B) (e : X.X ≃ₗ[A] (CosetMonomialIndex L s S × β → B)),
    Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) K ∧
    IsDistributionModule ϖ 𝔪 (fun jb => monomialWeightedDegree₂ L s S jb.1) K X e ∧
    ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A B ϖ) (cosetMonomialValue L s S B) (ptAct γ.1) (Wc γ) (K γ)

variable [Fintype β] [DecidableEq β]

theorem exists_pieceData_of_isPart {lam w : L.Emb → Fin L.m → ℤ} {R : L.IntegralMatrix₂ → Matrix β β B} {X : ProfiniteCoefficientModule A L.IwahoriTorusMonoid}
    (h : IsPart L s S A ϖ 𝔪 B β lam w R X) :
    ∃ c : PieceD L s S A ϖ 𝔪 B β (fun γ p => twW L s S B lam w γ.1 p • R γ.1), c.1 = X := by
  obtain ⟨K, e, h1, h2, h3⟩ := h
  exact ⟨⟨X, K, e, h1, h2, h3⟩, rfl⟩

theorem isPart_of_pieceData {lam w : L.Emb → Fin L.m → ℤ} {R : L.IntegralMatrix₂ → Matrix β β B}
    (c : PieceD L s S A ϖ 𝔪 B β (fun γ p => twW L s S B lam w γ.1 p • R γ.1)) :
    IsPart L s S A ϖ 𝔪 B β lam w R c.1 :=
  ⟨c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩
end

theorem chainOf_mono {A Δ : Type} [CommRing A] [Monoid Δ] {M : ProfiniteCoefficientModule A Δ} {P P' : ProfiniteCoefficientModule A Δ → Prop}
    (h : ChainOf M P) (hP : ∀ X, P X → P' X) : ChainOf M P' := by
  obtain ⟨n, Mc, G, h0, hs, hPG, hses⟩ := h
  exact ⟨n, Mc, G, h0, hs, fun j hj => hP _ (hPG j hj), hses⟩

theorem finsetMinor_empty {ι R : Type} [LinearOrder ι] [CommRing R] (a : ι → ι → R) :
    ChangeOfWeight.RestrictedSeriesDerivative.finsetMinor a ∅ ∅ = 1 := by
  unfold ChangeOfWeight.RestrictedSeriesDerivative.finsetMinor
  rw [dif_pos rfl]
  haveI : IsEmpty (Fin (∅ : Finset ι).card) := ⟨fun x => by simpa using x.2⟩
  exact Matrix.det_isEmpty

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (S D : Finset L.Emb) {k : ℕ}
  (lam lamA i μ : L.Emb → Fin L.m → ℤ) (K : VariableSubsetsOfCard L S D k)

theorem eq_empty_of_card_index_zero (hk : k = 0) : K.1 = ∅ := Finset.card_eq_zero.mp (K.2.1.trans hk)

theorem wt_off : ∀ e, e ∉ D → pieceW L S D i μ K.1 e = i e := fun _ he => pieceW_off L S D i μ K.2.2 he

theorem wt_dom (hμ : ∀ e, DomLe (μ e) (lamA e)) (hlamD : ∀ e ∈ D, lam e = lamA e) :
    ∀ e ∈ D, DomLe (pieceW L S D i μ K.1 e) (lam e) := by
  intro e he
  rw [pieceW_on L S D i μ K.1 he, hlamD e he]
  exact piece_dom L S (hμ e) K.1 e

theorem wt_box (hbox : ∀ e k, ∃ x y, lamA e x ≤ μ e k ∧ μ e k ≤ lamA e y) (hlamD : ∀ e ∈ D, lam e = lamA e) :
    ∀ e ∈ D, InBox (pieceW L S D i μ K.1 e) (lam e) := by
  intro e he
  rw [pieceW_on L S D i μ K.1 he, hlamD e he]
  exact piece_box L S (hbox e) K.1 e

theorem wt_ne_k (hμ : ∀ e, DomLe (μ e) (lamA e)) (hlamD : ∀ e ∈ D, lam e = lamA e) (hk : 1 ≤ k) :
    ∃ e ∈ D, pieceW L S D i μ K.1 e ≠ lam e := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [K.2.1]; omega : 0 < K.1.card)
  have he : v.1.1 ∈ D := K.2.2 v hv
  refine ⟨v.1.1, he, ?_⟩
  rw [pieceW_on L S D i μ K.1 he, hlamD _ he]
  exact piece_ne L S (hμ _) hv

theorem wt_ne_V (hlamD : ∀ e ∈ D, lam e = lamA e) (hne : ∃ e ∈ D, μ e ≠ lamA e) (hK : K.1 = ∅) :
    ∃ e ∈ D, pieceW L S D i μ K.1 e ≠ lam e := by
  obtain ⟨e, he, hne⟩ := hne
  refine ⟨e, he, ?_⟩
  rw [pieceW_on L S D i μ K.1 he, hK, Finset.sum_empty, add_zero, hlamD e he]
  exact hne

theorem wt_S (hμ : ∀ e, DomLe (μ e) (lamA e)) (hlamD : ∀ e ∈ D, lam e = lamA e)
    (hiOff : ∀ e, e ∉ D → DomLe (i e) (lam e)) : ∀ e ∈ S, DomLe (pieceW L S D i μ K.1 e) (lam e) := by
  intro e _
  by_cases he : e ∈ D
  · exact wt_dom L S D lam lamA i μ K hμ hlamD e he
  · rw [wt_off L S D i μ K e he]
    exact hiOff e he

theorem wt_base (hK : K.1 = ∅) (hμ : ∀ e ∈ D, μ e = lamA e) (hlamD : ∀ e ∈ D, lam e = lamA e)
    (hiD : ∀ e ∈ D, i e = lam e) : pieceW L S D i μ K.1 = i := by
  funext e
  by_cases he : e ∈ D
  · rw [pieceW_on L S D i μ K.1 he, hK, Finset.sum_empty, add_zero, hμ e he, hiD e he, hlamD e he]
  · exact wt_off L S D i μ K e he
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor

namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D Matrix
open scoped Kronecker

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S D : Finset L.Emb}
  (hD : D ⊆ S) [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (k : ℕ) [Fintype (VariableSubsetsOfCard L S D k)]
  [DecidableEq (VariableSubsetsOfCard L S D k)] {B : Type} [CommRing B] [Algebra O B] {β β₁ : Type} [Fintype β]
  [DecidableEq β] [Fintype β₁] [DecidableEq β₁] {nV n : ℕ}

theorem gauge_tri (hh : Hyp L s) (hUS : LowUp L s S) (hUD : LowUp L s D) (lam lamA i : L.Emb → Fin L.m → ℤ)
    (hlamD : ∀ e ∈ D, lam e = lamA e) (hiOff : ∀ e, e ∉ D → DomLe (i e) (lam e))
    (CV : L.IntegralMatrix₂ → Matrix β₁ β₁ O) (RA : L.IntegralMatrix₂ → Matrix β β B) (eg : L.IwahoriTorusMonoid → Pt L s S → B)
    (heg : ∀ (γ : L.IwahoriTorusMonoid) p, eg γ p = twW L s S B (offD L D lam) (offD L D i) γ.1 p)
    (μ : Fin nV → L.Emb → Fin L.m → ℤ) (GV : Pt L s D → Matrix (Fin nV) β₁ O)
    (G'V : Pt L s D → Matrix β₁ (Fin nV) O)
    (hGVtri : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ p a' a, (a' < a → (GV p * CV γ * G'V (ptAct γ p)) a' a = 0) ∧
      (GV p * CV γ * G'V (ptAct γ p)) a a = twW L s D O lamA (μ a) γ p)
    (hμ : ∀ a e, DomLe (μ a e) (lamA e))
    (H H' : Pt L s S → Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) (J : L.IwahoriTorusMonoid → Pt L s S → Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B)
    (hHb : ∀ p v w, v.1 ≠ w.1 → H p v w = 0 ∧ H' p v w = 0)
    (hHtri : ∀ (γ : L.IwahoriTorusMonoid) p v w, (v ≠ w → ¬ wv L S v < wv L S w → (H (ptAct γ.1 p) * J γ p * H' p) v w = 0) ∧
      (H (ptAct γ.1 p) * J γ p * H' p) v v = twW L s S B 0 (rtW L S v) γ.1 p)
    (σ : Fin n ≃ Fin nV × VariableSubsetsOfCard L S D k) (hσ : ∀ a a', a' < a → pieceSortKey L S D k (σ a') < pieceSortKey L S D k (σ a))
    (W : L.IwahoriTorusMonoid → Pt L s S → Matrix ((β₁ × β) × VariableSubsetsOfCard L S D k) ((β₁ × β) × VariableSubsetsOfCard L S D k) B)
    (hW : ∀ γ p, W γ p = eg γ p • (((CV γ.1).map (algebraMap O B) ⊗ₖ RA γ.1) ⊗ₖ (variableSubsetMinorMatrix (D := D) k (J γ p))ᵀ)) :
    ∀ (γ : L.IwahoriTorusMonoid) p a' a b' b,
      (a' < a → (frameG (β := β) hD k GV H' σ p * W γ p * frameG' hD k G'V H σ (ptAct γ.1 p) :
        Matrix (Fin n × β) (Fin n × β) B) (a', b') (a, b) = 0) ∧
      (frameG (β := β) hD k GV H' σ p * W γ p * frameG' hD k G'V H σ (ptAct γ.1 p) :
        Matrix (Fin n × β) (Fin n × β) B) (a, b') (a, b) =
        (twW L s S B lam (pieceW L S D i (μ (σ a).1) (σ a).2.1) γ.1 p • RA γ.1) b' b := by
  intro γ p a' a b' b
  have hent : ∀ (x₁ : Fin n) (x₂ : β) (y₁ : Fin n) (y₂ : β), (frameG (β := β) hD k GV H' σ p * W γ p *
      frameG' hD k G'V H σ (ptAct γ.1 p) : Matrix (Fin n × β) (Fin n × β) B) (x₁, x₂) (y₁, y₂) =
      eg γ p * (algebraMap O B ((GV (resP L s S hD p) * CV γ.1 * G'V (ptAct γ.1 (resP L s S hD p)))
        (σ x₁).1 (σ y₁).1) * RA γ.1 x₂ y₂ *
        finsetMinor (H (ptAct γ.1 p) * J γ p * H' p) (σ y₁).2.1 (σ x₁).2.1) := by
    intro x₁ x₂ y₁ y₂
    rw [hW]
    unfold frameG frameG'
    exact tri_entry k (GV (resP L s S hD p)) (CV γ.1) (G'V (ptAct γ.1 (resP L s S hD p))) (RA γ.1)
      (H (ptAct γ.1 p)) (J γ p) (H' p) (eg γ p) σ (fun v w h => (hHb _ v w h).1)
      (fun v w h => (hHb _ v w h).2) (x₁, x₂) (y₁, y₂)
  have htri : ∀ v w, (H (ptAct γ.1 p) * J γ p * H' p) v w ≠ 0 → v = w ∨ wv L S v < wv L S w := by
    intro v w h
    by_contra hn
    push Not at hn
    exact h ((hHtri γ p v w).1 hn.1 (not_lt.mpr hn.2))
  constructor
  · intro hlt
    rw [hent]
    rcases lt_or_of_pieceSortKey_lt L S D k (hσ a a' hlt) with h1 | ⟨_, h2, h3⟩
    · rw [(hGVtri γ.1 γ.2 (resP L s S hD p) _ _).1 h1, map_zero, zero_mul, zero_mul, mul_zero]
    · have h0 : finsetMinor (H (ptAct γ.1 p) * J γ p * H' p) (σ a).2.1 (σ a').2.1 = 0 := by
        by_contra h0
        rcases finsetMinor_tri (wv L S) htri h0 with h4 | h4
        · exact h2 (Subtype.ext h4).symm
        · exact absurd h3 (not_le.mpr h4)
      rw [h0, mul_zero, mul_zero]
  · rw [hent, (hGVtri γ.1 γ.2 (resP L s S hD p) (σ a).1 (σ a).1).2, algebraMap_twistedWeight, finsetMinor_diag (wv L S) htri,
      Finset.prod_congr rfl (fun v _ => (hHtri γ p v v).2), heg, Matrix.smul_apply, smul_eq_mul,
      ← twistedWeight_mul_prod_eq_pieceWeight hh hUS hUD hD γ.2 p lam lamA i (μ (σ a).1) (σ a).2.2.2 hlamD hiOff (hμ _)]
    ring
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O.DominanceOrderJacobianMinor Matrix
open scoped Kronecker

theorem flagDOf (hK : FormKerD) (hR : PartialFormKernelRepresents) (hV : VGauge) (hJ : JGauge) (hP : PartEx) (hG : GaugeFlag) :
    PartialFormsFlag := by
  intro F _ O _ L s S D hD _ _ A _ ϖ 𝔪 B _ _ _ _ _ β β₁ _ _ _ _ lam lamA i RA hh hlamA hU bs g ch ϖO
    hCM hinj hPID hUS hϖO hτ hFH hRA1 hRAm hlamD hiD hiOff hg k M ε hDM
  let _ : Fintype (VariableSubsetsOfCard L S D k) := Fintype.ofFinite _
  let _ : DecidableEq (VariableSubsetsOfCard L S D k) := Classical.decEq _
  obtain ⟨nV, μ, GV, G'V, a₀V, hGVp, hGVinv, hGVtri, hμ, hmin, hμ₀, hμne, hGVa₀⟩ :=
    hV F O L s D β₁ lamA hh hlamA hU bs hPID
  obtain ⟨H, H', hHp, hHinv, hHb, hHtri⟩ :=
    hJ F O L s S D A ϖ 𝔪 B (β₁ × β) (kron (clMat L s hh lamA hlamA D hU bs B) RA) g ch hFH inferInstance
      hinj hUS
  obtain ⟨n, σ, hσ⟩ := sortEquiv (pieceSortKey (nV := nV) L S D k) (pieceSortKey_injective L S D k)
  have hμ' : ∀ a e, DomLe (μ a e) (lamA e) := fun a e => ((hμ a).1.1 e).1
  have hex : ∀ a : Fin n, ∃ X : ProfiniteCoefficientModule A L.IwahoriTorusMonoid,
      IsPart L s S A ϖ 𝔪 B β lam (pieceW L S D i (μ (σ a).1) (σ a).2.1) RA X := fun a =>
    hP F O L s S A ϖ 𝔪 B β lam _ RA ϖO hh hCM hϖO hτ hFH.base.mem hFH.base.cpl hFH.base.fin hFH.base.ne
      hinj hUS hRA1 hRAm (wt_S L S D lam lamA i _ (σ a).2 (hμ' _) hlamD hiOff)
  have hpc : ∀ a : Fin n, Nonempty (PieceD L s S A ϖ 𝔪 B β
      (fun γ p => twW L s S B lam (pieceW L S D i (μ (σ a).1) (σ a).2.1) γ.1 p • RA γ.1)) := fun a => by
    obtain ⟨X, hX⟩ := hex a
    obtain ⟨c, -⟩ := exists_pieceData_of_isPart L s S A ϖ 𝔪 B β hX
    exact ⟨c⟩
  have hW : ∀ (γ : L.IwahoriTorusMonoid) (p : Pt L s S),
      ((fun (y x : (β₁ × β) × VariableSubsetsOfCard L S D k) => evP L s S ϖ (g γ.1 p.1) p *
        kron (clMat L s hh lamA hlamA D hU bs B) RA γ.1 y.1 x.1 *
        finsetMinor (fun v w => evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ.1 p.1).2 v w) p) x.2.1 y.2.1) :
        Matrix ((β₁ × β) × VariableSubsetsOfCard L S D k) ((β₁ × β) × VariableSubsetsOfCard L S D k) B) =
      evP L s S ϖ (g γ.1 p.1) p • (((clMat L s hh lamA hlamA D hU bs O γ.1).map (algebraMap O B) ⊗ₖ RA γ.1) ⊗ₖ
        (variableSubsetMinorMatrix (D := D) k (Matrix.of fun v w =>
          evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ.1 p.1).2 v w) p))ᵀ) := by
    intro γ p
    rw [← clMat_map]
    exact minorMatrix_eq_smul_kronecker k _ _ _ _
  have htri := gauge_tri (β := β) hD k hh hUS hU lam lamA i hlamD hiOff (clMat L s hh lamA hlamA D hU bs O) RA
    (fun γ p => evP L s S ϖ (g γ.1 p.1) p) (fun γ p => hg γ.1 γ.2 p) μ GV G'V hGVtri hμ' H H'
    (fun γ p => Matrix.of fun v w => evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ.1 p.1).2 v w) p)
    hHb (fun γ p v w => hHtri γ.1 γ.2 p v w) σ hσ _ hW
  have key := fun dd : ∀ a : Fin n, PieceD L s S A ϖ 𝔪 B β
      (fun γ p => twW L s S B lam (pieceW L S D i (μ (σ a).1) (σ a).2.1) γ.1 p • RA γ.1) =>
    hG F O L s S A ϖ 𝔪 B ((β₁ × β) × VariableSubsetsOfCard L S D k) β n (fun x => ∑ v ∈ x.2.1, wv L S v) (partialFormDegree L s S D k) _
      (fun γ => partialFormKernel L s S D ϖ (kron (clMat L s hh lamA hlamA D hU bs B) RA) g ch k γ.1) M ε
      (frameG hD k GV H' σ) (frameG' hD k G'V H σ)
      (fun a γ p => twW L s S B lam (pieceW L S D i (μ (σ a).1) (σ a).2.1) γ.1 p • RA γ.1)
      (fun a => (dd a).2.1) (fun a => (dd a).1) (fun a => (dd a).2.2.1) hFH.base.ev (fun _ => rfl)
      (hK F O L s S D A ϖ 𝔪 B (β₁ × β) _ g ch hFH k) hDM (hR F O L s S D A ϖ 𝔪 B (β₁ × β) _ g ch hFH k)
      (fun a => (dd a).2.2.2) (frameG_poly hD k GV G'V H H' σ hGVp hHp)
      (frameG_inv hD k GV G'V H H' σ hGVinv hHinv hHb) htri
  refine ⟨?_, ?_⟩
  · exact chainOf_mono (key fun a => Classical.choice (hpc a)).1 fun X ⟨a, hX⟩ =>
      ⟨pieceW L S D i (μ (σ a).1) (σ a).2.1, wt_off L S D i _ (σ a).2,
        fun e he => ⟨wt_dom L S D lam lamA i _ (σ a).2 (hμ' _) hlamD e he,
          wt_box L S D lam lamA i _ (σ a).2 (hμ _).2 hlamD e he⟩,
        fun hk1 => wt_ne_k L S D lam lamA i _ (σ a).2 (hμ' _) hlamD hk1,
        by rw [hX]; exact isPart_of_pieceData L s S A ϖ 𝔪 B β _⟩
  · intro hk0 P KP εP hKP hDMP hRepP
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : VariableSubsetsOfCard L S D k, K₀.1 = ∅ := ⟨⟨∅, by simp [hk0], by simp⟩, rfl⟩
    obtain ⟨a₀, hσa₀⟩ : ∃ a₀, σ a₀ = (a₀V, K₀) := ⟨σ.symm _, σ.apply_symm_apply _⟩
    have hKD : ∀ K K' : VariableSubsetsOfCard L S D k, K = K' :=
      fun K K' => Subtype.ext ((eq_empty_of_card_index_zero L S D K hk0).trans (eq_empty_of_card_index_zero L S D K' hk0).symm)
    have hwt : pieceW L S D i (μ (σ a₀).1) (σ a₀).2.1 = i := by
      rw [hσa₀]
      exact wt_base L S D lam lamA i (μ a₀V) K₀ hK₀ (fun e _ => congrFun hμ₀ e) hlamD hiD
    let c₀ : PieceD L s S A ϖ 𝔪 B β
        (fun γ p => twW L s S B lam (pieceW L S D i (μ (σ a₀).1) (σ a₀).2.1) γ.1 p • RA γ.1) :=
      ⟨P, KP, εP, hKP, hDMP, fun γ => by simp only [hwt]; exact hRepP γ⟩
    have hmin' : ∀ a, a₀ ≤ a := by
      intro a
      by_contra hlt
      push Not at hlt
      have h := hσ a₀ a hlt
      rw [hσa₀] at h
      rcases lt_or_of_pieceSortKey_lt L S D k h with h1 | ⟨_, h2, -⟩
      · exact absurd (hmin (σ a).1) (not_le.mpr h1)
      · exact h2 (hKD _ _)
    have hcl := (key (Function.update (fun a => Classical.choice (hpc a)) a₀ c₀)).2 a₀ hmin'
    beta_reduce at hcl
    rw [Function.update_self] at hcl
    obtain ⟨Q, ι, q, hses, hrows, hQ⟩ := hcl
    refine ⟨Q, ι, q, hses, fun x j T hT => hrows x j T ?_, chainOf_mono hQ ?_⟩
    · have hf : (fun (p : Pt L s S) (b' : β) => frameG hD k GV H' σ p (a₀, b') j.2 * cosetMonomialValue L s S B j.1 p) =
          fun p b => if b = j.2.1.2 then cosetMonomialValue L s S B j.1 p *
            algebraMap O B ((bs j.2.1.1 : ChangeOfWeight.LoFn.PointFunctionSpace L s D O) (resP L s S hD p)) else 0 := by
        funext p b'
        show algebraMap O B (GV (resP L s S hD p) (σ a₀).1 j.2.1.1) * (1 : Matrix β β B) b' j.2.1.2 *
          finsetMinor (H' p) j.2.2.1 (σ a₀).2.1 * cosetMonomialValue L s S B j.1 p = _
        rw [hσa₀]
        dsimp only
        rw [hGVa₀, eq_empty_of_card_index_zero L S D j.2.2 hk0, hK₀, finsetMinor_empty (H' p : PositiveRootVariables L S → PositiveRootVariables L S → B), Matrix.one_apply]
        split_ifs <;> ring
      rw [hf]
      exact hT
    · rintro X ⟨a, hne, hX⟩
      have h1 : (σ a).1 ≠ a₀V := fun h => hne (σ.injective (by rw [hσa₀]; exact Prod.ext h (hKD _ _)))
      exact ⟨pieceW L S D i (μ (σ a).1) (σ a).2.1, wt_off L S D i _ (σ a).2,
        fun e he => ⟨wt_dom L S D lam lamA i _ (σ a).2 (hμ' _) hlamD e he,
          wt_box L S D lam lamA i _ (σ a).2 (hμ _).2 hlamD e he⟩,
        wt_ne_V L S D lam lamA i _ (σ a).2 hlamD (hμne _ h1) (eq_empty_of_card_index_zero L S D (σ a).2 hk0),
        by rw [hX]; exact isPart_of_pieceData L s S A ϖ 𝔪 B β _⟩

end PhiModuleTheory.O
end
end
