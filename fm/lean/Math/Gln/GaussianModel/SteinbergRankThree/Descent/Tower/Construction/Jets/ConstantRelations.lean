import Gln.GaussianModel.RankTwo.Multipliers.Jets.ConstantRelations
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.MovingSubspacesLeak

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Hulls

namespace Origin₃
open Jets
variable {K : Ground} (O : Origin₃ K) (B : Ball) (m : ℕ) {R R' C N A E : (Fun K.k).Sub Unit}

theorem fibreImageRankLeak_self_eq_exc (n : K.S.V.const N) (a : K.S.V.field A) : O.fibreImageRankLeak B m N N A = exc N A := by
  obtain z | p := (exc_nonneg N A).eq_or_lt
  · rw [O.fibreImageRankLeak_eq_zero_of_exc_eq_zero B m z, z]
  rw [fibreImageRankLeak_def, Centre.freeze_const _ n, ← SubsystemClass.full_sys, SitedFieldEmbedding.subsystemMap_full, Spot.share_full _ (Balls.over_map _ (Sys.over_sys.2 ⟨n, a, p⟩)), mul_one]

theorem fibreImageRankLeak_le_of_le_sup (r : K.S.V.field R) (x : K.Moving R' N A) (e : K.S.V.const E) (n : E ≤ N) (a : E ≤ A) (l : R ≤ R' ⊔ E) :
    O.fibreImageRankLeak B m R N A ≤ O.fibreImageRankLeak B m R' N A := by
  have y := Ground.Moving.of_const e x.source x.kernel n
  linarith [O.fibreImageRankLeak_mono B m r (x.sup y) l, O.fibreImageRankLeak_sup_le B m x y, O.fibreImageRankLeak_le_exc_of_const B m y e, excess_eq_zero₂.2 a]

theorem fibreImageRankLeak_le_sup (x : K.Moving R N A) (e : K.S.V.const E) (a : E ≤ A) : O.fibreImageRankLeak B m R N A ≤ O.fibreImageRankLeak B m R (N ⊔ E) A := by
  have w := Class.sup _ x.source e
  have := O.fibreImageRankLeak_le_of_le_sup B m (K.S.V.le w) (.of_const x.source w x.kernel le_sup_left) e le_sup_right a le_rfl
  linarith [(O.fibreImageRankLeak_le_and_le_add_sub B m x w le_sup_left).2, O.fibreImageRankLeak_self_eq_exc B m w x.kernel, excess_mono₃ (le_sup_left (a := N) (b := E)) (le_refl A)]

theorem fibreImageRankLeak_inf_sup_le_add (x : K.Moving R N A) (c : K.S.V.const C) (e : K.S.V.const E) (l : C ≤ N ⊔ E) :
    O.fibreImageRankLeak B m (C ⊓ (R ⊔ E)) C (N ⊓ A ⊔ E) ≤ O.fibreImageRankLeak B m R N A + (exc ((C ⊔ E) ⊓ N) A - O.fibreImageRankLeak B m ((C ⊔ E) ⊓ N) N A) := by
  have w := Class.sup _ x.source e
  have y := Class.sup _ (K.S.V.field.inf (K.S.V.le x.source) x.kernel) (K.S.V.le e)
  have r := K.S.V.field.inf (K.S.V.le c) (Class.sup _ x.part (K.S.V.le e))
  have d := K.S.V.const.inf (Class.sup _ c e) x.source
  have x' : K.Moving R N _ := { x with kernel := y }
  have move := O.fibreImageRankLeak_le_add_exc_inf B m (.of_const d x.source x.kernel inf_le_right) y
  rw [inf_comm N (_ ⊔ E), sup_inf_assoc_of_le _ inf_le_left] at move
  linarith [exc_inf_sup_eq_sub_of_le_sup l A, (O.fibreImageRankLeak_le_and_le_add_sub B m ⟨r, c, y, inf_le_left⟩ w l).2, (O.fibreImageRankLeak_le_and_le_add_sub B m x' w le_sup_left).1, O.fibreImageRankLeak_le_of_inf_le B m x' x.kernel le_sup_left,
    O.fibreImageRankLeak_le_of_le_sup B m r ⟨x.part, w, y, le_sup_of_le_left x.le⟩ e le_sup_right le_sup_right inf_le_right,
    O.fibreImageRankLeak_le_of_le_sup B m (K.S.V.le d) (.of_const c w y l) e le_sup_right le_sup_right inf_le_left,
    O.fibreImageRankLeak_le_sup B m (.of_const d x.source y inf_le_right) e le_sup_right, excess_sup_le₂ (N ⊓ A) (E ⊓ N) A, excess_eq_zero₂.2 (inf_le_right (a := N) (b := A))]

theorem variation_le_of_trims (u) {G X : ℕ → Sys (Fun K.k)} (x : K.S.V.family.Over X) (h : ∀ᶠ n in hyperfilter ℕ, Trims K.S.V.const (G n) (X n)) :
    O.variation B u G ≤ O.variation B u X := le_of_forall_gt_imp_ge_of_dense fun ε l => by
  refine O.variation_le_of_fibreImageRankLeak_le B (x.mp (h.mono fun _ h => h.over)) ?_
  filter_upwards [h, x, O.eventually_fibreImageRankLeak_inf_le B x l] with n h x v
  have e := h.rank_eq
  obtain ⟨C, R, A, c, r, l, g, s⟩ := h
  obtain ⟨w, a, -⟩ := Sys.over_sys.1 (s ▸ x)
  have f := K.S.V.field.inf (K.S.V.le c) a
  rw [← g, ← s, Sys.rank_sys, Sys.rank_sys] at e
  exact ⟨C, A, g, (O.fibreImageRankLeak_le_sup B _ ⟨f, c, a, inf_le_left⟩ r l).trans <|
    (O.fibreImageRankLeak_mono B _ f ⟨K.S.V.field.inf (K.S.V.le w) a, w, a, inf_le_left⟩ (inf_le_inf_right _ le_sup_left)).trans (e ▸ v _ _ s)⟩

end Origin₃
end RankTwoForms
