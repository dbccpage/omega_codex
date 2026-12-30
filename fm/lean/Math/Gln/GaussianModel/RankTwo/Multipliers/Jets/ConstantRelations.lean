import Gln.GaussianModel.RankTwo.Multipliers.Jets.MovingSubspacesLeak
import Gln.GaussianModel.RankTwo.TameSystems.Norm.SubspaceTails

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Hulls

namespace Jets
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {G X : Sys Ω} {C N A A' E P Q : Ω.Sub Unit} {S : Set Site}

theorem exists_off_list (s : S.Countable) (l : List (Ω.Sub Unit)) : ∃ g, l.Forall fun Z => On Sᶜ (perm g Z) := by
  obtain ⟨T, t, h⟩ := Site.exists_large (l.finite_toSet.eventually_all.2 fun Z _ => eventually_on Z)
  exact (Site.exists_disjoint t s).imp fun g d => List.forall_iff_forall_mem.2 fun Z m => On.compl (On.image (h Z m) g) d

theorem excess_kernel_left (p : On S P) (q : On S Q) (n : On Sᶜ N) (a : On Sᶜ A) (a' : On Sᶜ A') : exc (P ⊓ N ⊓ (Q ⊔ A)) (Q ⊔ A') = exc P Q * exc (N ⊓ A) A' := by
  rw [inf_comm P, sup_comm Q, sup_comm Q, excess_kernel_inf_sup n a a' (by simpa) (by simpa), mul_comm]

omit [Tensor Ω] in
theorem sup_inf_sup (l : C ≤ N ⊔ E) : (C ⊔ E) ⊓ N ⊔ E = C ⊔ E := by rw [inf_sup_assoc_of_le _ le_sup_right, inf_eq_left.2 (sup_le l le_sup_right)]

theorem exc_inf_sup_eq_sub_of_le_sup (l : C ≤ N ⊔ E) (A) : exc C (N ⊓ A ⊔ E) = exc ((C ⊔ E) ⊓ N) A - exc (E ⊓ N) A := by
  have e (C) : exc (C ⊔ E) (N ⊓ A ⊔ E) = exc C (N ⊓ A ⊔ E) := by simp [excess_sup_eq_add₅]
  rw [← e, ← sup_inf_sup l, e, sup_inf_sup l, ← excess_inf_right_of_le₂ inf_le_right, inf_comm N, sup_inf_assoc_of_le _ inf_le_left,
    exc_sup_eq_sub_of_le (inf_le_inf_right _ le_sup_right), excess_inf_right_of_le₂ inf_le_right, excess_inf_right_of_le₂ inf_le_right]

theorem dist_inf_le (l : C ≤ N) (A A') : dist (C ⊓ A) (C ⊓ A') ≤ exc C A + exc C A' - 2 * exc C (N ⊓ A ⊔ C ⊓ A') := by
  have := excess_mono₃ (le_refl C) (sup_le_sup_right (inf_le_inf_right A l) (C ⊓ A'))
  rw [exc_sup_eq_sub_of_le inf_le_left (C ⊓ A), excess_self_inf₃] at this
  linarith [dist_comm (C ⊓ A) (C ⊓ A'), dist_eq_two_mul_excess (C ⊓ A') (C ⊓ A), excess_eq_rank_sub_rank_inf₂ C A, excess_eq_rank_sub_rank_inf₂ C A']

def Trims (k : SubField Ω) (G X : Sys Ω) : Prop := ∃ C R A, k C ∧ k R ∧ R ≤ A ∧ sys C A = G ∧ sys (C ⊔ R) A = X

namespace Trims
variable (h : Trims k G X)
include h

theorem rank_eq : G.rank = X.rank := by
  obtain ⟨C, R, A, -, -, l, rfl, rfl⟩ := h
  simp [excess_sup_eq_add₅, l]

theorem «over» (x : X.Over k F) : G.Over k F := by
  have p := h.rank_eq ▸ x.pos
  obtain ⟨C, R, A, c, -, -, rfl, rfl⟩ := h
  exact (Sys.isSub_sys c le_sup_left A).over x p

theorem incl : Sys.Incl k 0 G X := by
  have e := h.rank_eq
  obtain ⟨C, R, A, -, -, -, rfl, rfl⟩ := h
  exact Sys.incl_sys le_sup_left (by simp) (by simpa using e.ge)

theorem covers : Sys.Covers k 0 G X := fun M m Λ z => by
  rw [zero_mul, add_zero, Sys.hull_eq_div, Sys.hull_eq_div, Sys.rank_mul, Sys.rank_mul, h.rank_eq]
  obtain ⟨C, R, A, -, kr, l, rfl, rfl⟩ := h
  obtain ⟨P, B, S, c, r, a, -, p, b, rfl⟩ := M.exists_apart₄ C R A A
  rw [sys_mul c a p b, sys_mul (Class.sup _ c r) a p b, (On.indep_compl c p).sup_inf (On.indep_compl r p), Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull,
    unnormalisedHull_sup_of_le (k.inf kr (Sys.over_sys.1 m).1) z (inf_le_left.trans (le_sup_of_le_left l))]

theorem skew_eq [Complete Ω] (r : k.Rich) (x : X.Over k F) (H : Height k F) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : Norms.skew H G a b = Norms.skew H X a b := by
  refine le_antisymm (by simpa using Norms.skew_incl H r h.incl (h.over x) x p q) ?_
  have e := h.rank_eq
  obtain ⟨C, R, A, c, kr, l, rfl, rfl⟩ := h
  obtain ⟨n, f, -⟩ := Sys.over_sys.1 x
  rw [Sys.rank_sys, Sys.rank_sys] at e
  rw [Norms.skew_sys H (H.le n) f, Norms.skew_sys H (H.le c) f, e, ← H.emb.map_inf (H.le n) f, ← H.emb.map_inf (H.le c) f]
  refine div_le_div_of_nonneg_right ?_ (exc_nonneg ..)
  rw [sup_comm, sup_inf_assoc_of_le _ l, H.emb.map_sup (H.le kr) (F.inf (H.le c) f)]
  have z := H.neutral kr
  exact (Norms.skewHt_sup_le p q _ _).trans (add_le_of_nonpos_left ((Norms.skewHt_le p q z.1 _).trans (by simp [z.2])))

end Trims
end Jets

namespace Origin
open Jets
variable {K : Ground} (O : Origin K) (B : Ball) (m : ℕ) {R R' C N A E : (Fun K.k).Sub Unit}

theorem centreImageRankLeak_self_eq_exc (n : K.S.V.const N) (a : K.S.V.field A) : O.centreImageRankLeak B m N N A = exc N A := by
  obtain z | p := (exc_nonneg N A).eq_or_lt
  · rw [O.centreImageRankLeak_eq_zero_of_excess_eq_zero B m z, z]
  rw [centreImageRankLeak_def, Centre.freeze_const _ n, ← SubsystemClass.full_sys, SitedFieldEmbedding.subsystemMap_full, Spot.share_full _ (Balls.over_map _ (Sys.over_sys.2 ⟨n, a, p⟩)), mul_one]

theorem centreImageRankLeak_le_of_le_sup (r : K.S.V.field R) (x : K.Moving R' N A) (e : K.S.V.const E) (n : E ≤ N) (a : E ≤ A) (l : R ≤ R' ⊔ E) :
    O.centreImageRankLeak B m R N A ≤ O.centreImageRankLeak B m R' N A := by
  have y := Ground.Moving.of_const e x.source x.kernel n
  linarith [O.centreImageRankLeak_mono B m r (x.sup y) l, O.centreImageRankLeak_sup_le B m x y, O.centreImageRankLeak_le_excess_of_const B m y e, excess_eq_zero₂.2 a]

theorem centreImageRankLeak_le_sup (x : K.Moving R N A) (e : K.S.V.const E) (a : E ≤ A) : O.centreImageRankLeak B m R N A ≤ O.centreImageRankLeak B m R (N ⊔ E) A := by
  have w := Class.sup _ x.source e
  have := O.centreImageRankLeak_le_of_le_sup B m (K.S.V.le w) (.of_const x.source w x.kernel le_sup_left) e le_sup_right a le_rfl
  linarith [(O.centreImageRankLeak_between B m x w le_sup_left).2, O.centreImageRankLeak_self_eq_exc B m w x.kernel, excess_mono₃ (le_sup_left (a := N) (b := E)) (le_refl A)]

theorem centreImageRankLeak_inf_sup_le (x : K.Moving R N A) (c : K.S.V.const C) (e : K.S.V.const E) (l : C ≤ N ⊔ E) :
    O.centreImageRankLeak B m (C ⊓ (R ⊔ E)) C (N ⊓ A ⊔ E) ≤ O.centreImageRankLeak B m R N A + (exc ((C ⊔ E) ⊓ N) A - O.centreImageRankLeak B m ((C ⊔ E) ⊓ N) N A) := by
  have w := Class.sup _ x.source e
  have y := Class.sup _ (K.S.V.field.inf (K.S.V.le x.source) x.kernel) (K.S.V.le e)
  have r := K.S.V.field.inf (K.S.V.le c) (Class.sup _ x.part (K.S.V.le e))
  have d := K.S.V.const.inf (Class.sup _ c e) x.source
  have x' : K.Moving R N _ := { x with kernel := y }
  have move := O.centreImageRankLeak_le_add_excess B m (.of_const d x.source x.kernel inf_le_right) y
  rw [inf_comm N (_ ⊔ E), sup_inf_assoc_of_le _ inf_le_left] at move
  linarith [exc_inf_sup_eq_sub_of_le_sup l A, (O.centreImageRankLeak_between B m ⟨r, c, y, inf_le_left⟩ w l).2, (O.centreImageRankLeak_between B m x' w le_sup_left).1, O.centreImageRankLeak_anti B m x' x.kernel le_sup_left,
    O.centreImageRankLeak_le_of_le_sup B m r ⟨x.part, w, y, le_sup_of_le_left x.le⟩ e le_sup_right le_sup_right inf_le_right,
    O.centreImageRankLeak_le_of_le_sup B m (K.S.V.le d) (.of_const c w y l) e le_sup_right le_sup_right inf_le_left,
    O.centreImageRankLeak_le_sup B m (.of_const d x.source y inf_le_right) e le_sup_right, excess_sup_le₂ (N ⊓ A) (E ⊓ N) A, excess_eq_zero₂.2 (inf_le_right (a := N) (b := A))]

theorem variation_le_of_trims (u) {G X : ℕ → Sys (Fun K.k)} (x : K.S.V.family.Over X) (h : ∀ᶠ n in hyperfilter ℕ, Trims K.S.V.const (G n) (X n)) :
    O.variation B u G ≤ O.variation B u X := le_of_forall_gt_imp_ge_of_dense fun ε l => by
  refine O.variation_le_of_centreImageRankLeak B (x.mp (h.mono fun _ h => h.over)) ?_
  filter_upwards [h, x, O.eventually_centreImageRankLeak_kernel_le B x l] with n h x v
  have e := h.rank_eq
  obtain ⟨C, R, A, c, r, l, g, s⟩ := h
  obtain ⟨w, a, -⟩ := Sys.over_sys.1 (s ▸ x)
  have f := K.S.V.field.inf (K.S.V.le c) a
  rw [← g, ← s, Sys.rank_sys, Sys.rank_sys] at e
  exact ⟨C, A, g, (O.centreImageRankLeak_le_sup B _ ⟨f, c, a, inf_le_left⟩ r l).trans <|
    (O.centreImageRankLeak_mono B _ f ⟨K.S.V.field.inf (K.S.V.le w) a, w, a, inf_le_left⟩ (inf_le_inf_right _ le_sup_left)).trans (e ▸ v _ _ s)⟩

end Origin
end RankTwoForms
