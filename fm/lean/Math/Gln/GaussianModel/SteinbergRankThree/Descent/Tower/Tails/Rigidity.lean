import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Taylor.ConstantQuotient
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.ConstantQuotients
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.JetTails.FatPointDegree
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Tails.KernelGeneration

namespace SteinbergRankThree.Descent.Tower.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms RankTwoForms.Tails

variable {K : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {ε : ℝ}

section Term
variable {m : ℕ} {M D N A E C R : (Fun K.k).Sub Unit} {S : Set Site}

theorem leak_rigidityDefect_self_eq_excess (n : K.S.V.const N) (a : K.S.V.field A) : O.fibreImageRankLeak B m N N A = exc N A := by
  obtain p | p := (exc_nonneg N A).eq_or_lt
  · rw [O.fibreImageRankLeak_eq_zero_of_exc_eq_zero B m p, p]
  rw [O.fibreImageRankLeak_def, K.centre.freeze_const n, SitedFieldEmbedding.subsystemMap_subsys, ← SubsystemClass.full_sys, Spot.share_full, mul_one]
  simpa using Balls.over_map K.centre.toHom (Sys.over_sys.2 ⟨n, a, p⟩)

variable (O B m) in
theorem leak_rigidityDefect_projection_le (km : K.S.V.const M) (fd : K.S.V.field D) (kn : K.S.V.const N) (fa : K.S.V.field A) (fe : K.S.V.field E) (kr : K.S.V.const R)
    (c : Basis K.S.V.const C N E) (ae : A ≤ E) (le : R ≤ M ⊓ N) (on : On S N) (oa : On S A) (oe : On S E) (oc : On S C) (om : On Sᶜ M) (od : On Sᶜ D) :
    O.fibreImageRankLeak B m ((R ⊔ N ⊓ E ⊓ M) ⊓ (C ⊓ M)) (N ⊓ M) D ≤ exc R (D ⊔ A) + exc M D * (O.fibreImageRankLeak B m (N ⊓ E) N A - exc (N ⊓ E) A) := by
  have k := K.S.V.const.inf kn km
  have f := Class.sup _ fa fd
  have e : K.Moving (N ⊓ E) N A := (Ground.Moving.of_const kn kn fa le_rfl).inf fe
  have x {D} (f : K.S.V.field D) : K.Moving R (N ⊓ M) D := .of_const kr k f (by order)
  have y {D} (f : K.S.V.field D) : K.Moving (N ⊓ E ⊓ M) (N ⊓ M) D := ⟨Class.inf _ e.part (K.S.V.le km), k, f, by order⟩
  have z : K.Moving (C ⊓ M) (N ⊓ M) D := .of_const (Class.inf _ c.mem km) k fd (inf_le_inf_right _ c.le)
  have all : R ⊔ N ⊓ E ⊓ M ⊔ C ⊓ M = N ⊓ M := by
    rw [sup_assoc, ← Indep.sup_inf (by sites) (by sites), inf_sup_assoc_of_le _ c.le, inf_eq_left.2 c.span]; order
  have sub := O.fibreImageRankLeak_submodular B m ((x fd).sup (y fd)) z
  have move := (O.fibreImageRankLeak_le_add_exc_inf B m ((x fd).sup (y fd)) f).trans (add_le_add_left (O.fibreImageRankLeak_sup_le B m (x f) (y f)) _)
  have small := O.fibreImageRankLeak_le_exc_of_const B m z (Class.inf _ c.mem km)
  have rank {X} (o : On S X) : exc (X ⊓ M) D = exc M D * rk X := by rw [inf_comm, excess_inf_eq_mul_rk₂ om od (by sites)]
  have kernel : exc (N ⊓ M ⊓ (A ⊔ D)) D = exc (N ⊓ M) D - exc (N ⊓ M) (A ⊔ D) := by
    simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc _ (A ⊔ D), inf_eq_right.2 (le_sup_right : D ≤ A ⊔ D)]; ring
  have gap : exc (N ⊓ E) A = exc N A - exc N E := by simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 ae]; ring
  rw [all, leak_rigidityDefect_self_eq_excess k fd] at sub
  rw [O.fibreImageRankLeak_mul B m e km fd (by sites) on oa om od, kernel, Maass.excess_inf_sup_of_on_compl₂ on oa om od] at move
  rw [rank oc, c.rk] at small
  rw [gap, sup_comm D]
  linarith [O.fibreImageRankLeak_le_exc_of_const B m (x f) kr]

end Term

variable {N A E : ℕ → (Fun K.k).Sub Unit} {Y : (Fun K.k).Sub Unit} {Z : ℕ → Sys (Fun K.k)} {T : MovingFatPoint O B u}

theorem leak_rigidityDefect_le_excess_add_of_steady {s} (h : O.Small B) (top : Tendsto u (hyperfilter ℕ) atTop) (y : O.prod s = sys ⊤ Y) (le : ⟨s, 1, one_pos⟩ ≤ B)
    (steady : Steady K u Y N A E) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, O.fibreImageRankLeak B (u n) (N n ⊓ E n) (N n) (A n) ≤ exc (N n ⊓ E n) (A n) + rk (N n) * ε := by
  have lim := O.tendsto_error K.centre B u (X := fun n => O.ham K.centre ⟨s, 1, one_pos⟩ (u n)) (.of_forall fun _ => (O.fixed_hamming ..).isOver)
  rw [h.error_hamming_one _ top le] at lim
  simp only [O.fibreImageRankLeak_def]
  refine steady _ _ ⟨h.proper.nef_rest _, fun _ => O.isIdeal .., ⟨_, h.weight_pos, ?_⟩, by simpa [Origin₃.ham, y] using lim, fun x r => ?_⟩ ε e
  · filter_upwards [(h.tendsto_dot_div K.centre top).eventually_const_le (lt_two_mul_self h.weight_pos), top.eventually_gt_atTop 0] with n l p
    rwa [Surf.dot_smul_right, le_inv_mul_iff₀' (by simpa)] at l
  · simpa using (h.tendsto_share K.centre top x r).sub (O.tendsto_error K.centre B u (x.mono fun _ => K.centre.change.overSub))

theorem eventually_rigid (z : T.Serves Z) (g : (K.scaled u).Over fun n => sys (N n) (A n)) (h : (K.scaled u).Over fun n => sys (N n) (E n))
    (le : ∀ᶠ n in hyperfilter ℕ, A n ≤ E n) (e : 0 < ε) (spanned : Spanned (K.scaled u) ε Z fun n => sys (N n) (A n))
    (leak : ∀ᶠ n in hyperfilter ℕ, O.fibreImageRankLeak B (u n) (N n ⊓ E n) (N n) (A n) ≤ exc (N n ⊓ E n) (A n) + rk (N n) * ε) :
    ∀ᶠ n in hyperfilter ℕ, Block.RigidAt (T.probe n) (T.mass n) (7 * ε) (Z n) (sys (N n) (A n)) (sys (N n) (E n)) := by
  have serves := Taylor.serves_const₃ (G := N) z <| g.mono fun n o => ⟨(Sys.over_sys.1 o).1, fun z => by simp [z, exc] at o⟩
  filter_upwards [serves.exc_le_fibreImageRankLeak e, z.rational.over, g, h, le, spanned, leak] with n schwarz oZ oG oH le spanned leak
  have total : T.mass n = O.weight B * T.frame.κ n * exc (T.probe n).part (T.probe n).kernel := rfl
  have mass := T.mass_pos n
  generalize T.probe n = p at *
  obtain ⟨M, D, S, s, apart, om, od, eZ⟩ := (Z n).exists_off p.countable
  obtain ⟨σ, -, off⟩ := exists_perm_off_family (p.countable.union s) (X := fun _ : Unit => (⊤ : (Fun K.k).Sub Unit)) (fun _ => Class.top _) ![N n, A n, E n]
  obtain ⟨N, A, E, ⟨on, oa, oe⟩, ⟨eG, eH, eN⟩, le, leak⟩ : ∃ W X Y : (Fun K.k).Sub Unit, (On (p.sites ∪ S)ᶜ W ∧ On (p.sites ∪ S)ᶜ X ∧ On (p.sites ∪ S)ᶜ Y) ∧
      (sys W X = sys (N n) (A n) ∧ sys W Y = sys (N n) (E n) ∧ sys W ⊥ = sys (N n) ⊥) ∧ X ≤ Y ∧ O.fibreImageRankLeak B (u n) (W ⊓ Y) W X ≤ exc (W ⊓ Y) X + rk W * ε :=
    ⟨perm σ (N n), perm σ (A n), perm σ (E n), ⟨off 0, off 1, off 2⟩, ⟨sys_perm .., sys_perm .., by simpa using sys_perm σ (N n) ⊥⟩, by simpa,
      by simpa only [← Hom.map_inf, Origin₃.fibreImageRankLeak_perm, Emb.excess_hom_eq, Emb.rk_eq]⟩
  obtain ⟨R, or, r⟩ := spanned S _ M D N A eZ eG (Set.disjoint_compl_right_iff_subset.2 Set.subset_union_right) om od on oa
  clear spanned off
  replace or : On p.sitesᶜ R := On.mono or (by simp [apart.subset_compl_left])
  simp only [← eZ, ← eG, ← eH, Sys.over_sys] at oZ oG oH ⊢
  obtain ⟨⟨km, fd, -⟩, ⟨kn, fa, -⟩, -, fe, -⟩ := And.intro oZ (And.intro oG oH)
  obtain ⟨C, c, oc⟩ := (p.pt mass).exists_basis kn fe (p.countable.union s) on oe
  have op := p.on_part
  have size := mul_nonneg e.le (mul_nonneg (exc_nonneg M D) (rk_nonneg N))
  refine Block.Witness.rigid ⟨inf_le_of_right_le le, r.const, r.le, by linarith [r.spans], ?_⟩ S
  have small := leak_rigidityDefect_projection_le O B (u n) km fd kn fa fe r.const c le r.le on oa oe oc (by sites) (by sites)
  have x : K.Moving ((R ⊔ N ⊓ E ⊓ M) ⊓ (C ⊓ M)) (N ⊓ M) D :=
    ⟨Class.inf _ (Class.sup _ (K.S.V.le r.const) (Class.inf _ (Class.inf _ (K.S.V.le kn) fe) (K.S.V.le km))) (K.S.V.le (Class.inf _ c.mem km)),
      Class.inf _ kn km, fd, by have := c.le; order⟩
  have ox : On p.sitesᶜ ((R ⊔ N ⊓ E ⊓ M) ⊓ (C ⊓ M)) := by sites
  have split : R ≤ (R ⊔ N ⊓ E ⊓ M) ⊓ (C ⊓ M) ⊔ E := le_trans (b := (R ⊔ N ⊓ E ⊓ M) ⊓ (C ⊓ M) ⊔ N ⊓ E ⊓ M) (by
    rw [inf_sup_assoc_of_le _ le_sup_right, sup_comm (C ⊓ M), ← Indep.sup_inf (by sites) (by sites), inf_sup_assoc_of_le _ c.le, inf_eq_left.2 c.span]
    have := r.le; order) (by order)
  generalize (R ⊔ N ⊓ E ⊓ M) ⊓ (C ⊓ M) = X at *
  replace split := (inf_le_inf_right p.part split).trans_eq (Indep.sup_inf (by sites) (by sites))
  replace schwarz := schwarz (M ⊓ N) (D ⊔ ⊥) (X ⊓ p.part) (by rw [← eZ, ← eN, Maass.sys_mul om od (by sites) (Class.bot _)]) (by sites) (by sites)
    (Class.inf _ x.part (K.S.V.le p.part_mem)) (by have := x.le; order)
  rw [sup_bot_eq, p.value_const km kn om od on, excess_inf_eq_mul_rk₂ om od (by sites), inf_comm M, inf_comm p.part, sup_comm p.kernel,
    O.fibreImageRankLeak_mul B _ x p.part_mem p.kernel_mem ox (by sites) (by sites) (by simpa) (by simpa using p.on_kernel)] at schwarz
  refine (excess_mono₃ (c := X ⊓ p.part ⊔ E) (by order) (by order)).trans ((excess_sup_right_le _ (p.value M D ⊓ N) _).trans (schwarz.trans ?_))
  have := exc_nonneg M D
  linear_combination 3 * T.mass n * (small + r.inside + exc M D * leak) - 3 * O.fibreImageRankLeak B (u n) X (N ⊓ M) D * total

end SteinbergRankThree.Descent.Tower.Tails
