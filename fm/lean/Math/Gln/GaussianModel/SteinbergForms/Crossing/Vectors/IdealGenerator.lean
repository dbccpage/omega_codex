import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EndFrames
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.SectionRatio
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.SingleFibre
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.LimitKernels

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass RankTwoForms ValuedField Filling Topology Lin.Sub
open Filter (Tendsto)
open Canonical.Labels (exprs)
open HodgeMetricFramesVote (Approx)

variable {K : Lin} [Tensor K] [ValuedField K] {Q ι κ : Type} [Fintype ι] [Fintype κ] {ε δ θ : ℝ}
set_option linter.unusedSectionVars false

def relationFunctionDefect (R : K.Sub (ι ⊕ κ)) : ℝ := exc ⊤ (R.map .fst) + rk (R.comap .inr)

@[fun_prop] theorem bdd_relationDefect (R : Q → K.Sub (ι ⊕ κ)) : Bdd fun y => relationFunctionDefect (R y) := by unfold relationFunctionDefect; fun_prop

theorem relationFunctionDefect_eq (R : K.Sub (ι ⊕ κ)) : relationFunctionDefect R = Fintype.card ι - rk (R.map .fst) + rk (R.comap .inr) := by simp [relationFunctionDefect, excess_of_ge₂]

theorem abs_rk_sub_card_le_relationDefect (R : K.Sub (ι ⊕ κ)) : |rk R - Fintype.card ι| ≤ relationFunctionDefect R := by
  have := rk_map_fst_add R; have := rk_nonneg (R.comap .inr); have : rk (R.map .fst) ≤ Fintype.card ι := by simpa using rk_le_card (R.map .fst)
  rw [relationFunctionDefect_eq, abs_le]; constructor <;> linarith

theorem near_sub {X : K.Mod ι} {E : K.Sub ι} (h : rk E ≤ ε) : Near (0, ε) (X ⊔ sub E) X := ⟨le_rfl, E, h, by simp⟩

theorem near_rel (R R' : K.Sub (ι ⊕ κ)) (X : K.Mod ι) : Near (0, exc R R') ((sub R).relImage X) ((sub R').relImage X) := by
  convert ((Near.near_of_excess_le₂ (e := (0, exc R R')) le_rfl le_rfl).inf (X.comap .fst)).act (.ofMat .snd) <;> rw [act_ofMat] <;> ext <;> rw [mem_map_snd] <;>
    simp [Lin.Sub.Rel]

variable (w : Weight Q) [w.IsMean]

variable (ε) in
def Soft (X Y : Q → K.Mod ι) : Prop := ∃ d, Bdd d ∧ w d ≤ ε ∧ ∀ y, Near (ε, d y) (X y) (Y y)

namespace Soft
variable {w} {X Y Z : Q → K.Mod ι}

theorem of {d} (h : ∀ y, Near (0, d y) (X y) (Y y)) (l : w d ≤ ε) (b : Bdd d := by fun_prop) : Soft ε w X Y :=
  ⟨d, b, l, fun y => (h y).weaken ⟨(w.nonneg fun y => (h y).pos.2).trans l, le_rfl⟩⟩

theorem of_ae (h : ∀ᶠ y in w.ae, X y ≤ Y y) : Soft 0 w X Y := by
  classical
  refine .of (d := fun y => rk (if X y ≤ Y y then ⊥ else ⊤ : K.Sub ι)) (fun y => ⟨le_rfl, _, le_rfl, ?_⟩) ((w.mono_ae (g := fun _ => 0) (h.mono fun _ h => by simp [h])).trans (by simp))
  split_ifs <;> simp [*]

protected theorem trans : Soft ε w X Y → Soft δ w Y Z → Soft (ε + δ) w X Z
  | ⟨d, _, l, h⟩, ⟨e, _, m, k⟩ => ⟨fun y => d y + e y, by fun_prop, by rw [w.map_add]; linarith, fun y => (h y).trans (k y)⟩

theorem imp {X' Y' : Q → K.Mod κ} (k : ∀ y e, Near e (X y) (Y y) → Near e (X' y) (Y' y)) : Soft ε w X Y → Soft ε w X' Y' | ⟨d, b, l, h⟩ => ⟨d, b, l, fun y => k y _ (h y)⟩

theorem weaken (l : ε ≤ δ) : Soft ε w X Y → Soft δ w X Y | ⟨d, b, m, h⟩ => ⟨d, b, m.trans l, fun y => (h y).weaken ⟨l, le_rfl⟩⟩

end Soft

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {P : Type} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P}

theorem exists_complement {A : Y.Pt → K.Sub ι} (h : Approx Y {Y.gauss.mean} A) {r} (pos : 0 ≤ r) (l : (Y.gauss.mean fun y => max (exc ⊤ (A y) - r) 0) < ε) :
    ∃ C : K.Sub ι, rk C ≤ r ∧ ∃ d, Bdd d ∧ Y.gauss.mean d ≤ ε ∧ ∀ y, Near (0, d y) (ball 0) (lat C ⊔ lat (A y)) := by
  obtain ⟨D, κ, _, f, m, d⟩ := h.spanned (div_pos (sub_pos.2 l) three_pos)
  obtain ⟨S, s, o⟩ := Y.exists_sites fun x : _ × _ => ⟨_, m x.1 x.2⟩
  have := (Y.gauss.base_graph_of_matrix_mem_ring (⟨_, m · ·⟩)).map .snd
  obtain ⟨M, le, few, gen⟩ := Cover.Rational.exists_le_rk_span_le_and_gens_le (w := Y.gauss.mean) (Z := A) (U := ball 0) (R := ⊤) (ε := ε) (fun y => (SteinbergRankThree.Bop.toMap (f.map (· y))).graph.map .snd) s
    (fun y => (On S).map (FilledFibreForms.on_toMap fun i j => o (i, j) y)) ⟨0, by simp [lat]⟩ pos (by
      refine (Y.gauss.mean.mono (g := fun y => letI d := dist (SteinbergRankThree.Bop.toMap (f.map (· y))).range (A y); max (exc ⊤ (A y) - r) 0 + d + d) fun y => ?_).trans_lt
        (by rw [Weight.map_add, Weight.map_add]; linarith)
      rw [← relImage_top]
      exact add_le_add (max_le (by
        linarith! [excess_triangle₄ ⊤ (A y) (SteinbergRankThree.Bop.toMap (f.map (· y))).range, (excess_le_dist₂ (A y) (SteinbergRankThree.Bop.toMap (f.map (· y))).range).trans_eq (dist_comm ..),
          le_max_left (exc ⊤ (A y) - r) 0]) (by positivity)) (excess_le_dist₂ ..))
  exact ⟨_, few, _, by fun_prop, gen, fun y => (((Near.iff_gens (Y := M ⊔ sub (A y)) .rfl).2 (by simp)).inf (ball 0)).mono (by simp) (by
    rw [inf_comm, sup_inf_assoc_of_le _ le]; exact sup_le_sup_right (le_lat_iff.2 ⟨le_rfl, le⟩) _)⟩

variable (F : Cover.Framed Y V pt)
include F

theorem exprs_spec {A : Y.Pt → K.Sub ι} (h : (exprs V pt).Mem A) : Approx Y {Y.gauss.mean} A ∧ (∃ r, Tendsto (rk <| A ·) Y.gauss.mean.ae (𝓝 r)) ∧
    ∃ (k : ℕ) (T : Fin k → _) (ψ : _) (R : K.Sub _), (∀ i, V.Fits (T i) (ψ i)) ∧ A = fun y => R.relImage (Frame.block T ψ (pt y)) := by
  obtain ⟨k, T, ψ, R, f, rfl⟩ : ∃ (k : ℕ) (T : Fin k → _) (ψ : _) (R : K.Sub _), (∀ i, V.Fits (T i) (ψ i)) ∧ A = fun y => R.relImage (Frame.block T ψ (pt y)) := by
    obtain ⟨κ, _, B, R, rfl⟩ := h
    choose T ψ f eq using fun k => (B k).2
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    refine ⟨k, T ∘ e.symm, ψ ∘ e.symm, R.relComp (Lin.Map.ofMat (.pull (Prod.map e id))).graph, fun _ => f _, funext fun y => ?_⟩
    rw [relImage_relComp]; congr 1; ext x
    simp only [← eq, mem_relImage, Lin.Map.rel_graph, Frame.block]
    exact ⟨fun m => ⟨x ∘ Prod.map e.symm id, by simpa using fun i => mem_pi.1 m (e.symm i), by ext ⟨_, _⟩; simp⟩, fun ⟨z, m, k⟩ => k ▸ by simpa using fun i => mem_pi.1 m (e i)⟩
  exact ⟨.relImage (.pi fun i => F.algebraic (f i).mem _) R, (V.exists_tendsto_relImage (fun i => ⟨(f i).mem, (f i).wide⟩) R ⊥).imp fun _ t => by simpa using! t.comp F.generic,
    _, _, _, _, f, rfl⟩

theorem exists_total {A : Y.Pt → K.Sub (ι ⊕ κ)} (h : (exprs V pt).Mem A) (fn : ∀ y, (A y).comap .inr = ⊥) (p : 0 < ε) :
    ∃ B, (exprs V pt).Mem B ∧ A ≤ B ∧ Y.gauss.mean (relationFunctionDefect <| B ·) ≤ 3 * ε ∧
      Soft (4 * ε) Y.gauss.mean (fun y => (sub (B y)).relImage (ball 0)) fun y => (sub (A y)).relImage (ball 0) := by
  obtain ⟨a, ⟨r, t⟩, -⟩ := exprs_spec F ((exprs V pt).map .fst h)
  have near := Metric.tendsto_nhds.1 t _ (half_pos p)
  obtain ⟨C, rank, d, _, small, gen⟩ := exists_complement a (r := Fintype.card ι - r) (sub_nonneg.2 (le_of_tendsto' t fun _ => by simpa using rk_le_card (ι := ι) _))
    ((Y.gauss.mean.mono_ae (g := fun _ => ε / 2) (near.mono fun y l => max_le (by simp [excess_of_ge₂]; linarith [(abs_lt.1 l).1]) (half_pos p).le)).trans_lt (by simpa : _ < ε))
  have le : (Y.gauss.mean fun y => relationFunctionDefect (A y ⊔ C.map .inl)) ≤ 3 * ε := (Y.gauss.mean.mono_ae (g := fun y => d y + d y + ε) (near.mono fun y l => by
    have a := (gen y).rk_le; have b := rk_map_fst_add (A y); have c := rk_map_fst_add (A y ⊔ C.map .inl)
    have e : (A y ⊔ C.map .inl).map .fst = C ⊔ (A y).map .fst := by rw [Lin.Sub.map_sup, sup_comm]; congr 1; ext; simp
    simp [fn] at a b; rw [relationFunctionDefect_eq]; rw [e] at c ⊢
    linarith [(abs_lt.1 l).2, rk_sup_le (A y) (C.map .inl), rk_map_le (.inl : GaussianFoundations.Mat ι (ι ⊕ κ)) C])).trans (by rw [Weight.map_add, Weight.map_add]; simp; linarith)
  refine ⟨_, Canonical.FunctionFieldWithConstants.Mem.sup h ((exprs V pt).const (C.map .inl)), fun _ => le_sup_left, le, .of (fun y => ?_) (d := fun y => d y + rk ((A y ⊔ C.map .inl).comap .inr)) ?_⟩
  · refine (((gen y).relImage _).trans ((near_sub (E := (A y ⊔ C.map .inl).comap .inr) le_rfl).left fun z m => ?_)).weaken (by simp)
    obtain ⟨_, both, r⟩ := mem_relImage.1 m
    obtain ⟨c, k, x, m, rfl⟩ := mem_sup.1 both
    obtain ⟨u, s⟩ := mem_map_fst.1 (show x ∈ (sub (A y)).map .fst by simpa using (mem_inf.1 m).1)
    have t : (sub (A y ⊔ C.map .inl)).Rel c 0 := by rw [Hom.map_sup, Hom.map_map]; exact le_sup_right (a := sub (A y)) (mem_map.2 ⟨c, (mem_inf.1 k).1, by ext (_ | _) <;> simp⟩)
    exact mem_sup.2 ⟨u, mem_relImage.2 ⟨x, (mem_inf.1 m).2, s⟩, z - u, by
      rw [Hom.map_comap, ← relImage_bot]; exact mem_relImage.2 ⟨0, zero_mem _, by simpa using (r.sub t).sub (sub.mono le_sup_left s)⟩, by simp⟩
  rw [Weight.map_add]; grw [small, (Y.gauss.mean.mono (g := fun y => relationFunctionDefect (A y ⊔ C.map .inl)) fun _ => le_add_of_nonneg_left (exc_nonneg ..)).trans le]; linarith

theorem exists_generator {I : Y.Pt → K.Mod Unit} (h : (exprs V pt).Lat I) (int : ∀ y, I y ≤ ball 0) (p : 0 < ε) :
    ∃ B : _ → K.Sub (Unit ⊕ Unit), (exprs V pt).Mem B ∧ Y.gauss.mean (relationFunctionDefect <| B ·) ≤ ε ∧
      Soft ε Y.gauss.mean (fun y => (sub (B y)).relImage (ball 0)) I ∧ Soft ε Y.gauss.mean I fun y => (sub (B y)).relImage (ball 0) := by
  obtain ⟨ι, _, A, h, rfl⟩ := h
  have := Fintype.ofFinite ι
  obtain ⟨B, m, le, small, soft⟩ := exists_total F h (fun y => sub_le_ball_iff.1 (le_trans (by rw [Hom.map_comap, ← relImage_bot]; exact relImage_mono le_rfl bot_le) (int y)))
    (div_pos p four_pos)
  obtain ⟨C, rank, d, _, few, gen⟩ := exists_complement (ε := ε) ((exprs_spec F m).1.comap .inl) zero_le_one ((Y.gauss.mean.mono (g := (relationFunctionDefect <| B ·)) fun y => max_le (by
    simp [excess_of_ge₂]; linarith [(abs_le.1 (abs_rk_sub_card_le_relationDefect (B y))).1, rk_map_snd_add (B y), rk_le_one ((B y).map .snd)]) ((abs_nonneg _).trans (abs_rk_sub_card_le_relationDefect _))).trans_lt (by linarith))
  obtain ⟨v, eq⟩ : ∃ v : K.Map Unit ι, v.act (ball 0) = lat C := (Cover.Rational.split_top K).exists_basis (ι := Unit) trivial (by simpa) |>.imp fun _ => And.right
  have e (y) : (sub ((v.prod 1).preimage (B y))).relImage (ball 0) = (sub (B y)).relImage (lat C) := by
    rw [← eq]; ext; simp [Lin.Sub.Rel, Lin.Map.act]
  refine ⟨_, Canonical.FunctionFieldWithConstants.Mem.preimage m (v.prod 1), (Y.gauss.mean.mono (g := (relationFunctionDefect <| B ·)) fun y => add_le_add ?_ (congrArg rk (by ext; simp [mem_comap])).le).trans (by linarith), ?_⟩
  · refine le_trans (excess_mono₃ (by simp) fun x m => ?_) (v.excess_preimage_le₄ ⊤ _)
    exact mem_map_fst.2 ((mem_map_fst.1 (Lin.Map.mem_preimage.1 m)).imp (by simp [Lin.Sub.Rel]))
  simp only [e]
  refine ⟨(soft.weaken (by linarith)).imp fun _ _ h => h.left (by gcongr; exact lat_le_ball _), .of (fun y => (((gen y).relImage (sub (B y)))).mono (by gcongr; exact le y) fun z m => ?_) few⟩
  obtain ⟨_, both, r⟩ := mem_relImage.1 m
  obtain ⟨c, k, x, m, rfl⟩ := mem_sup.1 both
  exact mem_relImage.2 ⟨c, k, by simpa using r.sub (show (sub (B y)).Rel x 0 by simpa [← relPreimage_bot] using (mem_inf.1 m).1)⟩

end SteinbergForms.Crossing.Diagonal
