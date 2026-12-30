import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Axes
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.RankDrop
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Sites
import Gln.GaussianModel.RankTwo.Points.Cuts.Chains
import Gln.GaussianModel.RankTwo.Points.Rows.Algebraic
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Points Points.Grid Component.JetRanks
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {A B : F.Pt → F.K.Sub Unit} {σ v b d η : ℝ}

namespace Axes
variable (x : Axes F) (m r D q M u : ℕ) [NeZero M]

def jets : Jets F.K.Res (Draw F) (Fin (r * u)) (Fin m) x.sites x.Λ.sites ((M * u : ℕ) : ℝ)⁻¹ where
  N := (red ((plane M x.P x.disjoint).fst.polys (1 / M))).pow _
  ev ω y := (plane M x.P x.disjoint).res ((x.mesh r 0 0 M u ⊥ ω).ev _ y)
  subset := Set.subset_union_right
  on_N := On.inr ((On _).pow ((plane M x.P x.disjoint).on_red_polys _))
  on_ev _ _ := (plane M x.P x.disjoint).on_res _
  excessPreimageEval ω y _ _ o o' := ((x.mesh r 0 0 M u ⊥ ω).rankModulo_pow_preimage_eq_div y o o').trans (div_eq_mul_inv ..)

abbrev window (A : F.Pt → F.K.Sub Unit) (i : ℝ) (ω : Draw F) := (x.mesh r D q M u A ω).window (Fin (2 * D)) (Fin m) i

def rank (A : F.Pt → F.K.Sub Unit) (i : ℝ) (Y : F.K.Res.Sub Unit) : ℝ := M * (x.jets m r M u).rank (drawMean F) (x.window m r D q M u A i) Y

theorem rank_top (A i) : x.rank m r D q M u A i ⊤ = M * drawMean F fun ω => (x.mesh r D q M u A ω).rank (Fin m) (x.window m r D q M u A i ω) (1 / M) univ := by
  simp only [rank, Jets.rank, pow_top, inf_top_eq]; rfl

variable {m r D q M u}

theorem on_window {U} (o : ∀ z, On U (A z)) (i ω y) : On (x.P.low.sites ∪ U) (x.window m r D q M u A i ω y) :=
  (x.mesh r D q M u A ω).on_window y fun _ => o _

theorem off_window (o : ∀ z, On x.sitesᶜ (A z)) (i ω y) : On x.Λ.sitesᶜ (x.window m r D q M u A i ω y) :=
  On.compl (x.on_window o i ω y) (x.disjoint.symm.union_right (disjoint_compl_right.mono_left Set.subset_union_right))

theorem window_mono {i} (h : ∀ z, A z ≤ B z) : x.window m r D q M u A i ≤ x.window m r D q M u B i := fun ω y =>
  (x.mesh r D q M u A ω).window_mono y (A := (x.mesh r D q M u B ω).A) fun _ => h _

theorem step {T g Y Y'} {a c i : ℝ} (oa : ∀ z, On x.sitesᶜ (A z)) (ob : ∀ z, On T (B z)) (d : Disjoint x.sites T) (o : On (x.sites ∪ T)ᶜ g) (o' : On x.sitesᶜ Y')
    (l : g ≤ Y) (l' : Y' ≤ Y) (hi : 0 ≤ i) (hD : 0 < D) (hq : 0 < q) (hu : 0 < u)
    (gain : ∀ y, a ≤ (drawMean F fun ω => exc ((g ⊔ Y').pow _) (x.window m r D q M u (fun z => A z ⊔ B z) i ω y)) -
      drawMean F fun ω => exc (Y'.pow _) (x.window m r D q M u (fun z => A z ⊔ B z) i ω y))
    (block : ∀ y, (drawMean F fun ω => exc ⊤ (x.window m r D q M u B 0 ω y)) ≤ c) :
    r * a - rk g * (r * c - x.rank m r D q M u B 0 ⊤) ≤ x.rank m r D q M u A i Y - x.rank m r D q M u A i Y' := by
  have off (z) : On x.sitesᶜ (B z) := On.compl (ob z) d
  let C := x.window m r D q M u (fun z => A z ⊔ B z) i
  have good := ae_good M x.P x.disjoint (M * u) (r * u) (D * q) (π := fun i => -LocalRingAtPrime.dir (F.p i)) (.of_forall fun _ => .neg_left (LocalRingAtPrime.associated_dir _)) off
    (show 0 < (q : ℝ)⁻¹ by positivity)
  have same (Z y) : (drawMean F fun ω => exc Z (C ω y ⊔ x.window m r D q M u B 0 ω y)) = drawMean F fun ω => exc Z (C ω y) :=
    Weight.congr_ae _ <| good.mono fun ω _ => congrArg _ <| sup_eq_left.2 <|
      ((x.mesh r D q M u B ω).window_le y (by simpa [hq.ne', two_mul] using hD) le_rfl hi).trans (x.window_mono (fun _ => le_sup_right) ω y)
  have j := (x.jets m r M u).step (drawMean F) (W := x.window m r D q M u A i) (U := x.window m r D q M u B 0) (D := C ⊔ x.window m r D q M u B 0)
    (T := T) (x := a) (by positivity) (le_sup_of_le_left (x.window_mono fun _ => le_sup_left)) le_sup_right
    (fun ω y => On.mono (x.on_window ob 0 ω y) (by gcongr; exact Set.subset_union_left)) (x.off_window off 0)
    (fun ω y => (On _).sup (x.off_window (fun z => (On _).sup (oa z) (off z)) i ω y) (x.off_window off 0 ω y)) o o' l l' (by simpa only [Pi.sup_apply, same] using gain) block
  have := NeZero.pos M
  have e (y : ℝ) : M * (Fintype.card (Fin (r * u)) * y * ((M * u : ℕ) : ℝ)⁻¹) = r * y := by simp only [Fintype.card_fin]; push_cast; field_simp
  replace j := mul_le_mul_of_nonneg_left j M.cast_nonneg
  rwa [mul_sub, e, mul_left_comm, mul_sub (M : ℝ), e, mul_sub (M : ℝ)] at j

end Axes

variable [a : HasLim A] [k : HasLim B] [F.gauss.IsMeanExchangeable A] {r m : ℕ}

theorem wears_of_bezout (shares : Shares F) (fills : Fills F (sampledSystem₂ ⊤ B) v r m η) (ae : F.gauss.ae ≤ F.typicalPt)
    (ra : ∀ᶠ z in F.typicalPt, rk (A z) = 1 - σ) (rb : ∀ z, rk (B z) = 1 - v) (block : F.Algebraic F.typicalPt B (v * b))
    (both : ∀ g S, (∀ z, On S (A z)) → (∀ z, On Sᶜ (perm g (B z))) → F.Algebraic F.typicalPt (fun z => A z ⊔ perm g (B z)) (σ * v * b))
    (bezout : ∀ᶠ x in axes F, ∃ i : ℕ, ∀ᶠ D in atTop, ∀ᶠ q in atTop, ∀ᶠ M in atTop, ∀ [NeZero M], ∀ᶠ u in atTop, x.rank m r D q M u A i ⊤ ≤ σ * m * d)
    (hσ : 0 < σ) (hv : 0 < v) (hb : 1 ≤ b) (hη : 0 ≤ η) (hr : 0 < r) (hm : 0 < m) :
    F.gauss.CutSharesBoundedOffCountable ⊤ (fun z => red (A z)) (fun z => red (B z)) (d / r * σ) ((301 * b / m + η) * (σ * v)) := by
  obtain ⟨⟨S, s, oa⟩, T, t, ob⟩ := And.intro a.out k.out
  refine ⟨S, T, s, t, fun n Y π c => ?_⟩
  have oc (l z) : On (π l '' T) (perm (π l) (B z)) := On.image (ob z) _
  have rc (l z) : rk (perm (π l) (B z)) = 1 - v := by simpa using rb z
  have apart (l : Fin n) (z) : Indep (A z) (perm (π l) (B z)) := On.indep (oa z) (oc l z) (c.sites l l.2).1
  choose g le small off gain using fun l : Fin n => exists_section F.gauss (A := fun z => red (A z)) (B := fun z => red (perm (π l) (B z))) s (t.image (π l))
    (c.sites l l.2).1 (fun z => Point.on _ (oa z)) (fun z => Point.on _ (oc l z)) (c.sites l l.2).2 (c.anti l.1.le_succ)
    ((ra.filter_mono ae).mono fun z h => by simpa using h) (by simpa using rb) hσ.le hv.le (show 0 < σ * b / m by positivity)
  have sh (l : Fin n) := shares (mul_pos hσ hv) hb (both (π l) S oa fun z => On.compl (oc l z) (c.sites l l.2).1)
    (ra.mono fun z h => by rw [(apart l z).rk_sup, h, rc]; ring)
  have o (Z : F.K.Res.Sub Unit) : ∀ᶠ x in axes F, On x.sitesᶜ Z := let ⟨_, u, o⟩ := exists_on Z; (eventually_avoids u).mono fun _ => On.compl o
  obtain ⟨x, free, avoid, ⟨i, h⟩, k⟩ := ((eventually_off A).and <|
    (eventually_all.2 fun l : Fin n => (eventually_avoids (t.image (π l))).and ((o (g l)).and (o (Y (l + 1))))).and <| bezout.and <|
    eventually_all.2 fun l : Fin n => (sh l (g l ⊔ Y (l + 1))).and <| (sh l (Y (l + 1))).and <|
      (shares hv hb (block.perm (π l)) (.of_forall (rc l)) ⊤).and (fills (fun z => perm (π l) (B z)) (by simpa using sampled_perm (π l) ⊤ B))).exists
  obtain ⟨D, hD, h, k⟩ := ((eventually_gt_atTop 0).and <| h.and <| eventually_all.2 fun l =>
    ((k l).1 m i).and <| ((k l).2.1 m i).and <| ((k l).2.2.1 m 0).and (k l).2.2.2).exists
  obtain ⟨q, hq, h, k⟩ := ((eventually_gt_atTop 0).and <| h.and <| eventually_all.2 fun l => (k l).1.and <| (k l).2.1.and <| (k l).2.2.1.and (k l).2.2.2).exists
  obtain ⟨M, hM, h, f⟩ := ((eventually_gt_atTop 0).and <| h.and <| eventually_all.2 fun l => (k l).2.2.2).exists
  have := NeZero.of_pos hM
  obtain ⟨u, hu, h, f⟩ := ((eventually_gt_atTop 0).and <| h.and <| eventually_all.2 fun l => f l).exists
  let G (l) := F.gauss fun z => exc (Y l) (Y (l + 1) ⊔ (red (A z) ⊔ perm (π l) (red (B z))))
  have step (l : Fin n) : r * m * (G l - (301 * b / m + η) * (σ * v)) ≤ x.rank m r D q M u A i (Y l) - x.rank m r D q M u A i (Y (l + 1)) := by
    refine le_trans ?_ (x.step (a := m * G l - 201 * (σ * v) * b) (c := 100 * v * b + m * v) free (oc l) (avoid l).1
      (by rw [Set.compl_union]; exact On.inter (avoid l).2.1 (off l)) (avoid l).2.2 (le l) (c.anti l.1.le_succ) i.cast_nonneg hD hq hu (fun y => ?_) fun y => ?_)
    · have := mul_le_mul_of_nonneg_right (small l) (show 0 ≤ r * (100 * v * b + η * m * v) by positivity)
      rw [show r * m * (G l - (301 * b / m + η) * (σ * v)) = r * (m * G l - (301 * b + η * m) * (σ * v)) by field_simp, x.rank_top]
      nlinarith only [this, f l, rk_nonneg (g l)]
    · have := mul_le_mul_of_nonneg_left (gain l) m.cast_nonneg
      have lo := (abs_le.1 ((k l).1 r M u y)).1; have hi := (abs_le.1 ((k l).2.1 r M u y)).2
      rw [mul_sub, show m * (σ * b / m * v) = σ * v * b by field_simp] at this
      simp only [red.map_sup_of_indep (apart l _), red.map_perm] at this lo hi; linarith only [this, lo, hi]
    · simpa [Weight.share, excess_eq_rank_sub_rank_inf₂ ⊤ (perm _ _), rb] using (abs_le.1 ((k l).2.2.1 r M u y)).2
  rw [Fin.forall_iff] at step; dsimp only at step
  have sum := sum_le_sum fun l (h : l ∈ range n) => step l (mem_range.1 h)
  rw [sum_range_sub' fun l => x.rank m r D q M u A i (Y l), ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at sum
  have lo : 0 ≤ x.rank m r D q M u A i (Y n) := mul_nonneg M.cast_nonneg (Weight.nonneg _ fun _ => exc_nonneg ..)
  have hi : x.rank m r D q M u A i (Y 0) ≤ x.rank m r D q M u A i ⊤ := mul_le_mul_of_nonneg_left (Weight.mono _ fun _ => by gcongr; exact le_top) M.cast_nonneg
  rw [← sub_le_iff_le_add]; refine le_of_mul_le_mul_left (sum.trans ?_) (by positivity)
  rw [show r * m * (d / r * σ) = σ * m * d by field_simp]; linarith only [lo, hi, h]

end RankTwoForms.Congruence.Fibre.Lines
