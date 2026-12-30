import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.CommutingTilts
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.FreeObjectsToBundles
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.AlgebraicallyClosed

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub Galois Roots Topology MeasureTheory
open Filter hiding map comap
variable {L Ω : Lin} [World L] {ι : Type} [Finite ι] {T : Set Site} {B C : L.Sub ι} {F' F : L.Sub Unit}

theorem le_of_pieces {Q : L.Sub Unit → Prop} (f : L.Sub Unit → ℝ) {c K : ℝ} (c0 : 0 ≤ c) (k0 : 0 ≤ K) (h : IsSubbundlePair F' F) (lo : Q F') (hi : Q F)
    (q : ∀ s, Q (step F' F s)) (H : ∀ X Y s, Q X → Q Y → IsSubbundlePair X Y → f Y - f X ≤ c * s * (rk Y - rk X) + K * h0 X Y (-s)) :
    f F - f F' ≤ c * (ht F' - ht F) := by
  have t := ((((tendsto_h0 h).comp tendsto_neg_atTop_atBot).const_mul K).add ((tendsto_h1 h).const_mul c)).const_add (c * (ht F' - ht F))
  simp only [mul_zero, add_zero, Function.comp] at t
  refine ge_of_tendsto t ((eventually_ge_atTop 0).mono fun t p => ?_)
  have mid := HarderNarasimhanLattice.le_of_increments (f := fun s => f (step F' F (-s)) + c * ht (step F' F (-s))) (m := fun s => c * rk (step F' F (-s)))
    (neg_le_self p) fun t s _ l _ => by
      have r := subquotient_step_step_of_le h (neg_le_neg l)
      linear_combination H _ _ (-t) (q _) (q _) r + K * (slopesLe_iff r).1 ((slopesLe_step h _).sub (step_le h _)) +
        c * slopesGe_zero.1 (slopesGe_step h (-s)) _ r.left (le_step h _) r.le
  have bot := H _ _ (-t) (q (-t)) hi (subquotient_step_right h _)
  have e := h1_step h (-t)
  rw [(slopesLe_step h _).h0_eq (subquotient_step_right h _) (by simp)] at bot; rw [neg_neg] at mid e
  linear_combination mid + bot - c * e + H _ _ t lo (q t) (subquotient_left_step h t) + c * ht_step_le_left h t + K * h0_sub_le (subquotient_left_step h t) (subquotient_step_right h t) (-t)

theorem C4.piece (h : C4 L) {t : Tilt (L.Sub ι)} (o : t.All (On Tᶜ).Mem) (f' : On T F') (f : On T F) (p : IsSubbundlePair F' F) (c : Bdl C) (s w : ℝ) :
    t.deg 0 (C ⊓ F.pow ι) - t.deg 0 (C ⊓ F'.pow ι) + (w - s) * (rk (C ⊓ F.pow ι) - rk (C ⊓ F'.pow ι)) ≤
      (rk F - rk F') * t.h0 0 w + h0 F' F (-s) * Nat.card ι := by
  have k := (h 0 0 o (t' := .nil) ⟨⟩ (On _).bot (On _).top (by simpa) (by simpa) whole p).symm
  have b := Bdl.left (κ := Unit) c
  have r := k.pair.inf (.refl b)
  have e (F : L.Sub Unit) : F.right ι ⊓ C.left Unit = (C ⊓ F.pow ι).left Unit := by rw [left_inf, pow_left, ← pow_right, pow_unit, inf_comm]
  have n : (Tilt.nil.hn 0).h0 F' F (-s) = h0 F' F (-s) := by simp [h0, HarderNarasimhanLattice.h0, Tilt.deg]
  have := ((HarderNarasimhanLattice.le_h0 _ r r.2 r.le le_rfl _).trans (HarderNarasimhanLattice.h0_inf_le _ k.pair b _)).trans (k.h0_le_add s (w - s))
  simpa [e, n, Tilt.deg, Tilt.tens, ← left_inf, ht_left (Bdl.inf c (Bdl.pow p.1)), ht_left (Bdl.inf c (Bdl.pow p.2))] using this

variable [Tensor Ω] [Complete Ω] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  {j : SitedFieldEmbedding L Ω} (c4 : C4 L)
include c4

theorem C4.neutral_of_image [MeasurableSpace G] [BorelSpace G] {u : Label Ω G} (k : HasCocycle j u) (cT : T.Countable) (o : u.In (On T))
    {A : G → Ω.Sub ι} (h : u.HasIntegral A (j C)) (c : Neutral C) (b : On Tᶜ B) (a : ∀ t, On Tᶜ (A t)) (e : ∀ t, rk (A t) = rk B)
    (pos : ∀ ε > 0, 0 < rk (u {t | dist (A t) (j B) < ε})) : Neutral B := by
  let Q (F : L.Sub Unit) := On T F ∧ u.Inv (j F)
  have same {F} (q : Q F) : rk (C ⊓ F.pow ι) = rk B * rk F := by
    simpa only [← Lax.map_pow, ← Hom.map_inf, Emb.rk_eq] using share h o a e (j.on q.1) q.2
  have graded (t : Tilt (L.Sub ι)) (o : t.All (On Tᶜ).Mem) w {F' F} (p : IsSubbundlePair F' F) (q' : Q F') (q : Q F) :=
    le_of_pieces (Q := Q) (fun F => t.deg 0 (C ⊓ F.pow ι) + (w * rk B - t.h0 0 w) * rk F) (rk_nonneg B) (Nat.card ι).cast_nonneg p q' q
      (fun s => ⟨on_step p q'.1 q.1 s, k.inv_piece p q'.2 q.2 s⟩) fun X Y s x y p => by
        have := c4.piece o x.1 y.1 p c.1 s w; rw [same x, same y] at this; linarith
  let t := Tilt.cons 2 B .nil
  have bound {F} (f : Bdl F) (q : Q F) : 2 * rk (C ⊓ F.pow ι ⊓ B) ≤ (t.h0 0 (-1) + rk B) * rk F := by
    have sub := graded t ⟨b, ⟨⟩⟩ (-1) (isSubbundlePair_bot f) (by simp [Q]) q
    have quot := graded .nil ⟨⟩ 0 (isSubbundlePair_top f) q (by simp [Q])
    have z := mul_nonpos_of_nonpos_of_nonneg (Tilt.nil.h0_le (0 : ι → L.Div) (w := 0) fun X x => by simpa [Tilt.deg] using ht_nonneg x)
      (sub_nonneg.2 (rk_le_one F))
    generalize t.h0 0 (-1) = m at sub
    simp [Tilt.deg, t, c.2] at sub quot; linarith
  have top : rk B ≤ t.h0 0 (-1) := le_of_forall_pos_le_add fun ε p => by
    have v : MeasurableSet {t | dist (A t) (j B) < ε / 2} := measurableSet_lt (h.measurable.dist stronglyMeasurable_const).measurable measurable_const
    obtain ⟨E, -, q⟩ : j.range (u {t | dist (A t) (j B) < ε / 2}) := by
      convert (h.inf (Label.hasIntegral_on o (j.on b))).event_mem (F := j.range)
        (SubField.HasPackings.image _ fun ι _ _ => (World.exists_packing ι).imp fun _ h => by simp [h.1]) ⟨C ⊓ B, by simp⟩ cT o
        (fun t => (On _).inf (a t) (j.on b)) (rk B - ε / 4) using 4
      rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, e, j.rk_eq]; grind
    have on : On T E := j.on_iff.1 (q ▸ o _)
    have lim : 2 * rk (C ⊓ E.pow ι ⊓ B) ≤ (t.h0 0 (-1) + rk B) * rk E := by
      refine le_on_closure (f := fun F => 2 * rk (C ⊓ pow ι F ⊓ B)) (g := fun F => _ * rk F) (s := {F | Bdl F ∧ Q F}) (fun F f => bound f.1 f.2)
        (by fun_prop) (by fun_prop) (Metric.mem_closure_iff.2 fun δ d => ?_)
      obtain ⟨a, s, d⟩ := Tilt.exists_step_near E d
      exact ⟨_, ⟨Tilt.bundle_tilt_step .., Tilt.All.on_step _ (by simpa) _, k.inv_step (by simp [q, u.in_inv _]) _ _⟩, (dist_comm ..).trans_lt d⟩
    have d := (excess_le_dist₂ ..).trans (dist_event_le (ε := ε / 2) h o (j.on b) v fun _ h => le_of_lt h)
    have p := pos _ (half_pos p)
    simp only [← q, ← Lax.map_pow, ← Hom.map_inf, Emb.rk_eq, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right] at d p
    rw [same ⟨on, q ▸ u.in_inv _⟩, inf_right_comm] at d
    exact le_of_mul_le_mul_right (by linarith) p
  have x := t.bundle_tilt_step 0 1
  rw [t.h0_step] at top; generalize t.step 0 1 = X at x top
  have z : ht X + dist X B ≤ 0 := by simp [Tilt.deg, t] at top; rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]; linarith
  obtain rfl : X = B := dist_le_zero.1 (by linarith [ht_nonneg x])
  exact neutral_iff_le.2 ⟨x, by simpa using z⟩

theorem C4.neutral_of_algebraic [Theory] [T2Space G] {N : SubField Ω} (E : GalExt ((neutralSubfield L).image j) N G) (s : (Neutral : Class L).HasSwaps)
    (m : N (j B)) : Neutral B := by
  borelize G
  have r := (rich_neutrals_of_hasSwaps s).image j
  obtain ⟨R, cR, o⟩ := exists_on B
  obtain ⟨u, T, d, n⟩ := (Theory.out Ω).exists_normal E r cR
  have f := (Theory.out Ω).normalFacts r n
  have b := On.compl o d.symm
  have a t : On Tᶜ (E t (j B)) := let ⟨R, l, c, h⟩ := j.on b; ⟨R, l, c, fun g k => by rw [← (E t).map_perm g m, h g k]⟩
  obtain ⟨C, c, e⟩ := f.direct_image m (j.on b)
  refine c4.neutral_of_image (j := j) (fun A cA => ?_) n.countable n.on ⟨(Label.hasIntegral_of_continuous (E.continuous m) n.on a).1, e.symm⟩ c b a
    (fun t => ((E t).rk_eq m).trans (j.rk_eq B)) fun ε p => ?_
  · obtain ⟨g, d⟩ := Site.exists_disjoint n.countable (n.countable.union cA)
    rw [Set.disjoint_union_left] at d
    obtain ⟨c, k, -, -, e⟩ := f.cocycle d.1
    obtain ⟨c, rfl⟩ := Label.exists_image (u := c) j.toEmb fun V => (k V).imp fun _ => And.right
    exact ⟨c, _, fun V => by simpa [neutralSubfield] using k V, fun V => On.compl (n.on.copy g V) d.2, e⟩
  have v : IsOpen {t | dist (E t (j B)) (j B) < ε} := isOpen_lt ((E.continuous m).dist continuous_const) continuous_const
  exact rk_event_pos (fun g V v => by rw [← n.normal g v, (E g).rk_eq (n.mem V)]) v.measurableSet (v.mem_nhds (by simpa [E.one_apply m]))

end GaussianFoundations.Splitting
