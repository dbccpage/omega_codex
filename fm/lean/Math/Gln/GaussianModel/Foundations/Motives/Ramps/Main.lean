import Gln.GaussianModel.Foundations.Motives.Ramps.Properties
import Gln.GaussianModel.Foundations.Motives.Ramps.Sheaf

noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag Sheaf MeasureTheory Set Places Filter Topology
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {S : Set Site} {y y' z w w' : L.SubspaceFlag} {T : Finset ℝ} {G : Finset ℚ} {a b δ N : ℝ}
  {X : L.Sub Unit} {V : L.Div} {v : L.Place}

def midSheaf (V : L.Div) (T : Finset ℝ) (G : Finset ℚ) (c : ℝ) (y y' : L.SubspaceFlag) : L.Sheaf Unit :=
  G.sup fun x => rampSheaf V T (c + x) y ⊓ rampSheaf V T (c - x) y'

structure IsGrid (G : Finset ℚ) (b δ : ℝ) : Prop where
  bound : ∀ x ∈ G, (x : ℝ) ∈ Icc (-2 * b) (2 * b)
  near : ∀ r ∈ Icc (-b) b, ∃ x ∈ G, (x : ℝ) ∈ Icc (r - δ) (r + δ)

theorem exists_grid (p : 0 < δ) (l : δ ≤ b) : ∃ G, IsGrid G b δ := by
  obtain ⟨G, s, f, c⟩ := (isCompact_Icc (a := -b) (b := b)).elim_finite_subcover_image (b := {x : ℚ | (x : ℝ) ∈ Icc (-2 * b) (2 * b)})
    (c := fun x => Ioo (x - δ) (x + δ)) (fun _ _ => isOpen_Ioo) fun r m => by
      obtain ⟨x, a, b⟩ := exists_rat_btwn (lt_add_of_pos_right r p)
      exact mem_biUnion (x := x) ⟨by linarith [m.1], by linarith [m.2]⟩ ⟨by linarith, by linarith⟩
  refine ⟨f.toFinset, fun x m => s (by simpa using m), fun r m => ?_⟩
  obtain ⟨x, m, a, b⟩ := mem_iUnion₂.1 (c m)
  exact ⟨x, by simpa, by linarith, by linarith⟩

section
variable (o : HasOrder v V a) (q : 0 < a) (h : Fits T b y) (h' : Fits T b y')
include o q h h'

theorem imAt_midSheaf (l : 6 * b * a ≤ N) (g : ∀ x ∈ G, (x : ℝ) ∈ Icc (-2 * b) (2 * b)) {t} (e : 3 * b - N / (2 * a) = t) :
    imAt v N (midSheaf V T G (3 * b) y y') = G.sup fun x => rampFlag v N a y (x + t) ⊓ rampFlag v N a y' (-x + t) := by
  have := h.pos
  have p : 0 < N := lt_of_lt_of_le (by positivity) l
  rw [midSheaf, imAt_finsetSup]
  refine Finset.sup_congr rfl fun x m => ?_
  obtain ⟨lo, hi⟩ := g x m
  rw [(o.regular q).imAt_inf p (o.smul (by positivity)) l _ (by rw [Lin.Sub.pow_unit]; exact h'.ideal_le o.effective (by linarith)),
    h.imAt_eq o q p (by linarith), h'.imAt_eq o q p (by linarith), ← e]; ring_nf

def shortfall (v : L.Place) (N a c : ℝ) (y y' : L.SubspaceFlag) (F : L.Sheaf Unit) (X : L.Sub Unit) : ℝ :=
  (N - a * c) * rk X + a * midRampPairing v a y y' (ind X) - lenTo (sheaf X ⊓ F) v N

omit o in
theorem rk_mid_inf {t} (l : |t| ≤ N / (2 * a) - 3 * b) (X) :
    N * rk (mid (rampFlag v N a y) (rampFlag v N a y') t ⊓ redAt v N X) = (N / 2 - a * t) * rk X + a * midRampPairing v a y y' (ind X) := by
  rw [midRampPairing_ind_eq v q h.pos le_rfl h.bounded h'.bounded]; exact (isLattice_mid v q h.pos le_rfl h.bounded h'.bounded).rk_inf l X

theorem shortfall_mem (l : 6 * b * a ≤ N) (g : ∀ x ∈ G, (x : ℝ) ∈ Icc (-2 * b) (2 * b)) {F} (i : ideal ((6 * b) • V) ≤ F)
    (j : F ≤ midSheaf V T G (3 * b) y y') (x : Bdl X) : shortfall v N a (3 * b) y y' F X ∈ Icc 0 (shortfall v N a (3 * b) y y' F ⊤) := by
  have := h.pos
  have p : 0 ≤ N := le_trans (by positivity) l
  have k : imAt v N F ≤ mid (rampFlag v N a y) (rampFlag v N a y') (3 * b - N / (2 * a)) := ((imAt v N).mono j).trans <| by
    rw [imAt_midSheaf o q h h' l g rfl, mid_apply]; exact Finset.sup_le fun x _ => inf_le_add _ _ (by linarith)
  have e {X} (x : Bdl X) : shortfall v N a (3 * b) y y' F X =
      N * (rk (mid (rampFlag v N a y) (rampFlag v N a y') (3 * b - N / (2 * a)) ⊓ redAt v N X) - rk (imAt v N F ⊓ redAt v N X)) := by
    rw [mul_sub, rk_mid_inf q h h' (by rw [abs_sub_comm, abs_of_nonneg]; field_simp; linarith), shortfall,
      lenTo_deep (o.smul (by positivity)) (by positivity) i x l]; field_simp; ring
  rw [e x, e Bdl.top]
  exact ⟨mul_nonneg p (sub_nonneg.2 (by gcongr)), mul_le_mul_of_nonneg_left (rectangle k (by simp)) p⟩

theorem shortfall_le (g : IsGrid G b δ) (d : δ ∈ Ioc 0 b) : shortfall v (12 * b * a) a (3 * b) y y' (midSheaf V T G (3 * b) y y') ⊤ ≤ a * δ := by
  have := h.pos
  have p : 0 < 12 * b * a := by positivity
  have n : 12 * b * a / (2 * a) = 6 * b := by field_simp; ring
  have e := rk_mid_inf (v := v) (N := 12 * b * a) (t := δ - 3 * b) q h h' (by rw [n, abs_le]; constructor <;> linarith [d.1, d.2]) ⊤
  rw [shortfall, sheaf_top, top_inf_eq, ← (o.regular q).rk_imAt p, imAt_midSheaf (t := -(3 * b)) o q h h' (by linarith) g.bound (by linarith)]
  generalize 12 * b * a = N at *
  have r := joint_finsetSup (rampFlag v N a (y.shift (3 * b))) (rampFlag v N a (y'.shift (3 * b))) 0 G
  have s {y : L.SubspaceFlag} (h : Fits T b y) : (y.shift (3 * b)).LawSupportedIn (Icc (2 * b) (4 * b)) :=
    h.bounded.comp _ measurableSet_Icc fun x m => ⟨by linarith [m.1], by linarith [m.2]⟩
  replace r := ((rk_add _ _ (2 * δ)).trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae <|
    (ae_abs_sub_le v N a (s h) (s h')).mono fun z l (k : 2 * δ ≤ z.1 + z.2) => by
      rw [abs_le] at l
      exact (g.near ((z.1 - z.2) / 2) ⟨by linarith, by linarith⟩).imp fun x m => ⟨m.1, by linarith [m.2.2], by linarith [m.2.1]⟩))).trans_eq r
  simp only [← mid_apply, rampFlag_shift, shift_apply, zero_sub, Lax.map_top, inf_top_eq] at r e
  rw [mid_apply, shift_add, add_shift, shift_apply, shift_apply, show 2 * δ - 3 * b - 3 * b = 2 * (δ - 3 * b) by ring, ← mid_apply] at r
  simp only [← sub_eq_add_neg, show rk (⊤ : L.Sub Unit) = 1 by simp] at e ⊢
  linarith [mul_le_mul_of_nonneg_left r p.le, (div_eq_iff (by positivity)).1 n]

theorem midRampPairing_add_ind (k : Fits T b w) (k' : Fits T b w') (s : y.In (On S ·)) (s' : y'.In (On S ·)) (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·))
    (x : Bdl X) (i : On S X) : midRampPairing v a (y + w) (y' + w') (ind X) = midRampPairing v a y y' (ind X) + (w.mean + w'.mean) / 2 * rk X := by
  have p := h.pos
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨δ, d, l⟩ := exists_between (lt_min p (half_pos e))
  rw [lt_min_iff] at l
  obtain ⟨G, g⟩ := exists_grid d l.1.le
  have lies {S} {y y' : L.SubspaceFlag} (s : y.In (On S ·)) (s' : y'.In (On S ·)) : Lies S (midSheaf V T G (3 * b) y y') :=
    (Lies S).finsetSup fun _ _ => (Lies S).inf (lies_rampSheaf s) (lies_rampSheaf s')
  have deep {y y' : L.SubspaceFlag} (h : Fits T b y) (h' : Fits T b y') : ideal ((6 * b) • V) ≤ midSheaf V T G (3 * b) y y' := by
    obtain ⟨x, m, -⟩ := g.near 0 (by simp [p.le])
    obtain ⟨lo, hi⟩ := g.bound x m
    exact Finset.le_sup_of_le m (le_inf (h.ideal_le o.effective (by linarith)) (h'.ideal_le o.effective (by linarith)))
  have o' := o.smul (c := 6 * b) (by positivity)
  have n : 6 * b * a ≤ 12 * b * a := by gcongr; norm_num
  have A := shortfall_mem o q h h' n g.bound (deep h h') le_rfl x
  have B := shortfall_mem o q k k' n g.bound (deep k k') le_rfl Bdl.top
  have C := shortfall_mem (N := 12 * b * a) (G := G + G) (F := midSheaf V T G (3 * b) y y' * midSheaf V T G (3 * b) w w') o q (h.add k) (h'.add k')
    (by linarith) (Finset.forall_mem_image₂.2 fun x m y n => by have := g.bound x m; have := g.bound y n; push_cast; grind)
    (by rw [mul_add, add_smul, ideal_add o'.effective o'.effective]
        exact (Apart.mul_le_mul_left ⟨univ, by simp⟩ (deep h h')).trans (Apart.mul_le_mul_right ⟨S, lies s s', lies t t'⟩ (deep k k')))
    (sup_mul_sup_le (fun _ => (Lies S).inf (lies_rampSheaf s) (lies_rampSheaf s')) (fun _ => (Lies _).inf (lies_rampSheaf t) (lies_rampSheaf t'))
      fun x m z n => Finset.le_sup_of_le (Finset.add_mem_add m n) <| by
        obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (g.bound x m) (g.bound z n)
        refine (inf_mul_inf_le (lies_rampSheaf s) (lies_rampSheaf s') (lies_rampSheaf t) (lies_rampSheaf t')).trans ((inf_le_inf
          (rampSheaf_mul_le o.effective h k s t (by linarith) (by linarith)) (rampSheaf_mul_le o.effective h' k' s' t' (by linarith) (by linarith))).trans_eq ?_)
        push_cast; congr 2 <;> ring) x
  have A' := shortfall_le o q h h' g ⟨d, l.1.le⟩
  have B' := shortfall_le o q k k' g ⟨d, l.1.le⟩
  have B₀ := mul_nonneg (rk_nonneg X) B.1
  have B₁ := mul_le_of_le_one_left B.1 (show rk X ≤ 1 by simpa using rk_le_top X)
  have top (y y' : L.SubspaceFlag) : midRampPairing v a y y' (ind ⊤) = (y.mean + y'.mean) / 2 := by
    at_order N p; simp [mean_ramp_eq_mean p (unit_pos a)]
  have m {X} (x : Bdl X) (i : On S X) := lenTo_mul (N := 12 * b * a) o' (deep h h') (deep k k') x i (lies s s') (lies t t') (by linarith)
  simp only [shortfall, m x i, m Bdl.top (On S).top] at A C A' B' B₀ B₁
  simp only [top, mean_add, sheaf_top, top_inf_eq, show rk (⊤ : L.Sub Unit) = 1 by simp, mem_Icc] at A C A' B' B₀ B₁
  have := mul_le_mul_of_nonneg_left l.2.le q.le
  rw [Real.dist_eq, abs_le]; constructor <;> apply le_of_mul_le_mul_left _ q <;> linarith [A.1, A.2, C.1, C.2]

theorem midRampPairing_add_fits (k : Fits T b w) (k' : Fits T b w') (s : y.In (On S ·)) (s' : y'.In (On S ·)) (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·))
    (x : Fits T b z) (i : z.In (On S ·)) : midRampPairing v a (y + w) (y' + w') z = midRampPairing v a y y' z + (w.mean + w'.mean) / 2 * z.mean :=
  (integrates_midRampPairing ..).unique ((integrates_midRampPairing ..).add ((integrates_mean z).mul _)) fun τ => by
    rw [midRampPairing_add_ind o q h h' k k' s s' t t' (x.bdl τ) (i τ)]; split_ifs <;> simp; ring

end

theorem _root_.GaussianFoundations.Motives.RegularPlace.midRampPairing_add (r : RegularPlace v) (a) (s : y.In (On S ·)) (s' : y'.In (On S ·)) (i : z.In (On S ·))
    (t : w.In (On Sᶜ ·)) (t' : w'.In (On Sᶜ ·)) :
    midRampPairing v a (y + w) (y' + w') z = midRampPairing v a y y' z + (w.mean + w'.mean) / 2 * z.mean := by
  obtain ⟨V, o⟩ := r.exists_order (unit_pos a).le
  obtain ⟨S, f, g, F, G⟩ := exists_simple_apart (S := S) (A := {y, y', z}) (B := {w, w'}) (by simp) (by simp) (by simp [*]) (by simp [*])
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq] at F G
  obtain ⟨⟨s, c⟩, ⟨s', c'⟩, i, e⟩ := F
  obtain ⟨⟨t, d⟩, t', d'⟩ := G
  have lim {f f' g : ℕ → L.SubspaceFlag} {y y' z} (c : Converges f atTop y) (c' : Converges f' atTop y') (e : Converges g atTop z) :
      Tendsto (fun n => midRampPairing v a (f n) (f' n) (g n)) atTop (𝓝 (midRampPairing v a y y' z)) :=
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => (abs_sub_le ..).trans (add_le_add
      (show |_ - midRampPairing v a y y' (g n)| ≤ (d2 (f n) y + d2 (f' n) y') / 2 * ‖g n‖ by
        grw [abs_midRampPairing_sub_left, rampDist_le_l2Dist, rampDist_le_l2Dist] <;> simp) (abs_midRampPairing_sub_right ..)))
      (by simpa using (((Tendsto.add c c').div_const 2).mul e.norm).add (Tendsto.const_mul ((‖y‖ + ‖y'‖) / 2) e)))
  refine tendsto_nhds_unique (lim (c.add d) (c'.add d') e) (((lim c c' e).add (((d.mean.add d'.mean).div_const 2).mul e.mean)).congr fun n => ?_)
  obtain ⟨T, b, k⟩ := exists_fits (A := {f y n, f y' n, g w n, g w' n, f z n}) (by simp) (by simp [s n, s' n, t n, t' n, i n])
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq] at k
  rw [show midRampPairing v a = midRampPairing v (unit a) by unfold midRampPairing; rw [unit_eq (unit_pos a)],
    midRampPairing_add_fits o (unit_pos a) k.1 k.2.1 k.2.2.1 k.2.2.2.1 (s n).2 (s' n).2 (t n).2 (t' n).2 k.2.2.2.2 (i n).2]

instance inst : RampLaws L := ⟨fun D p => (ae_liesOver D p).mono fun _ h a _ _ _ _ _ _ => h.regular.midRampPairing_add a⟩

end GaussianFoundations.Motives.RampLaws
