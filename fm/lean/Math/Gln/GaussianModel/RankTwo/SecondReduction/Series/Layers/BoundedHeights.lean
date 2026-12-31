import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.ShrinkingTiles
import Gln.GaussianModel.Foundations.RiemannRoch.Lemmas

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory ValuedField Square Planes Set

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {Φ : HugePrime Q W} {ι : Type} [Finite ι] {S : Set Site} {E : Type} [Countable E] {e : E → Type} [∀ a, Finite (e a)]

namespace Stage
variable (s : Stage Q)

def Low (Z : ℕ × ℕ → L.Sub ι) : Prop := ∃ C, ∀ᶠ i : ℕ × ℕ in twice, Bdl (Z i) ∧ (s.F i.2).width * ht (Z i ⊓ ((s.F i.2).T s.w).pow ι) ≤ C

theorem exists_low {A : ℕ → Posn → Φ.K.Mod ι} (h : Φ.BoundedSeq S A) (o : S ⊆ s.sitesᶜ) : ∃ Z, s.Series A Z ∧ s.Low Z := by
  obtain ⟨w, ⟨C, k⟩, l⟩ := ((h.height gentle_tileProfile).and (eventually_ge_atTop s.w)).exists
  obtain ⟨B, k⟩ := exists_diagonal_pos (l := twice) (p := fun ε (i : ℕ × ℕ) B => Φ.IsTaylor (s.F i.2) tileProfile ε (A i.1) B ∧ Bdl B ∧
      ((s.F i.2).K tileProfile ⊓ (s.F i.2).T w).pow ι ≤ B ∧ B ≤ ((s.F i.2).T w).pow ι ∧ (s.F i.2).width * ht B ≤ C)
    (fun ε e => eventually_twice.2 (((k ε e).filter_mono Nat.hyperfilter_le_atTop).mono fun _ => (s.tendsto o).eventually)) fun _ l => .imp_left (·.mono l)
  refine ⟨_, .of_sup (fun n => ⟨fun u => Lies.mono ((h.analytic n).lies u) o, (h.analytic n).le, (h.analytic n).continuous⟩)
    fun ε e => (k ε e).mono fun _ => And.left, C, (k 1 one_pos).mono fun i ⟨_, b, lo, hi, c⟩ => ?_⟩
  dsimp only; generalize s.F i.2 = F at *
  have := F.width_pos
  refine ⟨Bdl.sup b (Bdl.pow (F.bundle_K (s.margin bump_mem_profilesBelowBump).tame)), ?_⟩
  grw [← inf_eq_right.2 (F.T_mono l), Lin.Sub.pow_inf, ← inf_assoc, sup_inf_assoc_of_le _ hi, ← Lin.Sub.pow_inf, sup_eq_left.2 lo,
    ht_inf_neutral b (Neutral.pow (F.neutral_T _)), c]

theorem ae_zoom {Z : ∀ a, ℕ × ℕ → L.Sub (e a)} (h : ∀ a, s.Low (Z a)) : ∀ᵐ z : Posn × ℝ, z.2 ∈ Ico 0 (tileProfile z.1) →
    ∃ o : s.Zoom z, ∀ a, ∃ C, ∀ᶠ i in o.layers.l, Bdl (Z a i.2) ∧ (o.layers.layer i).height (Z a i.2) ≤ C := by
  have k {ι : Type} [Finite ι] {Z : ℕ × ℕ → L.Sub ι} (h : s.Low Z) : ∃ C, ∀ᶠ i : ℕ × ℕ in twice,
      MonotoneOn (s.potential (s.F i.2) (Z i)) gentleProfilesBelowTileProfile ∧ s.potential (s.F i.2) (Z i) tileProfile - s.potential (s.F i.2) (Z i) 0 ≤ C :=
    have ⟨C, h⟩ := h; have ⟨D, k⟩ := s.potential_le (ι := ι)
    ⟨C + D, h.mono fun i h => ⟨s.monotoneOn_potential _ (s.le _) h.1, by grw [k _ _ (s.le _) h.1, h.2]⟩⟩
  filter_upwards [Tile.ae_exists_seq_ultra twice (H := fun (a : Option E) i => a.elim (s.potential (s.F i.2) (⊥ : L.Sub Unit)) fun a => s.potential (s.F i.2) (Z a i))
    (Option.rec (k (Z := fun _ => ⊥) ⟨0, by simp⟩) fun a => k (h a))] with z k m
  obtain ⟨T, p, t, k⟩ := k m
  exact ⟨⟨T, p, t, (k none).imp fun _ h n => (h n).mono fun _ => s.le_height _ _ _ _⟩, fun a => (k a).imp fun _ k => eventually_curry_iff.2 <|
    .of_forall fun n => ((h a).choose_spec.and (k n)).mono fun _ h => ⟨h.1.1, s.height_le _ _ _ _ h.1.1 h.2⟩⟩

end Stage

theorem Layers.Tests.bounded {Ω : Lin} [Tensor Ω] {Λ : Layers L} (T : Λ.Tests Ω) {Y : Ω.Sub ι} {Z C} (o : On Λ.sitesᶜ Y) (r : T.Rel Y Z)
    (h : ∀ᶠ i in Λ.l, Bdl (Z i) ∧ (Λ.layer i).height (Z i) ≤ C) : T.reading.Bounded Y :=
  ⟨o, _, C, T.rel r, h.mono fun i h => ⟨Layer.subbundle_cut _ h.1, show (Λ.layer i).height _ ≤ C by simpa [Layer.height] using h.2⟩⟩

namespace Stage.Zoom
variable {s : Stage Q} {z : Posn × ℝ} (o : s.Zoom z) (Φ) (p : 0 < z.2)

abbrev reading : LayerReading L Φ.Star.Res := (o.leadingTermTests Φ p).reading

variable {X : ℕ → L.Sub ι} (x : ∀ n, On s.sitesᶜ (X n))
include x

theorem rel_red_lim_baseSubspace : (o.reading Φ p).Rel (red (Φ.pow.lim fun n => Φ.old (X n))) fun i : ℕ × ℕ × ℕ => (o.layers.layer i).cut (X i.2.1) := by
  refine (congrArg _ (funext fun ⟨k, n, m⟩ => ?_)).mp
    ((o.leadingTermTests Φ p).rel ⟨_, _, .old Φ x, Leads.const (z := Φ.spot z) (mul_pos (Φ.scale_pos _) p) fun n => Φ.old (X n), rfl⟩)
  have x := On.mono (x n) (compl_subset_compl.2 (s.sites_le m))
  simp only [Layer.cut, Room.layer]
  generalize s.F m = F at *
  have l := F.K_anti (o.T k).hi_mem.1.profile gentle_tileProfile.profile (o.T k).hi_mem.2
  refine le_antisymm (sup_le ?_ le_sup_right) (by grw [← le_sup_left (a := X n)])
  nth_rw 1 [← inf_eq_right.2 (le_sup_right (a := X n) (b := (F.K (o.T k).lo ⊓ F.T s.w).pow ι))]
  grw [← inf_assoc, ← GaussianFoundations.RiemannRochFamily.sup_pow_inf (F.indep_K x _) ⟨_, x, On.mono (Class.inf _ (F.on_K _) (F.on_T _)) (by simp)⟩,
    inf_left_comm, inf_le_right (a := F.K (o.T k).lo) (b := _ ⊓ _), l, sup_comm, sup_inf_assoc_of_le _ (by grw [(o.T k).K_le]), sup_comm]

theorem bounded_red_lim_baseSubspace {H} (h : ∀ n, Bdl (X n) ∧ ht (X n) ≤ H) : (o.reading Φ p).Bounded (red (Φ.pow.lim fun n => Φ.old (X n))) := by
  refine ⟨red.on (Φ.pow.on_lim (.of_forall fun n => Φ.on_baseSubspace (x n))), _, H + s.w * Nat.card ι, o.rel_red_lim_baseSubspace Φ p x, .of_forall fun i => ⟨Layer.subbundle_cut _ (h _).1, ?_⟩⟩
  have k := Layer.height_le (Λ := o.layers.layer i) (s.slopes_layer _ (s.le _) _ (o.pos _)) (o.layers.on_M i) (o.layers.on_N i) (x i.2.1) (h _).1
  have := s.pos
  grw [(h _).2, rk_le_card] at k
  change (o.layers.layer i).height _ ≤ _; simpa only [Layer.height, Layer.cut_cut] using k

end Stage.Zoom

theorem HugePrime.exists_zoom [Q.Margins] {R : ∀ a, Posn → Φ.Star.Mod (e a)} (h : ∀ a, Φ.Exact (R a)) (c : S.Countable) :
    ∃ (s : Stage Q) (z : _) (o : s.Zoom z) (p : 0 < z.2), S ⊆ s.sitesᶜ ∧ |z.1.1| ≤ 1 ∧ z.2 < tileProfile z.1 ∧
      ∀ a, (o.reading Φ p).Bounded (lead (Φ.spot z).2 (R a z.1)) := by
  choose T A t b r using h
  obtain ⟨s, off⟩ := Stage.exists_off Q (c.union (countable_iUnion t))
  rw [union_subset_iff, iUnion_subset_iff] at off
  choose Z z low using fun a => s.exists_low (b a) (off.2 a)
  obtain ⟨u, m, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (Metric.measure_ball_pos volume (0 : Posn) (r := 8⁻¹) (by simp)).ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (s.ae_zoom low)))
  replace m := u.abs_fst_le.trans_lt (mem_ball_zero_iff.1 m)
  have k := ae_all_iff.2 fun a => ((monotone_rk_lead (R a u)).countable_not_continuousAt.preimage (mul_right_injective₀ (Φ.scale_pos u).ne')).ae_notMem volume
  obtain ⟨y, ⟨p, l⟩, h, k⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo 0 1) (by simp) (ae_restrict_of_ae (h.and k))
  rw [← bump_eq_one₂ m.le] at l
  obtain ⟨o, h⟩ := h ⟨p.le, l⟩
  have n : |u.1| < 1 := m.trans (by norm_num)
  refine ⟨s, _, o, p, off.1, n.le, l, fun a => ?_⟩
  replace k := not_not.1 (k a)
  rw [← r a u n.le] at k ⊢
  refine Layers.Tests.bounded _ ?_ ⟨_, _, z a, Leads.of_equicontinuous (z := Φ.spot (u, y)) (mul_pos (Φ.scale_pos _) p) (fun n => ((b a).analytic n).le) k
    fun θ ε e => ?_, rfl⟩ (h a).choose_spec
  · have := Φ.pow.lies_limMod (by simp) fun n => ((z a).family n).lies u
    change On s.sitesᶜ _; sites
  obtain ⟨d, q, h⟩ := (b a).equicontinuous θ e
  exact ⟨_, inter_mem ((continuous_fst.abs.tendsto u).eventually_le_const n) (Metric.closedBall_mem_nhds u (half_pos q)),
    (h.filter_mono Nat.hyperfilter_le_atTop).mono fun n h x i y j => h x y i.1 j.1
      (dist_eq_norm x y ▸ (dist_triangle_right x y u).trans ((add_le_add i.2.out j.2.out).trans (add_halves d).le))⟩

end RankTwoForms.Integers
