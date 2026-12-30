import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.MeanBound
import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.Potentials

noncomputable section
namespace SteinbergForms.Filling.Typical
open GaussianFoundations Maass RankTwoForms Filter Topology Set MeasureTheory SteinbergForms.Leaf.Potential
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting)
open Cells (apart)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Λ G : Type} [Group Λ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Λ G} {Y : Set (Pt (m + 1))} {ε : ℝ}
variable {I O : Type} {𝒰 : Ultrafilter I} {out : I → O}

section
variable {P : I → Type} (𝒰) (w : ∀ i, Weight (P i)) [∀ i, (w i).IsMean] {s t : Set (∀ i, P i)}

def Null (s : Set (∀ i, P i)) : Prop := ∀ ε > 0, ∃ U, Weight.Internal 𝒰 U ∧ (∀ x, s.indicator 1 x ≤ U x) ∧ Weight.ulim 𝒰 w U ≤ ε

variable {𝒰 w}

theorem abs_indicator_le (s : Set (∀ i, P i)) (x) : |(s.indicator 1 x : ℝ)| ≤ 1 := by by_cases h : x ∈ s <;> simp [h]

theorem Null.prob (h : Null 𝒰 w s) : (Weight.ulim 𝒰 w).prob s ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun ε e =>
  let ⟨_, i, l, u⟩ := h ε e; (Weight.mono _ l ⟨1, abs_indicator_le s⟩ i.1).trans u

theorem Null.union (h : Null 𝒰 w s) (k : Null 𝒰 w t) : Null 𝒰 w (s ∪ t) := fun ε e => by
  obtain ⟨⟨U, a, b, c⟩, V, d, f, g⟩ := And.intro (h _ (half_pos e)) (k _ (half_pos e))
  refine ⟨fun x => U x + V x, a.map₂ continuous_add d, fun x => ?_, by rw [Weight.map_add]; linarith⟩
  specialize b x; specialize f x
  by_cases p : x ∈ s <;> by_cases q : x ∈ t <;> simp [p, q] at b f ⊢ <;> linarith

theorem Null.iUnion [GaussianFoundations.Unbounded (𝒰 : Filter I)] {α : Type} [Countable α] {s : α → Set (∀ i, P i)} (h : ∀ a, Null 𝒰 w (s a)) : Null 𝒰 w (⋃ a, s a) := fun ε e => by
  cases isEmpty_or_nonempty α; · exact ⟨fun _ => 0, ⟨⟨0, by simp⟩, fun _ _ => 0, fun _ => tendsto_const_nhds⟩, by simp, by simp [e.le]⟩
  obtain ⟨f, onto⟩ := exists_surjective_nat α
  have k (n) : Null 𝒰 w (accumulate (s ∘ f) n) := by induction n <;> simp [h, Null.union, *]
  obtain ⟨U, i, l, u⟩ := Weight.Outer.exists_over (w := w) (f := fun n => (accumulate (s ∘ f) n).indicator 1)
    (fun n ε e => (k n ε e).imp fun _ h => ⟨h.1, h.2.1, le_add_of_nonneg_of_le (Weight.prob_nonneg ..) h.2.2⟩) (fun _ => abs_indicator_le _)
    (fun _ _ l => indicator_le_indicator_of_subset (monotone_accumulate l) zero_le_one) (k · |>.prob) e
  refine ⟨U, i, fun x => indicator_apply_le' (fun m => ?_) fun _ => (indicator_nonneg (by simp) x).trans (l 0 x), by simpa using u⟩
  obtain ⟨n, m⟩ := onto.exists.1 (mem_iUnion.1 m)
  exact (indicator_of_mem (subset_accumulate (s := s ∘ f) m) 1).ge.trans (l n x)

end

open Filling.Limit (Levels Common Outline)
variable {C : Common L} (Z : Levels C 𝒰 out)

theorem exists_bounded (v) : ∃ B, Leaf.Bounded B ∧ ∀ᶠ i in 𝒰, ∀ j, ((Z.level i).list v).piece j ⊆ B := by
  obtain ⟨⟨R, l, a⟩, ⟨c, p, b⟩, _, d⟩ := And.intro (Z.bounded v) (And.intro Z.off (Z.exists_size v ∅))
  refine ⟨{z | ‖z.entry‖ ≤ R ∧ c ≤ ‖Leaf.Roots.log z.base‖}, ⟨R, l, c, p, fun _ => id⟩, ?_⟩
  filter_upwards [a, b, d] with i a b d j z m using ⟨a j z m, b _ (Z.disc_subset i (d z (mem_iUnion_of_mem j m)).2)⟩

theorem exists_area (b : Leaf.Bounded Y) : ∃ A : Leaf.Annulus, ∀ᶠ i in 𝒰, ∀ z ∈ Y, z.base ∈ Z.disc i → Z.disc i ⊆ A.set 0 := by
  obtain ⟨⟨r, l, a⟩, c, p, off⟩ := And.intro b.family_base.bdd Z.off
  obtain ⟨u, u0, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (inter_mem (Ioc_mem_nhdsGT (zero_lt_one' ℝ)) (nhdsWithin_le_nhds
    (((NNReal.continuous_coe.comp Filling.Limit.continuous_power₂).tendsto' 0 1 (by simp)).eventually_const_le l)))
  obtain ⟨q, hq⟩ := exists_rat_btwn (mem_Ioi.1 u0)
  obtain ⟨A, x, y, holes⟩ := exists_annulus (m := m) ⟨1, 0, 0, q, mod_cast hq.1⟩ (c := ⟨c, p.le⟩) p
  refine ⟨A, off.mono fun i off z k d w e => ⟨?_, fun h j => le_of_not_ge fun l => (off w (Z.disc_subset i e)).not_gt (holes h j w (by simpa using l))⟩⟩
  have small {w} (e : w ∈ Z.disc i) : ‖w - (Z.plan i).area.centre‖₊ ≤ Leaf.pw q := ((Z.plan i).mem_set.1 e).trans <| Leaf.negPower_anti <| by
    linarith [(sub hq).1.2, (Rat.cast_pos (K := ℝ)).2 (Z.plan i).area.pos, (Z.level i).depth.cast_nonneg (α := ℝ)]
  simpa [x, y] using Leaf.nn_add_le (Leaf.nn_sub_le (small e) (small d)) (show ‖z.base‖₊ ≤ Leaf.pw q from (a z k).trans (sub hq).2)

theorem null_lt {R S ρ} (h : IsRank (L.toG.prod L.toSL).range 𝒰 R S ρ) (anchor : Anchored 𝒰 Z.disc S) (b) (r : Fin 2 → Fin (m + 1) → ℚ) {η : ℝ} (p : 0 < η) :
    Null 𝒰 (fun i => (Z.level i).mass (b, (r · ·))) {j | R (Z.point _ j) + η ≤ ρ} := fun δ d => by
  obtain ⟨_, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨L.topGroup, L.locallyCompact, L.second, L.borel, L.haar⟩
  obtain ⟨z, Y, y, inY, _, _, μ, _, most⟩ := anchor
  obtain ⟨i₀, -⟩ := inY.exists
  obtain ⟨w, eq⟩ : ∃ w, ∀ P : Outline, P.vertex (b, (r · ·)) = w := ⟨(Z.plan i₀).vertex (b, (r · ·)), by simp [Outline.vertex, Outline.round_rat]⟩
  generalize ((b, (r · ·)) : Filling.Limit.Norm m) = v at eq
  obtain ⟨⟨W, bW, inW⟩, A, area⟩ := And.intro (exists_bounded Z v) (exists_area Z y)
  have T := nodeTiling ((Z.level i₀).list v) Classical.ofNonempty
  obtain ⟨D, window, B, sub, c, bB, hull, spread⟩ := exists_mean_le μ T w A (y.union bW)
  obtain ⟨𝒜, charts, h⟩ := h D B c bB
  obtain ⟨E, spread⟩ := spread 𝒜 charts
  obtain ⟨ε, small, e⟩ := ((((continuous_const_mul (E + 4)).tendsto' 0 0 (mul_zero _)).eventually_le_const (mul_pos d p)).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨f, gauge, lim⟩ := h ε e
  have mem : ∀ᶠ i in 𝒰, ∀ x ∈ T.hull, (x.1, x.2 • z i) ∈ D ×ˢ B := inY.mono fun i h x k => ⟨(hull x k).1, (hull x k).2 ⟨_, .inl h.1, rfl⟩⟩
  obtain ⟨k, high⟩ := exists_anchor μ T (gauge · |>.1) bB e mem (most.mono fun s h g k => (lim (fun i => (g, s • z i)) (mem.mono fun _ h => h _ k)).2 (h g))
  have pts : ∀ᶠ i in 𝒰, ∀ j, ((Z.level i).list v).point j ∈ D ×ˢ B := inW.mono fun i h j =>
    (((Z.level i).list v).point_mem j).imp (window <| Setting.Listing.leaves_subset _ j ·) (sub <| .inr <| h j ·)
  let u (i j) := max 0 (ρ + ε - f k (((Z.level i).list v).point j)) / η
  have bd (i j) : |u i j| ≤ max 0 (ρ + ε) / η := by rw [abs_of_nonneg (by positivity)]; unfold u; gcongr; exact sub_le_self _ ((gauge k).1.mem _).1
  choose U t using fun j : ∀ i, _ => (⟨_, tendsto_ultrafilterLimitMean_of_le (𝒰 := 𝒰) (.of_forall fun i => bd i (j i))⟩ : ∃ U, Tendsto (fun i => u i (j i)) 𝒰 (𝓝 U))
  have bU : Bdd U := ⟨_, fun j => le_of_tendsto' (t j).abs fun _ => bd ..⟩
  refine ⟨U, ⟨bU, u, t⟩, fun j => indicator_apply_le' (fun (l : _ ≤ ρ) => ge_of_tendsto (t j) <| ((lim (Z.point v j) (pts.mono fun _ h => h _)).1 k).mono fun i h =>
    (one_le_div p).2 (le_max_of_le_right (by dsimp only [Levels.point] at h; linarith))) fun _ => ge_of_tendsto' (t j) fun _ => by positivity,
    le_of_tendsto (Weight.tendsto_ultralimit₃ _ t bU) ?_⟩
  filter_upwards [Z.fine (p := fun o N => (Z.outline o).disc N.depth ⊆ A.set 0 → (∀ j, (N.list v).piece j ⊆ W) → ∀ z ∈ Y, z.base ∈ (Z.outline o).disc N.depth →
      sheetMean μ (L.toG.prod L.toSL).range (f k) z ≤ ∑ j, N.share v j * f k ((N.list v).point j) + E * ε) fun o => .of_forall fun q => by
    obtain rfl := eq (Z.outline o)
    exact ((tendsto_eval_pi (fun v => Filling.Limit.lists L ((Z.outline o).vertex v) {(Z.outline o).frameCircle q}) v).eventually (spread ε e _ (gauge k).1 _)).mono fun X h =>
      .of_forall fun _ _ _ a b z i d => h (fun y l => a (Outline.mem_disc.2 l)) (fun j => (b j).trans subset_union_right) z (.inl i) (Outline.mem_disc.1 d),
    area, inW, inY, high, pts] with i h area inW inY high pts
  simp only [Filling.Limit.Level.mass, Weight.ofFinset_apply, u, fun j => max_eq_right (sub_nonneg.2 ((gauge k).2 _ (pts j))), ← mul_div_assoc, ← Finset.sum_div, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, Filling.Limit.Level.sum_share, div_le_iff₀ p]
  linarith [h (area _ inY.1 inY.2) inW _ inY.1 inY.2]

variable {Z} in
theorem _root_.SteinbergForms.Filling.Limit.Levels.Orders.typical [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] (R : Z.Orders)
    {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (centre : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o)) (V : ValuedPow 𝒰 1 K) [IsScaled V] [(m + 1).AtLeastTwo] :
    ((R.twigs centre).filled V).Typical where
  finite := finite_lattice L
  bounded b r := let ⟨B, a, h⟩ := exists_bounded Z (b, r); ⟨_, B, L.isCompact_window, a, Z.stages.ae_mean (b, r) fun j => h.mono fun i h =>
    (((Z.level i).list (b, r)).point_mem (j i)).imp (subset_closure <| Setting.Listing.leaves_subset _ _ ·) (h _ ·)⟩
  le {α _ F ρ _} h anchor b r := by
    have : GaussianFoundations.Unbounded (𝒰 : Filter I) := ⟨_, Z.tendsto_quality⟩
    refine le_trans (b := (Weight.ulim 𝒰 fun i => (Z.level i).mass (b, (r · ·))).prob {j | ¬∀ a, ρ a ≤ F a (Z.point _ j)}) le_rfl <| (Weight.prob_mono _ fun j k => ?_).trans
      (Null.iUnion fun a : α × ℕ => null_lt Z (h a.1) anchor b r (Nat.one_div_pos_of_nat (n := a.2))).prob
    obtain ⟨a, l⟩ := not_forall.1 k
    obtain ⟨n, l⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 l))
    exact mem_iUnion_of_mem (a, n) (le_sub_iff_add_le'.1 l.le)

variable (L) in
theorem _root_.SteinbergForms.Filling.Limit.exists_typical {𝒦 : Ultrafilter ℕ} {P : Sheets.Power K 𝒦} (two : 2 ≤ m) (dense : DenseRange L.toSL) (F : Sheets.Fibre P) :
    ∃ X : Over (L.toG.prod L.toSL).range F, X.filled.Stationary ∧ X.filled.Bumps ∧ X.filled.Irreducible ∧ Atom.Potentials X.filled ∧ X.filled.Typical :=
  have := L.topGroup; have := L.locallyCompact; have := L.second; have : (m + 1).AtLeastTwo := ⟨two.step⟩
  let ⟨_, _, h⟩ := Filling.Limit.exists_common two le_rfl L.isOpen_window L.nonempty_window
  let ⟨X, _, R, _, e⟩ := h.exists_orders Classical.ofNonempty F
  have : GaussianFoundations.Unbounded _ := ⟨_, Filling.Limit.tendsto_level P X.power.inner⟩
  ⟨⟨X, (R.twigs e).filled _⟩, (R.twigs e).stationary _, R.bumps _ e, R.irreducible e _ dense, R.potentials _ e, R.typical e _⟩

end SteinbergForms.Filling.Typical
