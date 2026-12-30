import Gln.GaussianModel.Foundations.Galois.Label.DirectIntegral

namespace GaussianFoundations.Splitting
open Lin.Sub Galois Topology
open Filter hiding map comap
variable {Ω : Lin} [Tensor Ω] {ι G : Type} [Finite ι] [MeasurableSpace G] {u : Label Ω G} {S T : Set Site} {X Y Z : Ω.Sub ι}
  {l : Filter (Set G)} {δ ε : ℝ}

def Within (u : Label Ω G) (l : Filter (Set G)) (ε : ℝ) (X Y : Ω.Sub ι) : Prop :=
  ∀ᶠ W in l, dist (X ⊓ (u W).pow ι) (Y ⊓ (u W).pow ι) ≤ ε * rk (u W)

theorem Within.symm (h : Within u l ε X Y) : Within u l ε Y X := h.mono fun _ => (dist_comm ..).trans_le
theorem Within.le (h : Within u l δ X Y) (k : δ ≤ ε) : Within u l ε X Y := h.mono fun _ h => h.trans (mul_le_mul_of_nonneg_right k (rk_nonneg _))
theorem Within.trans (h : Within u l δ X Y) (k : Within u l ε Y Z) : Within u l (δ + ε) X Z :=
  (h.and k).mono fun W h => by linarith [h.1, h.2, dist_triangle (X ⊓ (u W).pow ι) (Y ⊓ (u W).pow ι) (Z ⊓ (u W).pow ι)]

theorem Within.dist_le (h : Within u l ε X Y) (pos : ∃ᶠ W in l, 0 < rk (u W))
    (e : ∀ W, dist (X ⊓ (u W).pow ι) (Y ⊓ (u W).pow ι) = dist X Y * rk (u W)) : dist X Y ≤ ε :=
  let ⟨W, p, d⟩ := (pos.and_eventually h).exists; le_of_mul_le_mul_right (e W ▸ d) p

variable (o : u.In (On T)) (cS : S.Countable) (cT : T.Countable) (d : Disjoint S T) (x : On (S ∪ T) X)
include o cS cT d x

theorem exists_within {V} (v : MeasurableSet V) (p : 0 < rk (u V)) (e : 0 < ε) (H : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) →
    Disjoint T (g '' T) → Within u l (ε * rk (u V)) (perm g X ⊓ (perm g (u V)).pow ι) (X ⊓ (perm g (u V)).pow ι)) :
    ∃ Y, On Tᶜ Y ∧ Within u l (ε + ε) Y X := by
  have r : rk (u Vᶜ) = 1 - rk (u V) := by simp [u.rk_eq v, u.rk_eq v.compl, MeasureTheory.measureReal_compl v]
  obtain ⟨n, k⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (rk_nonneg (u Vᶜ)) (by linarith)).const_mul (Nat.card ι : ℝ)).eventually_le_const
    (u := ε) (by simpa)).exists
  suffices ∃ Y, On Tᶜ Y ∧ Within u l (ε + Nat.card ι * rk (u Vᶜ) ^ n) Y X from this.imp fun Y h => ⟨h.1, h.2.le (by linarith)⟩
  clear k
  induction n with
  | zero => exact ⟨⊥, by simp, Within.le (δ := Nat.card ι) (.of_forall fun W => by
      simpa [dist_of_le, rk_bot] using rk_mono (inf_le_right (a := X) (b := (u W).pow ι))) (by simp [e.le])⟩
  | succ n ih =>
    obtain ⟨Y, y, h⟩ := ih
    obtain ⟨A, cA, s, a, b⟩ := Site.exists_large ((Site.eventually_subset cT).and ((eventually_on X).and (eventually_on Y)))
    obtain ⟨g, f, k⟩ := exists_copy cS cT cA d
    have q W : On Aᶜ (perm g (u W)) := On.compl (o.copy g W) k
    have q' W : On Tᶜ (perm g (u W)) := On.compl (o.copy g W) (k.mono_left s)
    have x' : On Tᶜ (perm g X) := On.compl (On.copy x f) (d.symm.union_right (k.mono_left s))
    refine ⟨perm g X ⊓ (perm g (u V)).pow ι ⊔ Y ⊓ (perm g (u Vᶜ)).pow ι, by in_class, ?_⟩
    filter_upwards [h, H g f (k.mono_left s)] with W h H
    have i {Z : Ω.Sub ι} (z : On A Z) V : Indep (Z ⊓ (u W).pow ι) (perm g (u V)) := ⟨A, (On _).inf z ((On _).pow (On.mono (o W) s)), q V⟩
    have split := inf_pow_sup (i a V) (i a Vᶜ)
    rw [← Hom.map_sup, (u.isCompl v).sup_eq_top, Lax.map_top, pow_top, inf_top_eq] at split
    rw [split, sup_inf_pow (.symm ⟨T, o W, by in_class⟩) (.symm ⟨T, o W, by in_class⟩)]
    refine (dist_sup_sup ..).trans ?_
    rw [inf_right_comm Y, dist_inf_pow (i b _) (i a _), inf_right_comm X, Emb.rk_eq]
    linear_combination H + mul_le_mul_of_nonneg_right h (rk_nonneg (u Vᶜ)) + ε * rk (u W) * r

theorem exists_limit [Complete Ω] (pos : ∃ᶠ W in l, 0 < rk (u W)) (H : ∀ ε > 0, ∃ V, MeasurableSet V ∧ 0 < rk (u V) ∧
    ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → Disjoint T (g '' T) →
      Within u l (ε * rk (u V)) (perm g X ⊓ (perm g (u V)).pow ι) (X ⊓ (perm g (u V)).pow ι)) :
    ∃ Y, On Tᶜ Y ∧ ∀ ε > 0, Within u l ε Y X := by
  obtain ⟨e, -, p, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose Y y h using fun n => (H _ (p n)).elim fun V h => exists_within o cS cT d x h.1 h.2.1 (p n) h.2.2
  have k {Y Z : Ω.Sub ι} (y : On Tᶜ Y) (z : On Tᶜ Z) W := dist_inf_pow (.symm ⟨T, o W, y⟩) (.symm ⟨T, o W, z⟩)
  obtain ⟨Z, lim⟩ := cauchySeq_tendsto_of_complete (u := Y) <| Metric.cauchySeq_iff.2 fun ε q =>
    (eventually_atTop.1 (t.eventually_lt_const (div_pos q four_pos))).imp fun N s m a n b =>
      (((h m).trans (h n).symm).dist_le pos (k (y m) (y n))).trans_lt (by linarith [s m a, s n b])
  have z := On.of_tendsto lim (.of_forall y)
  refine ⟨Z, z, fun ε q => ?_⟩
  obtain ⟨n, a, b⟩ := ((t.eventually_lt_const (div_pos q four_pos)).and (Metric.tendsto_nhds.1 lim _ (half_pos q))).exists
  exact ((Within.symm (.of_forall fun W => (k (y n) z W).le)).trans (h n)).le (by linarith)

end GaussianFoundations.Splitting
