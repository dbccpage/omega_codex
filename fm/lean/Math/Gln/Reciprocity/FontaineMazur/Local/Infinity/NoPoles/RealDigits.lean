import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Defs
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.LargeBoxAdicDigits

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

variable (V σ bad) in
def IsTight (c : ℕ) : Prop :=
  ∀ {I : Type} {S : Scale I} {n h : I → ℕ} {u l e : I → ℝ} {W W' : I → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (W' i)]
    {C : ∀ i, Probe T.toSites (W i)} {C' : ∀ i, Probe T.toSites (W' i)} [S.Moderate fun i => Res B (n i)], (∀ i, n i ≤ h i) →
    (S.Small fun i => log (h i + 2)) → S.Small e → (∀ i, IsSpanningTraceSystem V bad (n i) (fineGauge V c (h i)) (u i) (l i) (e i) (C i)) →
    (∀ i, IsSpanningTraceSystem V bad (n i) (fineGauge V c (h i)) (u i) (l i) (e i) (C' i)) →
    (S.Short fun i => dist (graph V σ (n i) (C i) (cube ι (h i))) (graph V σ (n i) (C' i) (cube ι (h i)))) ∧
      ∀ δ : I → Λ, (S.Small fun i => l i - log (size (δ i))) →
        S.Small fun i => slack (G.pairingAt (δ i)) (graph V σ (n i) (C i) (cube ι (h i)))

theorem Large.exists_frame {A A' : Type} [Finite A] [Nonempty A] {ζ : A → A'} (h : IsUniform ζ) (onto : Function.Surjective ζ) :
    ∃ (m : ℕ) (e : A' × Fin (m + 1) ≃ A), ∀ x, ζ (e x) = x.1 :=
  have ⟨m, e, eq⟩ := h.exists_equiv
  ⟨m, ((Equiv.subtypeUnivEquiv onto).symm.prodCongr (.refl _)).trans e, fun _ => eq _⟩

theorem Large.slack_le {A Z F R : Type} [Finite A] [Nonempty A] [Finite Z] [Nonempty Z] [Finite F] [Nonempty F] [Finite R] [Nonempty R]
    (e : (A × Z) × F ≃ R) (y : G.points.Point (A × Z)) {Y : G.points.Point R} {δ : Λ} (low : HtLE Y.filt (exp (log (size δ)))) :
    slack (G.pairingAt δ) y ≤ slack G.points.innerPairing y +
      2 * (dist (G.points.relabel e (G.points.sum y 0)) Y + 1) * ‖vertical A Z G.points‖ := by
  by_cases pos : 0 < δ
  swap
  · rw [Ground.pairingAt, dif_neg pos]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (EuclideanCone.norm_nonneg _))
  have ht : HtLE (G.points.relabel e (G.points.sum (vertical A Z G.points) 0)).filt 0 := by
    rw [vertical, ← Points.noise_infoSubWhole_snd, ← G.points.noise_infoSubWhole_of_injective (Z := fun x : F => x) fun _ _ h => h,
      ← Points.noise_infoSubWhole_prodMap _ isUniform_snd isUniform_id, Points.noise_relabel_infoSubWhole]
    exact noise_htLE_infoSubWhole _
  have total : totalSize (fun _ : Unit => δ) = size δ := by simp [totalSize]
  have := sum_pair_sub_le (d := fun _ : Unit => δ) ⟨fun _ _ => pos.le, by simp⟩ (total ▸ size_pos pos)
    (G.points.relabel e (G.points.sum y 0)) ht (low.mono (by rw [total, exp_log (size_pos pos)]))
  rw [Fintype.sum_unique, share, total, div_self (size_pos pos).ne', Points.Pairing.pair_relabel, Points.Pairing.pair_sum,
    Points.Pairing.pair_zero, G.points.inner_relabel, G.points.inner_sum, EuclideanCone.inner_zero_left, G.points.norm_relabel,
    G.points.norm_sum_zero] at this
  rw [slack, slack, Points.innerPairing_pair]
  linarith

open Large Scale in
theorem IsWeightZero.eventually_isTight (hV : IsWeightZero V σ bad) : ∀ᶠ c in atTop, IsTight V σ bad c := by
  filter_upwards [eventually_isLarge hV] with c ⟨Q, b, b', each⟩ I S n h u l e W W' _ _ C C' _ nh small he probe obj588
  choose N X large far using fun i => each (h i)
  replace far : S.Small fun i => (X i).far := ((small.const_mul b).add (S.small_const b')).mono fun i => (far i).le
  have : S.Moderate fun i => Matrix ι ι (Res B (n i)) := inferInstanceAs (S.Moderate fun i => ι → ι → Res B (n i))
  have le i := (nh i).trans (large i).le
  have above : S.Small fun i => u i - l i := he.mono fun i => by
    linarith [abs_le.1 (probe i).total, (le_log_iff_exp_le (probe i).pos).2 (probe i).le_total]
  choose m frame eq using fun i => exists_frame (isUniform_addMonoidHom (lowDigits B ι (le i) (2 ^ h i))) (lowDigits_surjective _ _)
  have key {f} (hf : S.Small f) : ∃ Y : ∀ i, G.points.Point (Reg ι (Res B (N i)) (2 ^ h i)), (∀ i, HtLE (Y i).filt (exp (l i - f i))) ∧
      ∀ {W : I → Type} [∀ i, Fintype (W i)] {C : ∀ i, Probe T.toSites (W i)},
        (∀ i, IsSpanningTraceSystem V bad (n i) (fineGauge V c (h i)) (u i) (l i) (e i) (C i)) →
        (S.Short fun i => dist (G.points.relabel (frame i) (G.points.sum (graph V σ (n i) (C i) (cube ι (h i))) 0)) (Y i)) ∧
          S.Small fun i => slack G.points.innerPairing (graph V σ (n i) (C i) (cube ι (h i))) := by
    obtain ⟨Y, low, norm, test⟩ := exists_test hV large far le he above hf
    refine ⟨Y, low, fun {W} _ C probe => ?_⟩
    let F i (w : W i) r := reading V σ (n i) ((C i).rep w).sheet (cube ι (h i) r)
    have spans : S.Short _ := he.mono fun i => (probe i).spans
    have both : S.Small fun i => dist (G.points.relabel (frame i) (G.points.sum (graph V σ (n i) (C i) (cube ι (h i))) 0)) (Y i) ^ 2 +
        slack G.points.innerPairing (graph V σ (n i) (C i) (cube ι (h i))) :=
      ((norm.add ((test probe).const_mul 2)).add (spans.mul (bounded_equations G S (fun i => (C i).apart) F fun i => (probe i).areForms))).mono fun i => by
        have up : G.points.relabel (frame i) (G.points.sum (graph V σ (n i) (C i) (cube ι (h i))) 0) =
            upper G (C i).apart (Fintype.card (ι × ι)) fun w => equation σ (le i) (2 ^ h i) (V.matrix (N i) ((C i).rep w)) := by
          rw [graph, ← upper_fst]
          exact relabel_upper _ _ fun _ _ _ => by simp only [equation_matrix _ hV.weight, eq]
        rw [EuclideanCone.dist_sq_eq, Points.norm_relabel, Points.norm_sum_zero, EuclideanCone.inner_comm, up]
        have : ‖graph V σ (n i) (C i) (cube ι (h i))‖ ^ 2 + slack _ (graph V σ (n i) (C i) (cube ι (h i))) ≤ _ :=
          (probe i).areForms.norm_sq_add_slack_le (C i).apart (F i)
        linarith
    exact ⟨both.mono fun i => le_add_of_nonneg_right ((probe i).areForms.slack_nonneg (C i).apart (F i) _),
      both.mono fun i => le_add_of_nonneg_left (sq_nonneg _)⟩
  refine ⟨?_, fun δ deep => ?_⟩
  · obtain ⟨Y, -, near⟩ := key he
    exact ((near probe).1.add (near obj588).1).mono (fun _ => dist_nonneg) fun i =>
      le_trans (by rw [Points.dist_relabel, Points.dist_sum_left]) (dist_triangle_right ..)
  · obtain ⟨Y, low, near⟩ := key deep
    exact ((near probe).2.add ((((near probe).1.add (S.short_const 1)).const_mul 2).mul bounded_vertical)).mono fun i =>
      slack_le (frame i) _ ((low i).mono (by rw [sub_sub_cancel]))

end FontaineMazurTheory.Local.Infinity.NoPoles
