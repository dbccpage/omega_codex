import Gln.GaussianModel.SteinbergForms.Leaf.Lists.ContactDistance
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.EqualMass

noncomputable section

namespace SteinbergForms.Leaf.Grids

open Filter Topology Matrix Set
open Filling.Cells (apart shell Touches apart_trans)
open SteinbergRankThree.Datum (ℓ)
open Roots (log)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {m a : ℕ} {B : Set (Pt (m + 1))} {z w : Pt (m + 1)} {δ s t : ℝ}

private theorem mul_le {x y : Matrix (Fin m) (Fin m) ℚ_[ℓ]} (h : ∀ i j, ‖x i j‖ ≤ 1) (k : ∀ i j, ‖y i j‖ ≤ δ) (i j) : ‖(x * y) i j‖ ≤ δ :=
  Local.sum_le ((norm_nonneg _).trans (k i j)) fun l (_ : l ∈ Finset.univ) => show ‖x i l * y l j‖ ≤ δ by grw [norm_mul, h, k, one_mul]

private theorem le_one {x : Matrix (Fin m) (Fin m) ℚ_[ℓ]} (h : ∀ i j, ‖(x - 1) i j‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ a‖) (i j) : ‖x i j‖ ≤ 1 := by
  simpa using Local.add_le ((h i j).trans (ℓ ^ a : ℤ_[ℓ]).2) (show ‖(1 : Matrix _ _ ℚ_[ℓ]) i j‖ ≤ 1 by rw [one_apply]; split <;> simp)

variable (m a) in
def principal : Subgroup SL(m + 1, ℚ_[ℓ]) where
  carrier := {h | ∀ i j, ‖(h.1 - 1) i j‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ a‖}
  one_mem' := by simp
  mul_mem' h k i j := by simpa [mul_sub] using Local.add_le (mul_le (le_one h) k i j) (h i j)
  inv_mem' {g} h i j := by
    have := mul_le (x := g.1.adjugate) (fun i j => (congrArg norm (map_adjugate_apply (R := ℤ_[ℓ]) (of fun i j => (⟨_, le_one h i j⟩ : ℤ_[ℓ])) PadicInt.Coe.ringHom i j)).ge.trans
      (PadicInt.norm_le_one _)) h i j
    simpa [mul_sub, adjugate_mul, norm_sub_rev] using this

theorem isClopen_principal : IsClopen (principal m a : Set SL(m + 1, ℚ_[ℓ])) := by
  convert (IsUltrametricDist.isClopen_closedBall (of.symm 1) (r := ‖(ℓ : ℚ_[ℓ]) ^ a‖) (by simp [NeZero.ne])).preimage
    (f := fun h : SL(m + 1, ℚ_[ℓ]) => of.symm h.1) continuous_subtype_val
  ext; simp only [mem_preimage, mem_closedBall_iff_norm, pi_norm_le_iff_of_nonempty]; rfl

theorem isCompact_principal : IsCompact (principal m a : Set SL(m + 1, ℚ_[ℓ])) := 
  (SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_closedBall 0 1).matrix).of_isClosed_subset isClopen_principal.1
    fun _ h i j => mem_closedBall_zero_iff.2 (le_one h i j)

private theorem norm_swap {E : Type} [NormedAddCommGroup E] (f : Fin (m + 1) → Fin (m + 1) → E) : ‖Function.swap f‖ = ‖f‖ :=
  eq_of_forall_ge_iff fun _ => by simpa only [pi_norm_le_iff_of_nonempty] using forall_comm

@[simp] theorem apart_transpose : apart z.transpose w.transpose = apart z w := norm_swap (w.entry - z.entry)

theorem bounded_transpose (b : Bounded B) : Bounded (Shtuka.transpose ⁻¹' B) :=
  b.imp fun _ => .imp_right <| .imp fun _ => .imp_right fun h z i => (h _ i).imp (norm_swap z.entry).ge.trans (by simp)

theorem exists_apart {N} (h : N ∈ Potential.tight (m + 1)) : ∀ᶠ δ in 𝓝[>] 0, ∀ z w, apart z w ≤ δ → (w, z) ∈ N :=
  let ⟨_, p, k⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.1 h
  mem_of_superset (Ioo_mem_nhdsGT p) fun _ i _ _ l => k (mem_closedBall_zero_iff.2 (l.trans i.2.le))

theorem smul_small (c : ℚ_[ℓ]) (p : 0 < δ) : ∀ᶠ ε in 𝓝[>] 0, ∀ x : Local.Pt (Fin (m + 1)), ‖x‖ ≤ ε → ‖c • x‖ ≤ δ := by
  by_cases n : c = 0; · simp [n, p.le]
  filter_upwards [Ioo_mem_nhdsGT (Real.rpow_pos_of_pos p ‖c‖)] with ε h x l
  refine (pi_norm_le_iff_of_nonempty _).2 fun i => ?_
  grw [Pi.smul_apply, Roots.norm_smul n, norm_le_pi_norm, l, h.2, Real.rpow_rpow_inv p.le (by simpa)]; exact h.1.le

theorem col_smul (h : SL(m + 1, ℚ_[ℓ])) (i) : Filling.Cells.col (h • z).transpose i = Local.columnSpanMap z.transpose (h.1 i) :=
  funext fun j => (congrArg Roots.up (z.site_apply (h.1 i) j)).trans (by simp [Local.columnCombination_apply])

theorem apart_smul {C : Set SL(m + 1, ℚ_[ℓ])} (k : IsCompact C) (p : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ h ∈ C, ∀ z w : Pt (m + 1), apart z w ≤ ε → apart (h • z) (h • w) ≤ δ := by
  obtain ⟨R, b⟩ := k.exists_bound_of_continuousOn (f := fun h : SL(m + 1, ℚ_[ℓ]) => of.symm h.1) (Continuous.continuousOn (by exact continuous_subtype_val))
  obtain ⟨c, l⟩ := NormedField.exists_lt_norm ℚ_[ℓ] R
  refine (smul_small (m := m) c p).mono fun ε H h i z w d => Filling.Cells.apart_le_iff.2 (fun j => ?_) |> apart_transpose.ge.trans
  replace l := ((norm_le_pi_norm (of.symm h.1) j).trans (b h i)).trans_lt l
  simpa [col_smul, ← smul_sub, norm_pos_iff.1 ((norm_nonneg _).trans_lt l)] using
    H _ (Filling.Cells.norm_columnCombination_sub_le (v := c⁻¹ • h.1 j) (apart_transpose.trans_le d) (by simpa [norm_smul] using inv_mul_le_one_of_le₀ (a := ‖h.1 j‖) l.le (norm_nonneg _)))

variable (a z w) in
def Beside : Prop := ∀ j, Local.Near z.transpose (Filling.Cells.gap a z.transpose w.transpose j)

theorem beside_small (b : Bounded B) (p : 0 < δ) : ∀ᶠ a in atTop, ∀ z ∈ B, ∀ w, Beside a z w → apart z w ≤ δ :=
  (Filling.Cells.shell_small (bounded_transpose b).tame p).mono fun a h z i w n => by
    obtain ⟨s, k⟩ := Eventually.exists (f := atTop) (p := fun s => w.transpose ∈ shell a z.transpose (-s)) <| by
      have := (tendsto_rpow_atTop_of_base_gt_one _ Local.one_lt_p).eventually_ge_atTop
      simp only [shell, Local.tube, Local.Touch, mem_ofPred, n _, true_and, div_one, neg_neg, eventually_all, eventually_and, this, implies_true]
    simpa using h z.transpose i _ _ k

open Filling.Cells in
theorem beside_orbit (b : Bounded B) (a) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ s in atTop, ∀ z ∈ B, ∀ w, apart z w ≤ δ → ∀ h,
    (h ∈ principal m a → Beside a z (h • w)) ∧ ((h • w).transpose ∈ shell a z.transpose s → h ∈ principal m a) := by
  replace b := (bounded_transpose b).tame
  obtain ⟨r, T, r₀⟩ := ((tame_thick b).and self_mem_nhdsWithin).exists
  obtain ⟨ε, p, far⟩ := T.discrete
  obtain ⟨e, near, p, l⟩ := (b.near.and (Ioo_mem_nhdsGT p)).exists
  filter_upwards [smul_small (m := m) ((ℓ : ℚ_[ℓ]) ^ a)⁻¹ p, Ioo_mem_nhdsGT r₀, Ioo_mem_nhdsGT p] with δ small x y
  filter_upwards [b.close one_pos p] with s close z i w d h
  rw [← apart_transpose] at d
  suffices (∀ j, Local.Close z.transpose (gap a z.transpose (h • w).transpose j) e) ↔ h ∈ principal m a from
    ⟨fun k j => near _ i _ (this.2 k j), fun k => this.1 fun j => close _ i _ (k j)⟩
  refine forall_congr' fun j => Iff.trans (b := ‖((ℓ : ℚ_[ℓ]) ^ a)⁻¹ • (h.1 j - Pi.single j 1)‖ ≤ 1) ?_ ?_
  · have E {v} (l : ‖v‖ ≤ 1) : ‖gap a z.transpose (h • w).transpose j - Local.columnSpanMap z.transpose v -
        Local.columnSpanMap w.transpose (((ℓ : ℚ_[ℓ]) ^ a)⁻¹ • (h.1 j - Pi.single j 1) - v)‖ ≤ e := by
      convert Local.add_le (small _ (apart_le_iff.1 d j)) ((norm_columnCombination_sub_le d l).trans y.2.le) using 2
      simp only [gap, col_smul, map_sub, map_smul, columnCombination_single, smul_sub]; abel
    refine ⟨fun ⟨v, o, k⟩ => ?_, fun o => ⟨_, o, by simpa only [sub_self, map_zero, sub_zero] using E o⟩⟩
    replace k := Local.sub_le k (E o)
    rw [sub_sub_cancel] at k
    simpa only [sub_add_cancel] using Local.add_le (le_of_not_ge fun n => (far _ ⟨_, i, d.trans x.2.le⟩ _ n).not_gt (k.trans_lt l)) o
  rw [norm_smul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (pow_ne_zero _ Curve.ell_ne)), pi_norm_le_iff_of_nonempty]; simp only [Matrix.sub_apply, one_eq_pi_single]; rfl

theorem meets_iff : (∀ k, Meets (pw s) k z w) ↔ Touches z.transpose w.transpose ((ℓ : ℝ) ^ (-s)) := by
  have E (i j) : Local.cofactorNumerator z.transpose (Filling.Cells.col w.transpose j) i = w.mat j ⬝ᵥ (z.mat.adjugate · i) := by
    rw [Filling.Cells.cofactorNumerator_col, show z.transpose.mat = z.matᵀ from rfl, ← adjugate_transpose]; exact dotProduct_comm ..
  have F (i i' j l) : Local.wedge z.transpose (Filling.Cells.col w.transpose i') j l i = (z.mat i j * w.mat i' l - z.mat i l * w.mat i' j).theta := by
    simp [Local.wedge, Filling.Cells.col, Shtuka.mat, Shtuka.log]
  simp only [Touches, Local.Touch, forall_and, Fin.forall_fin_two, Meets, meet, Shtuka.side, ↓reduceIte, one_ne_zero, E, F, Roots.leg_unity_eq, ← Filling.Cells.power_coe]
  exact and_congr ⟨fun h _ _ _ _ => h .., fun h _ _ _ _ => h ..⟩ (by simpa using forall_comm)

end Grids

namespace Grid.Node
open Filter Topology Set Grids
open Filling.Cells (apart shell)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {m : ℕ} {v : Vertex m} {V : Finset Rim} {X : Grid v V} (u : X.Node) {B : Set (Pt (m + 1))} {z : Pt (m + 1)} {s t s' t' δ : ℝ}

def tube (s t : ℝ) : Set (Pt (m + 1)) := {z | Roots.log z.base ≠ 0 ∧ ∀ i, u.dist i z ≤ pw ((u.2.1.1 i).elim t fun _ => s)}

@[simp] theorem smul_mem_tube (γ : SL(m + 1, ℚ_[ℓ])) : γ • z ∈ u.tube s t ↔ z ∈ u.tube s t := by simp +contextual [tube, dist_smul]

theorem tube_anti (a : s' ≤ s) (b : t' ≤ t) : u.tube s t ⊆ u.tube s' t' := fun _ h => ⟨h.1, fun i => (h.2 i).trans (by cases u.2.1.1 i <;> simpa)⟩

theorem tube_subset (a : 0 < s) (b : 0 < t) : u.tube s t ⊆ u.class := fun _ h => ⟨h.1, fun i => (h.2 i).trans_lt (by cases u.2.1.1 i <;> simpa)⟩

theorem mem_tube (a : 0 < s) (b : 0 < t) :
    z ∈ u.tube s t ↔ Roots.log z.base ≠ 0 ∧ (∀ k, Within v u.coeff (pw s) k z) ∧ ‖z.base - u.spot‖₊ ≤ pw (t + u.1.1.depth) := by
  refine ⟨fun h => ⟨h.1, fun k => (u.of_dist h.1 (powNeg_lt_one_iff.2 a) fun i j => by simpa [(Finset.mem_filter.1 j).2] using h.2 i).2, ?_⟩, fun ⟨o, h, l⟩ => ⟨o, fun i => ?_⟩⟩
  · simpa [dist_last, size_base_eq_powNeg_depth (u.tube_subset a b h), div_le_iff₀, pw_add] using h.2 (last u.2.1)
  rcases e : u.2.1.1 i with _ | k
  · grw [eq_last.1 e, dist_last, l, Rim.size, ← le_max_right]; exacts [by simp [pw_add], negPower_pos _]
  · exact u.dist_le o (h k) (by simpa [colours])

theorem gauss_coeff (j ρ) : gauss ρ (u.coeff j) ≤ 1 := sym_mem (A := (gauss ρ).integer) (fun _ => by simp [Valuation.mem_integer_iff, X.root_le]) _

variable (v V) in
theorem eventually_shell (b : Bounded B) (a) : ∀ᶠ C in atTop, ∀ K, ∀ᶠ t in atTop, ∀ {X : Grid v V} (u : X.Node), ∀ z ∈ B ∩ u.tube (K + C) t, ∀ w ∈ B,
    ‖w.base - u.spot‖₊ ≤ pw (t + u.1.1.depth) → ∀ s ∈ Ioc 0 K, (w.transpose ∈ shell a z.transpose (s + C) → w ∈ u.tube s t) ∧
      (Beside a z w → w ∈ u.tube (s + C) t → w.transpose ∈ shell a z.transpose s) := by
  obtain ⟨D, D₀, S, M⟩ := ((eventually_ge_atTop 0).and <| (Filling.Cells.shell_touches (bounded_transpose b).tame a).and <|
    (show Tendsto (fun D => pw (-D)) atTop atTop from NNReal.tendsto_coe_atTop.1 (by
      simpa only [Filling.Cells.power_coe, neg_neg] using tendsto_rpow_atTop_of_base_gt_one _ Local.one_lt_p)).eventually (eventually_all.2 (eventually_meets v b))).exists
  filter_upwards [eventually_ge_atTop (D + D)] with C l K
  obtain ⟨r, p, A⟩ := (eventually_alike b (negPower_pos (K + C))).exists_gt
  obtain ⟨r, rfl⟩ := Curve.exists_eq_negPower p
  filter_upwards [eventually_ge_atTop r, eventually_gt_atTop 0] with t big t₀ X u z ⟨i, h⟩ w j d s ⟨s₀, le⟩
  obtain ⟨-, h, e⟩ := (u.mem_tube (by linarith) t₀).1 h
  have := Rat.cast_pos (K := ℝ) |>.2 u.1.1.pos
  replace M (x) (l : x ≤ K + C) (k) := M k z i w j _ (pw x) u.gauss_coeff
    (A z i w j (by simpa using (nn_sub_le d e).trans (negPower_anti (v := r) (by linarith))) _ (negPower_anti l)) fun i => by grw [h k i, negPower_anti l]
  simp only [← pw_add] at M
  refine ⟨fun h => (u.mem_tube s₀ t₀).2 ⟨b.log_ne j, fun k => ?_, d⟩, fun n h => (S z.transpose i _ s).2 n (meets_iff.1 fun k => ?_)⟩
  · simpa using (M (D + s) (by linarith) k).2 (meets_iff.2 ((S z.transpose i _ _).1 (Filling.Cells.antitone_shell _ _ (by linarith) h)) k)
  · simpa using (M (D + (s + D)) (by linarith) k).1 (((u.mem_tube (by linarith) t₀).1 (u.tube_anti (by linarith) le_rfl h)).2.1 k)

variable (v V) in
theorem eventually_orbit (b : Bounded B) (p : 0 < δ) : ∀ᶠ s in atTop, ∀ {X : Grid v V} (u : X.Node), ∀ z ∈ B ∩ u.tube s s, ∀ w ∈ B ∩ u.tube s s,
    ∃ γ : SL(m + 1, ℚ_[ℓ]), apart z (γ • w) ≤ δ := by
  obtain ⟨U, st, sub⟩ := b.exists_steady
  obtain ⟨r, o, _, h⟩ := Potential.eventually_contact (M := fun k => (isUnit_rows v k).unit) (b.subset (sep_subset B fun z => ∀ k, ‖z.form k (v.row k 0)‖₊ = v.metric k z))
    (fun k => ((above_metric v st k).subset fun _ i => sub i.1).mono fun _ i => (i.2 k).ge) 1 (preimage_mem_comap (Metric.closedBall_mem_nhds _ p))
  obtain ⟨r, rfl⟩ := Curve.exists_eq_negPower o
  filter_upwards [eventually_ge_atTop r, eventually_gt_atTop 0] with s l s₀ X u z i w j
  have E {z} (h : z ∈ u.tube s s) (k) := u.of_dist (k := k) h.1 (powNeg_lt_one_iff.2 s₀) fun i j => by simpa [(Finset.mem_filter.1 j).2] using h.2 i
  have G {z} (h : z ∈ u.tube s s) (j) : ‖Potential.gap (fun k => (isUnit_rows v k).unit) j (u.coeff j) z‖₊ ≤ pw r :=
    (nnnorm_div ..).trans_le (NNReal.div_le_of_le_mul (((E h j.1).2 j.2).trans (mul_le_mul' (negPower_anti l) (E h j.1).1.ge)))
  have := Rat.cast_pos (K := ℝ) |>.2 u.1.1.pos
  refine (h w ⟨j.1, fun k => (E j.2 k).1⟩ z ⟨i.1, fun k => (E i.2 k).1⟩ ?_ _ fun k => ⟨u.gauss_coeff k, G j.2 k, G i.2 k⟩).imp
    fun _ h => (norm_sub_rev ..).trans_le (mem_closedBall_zero_iff.1 h.2)
  simpa using (nn_sub_le ((u.mem_tube s₀ s₀).1 i.2).2.2 ((u.mem_tube s₀ s₀).1 j.2).2.2).trans (negPower_anti (v := r) (by linarith))

end SteinbergForms.Leaf.Grid.Node
