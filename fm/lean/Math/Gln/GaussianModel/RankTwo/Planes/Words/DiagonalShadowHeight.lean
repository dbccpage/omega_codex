import Gln.GaussianModel.RankTwo.Planes.Words.Diagonal
import Gln.GaussianModel.RankTwo.Planes.Shadows.HeightAndReductions

noncomputable section
namespace RankTwoForms.Planes.Letters.Diagonal
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz GaussianFoundations.Galois Lin.Sub Finset MeasureTheory Filter Topology RankTwoForms.Planes.Shadow
variable {L K : Lin} [World L] {T B : Type} [Fintype T] {S R : Set Site} {I : L.Sub T} {y : GaussianFoundations.Flag (L.Sub T)}

section
variable (ε δ : T → ℤˣ) (Z : K.Sub T)

def sign : Mat T T := ⟨fun t => .single t (ε t)⟩

def signed : K.Sub T := Z.comap (sign ε)

theorem sign_app (x : T → K.M) : (sign ε).app x = ε • x := by ext; simp [sign, Mat.app, Units.smul_def]
theorem mem_signed (x) : x ∈ signed ε Z ↔ ε • x ∈ Z := by rw [signed, Lin.Sub.mem_comap, sign_app]
theorem signed_signed : signed ε (signed δ Z) = signed (δ * ε) Z := by ext; simp only [mem_signed, mul_smul]

theorem signed_twice : signed ε (signed ε Z) = Z := by
  ext; rw [signed_signed, mem_signed, show ε * ε = 1 from funext fun _ => Int.units_mul_self _, one_smul]

theorem signed_diag (X : T → K.Sub Unit) : signed ε (diag X) = diag X := by
  ext x; simp only [mem_signed, mem_iff]
  refine forall_congr' fun t => ?_
  rcases Int.units_eq_one_or (ε t) with e | e
  · simp [e]
  · simpa [e] using! neg_mem_iff (H := X t) (x := fun _ => x t)

variable [Ranked K]

theorem rk_signed : rk (signed ε Z) = rk Z := by
  have l (Z : K.Sub T) : rk (signed ε Z) ≤ rk Z := (rk_mono fun x h => Lin.Sub.mem_map.2 ⟨_, (mem_signed ..).1 h, by
    ext; simp [sign_app, ← mul_smul]⟩).trans (rk_map_le (sign ε) Z)
  exact (l Z).antisymm (by simpa only [signed_twice] using l (signed ε Z))

theorem rk_signed_inf (X : T → K.Sub Unit) : rk (signed ε Z ⊓ diag X) = rk (Z ⊓ diag X) := by
  rw [← rk_signed ε (Z ⊓ _)]; nth_rw 1 [← signed_diag ε X]; rfl

theorem spec_signed (φ : Spec L K) (Z : L.Sub T) : φ (signed ε Z) = signed ε (φ Z) :=
  eq_of_le_of_rk_le (φ.comap_le ..) (by simp [rk_signed])

end

variable (two : ∀ v : L.M, v + v = 0 → v = 0)
include two

theorem diag_of_signed {Z : L.Sub T} (h : ∀ ε, signed ε Z = Z) : diag (entry · Z) = Z := by
  classical
  have i (x : T → L.M) (e : x + x = 0) : x = 0 := funext fun t => two _ (congrFun e t)
  have e : Z.map (1 + 1) = Z := eq_of_le_of_rk_le (map_le_iff.2 fun x m => by simpa using add_mem m m) (by
    rw [← rk_exact (1 + 1 : Mat T T) Z, show (ker (1 + 1 : Mat T T) : L.Sub T) = ⊥ from bot_unique fun x => by simpa using i x]; simp)
  refine le_antisymm (fun x m => univ_sum_single x ▸ sum_mem fun t _ => ?_) fun x m => mem_iff.2 fun t => Lin.Sub.mem_map.2 ⟨x, m, by simp⟩
  obtain ⟨z, k, l⟩ := Lin.Sub.mem_map.1 (mem_iff.1 m t)
  obtain ⟨w, n, q⟩ := Lin.Sub.mem_map.1 (e.ge (sub_mem k ((mem_signed (Pi.mulSingle t (-1)) ..).1 ((h _).ge k))))
  have l : z t = x t := by simpa using congrFun l ()
  refine sub_eq_zero.1 (i (w - Pi.single t (x t)) ?_) ▸ n
  rw [Mat.add_app, Mat.one_app] at q
  rw [sub_add_sub_comm, q]; ext s; by_cases e : s = t <;> simp [e, l]

variable (h : IsShadow (IsDiagonalOf (On S ·)) (ind I).meanOn y)
include h

theorem exists_sign {U} (o : On U I) {z : GaussianFoundations.Flag (L.Sub T)} (m : z.In (On (S ∪ Uᶜ) ·)) : ∃ ε, pair (ind (signed ε I)) z ≤ pair y z := by
  classical
  obtain ⟨E, s, e⟩ := Nullstellensatz.Shadow.isShadow_mix (T := S) (F := univ) (w := fun _ => (Fintype.card (T → ℤˣ) : ℝ)⁻¹)
    (D := fun ε => ind (signed ε I)) (lo := 0) (hi := 1) ⊤ ⟨fun _ _ => by positivity, fun _ _ => Nullstellensatz.Shadow.lawSupportedIn_ind _⟩
    fun _ _ => (isLat_class _).ind (Class.comap _ o)
  simp only [SubField.top_apply, true_and] at s
  have d (r) : IsDiagonalOf (On S ·) (E r) := of_iff.2 ⟨fun t => Class.map _ (On.mono (e r) Set.inter_subset_left), diag_of_signed two fun ε =>
    DFunLike.congr_fun ((s.map (f := .ofRk (signed ε) (fun _ _ => comap_mono _) rfl (rk_signed ε ·)) ⟨⟨(rk_signed ε ·)⟩, fun _ _ => rfl⟩
      (fun Y => ⟨fun k => ⟨signed ε Y, Class.comap _ k, signed_twice ..⟩, fun ⟨_, k, e⟩ => e ▸ Class.comap _ k⟩) fun X =>
      (Fintype.sum_equiv (.mulRight ε) _ _ fun δ => by
        rw [meanOn_ind, meanOn_ind, ← rk_signed ε, Equiv.coe_mulRight, ← signed_signed]; rfl).symm).unique s) r⟩
  obtain rfl := (isShadow_congr (s.restrict (fun _ k => On.inl k.mem) d) (isLat_of (isLat_class _)).top
    (by rintro _ ⟨X, -, rfl⟩; simp [Nullstellensatz.mix, rk_signed_inf])).unique h
  have l := s.integral_le (integrates_mix ..) m
  rw [← mul_sum, inv_mul_eq_div, ← Fintype.expect_eq_sum_div_card] at l
  simpa [Flag.pair_comm z] using exists_le_of_expect_le univ_nonempty l

theorem exists_tendsto (c : S.Countable) (c' : R.Countable) (d : Disjoint S R) : ∃ (g : ℕ → Equiv.Perm Site) (ε : ℕ → T → ℤˣ),
    (∀ i, ∀ s ∈ S, g i s = s) ∧ (∀ i, On Rᶜ (signed (ε i) (perm (g i) I))) ∧
      Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • total (fun i => signed (ε i) (perm (g i) I)) k) atTop (𝓝 y) := by
  obtain ⟨J, j, dj, o⟩ := exists_on_union S I
  obtain ⟨g, p, r⟩ := exists_copies ℕ c j c' dj
  have on (i) := On.copy o (p.fix i)
  have s (k) : IsShadow (IsDiagonalOf (On S ·)) (ind (perm (g k) I)).meanOn y := isShadow_congr h (isLat_of (isLat_class _)).top fun X x => by
    rw [meanOn_ind, meanOn_ind, ← (perm (g k)).rk_eq, Hom.map_inf, On.fixed x.mem (p.fix k)]
  choose! ε l using fun k z => exists_sign two (s k) (on k) (z := z)
  let Y : ℕ → GaussianFoundations.Flag (L.Sub T) := Nat.rec 0 fun k z => z + ind (signed (ε k z) (perm (g k) I))
  have e (k) : total (fun i => signed (ε i (Y i)) (perm (g i) I)) k = Y k := by induction k with | zero => rfl | succ k e => rw [total, e]
  refine ⟨g, fun i => ε i (Y i), p.fix, fun i => Class.comap _ (On.compl (on i) (d.symm.union_right (r i))), tendsto_total (fun k => ?_) fun k =>
    (isShadow_congr (s k) (isLat_of (isLat_class _)).top (by rintro _ ⟨X, -, rfl⟩; simp [rk_signed_inf])).pair_self⟩
  rw [e]; refine l k _ fun t => ?_
  rw [← e, total_apply]
  refine sorted_induction (On _ ·) (On _).top (On _).bot (On _).sup (On _).inf (fun i l => Class.comap _ (On.mono (on i) (Set.union_subset_union_right _ ?_))) _
  exact ((p.shared i).union_left (p.pairwise l.ne')).subset_compl_left

theorem sum_le {Λ : B → Lin} [∀ j, Ranked (Λ j)] {F : Finset B} {Δ : B → ℝ} {φ : ∀ j, Spec L (Λ j)} (H : Liouville F Δ φ)
    (c : S.Countable) (b : Bdl I) {Z : ∀ j, (Λ j).Sub T} (z : ∀ j, IsDiagonalOf (Span (φ j) S ·) (Z j)) :
    ∑ j ∈ F, Δ j * (rk (φ j I ⊓ Z j) - (hat (φ j) y).meanOn (Z j)) ≤ ht I := by
  obtain ⟨g, ε, e, -, lim⟩ := exists_tendsto two h c Set.countable_empty (by simp)
  have cont (j) : Continuous fun y => (hat (φ j) y).meanOn (Z j) :=
    (lipschitz_meanOn _).continuous.comp (LipschitzWith.mk_one (Map.isSpec_ofSpec (φ j)).dist_le).continuous
  refine le_of_tendsto (tendsto_finsetSum F fun j _ => ((((cont j).tendsto _).comp lim).const_sub _).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with k p
  set X := fun i => signed (ε i) (perm (g i) I)
  have bd (i) : Bdl (X i) := Class.comap _ ((subbundle_perm_iff _).2 b)
  have s := sum_sorted_le (X := X) (j := k) (Bdl ·) (fun X => ht X - ∑ j ∈ F, Δ j * rk (φ j X ⊓ Z j)) Bdl.sup Bdl.inf (fun {X Y} x y => by
    have := (sum_le_of_obeysLiouville H (a := fun j => rk (φ j X ⊓ Z j) + rk (φ j Y ⊓ Z j) - rk (φ j (X ⊔ Y) ⊓ Z j) - rk (φ j (X ⊓ Y) ⊓ Z j)) fun j _ _ => by
      have a := rk_sup_add_inf (φ j X ⊓ Z j) (φ j Y ⊓ Z j)
      have b := rectangle ((φ j).inf_le X Y) (le_top (a := Z j))
      have : rk (φ j X ⊓ Z j ⊔ φ j Y ⊓ Z j) ≤ rk (φ j (X ⊔ Y) ⊓ Z j) := rk_mono (sup_le (by gcongr; simp) (by gcongr; simp))
      rw [← inf_inf_distrib_right] at a; simp only [inf_top_eq, Spec.rk_eq] at b; linarith).trans (sum_inf_le H x y)
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at this; linarith) fun i _ => bd i
  have l := card_nsmul_le_sum (range k) _ _ fun i _ => sum_le_of_obeysLiouville H fun j _ f => show rk (φ j I ⊓ Z j) ≤ rk (φ j (X i) ⊓ Z j) by
    obtain ⟨Y, -, q⟩ := z j
    rw [← f.rk_copy_inf (e i) (z j).mem I, spec_signed, ← q, rk_signed_inf]
  have u := sum_le_card_nsmul (range k) (ht <| X ·) _ fun i _ => (ht_comap_le _ ((subbundle_perm_iff _).2 b)).trans_eq (ht_perm _ b)
  have n : 0 ≤ ∑ r ∈ range k, ht (sorted X k (r + 1)) := sum_nonneg fun r _ =>
    ht_nonneg (sorted_induction (Bdl ·) Bdl.top Bdl.bot Bdl.sup Bdl.inf (fun i _ => bd i) _)
  have m (j) : (hat (φ j) ((k : ℝ)⁻¹ • total X k)).meanOn (Z j) = (k : ℝ)⁻¹ * ∑ r ∈ range k, rk (φ j (sorted X k (r + 1)) ⊓ Z j) := by
    rw [← pair_ind, hat, Flag.map_smul, pair_smul_left _ _ (by positivity), pair_ind]
    exact congrArg _ ((integrates_meanOn ..).unique (integrates_total X k (fun Y => rk (φ j Y ⊓ Z j)) (by simp)) (by simp))
  simp only [Function.comp, m, mul_sub, sum_sub_distrib, mul_left_comm (Δ _), ← mul_sum]
  rw [sub_le_comm, le_inv_mul_iff₀ (by positivity)]
  simp only [mul_sum (range k)]; rw [sum_comm]
  simp only [sum_sub_distrib, card_range, nsmul_eq_mul] at s l u; linarith

theorem ht_stack {u : Label L ℝ} (w : u.IsUniform) (n : u.In Neutral) (o : u.In (On R)) (c : S.Countable) (c' : R.Countable)
    (d : Disjoint S R) (b : Bdl I) : Bdl (u.integral y) ∧ ht (u.integral y) ≤ ht I := by
  obtain ⟨g, ε, -, r, lim⟩ := exists_tendsto two h c c' d
  set X := fun i => signed (ε i) (perm (g i) I)
  have b' (i) : Bdl (X i) := Class.comap _ ((subbundle_perm_iff _).2 b)
  have i {y : GaussianFoundations.Flag (L.Sub T)} (h : y.In (On Rᶜ ·)) := Label.hasIntegral_flag fun t => o.off (h t)
  have i' (k : ℕ) := i ((in_total (isLat_class _) r k).smul (isLat_class _) (k : ℝ)⁻¹)
  refine bdl_and_height_le_of_tendsto (Z := fun k : ℕ => u.integral ⇑((k : ℝ)⁻¹ • total X k)) (l := atTop) ?_ tendsto_const_nhds (Eventually.frequently ?_)
  · rw [tendsto_iff_dist_tendsto_zero] at lim ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) lim
    rw [(i' k).dist_eq (i fun t => On.compl (h.mem t).mem d.symm), w]
    exact (setIntegral_le_integral (integrates_dist ..).integrable (.of_forall fun _ => dist_nonneg)).trans_eq (integrates_dist ..).eq
  filter_upwards [eventually_gt_atTop 0] with k q
  have bd := in_total (isLat_class Bdl) b' k
  have s := integrates_total X k ht ht_bot
  simp only [ht_top, ite_self, sub_zero] at s
  have j := s.integrable.comp_div (R := (k : ℝ)⁻¹) (by positivity)
  refine (((i' k).congr fun t => Flag.smul_apply _ (by positivity) ..).ht_eq n (fun _ => bd _) (w ▸ j.integrableOn)).imp_right fun h => ?_
  rw [h, w]
  grw [setIntegral_le_integral j (.of_forall fun _ => ht_nonneg (bd _)), Measure.integral_comp_div fun t => ht (total X k t), s.eq, smul_eq_mul,
    sum_sorted_le (X := X) (Bdl ·) ht Bdl.sup Bdl.inf ht_sup_add_inf fun i _ => b' i,
    sum_le_card_nsmul (range k) (ht <| X ·) _ fun i _ => (ht_comap_le _ ((subbundle_perm_iff _).2 b)).trans_eq (ht_perm _ b)]
  simp [q.ne']

end RankTwoForms.Planes.Letters.Diagonal
