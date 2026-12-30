import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Approximation
import Gln.GaussianModel.Foundations.Flag.TriangleInequality
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Set MeasureTheory
open GaussianFoundations.Flag (ind pair d2)

variable {K : Lin} [Tensor K] [Complete K] {X : ℕ → K.Sub Unit} {I : K.Sub Unit} {R T U : Set Site} {g : ℕ → Equiv.Perm Site}

def sortedFlag (X : ℕ → K.Sub Unit) : ℕ → GaussianFoundations.Flag (K.Sub Unit)
  | 0 => ind ⊥
  | m + 1 => sortedFlag X m + ind (X m)

theorem add_ind_apply (y : GaussianFoundations.Flag (K.Sub Unit)) (I : K.Sub Unit) {t δ : ℝ} (d : δ ∈ Ioc 0 1) (a : y (t - δ) = y t) (b : y (t - 1 - δ) = y (t - 1)) :
    (y + ind I) t = y t ⊔ y (t - 1) ⊓ I := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [inf_comm, ← sup_inf_assoc_of_le _ (y.antitone (by simp))]
    refine le_inf ?_ ?_
    · simpa [a, GaussianFoundations.Flag.ind_apply, d.1.not_ge, d.2] using y.add_le_sup (ind I) (sub_add_cancel t δ).le
    · simpa [b, GaussianFoundations.Flag.ind_apply, d.1.not_ge, (add_pos one_pos d.1).not_ge] using
        y.add_le_sup (ind I) (a := t - 1 - δ) (b := 1 + δ) (c := t) (by linarith)
  · simpa [GaussianFoundations.Flag.ind_apply] using y.inf_le_add (ind I) (add_zero t).ge
  · simpa [GaussianFoundations.Flag.ind_apply, one_pos.not_ge] using y.inf_le_add (ind I) (sub_add_cancel t 1).ge

theorem sortedFlag_apply (m t) : sortedFlag X m t = sorted X m ⌈t⌉₊ := by
  induction m generalizing t with
  | zero =>
    obtain l | l := le_or_gt t 0
    · simp [sortedFlag, GaussianFoundations.Flag.ind_apply, l, Nat.ceil_eq_zero.2 l]
    · simp [sortedFlag, GaussianFoundations.Flag.ind_apply, l.not_ge, sorted_eq_bot X (Nat.ceil_pos.2 l)]
  | succ m h =>
    have a := Int.le_ceil t; have b := Int.ceil_lt_add_one t
    obtain ⟨δ, d, e⟩ : ∃ δ ∈ Ioc (0 : ℝ) 1, ⌈t - δ⌉₊ = ⌈t⌉₊ := ⟨(t + 1 - ⌈t⌉) / 2, ⟨by linarith, by linarith⟩, by
      rw [← Int.ceil_toNat, ← Int.ceil_toNat, (Int.ceil_eq_iff (z := ⌈t⌉)).2 ⟨by linarith, by linarith⟩]⟩
    rw [sortedFlag, add_ind_apply _ _ d (by rw [h, h, e]) (by rw [h, h, sub_right_comm, Nat.ceil_sub_one, Nat.ceil_sub_one, e]), h, h, Nat.ceil_sub_one]
    cases ⌈t⌉₊ <;> simp [sorted_succ]

theorem d2_sortedFlag {e : GaussianFoundations.Flag (K.Sub Unit)} (a : ∀ m, pair (ind (X m)) e = ‖e‖ ^ 2)
    (b : ∀ m, pair (ind (X m)) (sortedFlag X m) ≤ pair e (sortedFlag X m)) (m : ℕ) :
    ‖sortedFlag X m‖ ^ 2 - 2 * m * pair (sortedFlag X m) e + m ^ 2 * ‖e‖ ^ 2 ≤ m := by
  induction m with
  | zero => simp [sortedFlag, GaussianFoundations.Flag.norm_ind]
  | succ m h =>
    have c := mul_le_mul_of_nonneg_left (a m ▸ GaussianFoundations.Flag.le_pair_add_left (y := sortedFlag X m) (y' := ind (X m)) (z := e)) m.cast_add_one_pos.le
    have b := b m; have r : rk (X m) ≤ 1 := by simpa using rk_mono (le_top (a := X m))
    rw [GaussianFoundations.Flag.pair_comm, GaussianFoundations.Flag.pair_comm e] at b
    rw [sortedFlag, GaussianFoundations.Flag.norm_add_sq, GaussianFoundations.Flag.norm_ind, Real.sq_sqrt (rk_nonneg _)]
    push_cast; linarith [sq_nonneg ‖e‖]

theorem dist_sortedFlag (c : Copies T U g) (o : On (T ∪ U) I) (n : ℕ) [NeZero n] :
    dist ((n : ℝ)⁻¹ • sortedFlag (fun j => perm (g j) I) n) (shadow T (ind I)) ≤ √(n : ℝ)⁻¹ := by
  have s := Shadow.lawSupportedIn_ind (α := K.Sub Unit)
  have e (j) : shadow T (ind (perm (g j) I)) = shadow T (ind I) := by
    have := shadow_perm (s I) (g j) T
    rw [Site.image_of_fix (c.fix j), img, GaussianFoundations.Flag.map_ind] at this
    exact this.trans (DFunLike.ext _ _ fun t => On.fixed (shadow_on (s I) T t) (c.fix j))
  have i (j) : On (T ∪ g j '' U) (perm (g j) I) := by simpa [image_union, Site.image_of_fix (c.fix j)] using On.image o (g j)
  have h := d2_sortedFlag (X := fun j => perm (g j) I) (e := shadow T (ind I)) (fun j => e j ▸ (isShadow_shadow (s _) T).pair_self) (fun m => by
    refine e m ▸ pair_le_shadow (s _) (U := T ∪ g m '' U) (T' := (g m '' U)ᶜ) (fun t => ?_) (fun t => ?_) fun x h => h.2.resolve_right h.1
    · rw [GaussianFoundations.Flag.ind_apply]; split_ifs; exacts [Class.top _, i m, Class.bot _]
    rw [sortedFlag_apply]
    exact sorted_induction (On _ ·) (Class.top _) (Class.bot _) (Class.sup _) (Class.inf _)
      (fun j l => On.mono (i j) (union_subset (c.shared m).subset_compl_right (c.pairwise l.ne).subset_compl_right)) _) n
  have p : (0 : ℝ) < n := Nat.cast_pos.2 n.pos_of_neZero
  refine Real.le_sqrt_of_sq_le ((GaussianFoundations.Flag.dist_sq_le ..).trans ?_)
  rw [show rk (⊤ : K.Sub Unit) = 1 by simp, one_mul]
  rw [GaussianFoundations.Flag.d2_sq, GaussianFoundations.Flag.norm_smul _ (inv_pos.2 p).le, GaussianFoundations.Flag.pair_smul_left _ _ (inv_pos.2 p).le]
  convert div_le_div_of_nonneg_right h (sq_nonneg (n : ℝ)) using 1 <;> field_simp

theorem Pattern.rk_slot [Datum] (p : Pattern K) {n : ℕ} [NeZero n] (k : Fin n) : rk (p.slots n k) = (n : ℝ)⁻¹ := by
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 n.pos_of_neZero
  have m := (measurable_from_nat (f := Fin.ofNat n)).comp (measurable_const_mul (n : ℝ)).nat_floor (.singleton k)
  refine (p.label.rk_eq m).trans ?_
  rw [p.uniform, ← restrict_Ico_eq_restrict_Ioc, measureReal_restrict_apply m, show _ ∩ _ = Ico (k / n : ℝ) ((k + 1) / n) from ?_]
  · simp [add_div]
  have l : (k + 1 : ℝ) ≤ n := mod_cast k.2
  ext t
  simp only [mem_inter_iff, mem_preimage, Function.comp, mem_singleton_iff, Fin.ext_iff, Fin.val_ofNat, mem_Ico, div_le_iff₀' pn, lt_div_iff₀' pn]
  refine ⟨fun ⟨e, a, b⟩ => ?_, fun h => ?_⟩
  · rwa [Nat.mod_eq_of_lt ((Nat.floor_lt (by positivity)).2 (mul_lt_of_lt_one_right pn b)), Nat.floor_eq_iff (by positivity)] at e
  · have a := k.1.cast_nonneg.trans h.1
    exact ⟨by rw [(Nat.floor_eq_iff a).2 h, Nat.mod_eq_of_lt k.2], by nlinarith, by nlinarith⟩

theorem Pattern.dist_mix_sorted [Datum] (p : Pattern K) (c : Copies T U g) (o : On (T ∪ U) I) (l : p.label.In (On R)) (d : Disjoint T R)
    (f : ∀ j, On Rᶜ (perm (g j) I)) (n : ℕ) [NeZero n] :
    dist ((p.slots n).mix fun k => sorted (fun j => perm (g j) I) n (k + 1)) (p.label.integral (shadow T (ind I))) ≤ √(n : ℝ)⁻¹ := by
  have s := Shadow.lawSupportedIn_ind I
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 n.pos_of_neZero
  have a (r) : p.label.Off (sorted (fun j => perm (g j) I) n r) := fun V => (On.indep_compl (l V) <|
    sorted_induction (On _ ·) (Class.top _) (Class.bot _) (Class.sup _) (Class.inf _) (fun j _ => f j) _).symm
  set y := (n : ℝ)⁻¹ • sortedFlag (fun j => perm (g j) I) n
  have e (t) : y t = sorted (fun j => perm (g j) I) n ⌈n * t⌉₊ := by
    simp [y, GaussianFoundations.Flag.smul_apply _ (inv_pos.2 pn), sortedFlag_apply, mul_comm]
  have h := Label.hasIntegral_flag (u := p.label) (y := y) fun t => e t ▸ a _
  have k := Label.hasIntegral_flag (u := p.label) fun t V => On.indep (shadow_on s T t) (l V) d
  rw [slots, (Label.hasIntegral_mix _ _ fun _ => a _).eq_iff h |>.2, p.uniform.dist_eq_dist h k _ (lawSupportedIn_shadow s T)]
  · exact dist_sortedFlag c o n
  · exact GaussianFoundations.Flag.lawSupportedIn_Icc_iff.2 ⟨by simp [e], fun t b => e t ▸ sorted_eq_bot _ (Nat.lt_ceil.2 (lt_mul_of_one_lt_right pn b))⟩
  have z : ∀ᵐ t ∂p.label.law, t ∉ range fun k : ℕ => (k / n : ℝ) := p.uniform ▸ ae_restrict_of_ae ((countable_range _).ae_notMem _)
  filter_upwards [p.uniform.ae_mem, z] with t m z
  have q := (mul_pos pn m.1).le
  rw [e, Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.floor_lt q).2 (mul_lt_of_lt_one_right pn m.2))]
  congr 1
  exact le_antisymm (Nat.lt_ceil.2 ((Nat.floor_le q).lt_of_ne fun h => z ⟨⌊n * t⌋₊, by simp [h, pn.ne']⟩)) (Nat.ceil_le_floor_add_one _)

end SteinbergRankThree.Coordinates
