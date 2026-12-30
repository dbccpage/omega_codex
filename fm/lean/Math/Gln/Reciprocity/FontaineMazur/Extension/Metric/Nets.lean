import Gln.Reciprocity.FontaineMazur.Extension.Metric.FramePairs

noncomputable section

open MeasureTheory Set MetricLattice

namespace FontaineMazurTheory.Naming

open IndexRelabelling

variable {Λ : DepthSpace} {G : Ground Λ} {μ : Measure ℝ} {D : Grading G.Sub μ} {S T : Set (ℕ ↪ ℕ)} {X : G.Sub}
  {f g : ℕ ↪ ℕ} {r : ℝ}

inductive Condition (D : Grading G.Sub μ) (S : Set (ℕ ↪ ℕ)) : G.Sub → Prop
  | top : Condition D S ⊤
  | inf {X Y} : Condition D S X → Condition D S Y → Condition D S (X ⊓ Y)
  | basic {f g A} : f ∈ S → g ∈ S → Apart f g → MeasurableSet A → Condition D S (between D f g A)

namespace Condition

theorem finsetInf {κ : Type} {u : Finset κ} {X : κ → G.Sub} (h : ∀ k ∈ u, Condition D S (X k)) : Condition D S (u.inf X) :=
  Finset.inf_induction (p := Condition D S) .top (fun _ a _ b => a.inf b) h

theorem rename (h : Condition D S X) (w : ℕ ↪ ℕ) (maps : ∀ f ∈ S, f.trans w ∈ T) : Condition D T ((G.rename w).sub X) := by
  induction h with
  | top => rw [map_top]; exact .top
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | basic hf hg a hA => rw [rename_between D a]; exact .basic (maps _ hf) (maps _ hg) (a.map w) hA

theorem avoids (h : Condition D {f | Apart f g} X) : Avoids g X := by
  intro w hw
  induction h with
  | top => rw [map_top]
  | inf _ _ a b => rw [map_inf, a, b]
  | basic hf hg a _ => rw [rename_between D a, hw _ hf, hw _ hg]

theorem splits (h : Condition D S X) (hD : G.IsDistance D) (hS : S.Pairwise Apart) (hf : f ∈ S) (hg : g ∈ S) (a : Apart f g) :
    (between D f g).Splits X := by
  induction h with
  | top => exact Grading.splits_top _
  | inf _ _ a b => exact a.inf b
  | basic hf' hg' a' hA => exact commute_of_pairwise hD hS hf hg hf' hg' a a' hA

theorem frameSplitting_splits_of_condition (h : Condition D S X) (hD : G.IsDistance D) (hS : S.Pairwise Apart) (hf : f ∈ S) :
    (probe D f).Splits ((G.rename odd).sub X) :=
  (h.rename odd fun _ => mem_widen).splits hD (pairwise_widen hS) (.inl rfl) (mem_widen hf) (apart_even_trans_odd f)

theorem exists_splitting (h : Condition D S X) (hD : G.IsDistance D) (hS : S.Pairwise Apart) :
    ∃ s : Splitting G.toBundle, s.fst = X ∧ ∀ f ∈ S, ∀ {A}, MeasurableSet A → (s.map (G.rename odd)).Splits (probe D f A) := by
  obtain ⟨ν, Γ, hΓ, -⟩ := Grading.exists_joint (X := fun _ => ℝ) (μ := fun _ => μ)
    (fun x : {x : (ℕ ↪ ℕ) × (ℕ ↪ ℕ) // x.1 ∈ S ∧ x.2 ∈ S ∧ Apart x.1 x.2} => between D x.1.1 x.1.2)
    fun x y => commute_of_pairwise hD hS x.2.1 x.2.2.1 y.2.1 y.2.2.1 x.2.2.2 y.2.2.2
  obtain ⟨C, hC, rfl⟩ : ∃ C, MeasurableSet C ∧ Γ C = X := by
    induction h with
    | top => exact ⟨_, .univ, Γ.map_univ⟩
    | inf _ _ a b =>
      obtain ⟨A, hA, rfl⟩ := a
      obtain ⟨B, hB, rfl⟩ := b
      exact ⟨_, hA.inter hB, Γ.map_inter hA hB⟩
    | @basic f g A hf hg a hA => exact ⟨_, measurable_pi_apply _ hA, hΓ ⟨(f, g), hf, hg, a⟩ hA⟩
  have deg := Γ.degGE_of_generateFrom (pi_eq_generateFrom_coordinateSets _) (by
    rintro _ ⟨i, A, hA, rfl⟩
    rw [← preimage_compl, hΓ i hA, hΓ i hA.compl]
    exact ⟨degGE_between hD _ _ hA, degGE_between hD _ _ hA.compl⟩)
  refine ⟨.ofDegGE (Γ.isCompl hC) (deg hC) (deg hC.compl), rfl, fun f hf A hA => ?_⟩
  have : (probe D f).Commute (Γ.read (G.rename odd).sub) :=
    Grading.mem_of_coordinates (probe D f).isClosed_splits (probe D f).splits_bot (probe D f).splits_top
      (fun _ a _ b => Grading.Splits.sup a b) (fun _ a _ b => Grading.Splits.inf a b) _ fun x B hB => by
        have := (basic x.2.1 x.2.2.1 x.2.2.2 hB).frameSplitting_splits_of_condition hD hS hf
        rw [← hΓ x hB] at this
        exact this
  exact this.symm hA hC

end Condition

def sample : ℕ → ℕ ↪ ℕ
  | 0 => even
  | k + 1 => (sample k).trans odd

theorem apart_sample : ∀ {k l : ℕ}, k ≠ l → Apart (sample k) (sample l)
  | 0, 0, h => (h rfl).elim
  | 0, _ + 1, _ => apart_even_trans_odd _
  | _ + 1, 0, _ => (apart_even_trans_odd _).symm
  | k + 1, l + 1, h => (apart_sample (k := k) (l := l) (by omega)).map odd

theorem pairwise_sample : (range sample).Pairwise Apart := Pairwise.range_pairwise fun _ _ => apart_sample

def spread (D : Grading G.Sub μ) (r : ℝ) : ℕ → G.Sub
  | 0 => ⊤
  | n + 1 => (G.rename odd).sub (spread D r n) ⊓ (Finset.range n).inf fun k => probe D (sample k) (Ioi r)

theorem condition_spread (n : ℕ) : Condition D (range sample) (spread D r n) := by
  induction n with
  | zero => exact .top
  | succ n ih =>
    exact .inf (ih.rename odd (by rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩))
      (.finsetInf fun k _ => .basic ⟨0, rfl⟩ ⟨k + 1, rfl⟩ (apart_even_trans_odd _) measurableSet_Ioi)

theorem spread_le {n k l : ℕ} (a : k < l) (b : l < n) : spread D r n ≤ between D (sample k) (sample l) (Ioi r) := by
  induction n generalizing k l with
  | zero => omega
  | succ n ih =>
    obtain _ | l := l
    · omega
    rw [spread]
    obtain _ | k := k
    · exact inf_le_right.trans (Finset.inf_le (f := fun k => probe D (sample k) (Ioi r)) (b := l) (Finset.mem_range.2 (by omega)))
    · exact inf_le_left.trans (((G.rename odd).sub_le_sub.2 (ih (k := k) (l := l) (by omega) (by omega))).trans_eq
        (rename_between D (apart_sample (by omega)) _ _))

variable (hD : G.IsDistance D)

include hD

theorem exists_spread_eq_bot (pos : 0 < r) : ∃ n, spread D (r + r) n = ⊥ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / μ.real (Iic r))
  rw [div_lt_iff₀ (measure_pos hD pos)] at hn
  let B (k) := (G.rename odd).sub (spread D (r + r) n) ⊓ probe D (sample k) (Iic r)
  have v (k) : val (B k) = val (spread D (r + r) n) * μ.real (Iic r) :=
    (val_inf_between hD (apart_even_trans_odd _) ((condition_spread n).frameSplitting_splits_of_condition hD pairwise_sample ⟨k, rfl⟩)
      (avoids_rename apart_even_odd.symm _) measurableSet_Iic).trans (by rw [Embedding.val_sub])
  have key (j) (le : j ≤ n) : val ((Finset.range j).sup B) = j * (val (spread D (r + r) n) * μ.real (Iic r)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have far : (Finset.range j).sup B ≤ probe D (sample j) (Iic r)ᶜ := Finset.sup_le fun k hk => by
        have lt := Finset.mem_range.1 hk
        have a := apart_sample lt.ne
        rw [compl_Iic]
        refine le_trans (le_inf (inf_le_right.trans_eq (between_symm hD (apart_even_trans_odd _) measurableSet_Iic)) ?_)
          ((triangle_lower hD r r).le (apart_even_trans_odd _).symm (a.map odd) (apart_even_trans_odd _))
        exact inf_le_left.trans (((G.rename odd).sub_le_sub.2 (spread_le lt le)).trans_eq (rename_between D a _ _))
      have d : Disjoint (B j) ((Finset.range j).sup B) :=
        ((probe D (sample j)).isCompl measurableSet_Iic).disjoint.mono inf_le_right far
      have := val_sup_add_val_inf (B j) ((Finset.range j).sup B)
      rw [d.eq_bot, ih (by omega), v, G.val_bot] at this
      rw [Finset.range_add_one, Finset.sup_insert]
      push_cast; linarith
  have le : (Finset.range n).sup B ≤ (G.rename odd).sub (spread D (r + r) n) := Finset.sup_le fun _ _ => inf_le_left
  have := val_mono le
  rw [key n le_rfl, Embedding.val_sub] at this
  exact ⟨n, CompleteMetricLattice.eq_bot_of_val_nonpos (not_lt.1 fun h => by linarith [mul_lt_mul_of_pos_left hn h])⟩

theorem exists_net (pos : 0 < r) : ∃ n W, Condition D (range sample) W ∧ 0 < val W ∧
    (G.rename odd).sub W ≤ (Finset.range n).sup fun k => probe D (sample k) (Iic r) := by
  obtain ⟨n, ne, eq⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => spread D r n = ⊥)
    (fun h => by simpa [spread] using congrArg val h) (by simpa only [add_halves] using exists_spread_eq_bot hD (half_pos pos))
  have key (u : Finset ℕ) (W : G.Sub) (s : ∀ k, (probe D (sample k)).Splits W)
      (h : W ⊓ u.inf (fun k => probe D (sample k) (Ioi r)) = ⊥) : W ≤ u.sup fun k => probe D (sample k) (Iic r) := by
    induction u using Finset.cons_induction generalizing W with
    | empty => simpa using h
    | cons a u _ ih =>
      rw [Finset.sup_cons]
      refine (s a (measurableSet_Iic (a := r))).trans (sup_le_sup inf_le_right (ih _
        (fun k => (s k).inf (frameSplitting_commute_of_apart hD pairwise_sample ⟨k, rfl⟩ ⟨a, rfl⟩ measurableSet_Iic.compl)) ?_))
      simpa only [Finset.inf_cons, inf_assoc, compl_Iic] using h
  exact ⟨n, spread D r n, condition_spread n, not_le.1 fun h => ne (CompleteMetricLattice.eq_bot_of_val_nonpos h),
    key _ _ (fun k => (condition_spread n).frameSplitting_splits_of_condition hD pairwise_sample ⟨k, rfl⟩) eq⟩

theorem exists_pair {ι : Type} {p : ι → ℕ ↪ ℕ} (apart : Pairwise fun k l => Apart (p k) (p l)) {W : G.Sub}
    (hW : Condition D (range p) W) (pos : 0 < val W) (u : Finset ι) (hr : 0 < r) {nets : Set (Finset ι × ℝ)}
    (le : ∀ x ∈ nets, (G.rename odd).sub W ≤ x.1.sup fun k => probe D (p k) (Iic x.2)) :
    ∃ P : Pair D {x | x.1 ∈ u ∧ r ≤ x.2} nets, 0 < val P.s.fst := by
  let X (u : Finset ι) := (G.rename even).sub W ⊓ u.inf fun k => between D ((p k).trans even) ((p k).trans odd) (Iic r)
  have a (k l) : Apart ((p k).trans even) ((p l).trans odd) := (apart_even_trans_odd _).left _
  have cond (u : Finset ι) (S : Set (ℕ ↪ ℕ)) (h₀ : ∀ k, (p k).trans even ∈ S) (h₁ : ∀ k ∈ u, (p k).trans odd ∈ S) :
      Condition D S (X u) :=
    .inf (hW.rename even (forall_mem_range.2 h₀)) (.finsetInf fun k m => .basic (h₀ k) (h₁ k m) (a k k) measurableSet_Iic)
  have mem (k) {w} (hw : w ∈ ({even, odd} : Set (ℕ ↪ ℕ))) : (p k).trans w ∈ double (range p) := mem_image2_of_mem ⟨k, rfl⟩ hw
  have all (u) := cond u _ (fun k => mem k (.inl rfl)) fun k _ => mem k (.inr rfl)
  have hS : (double (range p)).Pairwise Apart := pairwise_double (Pairwise.range_pairwise apart)
  have key (u) : 0 < val (X u) := by
    induction u using Finset.cons_induction with
    | empty => simpa [X] using pos
    | cons k u out ih =>
      have e : X (.cons k u out) = X u ⊓ between D ((p k).trans odd) ((p k).trans even) (Iic r) := by
        rw [between_symm hD (a k k).symm measurableSet_Iic]
        simp only [X, Finset.inf_cons]
        ac_rfl
      rw [e, val_inf_between hD (a k k).symm ((all u).splits hD hS (mem k (.inr rfl)) (mem k (.inl rfl)) (a k k).symm)
        (cond u {f | Apart f ((p k).trans odd)} (fun l => a l k) fun l m => (apart (ne_of_mem_of_not_mem m out)).map odd).avoids
        measurableSet_Iic]
      exact mul_pos ih (measure_pos hD hr)
  obtain ⟨s, e, h⟩ := (all u).exists_splitting hD hS
  refine ⟨⟨p, apart, s, fun k _ hw _ hA => h _ (mem k hw) hA, fun x hx => e.trans_le ?_, fun x hx => ?_⟩,
    (key u).trans_eq (congrArg val e.symm)⟩
  · exact inf_le_right.trans (Finset.inf_le_of_le hx.1 (Grading.mono _ measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.2 hx.2)))
  · refine ((G.rename odd).sub_le_sub.2 (e.trans_le inf_le_left)).trans ?_
    simpa only [map_finset_sup, Function.comp_def, rename_sides_frameSplitting, rename_sides_odd] using
      (G.rename (sides (.refl ℕ) even)).sub_le_sub.2 (le x hx)

theorem exists_pairs : ∃ (close : ℕ → Set ((ℕ × ℕ) × ℝ)) (nets : ℕ → Set (Finset (ℕ × ℕ) × ℝ)),
    (∀ k, ∀ ε > 0, ∀ᶠ n in Filter.atTop, (k, ε) ∈ close n) ∧ (∀ ε > 0, ∃ N, ∀ᶠ n in Filter.atTop, (N, ε) ∈ nets n) ∧
    ∀ n, ∃ P : Pair D (close n) (nets n), 0 < val P.s.fst := by
  choose N W cond pos le using fun m : ℕ => exists_net hD (Nat.one_div_pos_of_nat (n := m))
  let p (x : ℕ × ℕ) := (sample x.2).trans (factor x.1)
  have apart : Pairwise fun k l => Apart (p k) (p l) := by
    rintro ⟨m, k⟩ ⟨n, l⟩ ne
    obtain rfl | h := eq_or_ne m n
    exacts [(apart_sample (k := k) (l := l) (by simpa using ne)).map _, ((apart_factor h).left _).right _]
  refine ⟨fun n => {x | x.1 ∈ Finset.Iic (n, n) ∧ 1 / (n + 1 : ℝ) ≤ x.2},
    fun n => {x | ∃ m < n, x.1 = {m} ×ˢ Finset.range (N m) ∧ 1 / (m + 1 : ℝ) ≤ x.2}, fun k ε h => ?_, fun ε h => ?_,
    fun n => exists_pair hD apart (W := (Finset.range n).inf fun m => (G.copy m).sub (W m))
      (.finsetInf fun m _ => (cond m).rename (factor m) (by rintro _ ⟨k, rfl⟩; exact ⟨(m, k), rfl⟩))
      (by rw [G.val_inf_copy]; exact Finset.prod_pos fun m _ => pos m) _ Nat.one_div_pos_of_nat ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop k.1, Filter.eventually_ge_atTop k.2,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const h] with n a b c
    exact ⟨Finset.mem_Iic.2 ⟨a, b⟩, c⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt h
    exact ⟨{m} ×ˢ Finset.range (N m), (Filter.eventually_gt_atTop m).mono fun n lt => ⟨m, lt, rfl, hm.le⟩⟩
  · rintro x ⟨m, lt, e, hm⟩
    have := (G.rename (sides (.refl ℕ) (factor m))).sub_le_sub.2 (le m)
    simp only [map_finset_sup, Function.comp_def, rename_sides_frameSplitting, rename_sides_odd] at this
    refine ((G.rename odd).sub_le_sub.2 (Finset.inf_le (Finset.mem_range.2 lt))).trans (this.trans (Finset.sup_le fun k hk => ?_))
    exact Finset.le_sup_of_le (b := (m, k)) (e ▸ Finset.mk_mem_product (Finset.mem_singleton_self m) hk)
      (Grading.mono _ measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.2 hm))

end FontaineMazurTheory.Naming
