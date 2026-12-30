import Gln.Reciprocity.FontaineMazur.WeilPairing.RegularFunctions

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {D E : ℝ → ℝ} {s s' : Finset ℝ}

theorem block_eq_zero {a b : ℝ} (h : b ≤ a) : block a b = 0 := by
  ext u; simp only [block_apply, Pi.zero_apply]; grind

theorem block_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') : block a b ≤ block a' b' := fun u => by
  simp only [block_apply]; grind

theorem sum_block {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ) :
    ∑ i ∈ Finset.range n, block (t i) (t (i + 1)) = block (t 0) (t n) := by
  induction n with
  | zero => simp [block_eq_zero]
  | succ n ih => rw [Finset.sum_range_succ, ih, block_add_block (ht n.zero_le) (ht n.le_succ)]

theorem HasBreaks.mono (hD : HasBreaks s D) (h : s ⊆ s') : HasBreaks s' D :=
  ⟨fun u v k => hD.eq u v fun t ht => k t (h ht), fun u k => hD.left u fun t ht => k t (h ht),
    fun u k => hD.right u fun t ht => k t (h ht)⟩

theorem HasBreaks.zero (s : Finset ℝ) : HasBreaks s 0 :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem HasBreaks.comp₂ (hD : HasBreaks s D) (hE : HasBreaks s E) (F : ℝ → ℝ → ℝ) (h : F 0 0 = 0) :
    HasBreaks s fun u => F (D u) (E u) :=
  ⟨fun u v k => by rw [hD.eq u v k, hE.eq u v k], fun u k => by rw [hD.left u k, hE.left u k, h],
    fun u k => by rw [hD.right u k, hE.right u k, h]⟩

protected theorem HasBreaks.block (a b : ℝ) : HasBreaks {a, b} (block a b) := by
  constructor <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, block_apply] <;> grind

theorem exists_strictMono_image (s : Finset ℝ) :
    ∃ (n : ℕ) (t : ℕ → ℝ), StrictMono t ∧ s = (Finset.range n).image t := by
  refine Finset.induction_on_max s ⟨0, _, Nat.strictMono_cast, rfl⟩ ?_
  rintro a s ha ⟨n, t, ht, rfl⟩
  refine ⟨n + 1, fun i => if i < n then t i else a + (i - n), fun i j hij => ?_, ?_⟩
  · have hij' : (i : ℝ) < j := mod_cast hij
    dsimp only
    split_ifs with hi hj hj
    · exact ht hij
    · have : (n : ℝ) ≤ j := mod_cast not_lt.1 hj
      linarith [ha _ (Finset.mem_image_of_mem t (Finset.mem_range.2 hi))]
    · omega
    · linarith
  · rw [Finset.range_add_one, Finset.image_insert]
    congr 1
    · simp
    · exact Finset.image_congr fun i hi => (if_pos (by simpa using hi)).symm

theorem exists_cells (s : Finset ℝ) : ∃ (n : ℕ) (t : ℕ → ℝ), StrictMono t ∧ ∀ D, HasBreaks s D →
    D = ∑ i ∈ Finset.range n, D (t (i + 1)) • block (t i) (t (i + 1)) := by
  obtain ⟨n, t, ht, rfl⟩ := exists_strictMono_image s
  refine ⟨n, t, ht, fun D hD => funext fun u => ?_⟩
  have h1 : D u = D u * block (t 0) (t n) u := by
    rcases le_or_gt u (t 0) with h | h
    · rw [hD.left u (Finset.forall_mem_image.2 fun i _ => h.trans (ht.monotone i.zero_le)), zero_mul]
    rcases le_or_gt u (t n) with h' | h'
    · simp [block_apply, h, h']
    · rw [hD.right u (Finset.forall_mem_image.2 fun i hi => (ht (Finset.mem_range.1 hi)).trans h'), zero_mul]
  rw [h1, ← sum_block ht.monotone, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, block_apply, smul_eq_mul]
  split_ifs with h
  · rw [hD.eq u (t (i + 1)) (Finset.forall_mem_image.2 fun j _ =>
      ⟨fun k => ht.monotone (ht.lt_iff_lt.1 (h.1.trans_le k)), h.2.trans⟩)]
  · simp

namespace IsStep

theorem zero : IsStep 0 := ⟨∅, .zero _⟩

protected theorem block (a b : ℝ) : IsStep (block a b) := ⟨_, .block a b⟩

theorem comp₂ (hD : IsStep D) (hE : IsStep E) (F : ℝ → ℝ → ℝ) (h : F 0 0 = 0) : IsStep fun u => F (D u) (E u) :=
  ⟨_, (hD.choose_spec.mono Finset.subset_union_left).comp₂ (hE.choose_spec.mono Finset.subset_union_right) F h⟩

theorem comp (hD : IsStep D) (F : ℝ → ℝ) (h : F 0 = 0) : IsStep fun u => F (D u) :=
  hD.comp₂ hD (fun x _ => F x) h

theorem add (hD : IsStep D) (hE : IsStep E) : IsStep (D + E) := hD.comp₂ hE (· + ·) (by simp)

theorem neg (hD : IsStep D) : IsStep (-D) := hD.comp (-·) (by simp)

theorem sub (hD : IsStep D) (hE : IsStep E) : IsStep (D - E) := hD.comp₂ hE (· - ·) (by simp)

theorem mul (hD : IsStep D) (hE : IsStep E) : IsStep (D * E) := hD.comp₂ hE (· * ·) (by simp)

theorem sup (hD : IsStep D) (hE : IsStep E) : IsStep (D ⊔ E) := hD.comp₂ hE max (by simp)

theorem inf (hD : IsStep D) (hE : IsStep E) : IsStep (D ⊓ E) := hD.comp₂ hE min (by simp)

theorem smul (hD : IsStep D) (c : ℝ) : IsStep (c • D) := hD.comp (c * ·) (by simp)

theorem sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsStep (D i)) : IsStep (∑ i ∈ s, D i) :=
  Finset.sum_induction _ IsStep (fun _ _ => add) zero h

theorem induction_cells {P : (ℝ → ℝ) → Prop} (hD : IsStep D) (zero : P 0)
    (add : ∀ E a b, IsStep E → a < b → (∀ u, a < u → E u = 0) → P E → P (E + D b • block a b)) : P D := by
  obtain ⟨s, hs⟩ := hD
  obtain ⟨n, t, ht, h⟩ := exists_cells s
  rw [h D hs]
  clear h
  induction n with
  | zero => exact zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine add _ _ _ (sum _ fun i _ => (IsStep.block ..).smul _) (ht n.lt_succ_self) (fun u hu => ?_) ih
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬u ≤ t (i + 1) := ((ht.monotone (Finset.mem_range.1 hi)).trans_lt hu).not_ge
    simp [block_apply, this]

@[elab_as_elim] protected theorem induction {P : (ℝ → ℝ) → Prop} (hD : IsStep D) (zero : P 0)
    (add : ∀ E a b (c : ℝ), IsStep E → a < b → P E → P (E + c • block a b)) : P D :=
  hD.induction_cells zero fun E a b hE h _ => add E a b _ hE h

protected theorem translate (hD : IsStep D) (a : ℝ) : IsStep (translate a D) := by
  refine hD.induction zero fun E x y c _ _ ih => ?_
  rw [translate_add_right, translate_smul_right, translate_block]
  exact ih.add ((IsStep.block ..).smul c)

theorem regular (hD : IsStep D) : Regular D :=
  hD.induction .zero fun _ a b c _ _ ih => ih.add ((Regular.block a b).smul c)

theorem hasCompactSupport (hD : IsStep D) : HasCompactSupport D :=
  hD.induction .zero fun _ a b c _ _ ih => ih.add <| .intro (isCompact_Icc (a := a) (b := b)) fun u hu => by
    simp only [Pi.smul_apply, smul_eq_mul, block_apply]; grind

theorem finite_range (hD : IsStep D) : (range D).Finite := by
  refine hD.induction finite_range_const fun E a b c _ _ ih => (ih.union (ih.image (· + c))).subset ?_
  rintro _ ⟨u, rfl⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, block_apply]
  split_ifs <;> simp

theorem of_grid {h : ℝ} (hh : 0 < h) (hs : HasCompactSupport D) (hD : ∀ u v, ⌈u / h⌉ = ⌈v / h⌉ → D u = D v) :
    IsStep D := by
  obtain ⟨R, hR, hs⟩ := exists_eq_zero_of_hasCompactSupport hs
  have cell (i : ℤ) (u : ℝ) : block ((i - 1) * h) (i * h) u = if ⌈u / h⌉ = i then 1 else 0 := by
    simp only [block_apply, Int.ceil_eq_iff, lt_div_iff₀ hh, div_le_iff₀ hh]
  convert sum (Finset.Icc ⌈-R / h⌉ ⌈R / h⌉) fun i _ => (IsStep.block ((i - 1) * h) (i * h)).smul (D (i * h)) using 1
  ext u
  simp only [Finset.sum_apply, Pi.smul_apply, cell, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hu
  · exact hD _ _ (by simp [hh.ne'])
  · refine hs u (not_lt.1 fun k => hu (Finset.mem_Icc.2 ⟨?_, ?_⟩)) <;> gcongr <;> grind

end IsStep

end FontaineMazurTheory.Weil
