import Gln.GaussianModel.Foundations.Cube.Volumes.Compactness

noncomputable section
namespace Maass.HardSubspace₂.Volume
open Filter Matrix Topology GaussianFoundations.Cost GaussianFoundations.Cube GaussianFoundations.Cube.CubeVolumes
variable {A ι κ : Type} [Ring A] [Fintype ι] [Fintype κ] {O O' : Subring (Lam A Empty)}

structure Mesh where
  τ : ℕ → ℝ
  pos (j) : 0 < τ j
  le (j) : τ j ≤ 1
  tendsto : Tendsto τ (hyperfilter ℕ) (𝓝 0)

theorem Mesh.slope (M : Mesh) (d : ℝ) : Tendsto (fun j => (1 - Real.exp (-(M.τ j * d))) / M.τ j) (hyperfilter ℕ) (𝓝 d) := by
  have := (((hasDerivAt_mul_const (x := 0) d).neg.exp).const_sub 1).tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_iff.2 ⟨M.tendsto, .of_forall M.pos⟩)
  simpa [Function.comp_def, div_eq_inv_mul] using this

open Classical in
def zoom (t : ℝ) (r : MatFun (Lam A Empty)) : MatFun (Lam A Empty) := fun ι _ _ _ m =>
  if Full m then (r (m.map (magnusAuxiliaryRingMap t)) - Fintype.card ι) / t else 0

theorem zoom_eq {m : Matrix ι κ (Lam A Empty)} (h : Full m) (t r) : zoom t r m = (r (m.map (magnusAuxiliaryRingMap t)) - Fintype.card ι) / t := ite_eq_left h

theorem zoom_mono {t : ℝ} (ht : 0 < t) {r r' : MatFun (Lam A Empty)} (h : r ≤ r') (m : Matrix ι κ (Lam A Empty)) : zoom t r m ≤ zoom t r' m := by
  unfold zoom; split_ifs
  · gcongr; exact h _ _ _ _ _
  · rfl

theorem gates_le {r} (h : IsRank O O' r) : r (allGates A Empty) ≤ 1 :=
  h.one ▸ h.le id (fun _ => ()) fun _ γ => by simp [allGates, Subsingleton.elim γ 1]

variable (O O') in
structure Scales (M : Mesh) where
  (left right : ℕ → Subring (Lam A Empty))
  cost : ℕ → MatFun (Lam A Empty)
  scaleWeightConditionCost (j) : IsComplexityMeasure (left j) (right j) (cost j)
  orders₀ : Orders O O'
  orders (j) : Orders (left j) (right j)
  one (j) : 1 ≤ cost j (1 : Matrix Unit Unit (Lam A Empty))
  magnusAuxiliaryRingMapMemLeft (j) {x} : x ∈ O → magnusAuxiliaryRingMap (M.τ j) x ∈ left j
  magnusAuxiliaryRingMapMemRight (j) {x} : x ∈ O' → magnusAuxiliaryRingMap (M.τ j) x ∈ right j

namespace Scales
variable {M : Mesh} (H : Scales O O' M)

def ranks (j : ℕ) : Set (MatFun (Lam A Empty)) := {r | IsRank (H.left j) (H.right j) r ∧ r ≤ H.cost j}

def limits : Set (MatFun (Lam A Empty)) :=
  {w | ∃ r : ℕ → MatFun (Lam A Empty), (∀ j, r j ∈ H.ranks j) ∧ Tendsto (fun j => zoom (M.τ j) (r j)) (hyperfilter ℕ) (𝓝 w)}

def volumes : Set (MatFun (Lam A Empty)) := closure H.limits

theorem convex_ranks (j) : Convex ℝ (H.ranks j) := by
  rintro x ⟨h, l⟩ y ⟨h', l'⟩ a b ha hb e
  refine ⟨⟨⟨fun f m H => ?_, fun m f H => ?_⟩, h.orders, ?_, fun m => ?_, fun m n => ?_, fun m z n => ?_, fun e m => ?_⟩,
    fun ι κ _ _ m => ?_⟩ <;> simp only [combo_apply]
  · grw [h.left f m H, h'.left f m H]
  · grw [h.right m f H, h'.right m f H]
  · simpa [h.one, h'.one]
  · have := h.nonneg m; have := h'.nonneg m; positivity
  · rw [h.add, h'.add]; ring
  · grw [← h.tri m z n, ← h'.tri m z n]; linarith
  · rw [h.smul, h'.smul]; ring
  · grw [l ι κ _ _ m, l' ι κ _ _ m, ← add_mul, e, one_mul]

theorem convex : Convex ℝ H.volumes := by
  refine Convex.closure ?_
  rintro x ⟨r, hr, l⟩ y ⟨r', hr', l'⟩ a b ha hb h
  refine ⟨fun j => a • r j + b • r' j, fun j => H.convex_ranks _ (hr j) (hr' j) ha hb h,
    ((l.const_smul a).add (l'.const_smul b)).congr fun j => ?_⟩
  funext ι κ _ _ m
  obtain rfl : b = 1 - a := by linarith
  simp only [combo_apply, zoom]; split_ifs <;> ring

theorem between [DecidableEq ι] {m : Matrix ι κ (Lam A Empty)} (h : Full m) : ∃ c, ∀ j, Between (H.right j) (M.τ j * c) (m.map (magnusAuxiliaryRingMap (M.τ j))) :=
  (H.orders₀.between h).imp fun _ h j => h.magnusAuxiliaryRingMap fun _ => H.magnusAuxiliaryRingMapMemRight j

theorem exists_box : ∃ a b, ∀ j, ∀ r ∈ H.ranks j, zoom (M.τ j) r ∈ Set.Icc a b := by
  classical
  have (m : Mx (Lam A Empty)) : ∃ a b, ∀ j, ∀ r ∈ H.ranks j, a ≤ zoom (M.τ j) r m.m ∧ zoom (M.τ j) r m.m ≤ b := by
    by_cases h : Full m.m; swap
    · exact ⟨0, 0, by simp [zoom, h]⟩
    obtain ⟨c, hc⟩ := H.between h
    refine ⟨Fintype.card m.ι * -c, Fintype.card m.ι * Real.exp c, fun j r hr => ?_⟩
    have t0 := M.pos j; have t1 := M.le j
    obtain ⟨l, u⟩ := (hr.1.bounds (hc j) (d := 0) fun _ => le_rfl).1
    rw [zoom_eq h, le_div_iff₀ t0, div_le_iff₀ t0]
    constructor
    · grw [← l, ← Real.add_one_le_exp]; linarith
    · have := convexOn_exp.2 (Set.mem_univ c) (Set.mem_univ 0) t0.le (sub_nonneg.2 t1) (by ring)
      have : Real.exp (M.τ j * c) ≤ M.τ j * Real.exp c + 1 := by simp at this; linarith
      grw [u, gates_le hr.1, this]; linarith
  choose a b h using this
  exact ⟨fun _ _ _ _ m => a ⟨m⟩, fun _ _ _ _ m => b ⟨m⟩, fun j r hr =>
    ⟨fun _ _ _ _ m => (h ⟨m⟩ j r hr).1, fun _ _ _ _ m => (h ⟨m⟩ j r hr).2⟩⟩

theorem isCompact : IsCompact H.volumes := by
  obtain ⟨a, b, h⟩ := H.exists_box
  exact (isCompact_Icc (a := a) (b := b)).closure_of_subset fun w ⟨r, hr, l⟩ =>
    isClosed_Icc.mem_of_tendsto l (.of_forall fun j => h j _ (hr j))

theorem exists_limit {r : ℕ → MatFun (Lam A Empty)} (hr : ∀ j, r j ∈ H.ranks j) :
    ∃ w ∈ H.volumes, Tendsto (fun j => zoom (M.τ j) (r j)) (hyperfilter ℕ) (𝓝 w) := by
  obtain ⟨a, b, h⟩ := H.exists_box
  obtain ⟨w, -, l⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map fun j => zoom (M.τ j) (r j)) (Ultrafilter.mem_map.2 (univ_mem' fun j => h j _ (hr j)))
  exact ⟨w, subset_closure ⟨r, hr, l⟩, l⟩

theorem exists_max (m : Matrix ι κ (Lam A Empty)) : ∃ w ∈ H.volumes,
    Tendsto (fun j => zoom (M.τ j) (H.cost j) m) (hyperfilter ℕ) (𝓝 (w m)) ∧ ∀ w' ∈ H.volumes, w' m ≤ w m := by
  choose r hr eq using fun j => exists_isRank (H.scaleWeightConditionCost j) (H.orders j) (H.one j) (m.map (magnusAuxiliaryRingMap (M.τ j)))
  obtain ⟨w, hw, l⟩ := H.exists_limit hr
  have l : Tendsto (fun j => zoom (M.τ j) (H.cost j) m) (hyperfilter ℕ) (𝓝 (w m)) :=
    (((continuous_at m).tendsto w).comp l).congr fun j => by simp [zoom, eq]
  refine ⟨w, hw, l, le_on_closure (f := fun w : MatFun (Lam A Empty) => w m) (fun w' ⟨r, hr, l'⟩ => ?_)
    (continuous_at m).continuousOn continuousOn_const⟩
  exact le_of_tendsto_of_tendsto' (((continuous_at m).tendsto w').comp l') l fun j => zoom_mono (M.pos j) (hr j).2 m

theorem nonempty : H.volumes.Nonempty := (H.exists_max (1 : Matrix Unit Unit _)).imp fun _ => And.left

theorem isVolume_of_limit {w} (hw : w ∈ H.limits) : IsVolume O O' w := by
  obtain ⟨r, hr, l⟩ := hw
  have L {ι κ : Type} [Fintype ι] [Fintype κ] {m : Matrix ι κ (Lam A Empty)} (h : Full m) :
      Tendsto (fun j => (r j (m.map (magnusAuxiliaryRingMap (M.τ j))) - Fintype.card ι) / M.τ j) (hyperfilter ℕ) (𝓝 (w m)) :=
    (((continuous_at m).tendsto w).comp l).congr fun j => zoom_eq h ..
  have rows {ι κ : Type} [Fintype ι] [Fintype κ] {m : Matrix ι κ (Lam A Empty)} (h : Full m) (d : ι → ℝ)
      (hd : ∀ i, 0 ≤ d i) : w m - w (.of fun i k => shift A _ (d i) * m i k) = ∑ i, d i := by
    classical
    obtain ⟨c, hc⟩ := H.between h
    have b (j) := ((hr j).1.bounds (hc j) (d := fun i => M.τ j * d i) fun i => mul_nonneg (M.pos j).le (hd i)).2
    have eq (j) : (of fun i k => shift A _ (d i) * m i k).map (magnusAuxiliaryRingMap (M.τ j)) =
      of fun i k => shift A _ (M.τ j * d i) * m.map (magnusAuxiliaryRingMap (M.τ j)) i k := Matrix.ext (by simp)
    have S := tendsto_finsetSum .univ fun i _ => M.slope (d i)
    have l1 := (M.tendsto.mul_const c).neg.rexp.mul S
    have l2 := (M.tendsto.mul_const c).rexp.mul S
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, ← Finset.sum_div, ← mul_div_assoc] at l1 l2
    refine tendsto_nhds_unique ((L h).sub (L (full_rows h d)))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2 (fun j => ?_) fun j => ?_) <;>
      simp only [← sub_div, sub_sub_sub_cancel_right, eq] <;> refine div_le_div_of_nonneg_right ?_ (M.pos j).le
    · exact (b j).1
    · grw [(b j).2, gates_le (hr j).1, mul_one]
      exact Finset.sum_nonneg fun i _ => by simpa using mul_nonneg (M.pos j).le (hd i)
  refine ⟨?_, fun f m c hf h h' => ?_, fun m a ha h h' => ?_, fun a x b ha hb h => ?_, fun a b ha hb => ?_, fun d m h => ?_⟩
  · exact tendsto_nhds_unique (L full_one) (by simp [(hr _).1.one])
  · refine le_of_tendsto_of_tendsto' (L h') (L h) fun j => div_le_div_of_nonneg_right ?_ (M.pos j).le
    rw [Matrix.map_mul, c]
    exact sub_le_sub_right ((hr j).1.left _ _ fun _ _ => H.magnusAuxiliaryRingMapMemLeft j (hf _ _)) _
  · refine le_of_tendsto_of_tendsto' (L h') (L h) fun j => div_le_div_of_nonneg_right ?_ (M.pos j).le
    rw [Matrix.map_mul]
    exact sub_le_sub_right ((hr j).1.right _ _ fun _ _ => H.magnusAuxiliaryRingMapMemRight j (ha _ _)) _
  · refine le_of_tendsto_of_tendsto' ((L ha).add (L hb)) (L h) fun j => ?_
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (M.pos j).le
    rw [fromBlocks_map, Matrix.map_zero _ (map_zero _)]
    grw [← (hr j).1.tri]; simp; linarith
  · refine tendsto_nhds_unique (L (full_add ha hb)) (((L ha).add (L hb)).congr fun j => ?_)
    simp [fromBlocks_map, (hr j).1.add]; ring
  · obtain ⟨c, c0, hc⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (-d i))).exists
    have h1 := rows h (fun i => c + d i) fun i => by linarith [hc i]
    have h2 := rows (full_rows h d) (fun _ => c) fun _ => c0
    simp only [of_apply, ← mul_assoc, ← shift_add] at h2
    rw [Finset.sum_add_distrib] at h1; linarith

theorem isVolume {w} (hw : w ∈ H.volumes) : IsVolume O O' w := by
  have key {p : MatFun (Lam A Empty) → Prop} (c : IsClosed {w | p w}) (h : ∀ w, IsVolume O O' w → p w) : p w :=
    closure_minimal (fun w hw => h w (H.isVolume_of_limit hw)) c hw
  exact ⟨key (isClosed_eq (continuous_at _) continuous_const) fun _ h => h.one,
    fun f m a b c d => key (isClosed_le (continuous_at _) (continuous_at _)) fun _ h => h.left f m a b c d,
    fun f m a b c => key (isClosed_le (continuous_at _) (continuous_at _)) fun _ h => h.right f m a b c,
    fun f x m a b c => key (isClosed_le ((continuous_at _).add (continuous_at _)) (continuous_at _)) fun _ h => h.tri f x m a b c,
    fun f m a b => key (isClosed_eq (continuous_at _) ((continuous_at _).add (continuous_at _))) fun _ h => h.add f m a b,
    fun d m a => key (isClosed_eq (continuous_at _) ((continuous_at _).sub continuous_const)) fun _ h => h.rows d m a⟩

end Scales
end Maass.HardSubspace₂.Volume
