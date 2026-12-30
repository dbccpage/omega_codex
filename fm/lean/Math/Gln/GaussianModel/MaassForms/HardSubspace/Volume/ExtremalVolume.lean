import Gln.GaussianModel.MaassForms.HardSubspace.Volume.DisplacementBounds
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.LocalVolumes

noncomputable section
namespace Maass.HardSubspace₂.Volume
open Filter Matrix Topology MeasureTheory Set GaussianFoundations.Cost GaussianFoundations.Cube GaussianFoundations.Cube.CubeVolumes
variable {K A ι P : Type} [Field K] [Ring A] [DecidableEq ι] [Fintype ι] [Fintype P]
  {Φ : Coeffs K A} {T : Letters ι} {v : P → AbsoluteValue K ℝ} {r : MatFun (Entry A ι)} {t : ℝ}

theorem rank {O'} (h : IsRank (leftOrder ι Φ (zero K) 1) O' r) : Rank (leftOrder ι Φ (zero K) 1) O' r := ⟨h, fun g _ => int_mem g one_pos⟩

variable (ι) in
abbrev whole : ι ≃ ι × Unit := (Equiv.prodPUnit ι).symm

theorem full_merge (a) : Full (merge A (whole ι) a) := full_iff.2 ⟨fromRows 1 0, by simp, by simp [merge, fromCols_mul_fromRows]⟩

theorem short_merge (a i k) : merge A (whole ι) a i k ∈ shorts A ι := by
  rw [merge_eq]; cases k
  exacts [by simp, Subring.subset_closure ⟨_, a, congrArg (term · _ _) (perm_int ..)⟩]

def δ (w : MatFun (Entry A ι)) : ℝ := ∫ a in Ioi 0, w (merge A (whole ι) a) / Fintype.card ι

variable [Nonempty ι]

theorem zoom_merge (a) : zoom t r (merge A (whole ι) a) / Fintype.card ι = gap r (exchange (whole ι)) (t * a) / t := by
  rw [zoom_eq (full_merge a), gap, ← merge_eq, show (merge A (whole ι) a).map (magnusAuxiliaryRingMap t) = merge A (whole ι) (t * a) from
    Matrix.ext (by simp [merge, Matrix.one_apply]), div_right_comm, sub_div, div_self (by positivity)]

theorem δ_zoom (h : 0 < t) : δ (zoom t r) = (∫ a in Ioi 0, gap r (exchange (whole ι)) a) / t ^ 2 := by
  simp only [δ, zoom_merge]
  rw [integral_div, integral_comp_mul_left_Ioi (gap r _) 0 h]; simp; ring

namespace Series
variable (X : Series Φ T v)

theorem δ_continuous : ContinuousOn δ X.atZero.volumes ∧
    (∀ w ∈ X.atZero.volumes, IntegrableOn (fun a => w (merge A (whole ι) a) / Fintype.card ι) (Ioi 0)) ∧
    ∀ {w} {r : ℕ → MatFun (Entry A ι)}, (∀ j, r j ∈ X.atZero.ranks j) → Tendsto (fun j => zoom (X.τ j) (r j)) (hyperfilter ℕ) (𝓝 w) →
      Tendsto (fun j => δ (zoom (X.τ j) (r j))) (hyperfilter ℕ) (𝓝 (δ w)) := by
  obtain ⟨t, ht, m⟩ := exists_shift X.atZero.orders₀ (exchange (whole ι))
  have H (j r) (h : r ∈ X.atZero.ranks j) : Under (box t) fun a => zoom (X.τ j) r (merge A (whole ι) a) / Fintype.card ι := by
    have p := X.pos j
    obtain ⟨a, b, c⟩ := (rank h.1).under (g := exchange (whole ι)) (mul_nonneg p.le ht) fun x y => by simpa [perm] using X.atZero.magnusAuxiliaryRingMapMemRight j (m x y)
    simp only [zoom_merge]
    refine ⟨fun x y l => div_le_div_of_nonneg_right (a (by gcongr)) p.le, fun _ => div_nonneg (b _) p.le, fun x l => ?_⟩
    grw [div_le_iff₀ p, c _ (by positivity)]
    simp [box, indicator, p]; grind
  have c : Continuous fun (w : MatFun (Entry A ι)) a => w (merge A (whole ι) a) / Fintype.card ι :=
    continuous_pi fun _ => (continuous_at _).div_const _
  have cl := (isClosed_under (b := box t)).preimage c
  have co : ContinuousOn δ _ := (continuousOn_integral (integrable_box t)).comp c.continuousOn (mapsTo_preimage _ _)
  have sub := closure_minimal (s := X.atZero.limits) (fun w ⟨r, hr, l⟩ => cl.mem_of_tendsto l (.of_forall fun j => H j _ (hr j))) cl
  exact ⟨co.mono sub, fun w hw => Under.integrable (sub hw) (integrable_box t), fun {w r} hr l =>
    (co w (sub (subset_closure ⟨r, hr, l⟩))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨l, .of_forall fun j => H j _ (hr j)⟩)⟩

theorem exists_volumes {D w} (hw : w ∈ X.atZero.volumes) (hD : D ≤ δ w) : Nonempty (Volumes Φ T v D) := by
  have cV := X.atZero.isCompact
  obtain ⟨co, int, -⟩ := X.δ_continuous
  obtain ⟨u, hu, max⟩ := cV.exists_isMaxOn ⟨w, hw⟩ co
  let V := X.atZero.volumes ∩ δ ⁻¹' Ici (δ u)
  have c : IsCompact V := cV.of_isClosed_subset (co.preimage_isClosed_of_isClosed cV.isClosed isClosed_Ici) inter_subset_left
  let I := {m : Mx (Entry A ι) // Full m.m ∧ ∀ i k, m.m i k ∈ shorts A ι}
  let row (a : ℝ) : I := ⟨⟨merge A (whole ι) a⟩, full_merge a, short_merge a⟩
  obtain ⟨x₁, h₁, e₁⟩ := exists_extreme P c ⟨u, hu, le_refl (δ u)⟩ (fun (m : I) w => w m.1.m) fun _ => continuous_at _
  obtain ⟨x, ⟨⟨hx, long⟩, same⟩, e⟩ := exists_extreme P (V := V ∩ ⋂ m : I, {w | w m.1.m = x₁ m.1.m})
    (c.inter_right (isClosed_iInter fun _ => isClosed_eq (continuous_at _) continuous_const))
    ⟨x₁, h₁, mem_iInter.2 fun _ => rfl⟩ (fun (m : {m : Mx (Entry A ι) // Full m.m}) w => w m.1.m) fun _ => continuous_at _
  replace same (m : I) : x m.1.m = x₁ m.1.m := mem_iInter.1 same m
  replace long : _ ≤ δ x := long
  have short (y : P → MatFun (Entry A ι)) (hy : ∀ p, y p ∈ X.atZero.volumes)
      (h : ∀ m : I, Fintype.card P * x m.1.m ≤ ∑ p, y p m.1.m) : ∀ p (m : I), y p m.1.m = x₁ m.1.m := by
    refine e₁ y (fun p => ⟨hy p, (eq_of_mean (y := fun p => δ (y p)) (fun p => max (hy p)) ?_ p).ge⟩) fun m => same m ▸ h m
    grw [long]
    unfold δ
    rw [← integral_const_mul, ← integral_finsetSum _ fun p _ => int _ (hy p)]
    refine integral_mono ((int x hx).const_mul _) (integrable_finsetSum _ fun p _ => int _ (hy p)) fun a => ?_
    simp only [← Finset.sum_div, ← mul_div_assoc]; gcongr; exact h (row a)
  refine X.exists_volAt hx (fun y hy h p m a b => (short y hy (fun m => h _ m.2.1 m.2.2) p ⟨m, a, b⟩).trans (same ⟨m, a, b⟩).symm)
    (fun y hy h p m hm => e y (fun p => ?_) (fun m => h _ m.2) p ⟨m, hm⟩) ?_
  · have := short y hy (fun m => h _ m.2.1) p
    exact ⟨⟨hy p, long.trans_eq (congrArg (integral _) (funext fun a => congrArg (· / _) ((same (row a)).trans (this (row a)).symm)))⟩, mem_iInter.2 this⟩
  · rw [← le_div_iff₀ (by positivity), ← integral_div]
    exact hD.trans (le_trans (max hw) long)

end Series

variable (Φ T v) in
def Moved (q D : ℝ) : Prop := ∃ (X : MatrixWeightDataCost Φ T q v) (r : MatFun (Entry A ι)),
  (IsRank (leftOrder ι Φ (zero K) 1) (rightOrder Φ T q (zero K) 1) r ∧ r ≤ X.cost) ∧ D ≤ ∫ a in Ioi 0, gap r (exchange (whole ι)) a

theorem volumes_of_moved {D} (hv : Φ.Covers v) (hT : T.Spans) (H : ∀ η > 0, ∃ q > 0, q ≤ η ∧ Moved Φ T v q (D * q ^ 2)) :
    Nonempty (Volumes Φ T v D) := by
  choose q pos le C r h far using fun j => H _ (τ_pos j)
  let X : Series Φ T v := ⟨⟨q, pos, fun j => (le j).trans (τ_le j), squeeze_zero (fun j => (pos j).le) le tendsto_τ⟩, hv, hT, C,
    fun j => (h j).1.one.ge.trans ((h j).2 _ _ _ _ _)⟩
  obtain ⟨w, hw, l⟩ := X.atZero.exists_limit h
  refine X.exists_volumes hw (ge_of_tendsto' (X.δ_continuous.2.2 h l) fun j => ?_)
  rw [δ_zoom (X.pos j), le_div_iff₀ (pow_pos (X.pos j) 2)]; exact far j

end Maass.HardSubspace₂.Volume
