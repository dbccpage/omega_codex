import Gln.GaussianModel.MaassForms.HardSubspace.Volume.CompactConvexity
import Gln.GaussianModel.MaassForms.HardSubspace.Volume.Orders

noncomputable section
namespace Maass.HardSubspace₂.Volume
open Filter Matrix Topology MeasureTheory Set GaussianFoundations.Cost GaussianFoundations.Cube GaussianFoundations.Cube.CubeVolumes
variable {K A ι P : Type} [Field K] [Ring A] [DecidableEq ι] [Fintype ι] [Fintype P]

structure Series (Φ : Coeffs K A) (T : Letters ι) (v : P → AbsoluteValue K ℝ) extends Mesh where
  covers : Φ.Covers v
  spans : T.Spans
  costs (j) : MatrixWeightDataCost Φ T (τ j) v
  one (j) : 1 ≤ (costs j).cost (1 : Matrix Unit Unit (Entry A ι))

namespace Series
variable {Φ : Coeffs K A} {T : Letters ι} {v : P → AbsoluteValue K ℝ} (X : Series Φ T v) {ε : ℝ} {x : MatFun (Entry A ι)}

def atZero : Scales (leftOrder ι Φ (zero K) 1) (rightOrder Φ T 1 (zero K) 1) X.toMesh :=
  have s j a e (h : Φ.Small (zero K) a (e / 1)) : Φ.Small (zero K) a (X.τ j * e / 1) := by simpa using small_zero_mul h (X.pos j).le
  ⟨_, _, _, fun j => (X.costs j).weightCondition₅Cost, orders (bounded_zero Φ) one_pos one_pos.le X.spans,
    fun j => orders (bounded_zero Φ) one_pos (X.pos j).le X.spans, X.one, fun j => magnify_mem_leftOrder (s j), fun j => magnify_mem_rightOrder (s j)⟩

def atPlace (p : P) (hε : 0 < ε) : Scales (leftOrder ι Φ (v p) ε) (rightOrder Φ T 1 (v p) ε) X.toMesh :=
  have s j a e (h : Φ.Small (v p) a (e / ε)) : Φ.Small (v p) a (X.τ j * e / (X.τ j * ε)) := by rwa [mul_div_mul_left _ _ (X.pos j).ne']
  have k j := mul_pos (X.pos j) hε
  ⟨_, _, _, fun j => (X.costs j).isWeightAt p _ (k j), orders (X.covers.bounded p) hε one_pos.le X.spans,
    fun j => orders (X.covers.bounded p) (k j) (X.pos j).le X.spans, fun j => cost_one_le_localValue_one _ (X.one j) p (k j),
    fun j => magnify_mem_leftOrder (s j), fun j => magnify_mem_rightOrder (s j)⟩

theorem exists_places (hε : 0 < ε) (hx : x ∈ X.atZero.volumes) : ∃ w : P → MatFun (Entry A ι), (∀ p, w p ∈ (X.atPlace p hε).volumes) ∧
    ∀ m : Mx (Entry A ι), Full m.m → Fintype.card P * x m.m ≤ ∑ p, w p m.m := by
  let S (p) := X.atPlace p hε
  obtain ⟨w, hw, h⟩ := minimax (isCompact_univ_pi fun p => (S p).isCompact) (convex_pi fun p _ => (S p).convex)
    (univ_pi_nonempty_iff.2 fun p => (S p).nonempty)
    (fun (m : {m : Mx (Entry A ι) // Full m.m}) w => ∑ p, w p m.1.m - Fintype.card P * x m.1.m)
    (fun m => (continuous_finsetSum _ fun p _ => (continuous_at _).comp (continuous_apply p)).sub continuous_const)
    (fun m a b t => by
      change ∑ p, ((1 - t) * a p m.1.m + t * b p m.1.m) - _ = _
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring)
    (fun m n => ⟨⟨⟨fromBlocks m.1.m 0 0 n.1.m⟩, full_add m.2 n.2⟩, fun w hw => by
      simp only [fun p => ((S p).isVolume (hw p trivial)).add _ _ m.2 n.2,
        (X.atZero.isVolume hx).add _ _ m.2 n.2, Finset.sum_add_distrib]; ring⟩)
    fun ⟨m, hm⟩ => by
      choose w hw l _ using fun p => (S p).exists_max m.m
      obtain ⟨y, -, l₀, le⟩ := X.atZero.exists_max m.m
      refine ⟨w, fun p _ => hw p, sub_nonneg.2 ?_⟩
      grw [le x hx]
      refine le_of_tendsto_of_tendsto' (l₀.const_mul _) (tendsto_finsetSum _ fun p _ => l p) fun j => ?_
      simp only [zoom_eq hm, ← Finset.sum_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (X.pos j).le
      simpa [mul_sub, S, atZero, atPlace] using (X.costs j).product _ (m.m.map (magnusAuxiliaryRingMap (X.τ j))) (mul_pos (X.pos j) hε)
  exact ⟨w, fun p => hw p trivial, fun m hm => sub_nonneg.1 (h ⟨m, hm⟩)⟩

theorem exists_above {p} (hε : 0 < ε) (hx : x ∈ (X.atPlace p hε).volumes) :
    ∃ y ∈ X.atZero.volumes, ∀ (m : Mx (Entry A ι)) (b : m.ι → ℝ), Full m.m → (∀ i, 0 ≤ b i) →
      (∀ i k, m.m i k ∈ sized ι Φ (v p) (b i)) → x m.m ≤ y m.m + ε * ∑ i, b i := by
  let S := X.atPlace p hε; let S₀ := X.atZero
  obtain ⟨y, hy, h⟩ := minimax S₀.isCompact S₀.convex S₀.nonempty
    (fun (m : Σ m : Mx (Entry A ι), {b : m.ι → ℝ // Full m.m ∧ (∀ i, 0 ≤ b i) ∧ ∀ i k, m.m i k ∈ sized ι Φ (v p) (b i)}) y =>
      y m.1.m + ε * ∑ i, m.2.1 i - x m.1.m)
    (fun m => ((continuous_at _).add continuous_const).sub continuous_const)
    (fun m a b t => by simp only [combo_apply]; ring)
    (fun ⟨m, b, hm, b0, hb⟩ ⟨n, c, hn, c0, hc⟩ => ⟨⟨⟨fromBlocks m.m 0 0 n.m⟩, Sum.elim b c, full_add hm hn,
      by simp [b0, c0], by simp [hb, hc]⟩, fun y hy => by
      simp [(S.isVolume hx).add _ _ hm hn, (S₀.isVolume hy).add _ _ hm hn]; ring⟩)
    fun ⟨m, b, hm, b0, hb⟩ => by
      obtain ⟨w, -, l, le⟩ := S.exists_max m.m
      obtain ⟨y, hy, l₀, -⟩ := S₀.exists_max (.of fun i k => shift _ _ (-(ε * b i)) * m.m i k)
      refine ⟨y, hy, sub_nonneg.2 <| ((le x hx).trans (le_of_tendsto_of_tendsto' l l₀ fun j => ?_)).trans ?_⟩
      · rw [zoom_eq hm, zoom_eq (full_rows hm _)]
        refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (X.pos j).le
        exact ((X.costs j).compare p _ (m.m.map (magnusAuxiliaryRingMap (X.τ j))) b (mul_pos (X.pos j) hε) b0 fun i k => magnification_mem_sized _ (hb i k)).trans_eq
          (congrArg ((X.costs j).cost ·) (Matrix.ext (by simp [mul_assoc])))
      · simp [(S₀.isVolume hy).rows _ _ hm, Finset.mul_sum]
  exact ⟨y, hy, fun m b hm b0 hb => sub_nonneg.1 (h ⟨m, b, hm, b0, hb⟩)⟩

theorem exists_volAt (hx : x ∈ X.atZero.volumes)
    (short : ∀ y : P → MatFun (Entry A ι), (∀ p, y p ∈ X.atZero.volumes) →
      (∀ m : Mx (Entry A ι), Full m.m → (∀ i k, m.m i k ∈ shorts A ι) → Fintype.card P * x m.m ≤ ∑ p, y p m.m) →
      ∀ p (m : Mx (Entry A ι)), Full m.m → (∀ i k, m.m i k ∈ shorts A ι) → y p m.m = x m.m)
    (all : ∀ y : P → MatFun (Entry A ι), (∀ p, y p ∈ X.atZero.volumes) →
      (∀ m : Mx (Entry A ι), Full m.m → Fintype.card P * x m.m ≤ ∑ p, y p m.m) → ∀ p (m : Mx (Entry A ι)), Full m.m → y p m.m = x m.m)
    {D : ℝ} (hD : D * Fintype.card ι ≤ ∫ a in Ioi 0, x (merge A (Equiv.prodPUnit ι).symm a)) : Nonempty (Volumes Φ T v D) := by
  classical
  choose! w hw mean using fun ε (hε : 0 < ε) => X.exists_places hε hx
  choose! y hy above using fun ε (hε : 0 < ε) p => X.exists_above hε (hw ε hε p)
  refine ⟨x, fun p ε => w ε p, X.atZero.isVolume hx, fun p ε hε => Scales.isVolume _ (hw ε hε p),
    hD, fun m ε hε => mean ε hε ⟨m⟩, fun m p ε hε hm hs => ?_, fun m p hm => ?_⟩
  · have le (p) (m : Mx (Entry A ι)) (hm : Full m.m) (hs : ∀ i k, m.m i k ∈ shorts A ι) : w ε p m.m ≤ y ε p m.m := by
      simpa using above ε hε p m 0 hm (fun _ => le_rfl) fun i k => short_sized (hs i k)
    have := short (y ε) (hy ε hε) fun m hm hs => (mean ε hε m hm).trans (Finset.sum_le_sum fun p _ => le p m hm hs)
    exact eq_of_mean (fun p => (le p ⟨m⟩ hm hs).trans (this p ⟨m⟩ hm hs).le) (mean ε hε ⟨m⟩ hm) p
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have pos : ∀ᶠ ε in (U : Filter ℝ), 0 < ε := hU self_mem_nhdsWithin
  choose z hz l using fun p => X.atZero.isCompact.ultrafilter_le_nhds' (U.map (y · p))
    (Ultrafilter.mem_map.2 (pos.mono fun ε hε => hy ε hε p))
  have up (m : Mx (Entry A ι)) (hm : Full m.m) (p) : ∃ u : ℝ → ℝ, Tendsto u U (𝓝 (z p m.m)) ∧ ∀ ε > 0, w ε p m.m ≤ u ε := by
    obtain ⟨b, b0, hb⟩ := ((eventually_ge_atTop 0).and
      (eventually_all.2 fun i => eventually_all.2 fun k => eventually_sized (X.covers.bounded p) (m.m i k))).exists
    refine ⟨_, ?_, fun ε hε => above ε hε p m (fun _ => b) hm (fun _ => b0) hb⟩
    have l : Tendsto (y · p) U (𝓝 (z p)) := l p
    simpa using (((continuous_at m.m).tendsto _).comp l).add
      ((tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)).mul_const (∑ _ : m.ι, b))
  choose u lu le using up
  have eq := all z hz fun m hm => ge_of_tendsto (tendsto_finsetSum _ fun p _ => lu m hm p)
    (pos.mono fun ε hε => (mean ε hε m hm).trans (Finset.sum_le_sum fun p _ => le m hm p ε hε))
  have lu (p) : Tendsto (u ⟨m⟩ hm p) U (𝓝 (x m)) := eq p ⟨m⟩ hm ▸ lu ⟨m⟩ hm p
  have low := (lu p).sub ((tendsto_finsetSum .univ fun p _ => lu p).sub_const (Fintype.card P * x m))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self, sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low (lu p) (pos.mono fun ε hε => ?_) (pos.mono (le ⟨m⟩ hm p))
  have := Finset.single_le_sum (fun p _ => sub_nonneg.2 (le ⟨m⟩ hm p ε hε)) (Finset.mem_univ p)
  rw [Finset.sum_sub_distrib] at this
  linarith [mean ε hε ⟨m⟩ hm]

end Series
end Maass.HardSubspace₂.Volume
