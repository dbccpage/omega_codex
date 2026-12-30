import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.SheetPatterns
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic

noncomputable section

open Filter Topology Discrete CatZeroCone EuclideanCone RealFiltration FontaineMazurTheory.Registers
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} [Registers G] [Registers G'] {ι Ω A : Type}
  [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]

variable (G G') in
structure Passage (φ : DepthHom Λ Λ') (l : Filter ι) (s : ι → ℝ) where
  Lim : (ι → RealFiltration G.Sub) → RealFiltration G'.Sub → Prop
  coneAdd : ∀ {x x' y y'}, Lim x x' → Lim y y' → Lim (fun i => x i ∔ y i) (x' ∔ y')
  perm : ∀ {x x'} (g : LocalPerm), Lim x x' → Lim (fun i => g • x i) (g • x')
  rename : ∀ {x x'} f, Lim x x' → Lim (fun i => (G.rename f).filt (x i)) ((G'.rename f).filt x')
  point : ∀ p, Lim (fun _ => Registers.point p) (Registers.point p)
  tendsto_mean : ∀ {x x'}, Lim x x' → Tendsto (fun i => (x i).mean) l (𝓝 x'.mean)
  tendsto_dist : ∀ {x x' y y'}, Lim x x' → Lim y y' → Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist x' y'))
  tendsto_pairing : ∀ {x x' y y'} {δ : Λ}, 0 ≤ δ → Lim x x' → Lim y y' →
    Tendsto (fun i => pairing (Real.exp (s i) • δ) (x i) (y i) / Real.exp (s i)) l (𝓝 (pairing (φ δ) x' y'))

namespace Passage

variable {φ : DepthHom Λ Λ'} {l : Filter ι} {s : ι → ℝ} (L : Passage G G' φ l s)

theorem zero : L.Lim (fun _ => 0) 0 := by simpa only [Registers.point_zero] using L.point 0

theorem tendsto_inner {x x' y y'} (h : L.Lim x x') (k : L.Lim y y') :
    Tendsto (fun i => ⟪x i, y i⟫) l (𝓝 ⟪x', y'⟫) := by
  simp only [CatZeroCone.inner_eq]
  exact ((((L.tendsto_dist h L.zero).pow 2).add ((L.tendsto_dist k L.zero).pow 2)).sub
    ((L.tendsto_dist h k).pow 2)).div_const 2

theorem eq [l.NeBot] {x x' y y'} (h : L.Lim x x') (k : L.Lim y y') (eq : ∀ i, x i = y i) : x' = y' :=
  dist_le_zero.1 (le_of_tendsto' (L.tendsto_dist h k) fun i => by simp [eq])

theorem isPoint [l.NeBot] {x : ι → Point G Ω} {x'} (h : L.Lim (fun i => (x i).filt) x') :
    IsPoint (.std Ω 0) x' where
  onSites := Ground.onSites_of_eventually fun f => (Placement.eventually_smul_std Ω f 0).mono fun g hg =>
    L.eq (L.perm g h) (L.rename f h) fun i => by rw [Point.rename_filt, ← hg, ← Point.smul_read, Point.read_std]
  fixed g hg := L.eq (L.perm g h) h fun i => (x i).isPoint.fixed g hg
  mean_eq := tendsto_nhds_unique (L.tendsto_mean h) (by simp)
  splits := tendsto_nhds_unique ((L.tendsto_inner h (L.point _)).add (L.tendsto_inner h (L.point _)))
    (tendsto_const_nhds.congr fun i => Eq.symm (x i).isPoint.splits)

def PointLim (x : ι → Point G Ω) (x' : Point G' Ω) : Prop := L.Lim (fun i => (x i).filt) x'.filt

namespace PointLim

variable {L} {x y : ι → Point G Ω} {x' y' : Point G' Ω}

theorem relabel (h : L.PointLim x x') (e : Ω ≃ A) :
    L.PointLim (fun i => Point.relabel e (x i)) (Point.relabel e x') := by
  simp only [PointLim, Point.filt_relabel]; exact L.perm _ h

theorem coneAdd (h : L.PointLim x x') (k : L.PointLim y y') : L.PointLim (fun i => x i ∔ y i) (x' ∔ y') :=
  L.coneAdd h k

theorem sum {y : ι → Point G A} {y'} (h : L.PointLim x x') (k : L.PointLim y y') :
    L.PointLim (fun i => Point.sum (x i) (y i)) (Point.sum x' y') := by
  obtain ⟨g, hg⟩ := exists_filt_sum_eq Ω A
  simp only [PointLim, hg]
  exact L.coneAdd (L.perm g (L.rename _ h)) (L.perm g (L.rename _ k))

theorem zero : L.PointLim (Ω := Ω) (fun _ => 0) 0 := L.zero

theorem block (c : ℝ) : L.PointLim (fun _ => Point.block G Ω c) (Point.block G' Ω c) := L.point _

theorem info {α : Type} (Z : Ω → α) : L.PointLim (fun _ => G.points.info Z) (G'.points.info Z) := by
  by_cases u : Traces.IsUniform Z
  · obtain ⟨n, e, -, h, eq⟩ := G.points.exists_info_eq u
    rw [eq, G'.points.info_eq e h]
    exact ((block 1).sum zero).relabel e
  · rw [G.points.info_of_not_isUniform u, G'.points.info_of_not_isUniform u]; exact zero

theorem noise_pointLim_fibrePoint {α : Type} (Z : Ω → α) : L.PointLim (fun _ => G.points.noise Z) (G'.points.noise Z) :=
  (info Z).coneAdd (block (-1))

theorem tendsto_dist (h : L.PointLim x x') (k : L.PointLim y y') :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist x' y')) := L.tendsto_dist h k

theorem tendsto_inner (h : L.PointLim x x') (k : L.PointLim y y') :
    Tendsto (fun i => ⟪x i, y i⟫) l (𝓝 ⟪x', y'⟫) := L.tendsto_inner h k

end PointLim

end Passage

end FontaineMazurTheory.Fine
