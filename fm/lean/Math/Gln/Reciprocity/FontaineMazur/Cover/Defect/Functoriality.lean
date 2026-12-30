import Gln.Reciprocity.FontaineMazur.Cover.Defect.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction

noncomputable section

open Filter MetricLattice

namespace FontaineMazurTheory.Scales

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {E W T : Bundle Λ} {X : Scales ℕ} [X.IsFar] {V : Places P law} {d η η' : ℝ}
  {S : (Pt K → ℝ) → E.Sub} {t : Tensor E W T} {c c' : ℝ → ℝ} {D : Pt K → ℝ} {U U' : T.Sub} {Y Y' : (X.farBundle W).Lat}
  {E' W' T' : Bundle Λ} {S' : (Pt K → ℝ) → E'.Sub} {t' : Tensor E' W' T'}

theorem HasDefect.regroup (h : X.HasDefect V d S t c U Y η) (curve : IsWeakCurve V d S') (e : Embedding T T')
    {Z : (X.farBundle W').Lat} (left : ∀ D, e.sub (t.left (S D)) = t'.left (S' D))
    (right : (X.farEmbedding e).lat ((X.farTensor t).lat (X.farBundle E).o Y) = (X.farTensor t').lat (X.farBundle E').o Z) :
    X.HasDefect V d S' t' c (e.sub U) Z η := by
  have := curve.isSpace
  have := h.jets.curve.isSpace
  let a := ((X.farTensor t).rightEmbedding IsSpace.dim_eq).trans (X.farEmbedding e)
  let b := (X.farTensor t').rightEmbedding IsSpace.dim_eq
  have eq : a.lat Y = b.lat Z := right
  have length : X.farLength d S' t' (e.sub U) Z = X.farLength d S t U Y := limsup_congr <| by
    filter_upwards [Defect.eventually_bump one_pos] with ψ hψ
    have l := (X.embeddingLimit_farEmbedding e).sub
      ((X.tensorLimit_farTensor t).left (h.jets.curve.subLim_farSections X hψ.1.isDivisor))
    simp only [left] at l
    rw [fibreLength, ← right, ← l.unique ((X.tensorLimit_farTensor t').left (curve.subLim_farSections X hψ.1.isDivisor)),
      X.farSubspace_sub, ← (X.farEmbedding e).lat_o, Embedding.mapLength_sub, fibreLength]
  refine ⟨{ h.jets with curve }, left _ ▸ OrderHomClass.mono _ h.ge, b.lat_le_lat.1 ?_, b.lat_le_lat.1 ?_, ?_⟩
  · simpa only [eq, Embedding.lat_vadd, Embedding.lat_o] using a.lat_le_lat.2 h.lat_ge
  · simpa only [eq, Embedding.lat_o] using a.lat_le_lat.2 h.lat_le
  · rw [length, e.val_sub, ← b.val_lat, ← eq, a.val_lat]
    exact h.le

theorem farEmbedding_lat_eq_of_forall {A : Bundle Λ} (e : Embedding T T') (g : Embedding A W) (f : Embedding A W')
    (h : ∀ Y, e.lat (t.lat E.o (g.lat Y)) = t'.lat E'.o (f.lat Y)) (Y : (X.farBundle A).Lat) :
    (X.farEmbedding e).lat ((X.farTensor t).lat (X.farBundle E).o ((X.farEmbedding g).lat Y)) =
      (X.farTensor t').lat (X.farBundle E').o ((X.farEmbedding f).lat Y) := by
  obtain ⟨y, lim⟩ := (X.farLimit A).lat_exists_family Y
  have l := (X.embeddingLimit_farEmbedding e).lat
    ((X.tensorLimit_farTensor t).lat (X.farLimit E).lat_o ((X.embeddingLimit_farEmbedding g).lat lim))
  simp only [h] at l
  exact l.unique ((X.tensorLimit_farTensor t').lat (X.farLimit E').lat_o ((X.embeddingLimit_farEmbedding f).lat lim))

theorem HasDefect.map (h : X.HasDefect V d S t c U Y η) (curve : IsWeakCurve V d S') (e : Embedding T T')
    (f : Embedding W W') (left : ∀ D, e.sub (t.left (S D)) = t'.left (S' D))
    (right : ∀ Y, e.lat (t.lat E.o Y) = t'.lat E'.o (f.lat Y)) :
    X.HasDefect V d S' t' c (e.sub U) ((X.farEmbedding f).lat Y) η := by
  obtain ⟨y, lim⟩ := (X.farLimit W).lat_exists_family Y
  refine h.regroup curve e left ?_
  rw [← farEmbedding_lat_eq_of_forall e (.refl W) f right, ((X.embeddingLimit_farEmbedding (.refl W)).lat lim).unique lim]

theorem HasLattice.map (h : X.HasLattice V d S t c U Y η) (curve : IsWeakCurve V d S') (e : Embedding T T')
    (f : Embedding W W') (left : ∀ D, e.sub (t.left (S D)) = t'.left (S' D))
    (right : ∀ Y, e.lat (t.lat E.o Y) = t'.lat E'.o (f.lat Y)) :
    X.HasLattice V d S' t' c (e.sub U) ((X.farEmbedding f).lat Y) η := by
  obtain ⟨A, h⟩ := h
  exact ⟨e.sub A, e.dist_sub U A ▸ h.map curve e f left right⟩

end FontaineMazurTheory.Scales
