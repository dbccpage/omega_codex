import Gln.Reciprocity.FontaineMazur.Registers.PointAxioms
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.BarycentreSum
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Depth

noncomputable section

open Finset Real Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {G : Ground Λ} {ι : Type*} {s : Finset ι} {d : ι → Λ} {δ : Λ}
  {Ω A B : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B] [Nonempty B]

theorem Ground.perm_barycentre [G.Perms] (h : Depth.Apart s d) (g : LocalPerm) (x : ι → RealFiltration G.Sub) :
    g • barycentre s d x = barycentre s d fun i => g • x i := (barycentre_filt h (G.perm g) x).symm

variable [Registers G]

namespace Registers

theorem htLE_point (z) : HtLE (point (G := G) z) 0 := htLE_zero_iff_step.2 (degGE_step z)

theorem isPoint_barycentre {P : Placement Ω} (h : Depth.Apart s d) {x : ι → RealFiltration G.Sub}
    (hx : ∀ i, IsPoint P (x i)) : IsPoint P (barycentre s d x) where
  onSites f := by
    simp only [Ground.perm_barycentre h, ← barycentre_filt h]
    exact tendsto_barycentre h fun i _ => (hx i).onSites f
  fixed g hg := by simp only [Ground.perm_barycentre h, (hx _).fixed g hg]
  mean_eq := by simp [mean_barycentre h, (hx _).mean_eq]
  splits := splits_barycentre h x (isOpposite_placement P) (htLE_point _) (htLE_point _)
    fun i _ => (hx i).splits

namespace Point

def gradient (h : Depth.Apart s d) (z : ι → Point G Ω) : Point G Ω :=
  mk _ (isPoint_barycentre h fun i => (z i).isPoint)

@[simp] theorem filt_gradient (h : Depth.Apart s d) (z : ι → Point G Ω) :
    (gradient h z).filt = barycentre s d fun i => (z i).filt := rfl

theorem gradient_sum (h : Depth.Apart s d) (z : ι → Point G A) (z' : ι → Point G B) :
    gradient h (fun i => sum (z i) (z' i)) = sum (gradient h z) (gradient h z') :=
  ext (by simp only [filt_gradient, filt_sum, barycentre_sum h])

theorem pairing_relabel (hδ : 0 ≤ δ) (e : A ≃ B) (y x : Point G A) :
    pairing δ (relabel e y).filt (relabel e x).filt = pairing δ y.filt x.filt := by
  rw [filt_relabel, filt_relabel, Embedding.pairing_filt _ hδ]

theorem pairing_sum (hδ : 0 ≤ δ) (y x : Point G A) (y' x' : Point G B) :
    pairing δ (sum y y').filt (sum x x').filt = pairing δ y.filt x.filt + pairing δ y'.filt x'.filt := by
  simp [filt_sum, Tensor.pairing_sum _ hδ]

variable (G Ω) in
def busemann (hδ : 0 < δ) : BusemannPairing (Point G Ω) 1 where
  pair y x := pairing δ y.filt x.filt / size δ
  weight_nonneg := zero_le_one
  inner_le y x := by
    rw [one_mul, le_div_iff₀' (size_pos hδ)]
    exact inner_le_pairing hδ.le y.filt x.filt
  zero_right y := by simp [pairing_zero_right hδ.le]
  smul_left t y x := by simp [pairing_smul_left hδ.le, mul_div_assoc]
  four_points y y' x x' := by
    obtain ⟨β, h⟩ := exists_filtrationPairing (E := G.toBundle) hδ.le
    have := β.four_points y.filt y'.filt x.filt x'.filt
    simp only [h, dist_filt, norm_filt, ← div_le_iff₀' (size_pos hδ)] at this
    linear_combination this

end Point

end Registers

open Registers

variable (G) in
open Classical in
def Ground.pairingAt (δ : Λ) : G.points.Pairing :=
  if h : 0 < δ then
    { onSample Ω _ _ := Point.busemann G Ω h
      relabel' e y x := congrArg (· / size δ) (Point.pairing_relabel h.le e y x)
      sum' y x y' x' := (congrArg (· / size δ) (Point.pairing_sum h.le y x y' x')).trans (add_div ..) }
  else G.points.innerPairing

theorem Ground.pairingAt_pair (h : 0 < δ) (y x : Point G Ω) :
    (G.pairingAt δ).pair y x = pairing δ y.filt x.filt / size δ := by
  rw [pairingAt, dif_pos h]; rfl

variable (Λ) in
structure EqualPlaces where
  Place : ℕ → Type
  [fintypePlace : ∀ p, Fintype (Place p)]
  [nonemptyPlace : ∀ p, Nonempty (Place p)]
  depth : ∀ {p}, Place p → Λ
  apart : ∀ s : Finset (Σ p, Place p), Depth.Apart s fun v => depth v.2
  size_eq : ∀ {p}, p.Prime → ∀ v : Place p, size (depth v) = log p / Fintype.card (Place p)

namespace EqualPlaces

attribute [instance] fintypePlace nonemptyPlace

variable (V : EqualPlaces Λ) {p : ℕ}

theorem nonneg (v : V.Place p) : 0 ≤ V.depth v := (V.apart {⟨p, v⟩}).1 ⟨p, v⟩ (mem_singleton_self _)

theorem pos (hp : p.Prime) (v : V.Place p) : 0 < V.depth v := (V.nonneg v).lt_of_ne fun h => by
  have : 0 < size (V.depth v) := by
    rw [V.size_eq hp]
    exact div_pos (log_pos (mod_cast hp.one_lt)) (mod_cast Fintype.card_pos)
  simp [← h] at this

theorem mul_expect_div (hp : p.Prime) (f : V.Place p → ℝ) : log p * 𝔼 v, f v / size (V.depth v) = ∑ v, f v := by
  have : 0 < log p := log_pos (mod_cast hp.one_lt)
  have : (0 : ℝ) < Fintype.card (V.Place p) := mod_cast Fintype.card_pos
  simp only [V.size_eq hp, Fintype.expect_eq_sum_div_card, ← sum_div]
  field_simp

theorem sum_pair {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (y : Point G Ω) (z : ∀ p, V.Place p → Point G Ω) :
    ∑ p ∈ s, log p * 𝔼 v, (G.pairingAt (V.depth v)).pair y (z p v) =
      ∑ v ∈ s.sigma fun _ => univ, pairing (V.depth v.2) y.filt (z v.1 v.2).filt := by
  rw [sum_sigma]
  refine sum_congr rfl fun p hp => ?_
  simp only [G.pairingAt_pair (V.pos (hs p hp) _), V.mul_expect_div (hs p hp)]

end EqualPlaces

variable (G) in
@[reducible] def Ground.model (V : EqualPlaces Λ) : Traces.Model where
  toPoints := G.points
  Place := V.Place
  pairing v := G.pairingAt (V.depth v)
  pair_smul_le hp v _ _ _ y x a ha := by
    have pos := V.pos hp v
    have ha' : (0 : ℝ) < a := zero_lt_one.trans_le ha
    have := antitoneOn_pairing_div pos.le y.filt x.filt (Set.mem_Ioi.2 zero_lt_one) ha' ha
    simp only [one_smul, div_one, div_le_iff₀' ha'] at this
    rw [G.pairingAt_pair pos, G.pairingAt_pair pos, Point.filt_smul, pairing_smul_right pos.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right this (size_pos pos).le
  HeightLE x c := HtLE x.filt c
  height_nonneg h := h.nonneg
  height_mono h := h.mono
  height_smul h := h.smul
  height_coneAdd h := h.coneAdd
  height_relabel h _ := h.filt (G.perm _)
  height_sum h k := by simpa [Point.filt_sum] using (tensorAt G _).htLE_sum h k
  height_whole _ _ _ := htLE_point _
  height_neg _ _ _ := htLE_point _
  gradient s z := Point.gradient (V.apart (s.sigma fun _ => univ)) fun v => z v.1 v.2
  le_inner_gradient hs z y c h := by
    rw [V.sum_pair hs, ← sub_le_iff_le_add]
    exact (isBarycentre_barycentre (V.apart _) fun v => (z v.1 v.2).filt).le_inner h
  height_gradient hs z := by
    rw [V.sum_pair hs]
    exact (isBarycentre_barycentre (V.apart _) fun v => (z v.1 v.2).filt).htLE
  gradient_sum _ _ _ := Point.gradient_sum ..

theorem Ground.model_atDepth_pair (V : EqualPlaces Λ) {p : ℕ} (hp : p.Prime) (v : V.Place p) {t : ℝ} (ht : 0 < t)
    (y x : Point G Ω) : ((G.model V).atDepth v t).pair y x =
      pairing (t • V.depth v) y.filt x.filt / size (t • V.depth v) := by
  rw [(G.model V).atDepth_pair hp v ht]
  change (G.pairingAt _).pair y _ / t = _
  rw [G.pairingAt_pair (V.pos hp v), Point.filt_smul, pairing_smul_right (V.nonneg v), Real.coe_toNNReal _ ht.le,
    size_smul, div_div, mul_comm]

end FontaineMazurTheory
