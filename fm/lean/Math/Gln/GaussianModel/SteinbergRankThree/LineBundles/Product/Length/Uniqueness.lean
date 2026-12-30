import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.TensorProduct
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Smith

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite
open scoped ENNReal

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {ι α : Type} {S : Set Site} {N N₀ N₁ N₂ : Submodule (UnitBallSubring₆ K) (α → Bop K)} {t : ℝ}
  {μ : ∀ {α : Type}, Submodule (UnitBallSubring₆ K) (α → Bop K) → Submodule (UnitBallSubring₆ K) (α → Bop K) → ℝ}

theorem OffPair.trans (p : OffPair S N₀ N₁) (q : OffPair S N₁ N₂) : OffPair S N₀ N₂ := ⟨p.top, q.bot, q.le.trans p.le, p.shallow.trans q.shallow⟩

theorem OffPair.relLength_ne_top (p : OffPair S N₀ N₁) : relLength N₀ N₁ ≠ ⊤ := p.top.isLat.relLength_ne_top p.shallow

theorem OffLat.pair (h : OffLat S N) (p : 0 ≤ t) : OffPair S N (deep t N) := ⟨h, h.deep t, deep_le p, t, le_rfl⟩

theorem ModPair.offPair [Fintype ι] {Y Z : K.Mod ι} (p : ModPair S Y Z) (c : S.Countable) : OffPair S (opn (cols Y)) (opn (cols Z)) :=
  ⟨offLat_cols c p.top p.bounded, offLat_cols c p.bot (p.le.trans_within p.bounded), openPart_mono (cols_mono p.le),
    p.shallow.imp fun t l => by rw [deep_latticeInterior, deep_cols]; exact openPart_mono (cols_mono l)⟩

theorem unitLat_eq : unitLat K = opn (cols (ball 0)) := by
  rw [unitLat, openLat, span_eq_cols, show (matMap fun _ : Unit => (1 : Unit → Bop K)) = 1 by ext; simp [matMap], act_one]

theorem IsAdditive.modAdditive (h : IsAdditive S μ) : ModAdditive (K := K) S fun Y Z => μ (opn (cols Y)) (opn (cols Z)) := by
  have c := h.countable
  refine ⟨c, fun p => h.nonneg (p.offPair c), fun p q => h.add (p.offPair c) (q.offPair c), fun p q o b x y => ?_⟩
  obtain ⟨v, i, rfl⟩ := exists_matMap b o
  refine h.iso (p.offPair c) (q.offPair c) i ?_ ?_
  · rw [map_latticeInterior, map_cols v p.bounded, ← latticeInterior_sup, ← cols_sup (matMap_within v p.bounded) (q.le.trans_within q.bounded), x]
  · rw [comap_latticeInterior, comap_cols, ← submoduleInterior_inf, ← cols_inf, y]

theorem IsAdditive.eq_mul [Fintype α] (h : IsAdditive S μ) (p : OffPair S N₀ N₁) : μ N₀ N₁ = rlen N₀ N₁ * μ (unitLat K) (deep 1 (unitLat K)) := by
  obtain ⟨⟨Y, y, a, rfl⟩, Z, z, b, rfl⟩ := And.intro p.top.exists_cols p.bot.exists_cols
  have l := relLength_of_le p.le
  have n := p.relLength_ne_top
  rw [relLength_latticeInterior_left, relLength_latticeInterior_right, relLength_cols ‹_›] at l
  rw [relLength_latticeInterior_left, relLength_latticeInterior_right, relLength_cols a] at n
  have w : Y ≲ Z := by_contra fun w => n (by simp [extendedLength, w])
  rw [realRelLength_latticeInterior_left, realRelLength_latticeInterior_right, realRelLength_cols, unitLat_eq, deep_latticeInterior, deep_cols, twist_ball, add_zero]
  exact h.modAdditive.eq_mul ⟨modRelLength_eq_zero_iff.1 l, y, z, a, w⟩

theorem IsAdditive.eq_mul' (h : IsAdditive S μ) (p : OffPair S N₀ N₁) (k : ∀ {n : ℕ} {v : Fin n → α → Bop K} {P₀ P₁}, OffPair S P₀ P₁ → (∀ k, IsOff S (v k)) →
    P₀.map (colMap v) = N₀ → P₀ ⊓ N₁.comap (colMap v) = P₁ → μ P₀ P₁ = μ N₀ N₁) : μ N₀ N₁ = rlen N₀ N₁ * μ (unitLat K) (deep 1 (unitLat K)) := by
  obtain ⟨n, v, P₀, P₁, o, q, a, b⟩ := p.exists_finite h.countable
  rw [← k q o a b, h.eq_mul q, realRelLength_congr (by rw [a, sup_eq_left.2 p.le]) b]

variable {M : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [LeftOps K M] {Λ : Submodule (UnitBallSubring₆ K) M}

namespace ActsOff
variable (h : ActsOff K M S)
include h

theorem tensor_ne_top (s : StableOff S Λ) (p : OffPair S N₀ N₁) (n : relLength Λ (deep 1 Λ) ≠ ⊤) : relLength (tensorOff S N₀ Λ) (tensorOff S N₁ Λ) ≠ ⊤ := by
  refine Shallow.relLength_ne_top (p.shallow.imp fun _ l => h.tensor_deep.ge.trans (tensorOff_mono l le_rfl)) ?_
  obtain ⟨_, v, o, rfl⟩ := p.top
  rw [openLat, h.tensorOff_latticeInterior_left, deep_latticeInterior, relLength_latticeInterior_left, relLength_latticeInterior_right, h.tensor_span s o]
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun k _ => relLength_ne_top (ne_top_of_le_ne_top n (relLength_map_le (outer (v k)) ..)) le_rfl
    ((map_deep ..).trans_le (deep_mono le_rfl (le_iSup (fun k => Λ.map (outer (v k))) k)))) (relLength_iSup_le ..)

theorem realRelLength_tensorOff_congr [Fintype ι] (s : StableOff S Λ) {P₀ P₁} {v : ι → α → Bop K} (p : OffPair S P₀ P₁) (q : OffPair S N₀ N₁) (o : ∀ k, IsOff S (v k))
    (a : P₀.map (colMap v) ⊔ N₁ = N₀) (b : P₀ ⊓ N₁.comap (colMap v) = P₁) :
    rlen (tensorOff S P₀ Λ) (tensorOff S P₁ Λ) = rlen (tensorOff S N₀ Λ) (tensorOff S N₁ Λ) := by
  have e := h.extends (N := P₀) o
  apply realRelLength_congr (f := colMapOn M v)
  · rw [← h.tensor_map s p.top.genOff e, ← h.tensor_sup s (p.top.map (f := colMap v) fun c m k => (e c m k).1).genOff q.bot.genOff, a]
  · rw [← h.tensor_inf_comap e, b]

theorem realRelLength_tensorOff_unitLat (s : StableOff S Λ) : rlen (tensorOff S (unitLat K) Λ) (tensorOff S (deep 1 (unitLat K)) Λ) = rlen Λ (deep 1 Λ) := by
  rw [h.tensor_deep, unitLat, openLat, h.tensorOff_latticeInterior_left, deep_latticeInterior, realRelLength_latticeInterior_left, realRelLength_latticeInterior_right, h.tensor_span (v := fun _ : Unit => 1) s fun _ _ => .one,
    iSup_const, ← map_deep, rlen, rlen, relLength_map_eq]
  intro x y e; simpa [h.left_one] using congrFun e ()

theorem realRelLength_tensorOff_eq_mul (s : StableOff S Λ) (p : OffPair S N₀ N₁) (n : relLength Λ (deep 1 Λ) ≠ ⊤) :
    rlen (tensorOff S N₀ Λ) (tensorOff S N₁ Λ) = rlen N₀ N₁ * rlen Λ (deep 1 Λ) := by
  have k : IsAdditive (K := K) S fun N₀ N₁ => rlen (tensorOff S N₀ Λ) (tensorOff S N₁ Λ) := ⟨h.countable, fun _ => realLength_nonneg ..,
    fun p q => realRelLength_add (tensorOff_mono q.le le_rfl) (tensorOff_mono p.le le_rfl) (h.tensor_ne_top s (p.trans q) n), h.realRelLength_tensorOff_congr s⟩
  rw [← h.realRelLength_tensorOff_unitLat s]
  exact k.eq_mul' p fun q o a => h.realRelLength_tensorOff_congr s q p o (by rw [a, sup_eq_left.2 p.le])

theorem relLength_tensor (s : StableOff S Λ) (p : OffPair S N₀ N₁) (n : relLength Λ (deep 1 Λ) ≠ ⊤) :
    relLength (tensorOff S N₀ Λ) (tensorOff S N₁ Λ) = relLength N₀ N₁ * relLength Λ (deep 1 Λ) := by
  rw [← ofReal_realRelLength (h.tensor_ne_top s p n), h.realRelLength_tensorOff_eq_mul s p n, ENNReal.ofReal_mul (realLength_nonneg ..), ofReal_realRelLength n, ofReal_realRelLength p.relLength_ne_top]

end ActsOff
end SteinbergRankThree.Bundles
