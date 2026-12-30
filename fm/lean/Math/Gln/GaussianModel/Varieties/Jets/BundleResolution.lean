import Gln.GaussianModel.Varieties.Jets.Defs
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LocalSplitting

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Matrix TensorProduct
open Fintype (card)

variable {k σ : Type} [CommRing k] {X : Variety k} {x : X.System σ} {c c' : ℕ} {N N' : ℝ} {B B' : X.Mod}

theorem isBundle_of (h : ∀ j, ∃ (ι : Idx) (v : ι → B) (φ : ι → B →ₗ[X.A] X.A), card ι ≤ N ∧ (∀ i, v i ∈ B.deg (c • x.deg)) ∧
    ∀ b, ∑ i, φ i b • v i = x.val j ^ (2 * c) • b) : IsBundle x c N B := fun j => by
  obtain ⟨ι, v, ψ, le, mem, sum⟩ := h j
  choose φ hφ using fun i => B.exists_homDeg X.O (ψ i) (c • x.deg)
  refine ⟨ι, v, φ, le, mem, fun i g m h => hφ i h ▸ X.O.proj_mem ..,
    B.induction (fun g m h => ?_) fun _ _ a b => by simp only [map_add, add_smul, sum_add_distrib, a, b, smul_add]⟩
  rw [← B.proj_of_mem (B.smul_mem (X.pow_mem (x.mem j) (2 * c)) h), ← sum, map_sum]
  exact sum_congr rfl fun i _ => by rw [B.proj_smul_right (mem i), hφ i h, show (2 * c) • x.deg + g - c • x.deg = g + c • x.deg by module]

theorem IsBundle.mono (h : IsBundle x c N B) (l : c ≤ c') (l' : N ≤ N') : IsBundle x c' N' B := isBundle_of fun j => by
  obtain ⟨d, rfl⟩ := exists_add_of_le l
  obtain ⟨ι, v, φ, le, mem, -, sum⟩ := h j
  refine ⟨ι, x.val j ^ d • v, x.val j ^ d • φ, le.trans l', fun i => B.smul_mem' (X.pow_mem (x.mem j) d) (mem i) (by module), fun b => ?_⟩
  rw [mul_add, add_comm, pow_add, mul_smul, ← sum, smul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]; module

theorem isBundle_O : IsBundle x 0 1 X.O := isBundle_of fun _ => ⟨.of Unit, 1, fun _ => .id, by simp, fun _ => by simpa using X.one_mem, by simp⟩

theorem IsBundle.twist (h : IsBundle x c N B) (a : ℤ) : IsBundle x (c + a.natAbs) N (B.twist (a • x.deg)) := isBundle_of fun j => by
  obtain ⟨ι, v, φ, le, mem, -, sum⟩ := h j
  obtain ⟨p, q, s, d⟩ : ∃ p q : ℕ, 2 * (c + a.natAbs) = p + q + 2 * c ∧ (p : ℤ) + c = (c + a.natAbs : ℕ) + a := ⟨(a.natAbs + a).toNat, (a.natAbs - a).toNat, by omega⟩
  refine ⟨ι, x.val j ^ p • v, x.val j ^ q • φ, le, fun i => B.smul_mem' (X.pow_mem (x.mem j) p) (mem i) (by simp only [← natCast_zsmul, ← add_smul, d]), fun b => ?_⟩
  rw [s, pow_add, mul_smul, ← sum, smul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]; module

theorem IsBundle.tensor (h : IsBundle x c N B) (h' : IsBundle x c' N' B') : IsBundle x (c + c') (N * N') (B.tensor B') := isBundle_of fun j => by
  obtain ⟨ι, v, φ, le, mem, -, sum⟩ := h j
  obtain ⟨κ, w, ψ, le', mem', -, sum'⟩ := h' j
  refine ⟨.of (ι × κ), fun i => v i.1 ⊗ₜ w i.2, fun i => dualDistrib X.A B B' (φ i.1 ⊗ₜ ψ i.2), ?_, fun i => B.tmul_mem B' (mem _) (mem' _) (add_smul ..).symm,
    fun b => TensorProduct.inductionOn b (fun a b => ?_) fun _ _ a b => by simp only [map_add, add_smul, sum_add_distrib, a, b, smul_add]⟩
  · simpa using mul_le_mul le le' (by simp) ((Nat.cast_nonneg _).trans le)
  · rw [mul_add, pow_add, ← smul_tmul_smul, ← sum, ← sum', sum_tmul, Fintype.sum_prod_type]
    simp only [tmul_sum, smul_tmul_smul, dualDistrib_apply, mul_comm]

theorem IsBundle.of_iso (h : IsBundle x c N B) (i : B ≅ B') : IsBundle x c N B' := isBundle_of fun j =>
  have ⟨ι, v, φ, le, mem, _, sum⟩ := h j
  ⟨ι, fun r => i.hom (v r), (φ · ∘ₗ i.inv.hom), le, fun r => i.hom.map_mem (mem r), fun b => by simpa using congrArg i.hom.hom (sum (i.inv b))⟩

theorem IsBundle.pi {κ : Type} [Fintype κ] {B : κ → X.Mod} {N : κ → ℝ} (h : ∀ p, IsBundle x c (N p) (B p)) : IsBundle x c (∑ p, N p) (.pi B) := isBundle_of fun j => by
  classical
  choose ι v φ le mem _ sum using fun p => h p j
  refine ⟨.of (Σ p, ι p), fun i => Mod.piIncl B i.1 (v _ i.2), fun i => φ _ i.2 ∘ₗ .proj i.1, by simpa using sum_le_sum fun p _ => le p,
    fun i => (Mod.piIncl B _).map_mem (mem ..), fun b => ?_⟩
  rw [Fintype.sum_sigma, ← univ_sum_single (_ • b)]
  exact sum_congr rfl fun p _ => .trans (by simp only [map_sum, map_smul]; rfl) (congrArg (Mod.piIncl B p).hom (sum p (b p)))

theorem _root_.RamanujanBound.Variety.System.exists_pow_notMem (x : X.System σ) (z : X.Point) : ∃ j, ∀ n : ℕ, x.val j ^ n ∉ z.ideal := by
  by_contra! h
  exact z.relevant (x.irr_le.trans (z.isPrime.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => z.isPrime.isRadical (h j)))))

theorem IsBundle.flatOn (h : IsBundle x c N B) : X.FlatOn .univ B := fun z _ =>
  have ⟨j, n⟩ := x.exists_pow_notMem z
  have ⟨_, v, φ, _, _, _, sum⟩ := h j
  Mod.flatOn_of_stable (mem_stable (.pi φ) (Fintype.linearCombination X.A v) sum) z (n _)

theorem pow_eq {ι : Type} [DecidableEq ι] (j) : x.scale.pow ι j c = x.val j ^ c • 1 := (smul_one_eq_diagonal _).symm

theorem Cx.Split.exact {tw n} {L : Cx x.scale tw} (h : L.Split c n) : L.Exact n := fun p l =>
  (exactOn_iff (by simp [L.d_d])).2 fun z _ m (q : m ᵥ* _ = 0) =>
    have ⟨j, n⟩ := x.exists_pow_notMem z
    have ⟨H, _, s⟩ := h j
    ⟨_, n c, m ᵥ* H (p + 1), by simpa [vecMul_add, pow_eq, vecMul_smul, ← vecMul_vecMul, q] using congrArg (m ᵥ* ·) (s p l)⟩

variable (x) in
structure Arrow (c : ℕ) (W : Idx) where
  V : Idx
  d : Matrix V W X.A
  h : σ → Matrix W V X.A
  maps : x.scale.Maps 0 c d
  maps' (j) : x.scale.Maps 0 0 (h j)
  eq (j) : d * h j * d = x.val j ^ c • d

def Arrow.Before {W} (g : Arrow x c W) (f : Arrow x c g.V) : Prop := f.d * g.d = 0 ∧ ∀ j, g.d * g.h j + f.h j * f.d = x.val j ^ c • 1

variable [Fintype σ]

theorem Arrow.exists_left {W} (g : Arrow x c W) : ∃ f, g.Before f ∧ card f.V = card σ * card g.V ∧
    ∀ q, ∃ j i, f.d q = (x.val j ^ c • 1 - g.d * g.h j : Matrix g.V g.V X.A) i := by
  classical
  let d : Matrix (σ × g.V) g.V X.A := fun i => (x.val i.1 ^ c • 1 - g.d * g.h i.1 : Matrix g.V g.V X.A) i.2
  let h (j) : Matrix g.V (σ × g.V) X.A := fun i => (1 : Matrix (σ × g.V) _ _) (j, i)
  have zero : d * g.d = 0 := funext fun i => 
    have : (x.val i.1 ^ c • 1 - g.d * g.h i.1 : Matrix g.V g.V X.A) * g.d = 0 := by simp [Matrix.sub_mul, g.eq]
    congrFun this i.2
  have hd (j) : h j * d = x.val j ^ c • 1 - g.d * g.h j := funext fun i => congrFun (Matrix.one_mul d) (j, i)
  exact ⟨⟨.of _, d, h, fun i => (pow_eq (x := x) (ι := g.V) i.1 ▸ x.scale.maps_pow i.1 (zero_add _)).sub (g.maps.mul (c := c) (g.maps' i.1).cast) i.2,
    fun j i => Scale.maps_one (j, i), fun j => by rw [Matrix.mul_assoc, hd, Matrix.mul_sub, ← Matrix.mul_assoc, zero]; simp⟩, ⟨zero, fun j => by simp [hd]⟩, by simp,
    fun i => ⟨i.1, i.2, rfl⟩⟩

theorem Arrow.exists_right {W} (f : Arrow x c W) : ∃ U d h a b e, Before (W := U) ⟨W, d, h, a, b, e⟩ f ∧ card U = card σ * card W := by
  obtain ⟨g, ⟨zero, split⟩, size, -⟩ := exists_left (x := x) (c := c) ⟨W, f.dᵀ, fun j => (f.h j)ᵀ, fun _ _ => f.maps _ _, fun _ _ _ => f.maps' _ _ _,
    fun j => by simpa [Matrix.mul_assoc] using congrArg transpose (f.eq j)⟩
  exact ⟨g.V, g.dᵀ, fun j => (g.h j)ᵀ, fun _ _ => g.maps _ _, fun _ _ _ => g.maps' _ _ _, fun j => by simpa [Matrix.mul_assoc] using congrArg transpose (g.eq j),
    ⟨by simpa using congrArg transpose zero, fun j => by simpa [add_comm] using congrArg transpose (split j)⟩, size⟩

theorem IsBundle.exists_complex_frames_card_le (h : IsBundle x c N B) (pos : 0 ≤ N) (r : ℕ) : ∃ L : Cx x.scale fun p => c + 2 * c * (r - p : ℤ),
    (∀ n, L.Split (2 * c) n) ∧ (L.drop r).Frames B ∧ ∀ p, card (L.V p) ≤ (card σ + 1) ^ (p + r + 1) * N := by
  classical
  suffices ∃ (V : ℕ → Idx) (d : ∀ p, Matrix (V (p + 1)) (V p) X.A) (h : σ → ∀ p, Matrix (V p) (V (p + 1)) X.A),
      (∀ p, x.scale.Maps 0 (2 * c : ℕ) (d p) ∧ (∀ j, x.scale.Maps 0 0 (h j p)) ∧ d (p + 1) * d p = 0 ∧ ∀ j, d p * h j p + h j (p + 1) * d (p + 1) = x.val j ^ (2 * c) • 1) ∧
      (∀ j, d 0 * h j 0 * d 0 = x.val j ^ (2 * c) • d 0) ∧ (∀ p, card (V p) ≤ (card σ + 1) ^ (p + r + 1) * N) ∧
      ∃ v : V (r + 1) → B, (∀ i, v i ∈ B.deg (c • x.deg)) ∧ (∀ q, ∑ i, d (r + 1) q i • v i = 0) ∧
        X.SurjOn .univ (Fintype.linearCombination X.A v) ∧ X.ExactOn .univ (d (r + 1)).vecMulLinear (Fintype.linearCombination X.A v) by
    obtain ⟨V, d, h, s, -, size, v, mem, a, b, e⟩ := this
    let L : Cx x.scale fun p => c + 2 * c * (r - p : ℤ) := ⟨V, d, fun p => (s p).1.cast (by push_cast; ring), fun p => (s p).2.2.1⟩
    have split (n) : L.Split (2 * c) n := fun j => ⟨h j, fun p => ((s p).2.1 j).cast (by push_cast; ring), fun p _ => ((s p).2.2.2 j).trans (pow_eq j).symm⟩
    exact ⟨L, split, ⟨⟨v, fun i => B.mem_of_eq (mem i) (by push_cast; module), a, b, e⟩, fun n => (split (r + n)).drop.exact⟩, size⟩
  have grow {a b n : ℕ} (h : a ≤ (card σ + 1) ^ n * N) (q : b = card σ * a) : b ≤ (card σ + 1) ^ (n + 1) * N := by
    rw [q, pow_succ', mul_assoc, Nat.cast_mul]; gcongr; simp
  induction r with
  | zero =>
    choose ι v φ le hv hφ sum using h
    let W := Idx.of (Σ j, ι j)
    let π := Fintype.linearCombination X.A fun i : W => v _ i.2
    let Φ : B →ₗ[X.A] W → X.A := .pi fun i => φ _ i.2
    let d : Matrix W W X.A := .of fun i => Φ (v _ i.2)
    let H (j) : Matrix W W X.A := .diagonal fun i => if i.1 = j then 1 else 0
    have hd (m) : m ᵥ* d = Φ (π m) := by simp [π, Fintype.linearCombination_apply, vecMul_eq_sum]; rfl
    have hH (j b) : π (Φ b ᵥ* H j) = x.val j ^ (2 * c) • b := by
      rw [← sum, Fintype.linearCombination_apply, Fintype.sum_sigma, Fintype.sum_eq_single j] <;> simp +contextual [H, vecMul_diagonal, Φ]
    let f : Arrow x (2 * c) W := ⟨W, d, H, fun _ _ => X.O.mem_of_eq (hφ _ _ _ _ (hv ..)) (by push_cast; module), fun j a b => by
      simp only [H, diagonal_apply]; split_ifs; exacts [x.scale.one_mem, zero_mem _, zero_mem _],
      fun j => funext fun i => (hd (Φ (v _ i.2) ᵥ* H j)).trans ((congrArg Φ (hH ..)).trans (Φ.map_smul ..))⟩
    choose next before size rows using fun W (g : Arrow x (2 * c) W) => g.exists_left
    let s (p : ℕ) : Σ W, Arrow x (2 * c) W := p.rec ⟨W, f⟩ fun _ g => ⟨_, next _ g.2⟩
    have base (n) : card W ≤ (card σ + 1) ^ (n + 1) * N := le_trans (b := card σ * N) (by simpa [W] using sum_le_sum (s := univ) fun j _ => le j)
      (by gcongr; exact le_trans (by simp) (le_self_pow₀ (by simp) (by simp)))
    refine ⟨fun p => (s p).1, fun p => (s p).2.d, fun j p => (s p).2.h j, fun p => ⟨(s p).2.maps, (s p).2.maps', before _ (s p).2⟩, f.eq,
      Nat.rec (base 0) fun p _ => Nat.rec (base 1) (fun p h => grow h (size _ (s p).2)) p, fun i : W => v _ i.2, fun _ => hv .., ?_⟩
    have zero (q) : π ((next W f).d q) = 0 := by
      obtain ⟨j, i, q⟩ := rows W f q
      refine (congrArg π q).trans ((π.map_sub ..).trans (sub_eq_zero.2 (.trans ?_ (hH j (v _ i.2)).symm)))
      simp [π, Fintype.linearCombination_apply, one_apply]
    refine ⟨zero, surjOn_iff.2 fun z _ b => have ⟨j, n⟩ := x.exists_pow_notMem z; ⟨_, n _, _, hH j b⟩, (exactOn_iff fun m => ?_).2 fun z _ m (q : π m = 0) => ?_⟩
    · change π (m ᵥ* (next W f).d) = 0
      simp [vecMul_eq_sum, zero]
    · obtain ⟨j, n⟩ := x.exists_pow_notMem z
      have := congrArg (m ᵥ* ·) ((before W f).2 j)
      simp only [vecMul_add, ← vecMul_vecMul, show m ᵥ* f.d = 0 from (hd m).trans (by rw [q, map_zero]), zero_vecMul, zero_add, vecMul_smul, vecMul_one] at this
      exact ⟨_, n _, _, this⟩
  | succ r ih =>
    obtain ⟨V, d, h, s, eq, size, v⟩ := ih
    obtain ⟨U, d', h', a, b, eq, before, q⟩ := Arrow.exists_right ⟨V 1, d 0, (h · 0), (s 0).1, (s 0).2.1, eq⟩
    exact ⟨fun p => p.casesOn U V, fun p => p.casesOn d' d, fun j p => p.casesOn (h' j) (h j), fun p => p.casesOn ⟨a, b, before⟩ s, eq,
      fun | 0 => grow (size 0) q | p + 1 => (size p).trans (by gcongr <;> simp), v⟩

end GaussianVarieties.Jets
