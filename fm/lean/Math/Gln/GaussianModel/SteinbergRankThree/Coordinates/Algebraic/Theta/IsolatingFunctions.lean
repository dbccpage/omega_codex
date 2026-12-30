import Gln.GaussianModel.SteinbergRankThree.Coordinates.Laminations
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Cauchy
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology Half
open scoped NNReal

variable [Datum]

namespace Isolate
open IsUltrametricDist

variable {𝕜 : Coef} {f g : Hs → Cl} {y z : Hs} {r s : ℝ≥0}

noncomputable def size (f : Hs → Cl) (y : Hs) : ℝ≥0 := ‖f y‖₊ / canon y ^ 2

theorem size_le : size f y ≤ s ↔ ‖f y‖₊ ≤ s * canon y ^ 2 := div_le_iff₀ (by simp)

theorem size_eq_one : size f y = 1 ↔ ‖f y‖₊ = canon y ^ 2 := div_eq_one_iff_eq (by simp)

theorem size_add_le (f g y) : size (f + g) y ≤ size f y ⊔ size g y := by
  simp only [size, max_div_div_right zero_le]; gcongr; exact nnnorm_add_le_max ..

theorem size_sum_le {ι : Type} {t : Finset ι} {f : ι → Hs → Cl} (h : ∀ i ∈ t, size (f i) y ≤ s) : size (∑ i ∈ t, f i) y ≤ s := by
  simp only [size_le, Finset.sum_apply] at *; exact nnnorm_sum_le_of_forall_le h

theorem nnnorm_add_eq {a b : Cl} (h : ‖a‖₊ = canon z ^ 2) (k : ‖b‖₊ ≤ s * canon z ^ 2) (l : s < 1) : ‖a + b‖₊ = canon z ^ 2 := by
  have l := h ▸ k.trans_lt (mul_lt_of_lt_one_left (by simp) l)
  rw [nnnorm_add_eq_max_of_nnnorm_ne_nnnorm l.ne', max_eq_left l.le, h]

variable (𝕜) in
def decaying : AddSubmonoid (Hs → Cl) where
  carrier := {f | IsFn 𝕜 f ∧ (∀ y, size f y ≤ 1) ∧ ∃ B, ∀ y, size f y ^ 6 * height y ≤ B}
  zero_mem' := ⟨isFn_zero, by simp [size]⟩
  add_mem' {f g} := fun ⟨a, b, B, c⟩ ⟨a', b', B', c'⟩ => ⟨a.add a', fun y => (size_add_le ..).trans (max_le (b y) (b' y)), B ⊔ B', fun y => by
    obtain l | l := le_sup_iff.1 (size_add_le f g y) <;> grw [l]
    exacts [le_sup_of_le_left (c y), le_sup_of_le_right (c' y)]⟩

def Far (y z : Hs) : Prop := 2 ^ 6 * ℓ ^ 4 ≤ spread y z

theorem exists_peak (𝕜 z) : ∃ p ∈ decaying 𝕜, size p z = 1 ∧ ∀ y, Far z y → size p y ≤ 2⁻¹ := by
  obtain ⟨γ, m⟩ := exists_smul_mem_chamber z
  have e : size (slash 2 γ.toGL peak) z = 1 := (nnnorm_slash_div ..).trans (size_eq_one.2 (nnnorm_peak m))
  have l y : (size _ z * size _ y) ^ 6 * _ ≤ _ := peak_pow_mul_spread γ.toGL z y
  simp only [e, one_mul] at l
  refine ⟨slash 2 γ.toGL peak, ⟨isFn_peak.slash _ _, fun y => div_le_one_of_le₀ (slash_peak_le ..) zero_le, ℓ ^ 4 * height z, fun y => ?_⟩, e, fun y (h : _ ≤ _) => ?_⟩
  · grw [height_le_spread z y, ← mul_assoc, l]
  · refine le_of_pow_le_pow_left₀ (n := 6) (by simp) zero_le (le_of_mul_le_mul_right ((l y).trans ?_) (spread_pos z y))
    grw [← h]; simp

theorem exists_cancel (h : f ∈ decaying 𝕜) (k : 𝕜.Has z) : ∃ p ∈ decaying 𝕜, f z + p z = 0 ∧ ∀ y, Far z y → size p y ≤ size f z * 2⁻¹ := by
  obtain ⟨p, ⟨a, b, B, c⟩, e, l⟩ := exists_peak 𝕜 z
  rw [size_eq_one] at e
  have n : p z ≠ 0 := nnnorm_ne_zero_iff.1 (by simp [e])
  have q y : size (fun y => -f z / p z * p y) y = size f z * size p y := by simp [size, e, mul_div_assoc]
  refine ⟨fun y => -f z / p z * p y, ⟨.mul (isFn_const (div_mem (neg_mem (h.1.apply_mem k)) (a.apply_mem k))) a, fun y => ?_, B, fun y => ?_⟩,
    by simp [n], fun y d => ?_⟩ <;> rw [q]
  · exact mul_le_one' (h.2.1 z) (b y)
  · grw [h.2.1 z, one_mul, c]
  · grw [l y d]

theorem exists_small {ι : Type} (x : ι → Hs) (k : ∀ i, 𝕜.Has (x i)) (far : Pairwise fun i j => Far (x i) (x j))
    (fin : ∀ B, {i | height (x i) ≤ B}.Finite) (o : ι) (n : ℕ) : ∃ f ∈ decaying 𝕜, size f (x o) = 1 ∧ ∀ i ≠ o, size f (x i) ≤ 2⁻¹ ^ n := by
  classical
  induction n with
  | zero => exact let ⟨p, a, b, _⟩ := exists_peak 𝕜 (x o); ⟨p, a, b, fun _ _ => by simpa using a.2.1 _⟩
  | succ n ih =>
  obtain ⟨f, h, one, small⟩ := ih
  choose p m zero l using fun i => exists_cancel h (k i)
  obtain ⟨B, b⟩ := h.2.2
  obtain ⟨t, e⟩ := Set.Finite.exists_finset (s := {i | i ≠ o ∧ 2⁻¹ ^ (n + 1) < size f (x i)}) <|
    (fin (B / (2⁻¹ ^ (n + 1)) ^ 6)).subset fun i q => show height _ ≤ _ from (le_div_iff₀' (by positivity)).2 (by grw [q.2.le, b])
  have other i j (a : j ∈ t) (d : j ≠ i) : size (p j) (x i) ≤ 2⁻¹ ^ (n + 1) := by grw [l j _ (far d), small j ((e j).1 a).1, pow_succ]
  refine ⟨f + ∑ j ∈ t, p j, add_mem h (sum_mem fun j _ => m j), ?_, fun i d => ?_⟩
  · exact size_eq_one.2 (nnnorm_add_eq (size_eq_one.1 one) (size_le.1 (size_sum_le fun j a => other o j a ((e j).1 a).1))
      (pow_lt_one₀ zero_le two_inv_lt_one (by simp)))
  by_cases a : i ∈ t
  · refine le_of_eq_of_le ?_ (size_sum_le (t := t.erase i) fun j a => other i j (Finset.mem_of_mem_erase a) (Finset.ne_of_mem_erase a))
    simp only [size, ← t.add_sum_erase p a, Pi.add_apply, ← add_assoc, zero, zero_add]
  · exact (size_add_le ..).trans (max_le (not_lt.1 fun q => a ((e i).2 ⟨d, q⟩)) (size_sum_le fun j q => other i j q (ne_of_mem_of_not_mem q a)))

theorem canon_eq (h : r * height z < 1) (m : y ∈ disc z r) : canon y = canon z := canon_congr <| spread_eq_one.2 fun a => by
  obtain rfl | n := eq_or_ne a 0
  · simp
  obtain ⟨c, n, e⟩ := exists_norm_smul n
  simpa [nnnorm_smul, n] using nnnorm_wall_eq h m ⟨_, e, rfl⟩

theorem sub_le (a : IsFn 𝕜 f) (b : ∀ y, size f y ≤ 1) (h : r * height z < 1) (l : s ≤ 1) (m : y ∈ disc z (r * s)) : ‖f y - f z‖₊ ≤ s * canon z ^ 2 :=
  (a.nnnorm_sub_le h (fun y m => by simpa [size_le, canon_eq h m] using b y) l m).trans_eq (mul_comm ..)

theorem size_near (a : f ∈ decaying 𝕜) (h : r * height z < 1) (γ : GL (Fin 3) ℚ_[ℓ]) (k : size f (γ • z) ≤ s) (m : y ∈ disc z (r * s)) :
    size f (γ • y) ≤ s := by
  obtain l | l := le_total 1 s
  · exact (a.2.1 _).trans l
  have e y : size (slash 2 γ f) y = size f (γ • y) := nnnorm_slash_div ..
  rw [← e, size_le] at k ⊢
  rw [canon_eq h (disc_mono (mul_le_of_le_one_right' l) m), ← sub_add_cancel (slash 2 γ f y) (slash 2 γ f z)]
  exact (nnnorm_add_le_max ..).trans (max_le (sub_le (a.1.slash 2 γ) (fun y => e y ▸ a.2.1 _) h l m) k)

open scoped MatrixGroups in
theorem exists_compact (B : ℝ≥0) : ∃ S : Set SL(3, ℚ_[ℓ]), IsCompact S ∧ ∀ γ (z : Hs), height z ≤ B → height (γ • z) ≤ B → γ ∈ S :=
  let ⟨R, l⟩ := pow_unbounded_of_one_lt B one_lt_ell
  let ⟨S, c, h⟩ := exists_isCompact R
  ⟨S, c, fun γ z a b => h γ z (mem_region_iff_height.2 (a.trans l.le)) (mem_region_iff_height.2 (b.trans l.le))⟩

theorem finite_low {C : Set G} (c : IsCompact C) (z : Hs) (B) : {γ : Γ | Γ.toG γ ∈ C ∧ height (γ • z) ≤ B}.Finite :=
  let ⟨_, k, h⟩ := exists_compact (height z ⊔ B)
  (Γ.finite c k).subset fun _ p => ⟨p.1, h _ z le_sup_left (le_sup_of_le_right p.2)⟩

theorem exists_far (ρ : ℕ) : ∃ V ∈ 𝓝 (1 : G), IsCompact V ∧ ∀ g : G, ∀ z ∈ region Hs ρ,
    {γ | g⁻¹ * Γ.toG γ * g ∈ V}.Pairwise fun γ δ => Far (γ • z) (δ • z) := by
  obtain ⟨S, c, h⟩ := exists_compact (ℓ ^ ρ ⊔ 2 ^ 6 * ℓ ^ 4 * ℓ ^ ρ)
  obtain ⟨U, u, free⟩ := Γ.exists_nhds_free c
  obtain ⟨W, w, half⟩ := exists_nhds_one_split u
  obtain ⟨V, v, l, k⟩ := local_compact_nhds (inter_mem w (inv_mem_nhds_one G w))
  refine ⟨V, v, k, fun g z m γ a δ b n => le_of_not_ge fun q => n (inv_mul_eq_one.1 (free _ g 1 ?_ ?_))⟩
  · simpa [mul_assoc] using half _ (Set.mem_inv.1 (l a).2) _ (l b).1
  rw [mem_region_iff_height] at m
  rw [← spread_sl_smul (Γ.toSL γ⁻¹), ← Γ.smul_Hs, ← Γ.smul_Hs, inv_smul_smul, smul_smul] at q
  rw [inv_one, one_mul, mul_one]
  exact h _ z (le_sup_of_le_left m) (le_sup_of_le_right ((height_le_spread z _).trans (mul_le_mul' q m)))

end Isolate
open Isolate

theorem exists_isolating (ρ : ℕ) : ∃ V ∈ 𝓝 (1 : G), ∃ n > 0, ∃ c > (0 : ℝ), ∃ r > (0 : ℝ≥0), ∀ g : G, ∀ z ∈ region Hs ρ, ∃ 𝕜 : Coef, ∀ κ > (0 : ℝ≥0),
    ∃ (f : Hs → Cl) (B : ℝ≥0), IsFn 𝕜 f ∧ (∀ y, ‖f y‖₊ ≤ canon y ^ n * (1 ⊓ B / height y) ^ c) ∧ (∀ y ∈ disc z r, ‖f y‖₊ = canon z ^ n) ∧
      ∀ γ ≠ (1 : Γ), g⁻¹ * Γ.toG γ * g ∈ V → ∀ y ∈ disc z (κ * r), ‖f (γ • y)‖₊ ≤ κ * canon (γ • y) ^ n := by
  obtain ⟨V, v, k, far⟩ := exists_far ρ
  obtain ⟨r, p, l⟩ := exists_pos_mul_lt one_pos (ℓ ^ ρ : ℝ≥0)
  refine ⟨V, v, 2, two_pos, (6 : ℕ)⁻¹, by simp, r * 2⁻¹, by positivity, fun g z m => ?_⟩
  have h := mul_height_lt m ((mul_comm ..).trans_lt l)
  obtain ⟨𝕜, has⟩ := (Coef.eventually_has z).exists
  refine ⟨𝕜, fun κ pos => ?_⟩
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one pos two_inv_lt_one
  have c := ((Homeomorph.mulLeft g⁻¹).trans (.mulRight g)).isCompact_preimage.2 k
  obtain ⟨f, a, one, small⟩ := exists_small (𝕜 := 𝕜) (fun γ : {γ | g⁻¹ * Γ.toG γ * g ∈ V} => γ.1 • z) (fun γ => (Hs.isFn_sl_smul isFn_id (Γ.toSL γ)).has has)
    (fun i j n => far g z m i.2 j.2 (Subtype.val_injective.ne n))
    (fun B => ((finite_low c z B).preimage Subtype.val_injective.injOn).subset fun i q => ⟨i.2, q⟩) ⟨1, by simpa using mem_of_mem_nhds v⟩ n
  obtain ⟨B, b⟩ := a.2.2
  refine ⟨f, B, a.1, fun y => ?_, fun y m => ?_, fun γ n i y m => ?_⟩
  · exact Hs.le_mul_rpow (by simp) (by simp) (le_inf (pow_le_one' (a.2.1 y) _) ((le_div_iff₀ (height_pos y)).2 (b y)))
  · simpa using nnnorm_add_eq (size_eq_one.1 (by simpa using one : size f z = 1)) (sub_le a.1 a.2.1 h two_inv_lt_one.le m) two_inv_lt_one
  · refine size_le.1 (size_near a h (Γ.toSL γ).toGL ((small ⟨γ, i⟩ (by simpa)).trans l.le) (disc_mono ?_ m))
    grw [mul_comm κ, two_inv_lt_one.le, mul_one]

end SteinbergRankThree.Coordinates.Theta
