import Gln.GaussianModel.RankTwo.Points.Balance.Frames.DegreeSuperadditivity
import Gln.GaussianModel.RankTwo.Points.Cuts.Chains

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A B : P → K.Sub Unit} {Y : K.Mod Unit} {S : Set Site} {X Z V : Samp K P}
  {a d m ρ η ξ : ℝ}

theorem Net.defect_le (x : Net K P) (y : Lies S Y) (a : ∀ z, On S (A z)) (b : ∀ z, On Sᶜ (B z)) (y' : Lies x.sitesᶜ Y) (a' : ∀ z, On x.sitesᶜ (A z))
    (i : Y ≲ ball 0) (l : ∀ z, exc (span Y) (A z) ≤ ρ) (r t) :
    ∑ c ∈ t, len Y (x.cell (fun z => A z ⊔ B z) (twist 1 Y) r c) - len Y (x.row (fun z => A z ⊔ B z) (twist 1 Y) r t) ≤
      ρ * (∑ c ∈ t, len (ball 0) (x.cell B (ball 1) r c) - len (ball 0) (x.row B (ball 1) r t)) := by
  have step (A) {Y Z : K.Mod Unit} (v : Y ≲ Z) (c t) : len Y (x.row A Z r (insert c t)) =
      len Y (x.row A Z r t) + len Y (x.cell A Z r c) - len Y (Y ⊓ x.row A Z r t ⊔ x.cell A Z r c) := by
    have p := v.trans_le (x.le_cell A Z r c)
    rw [Net.row, inf_insert, inf_comm, ← Net.row, len_inf_eq _ _ _ ((v.trans_le (x.le_row ..)).inf p),
      len_eq_of_le_left (inf_le_left (b := x.row A Z r t)) _ p]; ring
  induction t using Finset.induction with
  | empty => simp [Net.row]
  | insert c t n ih =>
    rw [sum_insert n, sum_insert n, step _ (within_twist 1 Y), step _ (ball_within_ball 0 1)]
    set I := ball 0 ⊓ x.row B (ball 1) r t
    suffices len Y (Y ⊓ x.row (fun z => A z ⊔ B z) (twist 1 Y) r t ⊔ x.cell (fun z => A z ⊔ B z) (twist 1 Y) r c) ≤
      len (ball 0) (I ⊔ x.cell B (ball 1) r c) * ρ by linarith
    have o (c) : Lies (Sᶜ ∪ x.sites) (x.cell B (ball 1) r c) := by unfold Net.cell; sites [x.cone.on_ker r c, b (x.pt r c)]
    have oI : Lies (Sᶜ ∪ x.sites) I := by unfold I Net.row; sites
    have mul (c) {T : K.Mod Unit} (h : Lies (S \ x.sites) T) : x.cell B (ball 1) r c * T ≤ twist 1 T ⊔ sub (B (x.pt r c) ⊔ x.cone.ker r c) := by
      simpa only [ball_mul_eq] using mul_le_sup (I' := ball 1) (Y := T) (J := B (x.pt r c) ⊔ x.cone.ker r c) (by simp [Net.cell, sup_assoc]) (by sites) (o c)
        (by sites) (by sites [x.cone.on_ker r c, b (x.pt r c)])
    have oc := o c; have ac := a (x.pt r c); have ac' := a' (x.pt r c)
    have k : I * Y ≤ Y ⊓ x.row (fun z => A z ⊔ B z) (twist 1 Y) r t := by
      refine le_inf (by simpa [twist_zero] using mul_le_mul_of_apart (inf_le_left : I ≤ _) (le_refl Y)) (Finset.le_inf fun c m => ?_)
      have := o c
      refine (mul_le_mul_of_apart (I := I) (I' := x.cell B (ball 1) r c) (inf_le_of_right_le (Finset.inf_le m)) (le_refl Y)).trans ((mul c (by sites)).trans ?_)
      simp only [Net.cell, Hom.map_sup]; order
    have := len_nonneg (ball 0) (I ⊔ x.cell B (ball 1) r c)
    have v : ball 0 ≲ I ⊔ x.cell B (ball 1) r c := ball_within (le_sup_of_le_right (x.le_cell ..)) 0
    grw [← l (x.pt r c)]
    rw [← fibreRank_sup_sub _ _ i, ← len_mul_left _ _ _ v, ball_mul_eq, twist_zero]
    refine ValuedField.len_mono le_sup_left ?_ ⟨1, ?_⟩
    · rw [sup_mul_eq, mul_sup_eq (I := I), mul_sub_eq]
      grw [k, mul c (by sites)]
      simp only [Net.cell, Hom.map_sup, Hom.map_inf, twist_sub]; order
    · rw [← ball_mul_eq]; exact mul_le_mul_of_apart (le_sup_of_le_right (x.le_cell ..)) le_rfl

def IsPiece (Z X : Samp K P) : Prop := ∃ (C' C A : _) (_ : HasLim A), C' ≤ C ∧ sampledSystem₂ ⊤ A = X ∧ sampledSystem₂ C (fun z => A z ⊔ C') = Z

theorem IsPiece.exists_mul (h : IsPiece Z X) (v : V.size = 1) : ∃ (C' C A D : _) (_ : HasLim A) (_ : HasLim D), C' ≤ C ∧ sampledSystem₂ ⊤ A = X ∧ X * V = sampledSystem₂ ⊤ D ∧
    Z * V = sampledSystem₂ C (fun z => D z ⊔ C') ∧ sampledSystem₂ ⊤ (fun z => A z ⊔ C) * V = sampledSystem₂ ⊤ (fun z => D z ⊔ C) ∧ sampledSystem₂ C' A * V = sampledSystem₂ C' D := by
  obtain ⟨C', C, A, _, l, rfl, rfl⟩ := h
  obtain ⟨S, s, c, a⟩ := exists_common_sites C A
  obtain ⟨T, t, c', -⟩ := exists_common_sites C' A
  obtain ⟨N, B, U, u, d, -, b, -, rfl⟩ := V.exists_off (s.union t)
  have := HasLim.of_on u b
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using v.ge)
  refine ⟨C', C, A, fun z => A z ⊔ B z, ‹_›, inferInstance, l, rfl, ?_, ?_, ?_, ?_⟩ <;>
    rw [sampledSystem_mul (S := S ∪ T) (by sites) (fun z => by sites [a z]) (by sites) fun z => by sites [b z]] <;> simp only [inf_top_eq, sup_right_comm]

theorem IsPiece.mul_right (h : IsPiece Z X) (v : V.size = 1) : IsPiece (Z * V) (X * V) :=
  let ⟨C', C, _, D, _, i, l, _, x, z, _⟩ := h.exists_mul v; ⟨C', C, D, i, l, x.symm, z.symm⟩

namespace Nets
variable (𝒩 : Nets K w)

def Fills (V : Samp K P) (a η : ℝ) : Prop := (1 - η) * (a * w V.rank) ≤ 𝒩.len V.kernel (ball 0) (ball 1) a

structure Thick (V : Samp K P) (a ξ : ℝ) : Prop where
  size : V.size = 1
  le {Z : Samp K P} {ρ d} : (∀ z, Z.rank z ≤ ρ) → 0 ≤ ρ → 𝒩.Deg (Z * V) d → a * w (Z * V).rank - ξ * (ρ * w V.rank) ≤ d

variable {𝒩}

theorem Fills.thick (h : 𝒩.Fills V a (η ^ 2)) (v : V.size = 1) (p : 0 ≤ a) (e : 0 < η) (e1 : η ≤ 1) : 𝒩.Thick V a ((a + 1) * η) := by
  refine ⟨v, fun {Z ρ d} l r k => ?_⟩
  have le : w (Z * V).rank ≤ ρ * w V.rank := by
    rw [← w.const_mul]; exact w.mono fun z => by rw [Samp.rank_mul]; exact mul_le_mul_of_nonneg_right (l z) (V.rank_nonneg z)
  have nn : 0 ≤ w (Z * V).rank := w.nonneg fun _ => Samp.rank_nonneg ..
  have rv : w.share V.kernel ⊤ = w V.rank := by rw [← Samp.source_eq_top v]; rfl
  obtain ⟨T, t, -, b⟩ := exists_common_sites ⊤ V.kernel
  obtain ⟨N, A, S, s, dj, n, o, -, rfl⟩ := Z.exists_off t
  have := HasLim.of_on s o
  replace b z : On Sᶜ (V.kernel z) := by sites [b z]
  have E := sampledSystem_mul (N' := ⊤) n o (by sites) b
  rw [Samp.samp_top_kernel v, inf_top_eq] at E
  have rz : w.share (fun z => A z ⊔ V.kernel z) N = w (sampledSystem₂ N A * V).rank := by rw [E]; exact w.congr (by simp)
  rw [E, deg_samp_iff] at k
  have main := 𝒩.line_mono (fun y => y.total (gap (fun z => A z ⊔ V.kernel z) (lat N) (twist 1 (lat N))) 0 a - y.len (fun z => A z ⊔ V.kernel z) (lat N) (twist 1 (lat N)) 0 a)
      (fun y => ρ * (y.total (gap V.kernel (ball 0) (ball 1)) 0 a - y.len V.kernel (ball 0) (ball 1) 0 a)) (by
    filter_upwards [𝒩.on A, 𝒩.on V.kernel, 𝒩.lies (lat N)] with x a' b' y r π
    have := mul_le_mul_of_nonneg_left (x.defect_le (ρ := ρ) (lies_lat.2 n) o b y a' (by within) (by simpa using l) r (seg π 0 a)) x.unit_pos.le
    simp only [Row.len, Row.total, Net.rowLen]
    rw [x.total_gap (fun z => Class.sup _ (a' z) (b' z)) y (by sites) (by within), x.total_gap b' (by sites) (by sites) (by within), ← mul_sum, ← mul_sum]
    linarith)
  have g := mean_gap_self (w := w) (A := V.kernel) (Y := ball 0) zero_le_one .rfl
  rw [twist_ball, add_zero, span_ball, rv] at g
  have less := 𝒩.len_sub_le (A := fun z => A z ⊔ V.kernel z) (A' := fun z => A z ⊔ V.kernel z) (Y := lat N)
    (fun _ => sup_le_sup_right (twist_le_twist e1 (le_refl (lat N))) _) (by within) p (by within) (by within)
  simp only [Weight.map_sub, Weight.const_mul, line_len] at main
  rw [𝒩.line_total (bdd_gap (by within)) p, 𝒩.line_total (bdd_gap (by within)) p, g] at main
  have k := k η e.le a p
  rw [mean_gap_self e.le (by within)] at less
  rw [span_lat, rz] at k less
  refine le_of_mul_le_mul_right ?_ e
  nlinarith [mul_le_mul_of_nonneg_left h r, mul_le_mul_of_nonneg_left le (sq_nonneg η), mul_nonneg nn (sq_nonneg η)]

theorem Thick.mono {ξ'} (h : 𝒩.Thick V a ξ) (l : ξ ≤ ξ') : 𝒩.Thick V a ξ' := ⟨h.size, fun r p k => (h.le r p k).trans' <| by
  have : 0 ≤ w V.rank := w.nonneg fun _ => Samp.rank_nonneg ..
  gcongr⟩

theorem AllDeg.piece (h : 𝒩.AllDeg (X * V) (a * w (X * V).rank + d)) (i : IsPiece Z X) (g : ∀ A [HasLim A], sampledSystem₂ ⊤ A = X * V → Tight w A)
    (t : 𝒩.Thick V a ξ) (r : ∀ z, X.rank z ≤ ρ) (p : 0 ≤ ρ) : 𝒩.AllDeg (Z * V) (a * w (Z * V).rank + d + 2 * ξ * (ρ * w V.rank)) := by
  obtain ⟨C', C, A, D, _, _, l, rfl, x, z, e, e'⟩ := i.exists_mul t.size
  have g := g D x.symm
  simp only [Samp.rank_sampledSystem] at r
  rw [x] at h; rw [z]
  refine ((h.sub g le_top fun d k => t.le (Z := sampledSystem₂ ⊤ fun z => A z ⊔ C) (fun z => (r z).trans' ?_) p (e ▸ 𝒩.deg_samp_iff.2 k)).quotient g l
    fun d k => t.le (Z := sampledSystem₂ C' A) (fun z => (r z).trans' ?_) p (e' ▸ 𝒩.deg_samp_iff.2 k)).mono ?_
  · simp only [Samp.rank_sampledSystem]; gcongr; exact le_sup_left
  · simp only [Samp.rank_sampledSystem]; gcongr; exact le_top
  have s : w (sampledSystem₂ ⊤ D).rank = w (sampledSystem₂ ⊤ fun z => D z ⊔ C).rank + w (sampledSystem₂ C fun z => D z ⊔ C').rank + w (sampledSystem₂ C' D).rank := by
    simp only [← w.map_add]
    exact w.congr fun z => by simp only [Samp.rank_sampledSystem, exc, top_sup_eq]; rw [show C ⊔ (D z ⊔ C') = D z ⊔ C by order, sup_comm C']; ring
  rw [e, e', s]; linarith

end Nets
end RankTwoForms.Points.Balance
