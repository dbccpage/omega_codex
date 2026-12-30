import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume

namespace FormsAsCovers.Summit.Near

open Grand.Limit Filter Topology Finset

variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {l : Filter ι} {e : ℕ} {A B : P → ℝ}

theorem vol_le_of_pseudo (h : X.Pseudo (B - A)) (a : IsConvex A) (b : IsConvex B) : X.vol A ≤ X.vol B :=
  ge_of_tendsto (X.tendsto_vol X.isConvex_first b) <| eventually_mem_nhdsWithin.mono fun t (p : 0 < t) =>
    Model.Effective.vol_le ((h one_pos (X.isBig_first.smul p)).mono (le_of_eq (by module))) a (Divisors.add_mem (Divisors.smul_mem p.le X.isConvex_first) b)

theorem pseudo_of_convex (c : IsConvex A) : X.Pseudo A := fun _ _ p big => .of_convex (Divisors.add_mem (Divisors.smul_mem p.le c) big.1)

variable (X l e) in
structure Sizes (C : ℝ) where
  D : Fin 4 → ι → P → ℝ
  unit : ι → ℝ
  pos (n : ι) : 0 < unit n
  positive (i : Fin 4) (n : ι) : IsConvex (D i n) ∧ 0 ≤ D i n
  vol_le : ∀ v ≥ (0 : Fin 4 → ℝ), ∀ ε > 0, ∀ᶠ n in l, X.vol (∑ i, v i • D i n) ≤ (C * v 1 ^ e * v 0 ^ e * v 2 * v 3 + ε) * unit n

namespace Sizes

variable {C c : ℝ} (S : Sizes X l e C) {u u' : ι → P → ℝ} {v v' : Fin 4 → ℝ}

abbrev comap {k : Filter κ} {f} (h : Tendsto f k l) : Sizes X k e C :=
  ⟨(S.D · ∘ f), S.unit ∘ f, fun _ => S.pos _, fun _ _ => S.positive .., fun v p ε q => h.eventually (S.vol_le v p ε q)⟩

noncomputable abbrev times (p : 0 < c) : Sizes X l e (C / c) :=
  ⟨S.D, (c * S.unit ·), (mul_pos p <| S.pos ·), S.positive, fun v z ε q => (S.vol_le v z _ (mul_pos q p)).mono fun _ l => l.trans_eq (by field_simp)⟩

def AsymptoticallyLe (u : ι → P → ℝ) (v : Fin 4 → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n in l, X.Pseudo (∑ i, (v i + ε) • S.D i n - u n)

theorem sum_le (h : v ≤ v') (n) : ∑ i, v i • S.D i n ≤ ∑ i, v' i • S.D i n := sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (h i) (S.positive i n).2

theorem le_sum (v : Fin 4 → ℝ) : S.AsymptoticallyLe (∑ i, v i • S.D i ·) v := fun _ p => .of_forall fun n => .of_nonneg (sub_nonneg.2 (S.sum_le (fun _ => le_add_of_nonneg_right p.le) n))

theorem le_self (i) : S.AsymptoticallyLe (S.D i) (Pi.single i 1) := by simpa [Pi.single_apply] using S.le_sum (Pi.single i 1)

namespace AsymptoticallyLe

variable {S} (h : S.AsymptoticallyLe u v)
include h

theorem of_pseudo (k : ∀ᶠ n in l, X.Pseudo (u n - u' n)) : S.AsymptoticallyLe u' v := fun ε p => ((h ε p).and k).mono fun _ k => (k.1.add k.2).mono (sub_add_sub_cancel ..).le

theorem of_le (k : ∀ᶠ n in l, u' n ≤ u n) : S.AsymptoticallyLe u' v := h.of_pseudo (k.mono fun _ k => .of_nonneg (sub_nonneg.2 k))

theorem mono (k : v ≤ v') : S.AsymptoticallyLe u v' := fun ε p => (h ε p).mono fun n h => h.mono (sub_le_sub_right (S.sum_le (fun i => add_le_add_left (k i) ε) n) _)

theorem add (k : S.AsymptoticallyLe u' v') : S.AsymptoticallyLe (fun n => u n + u' n) (v + v') := fun ε p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun n k =>
  (k.1.add k.2).mono (le_of_eq (by simp only [Fin.sum_univ_four, Pi.add_apply]; module))

theorem smul (p : 0 ≤ c) : S.AsymptoticallyLe (c • u ·) (c • v) := fun ε q => by
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt q c
  refine (h δ z).mono fun n k => (k.smul p).mono ?_
  simp only [smul_sub, smul_sum, smul_smul]
  exact sub_le_sub_right (S.sum_le (fun i => (mul_add ..).trans_le (add_le_add_right small.le _)) n) _

theorem small (k : ∀ δ > (0 : ℝ), ∀ᶠ n in l, X.Pseudo (δ • u n - u' n)) : S.AsymptoticallyLe u' 0 := fun ε p => by
  obtain ⟨δ, z, lt⟩ := exists_pos_mul_lt (half_pos p) ‖v‖
  simpa only [add_halves, Pi.zero_apply, zero_add] using ((h.smul z.le).of_pseudo (k δ z)).mono (v' := fun _ => ε / 2)
    (fun i => ((mul_le_mul_of_nonneg_left (le_of_abs_le (norm_le_pi_norm v i)) z.le).trans_eq (mul_comm ..)).trans lt.le) _ (half_pos p)

theorem vol (pos : 0 ≤ v) (cv : ∀ n, IsConvex (u n)) {x} (lt : C * v 1 ^ e * v 0 ^ e * v 2 * v 3 < x) : ∀ᶠ n in l, X.vol (u n) ≤ x * S.unit n := by
  obtain ⟨δ, (p : 0 < δ), near⟩ := ((eventually_mem_nhdsWithin (s := .Ioi (0 : ℝ))).and (nhdsWithin_le_nhds ((Continuous.tendsto
    (f := fun δ => C * (v 1 + δ) ^ e * (v 0 + δ) ^ e * (v 2 + δ) * (v 3 + δ) + δ) (by fun_prop) 0).eventually_le_const (u := x) (by simpa)))).exists
  have z (i) := add_nonneg (pos i) p.le
  filter_upwards [h δ p, S.vol_le _ z δ p] with n a b
  exact (vol_le_of_pseudo a (cv n) ((convex P).Convex.sum_mem fun i _ => Divisors.smul_mem (z i) (S.positive i n).1)).trans (b.trans (mul_le_mul_of_nonneg_right near (S.pos n).le))

end AsymptoticallyLe

end Sizes

end FormsAsCovers.Summit.Near
