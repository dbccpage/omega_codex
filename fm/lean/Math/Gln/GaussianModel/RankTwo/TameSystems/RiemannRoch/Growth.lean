import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.DivisorIntersections
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles

namespace Maass.Varieties.Rate
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N N' X V : ∀ n, Sys (Ω n)} {P Z Q B : ℕ → ∀ n, Sys (Ω n)} {b t η σ A G : ℝ} {k : ℕ}

variable (𝓕) in
theorem exists_thin_const : ∃ E, (∀ n, Sys.Over (E n) (𝓕.const n) (𝓕.const n)) ∧ 𝓕.Even E 0 ∧
    ∀ V : ∀ n, Sys (Ω n), Tendsto (fun n => ((V * E) n).rank) 𝓕.𝒰 (𝓝 0) := by
  obtain ⟨ε, p, t, -⟩ := exists_slow_pos (l := (𝓕.𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  choose Q q _ e using fun n => (𝓕.term n).rich.ample.exists_rk Set.countable_empty (le_min (p n).le zero_le_one) (min_le_right ..)
  have c (n) (F) : (sys (Q n) ⊥).Over (𝓕.const n) F := Sys.over_sys.2 ⟨q n, Class.bot _, by simp [e, p]⟩
  have o : 𝓕.Over fun n => sys (Q n) ⊥ := .of_forall fun n => c n _
  have r := o.rational (a := 0) fun i Λ => o.tilt_le Λ.cast_nonneg <| .of_forall fun n => by
    simp [Height.tilt_const _ (q n) (Class.bot _) (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)]
  refine ⟨_, fun n => c n _, r.1.even_zero fun i => (r.2 i).antisymm (deg_nonneg ..), fun V => squeeze_zero (fun _ => Sys.rank_nonneg _) (fun n => ?_) t⟩
  rw [Pi.mul_apply, Sys.rank_mul]
  exact (mul_le_of_le_one_left (Sys.rank_nonneg _) ((V n).rank_le_size.trans (V n).size_le_one)).trans (by simp [e])

theorem exists_half (v : 𝓕.Box V fun _ => t) : ∃ W, 𝓕.Box W (fun _ => t / 2) ∧ ∀ M, Mild 𝓕 M → 𝓕.dim (W ^ 2 * M) ≤ 𝓕.dim (V * M) := by
  obtain ⟨U, u, e⟩ := v.exists_factors
  choose F f using fun i => Growth.exists_hasRoots 𝓕 (u i).nonneg
  choose W E w z eq using fun i => f i 2 two_pos
  refine ⟨W 0 * W 1, box_of_factors (V := W) (fun i => by simpa [← Pi.single_smul, div_eq_inv_mul] using w i) (by simp), fun M m => (v.mild.mul m).le_dim fun Λ l => ?_⟩
  have o := (((w 0).over.mul (w 1).over).pow 2).mul m.over
  have o' := (z 0).over.mul (z 1).over
  calc _ ≤ _ := (covers_mul o o').hull_le (o.mul o') o l
    _ = 𝓕.hull (F 0 * (F 1 * M)) Λ := by rw [eq, eq, mul_pow]; congr 1; ac_rfl
    _ ≤ _ := Growth.hull_le_axis (u 0) (f 0) le_rfl ((f 1).even.over.mul m.over) l
    _ ≤ _ := mul_left_comm (F 1) _ M ▸ Growth.hull_le_axis (u 1) (f 1) le_rfl ((u 0).over.mul m.over) l
    _ = _ := by
      rw [← hullOver_univ ((u 1).over.mul ((u 0).over.mul m.over)) l, ← hullOver_univ (v.mild.mul m).over l]
      rw [hullOver_congr (Y := V * M) (e.mono fun n h => by simp only [Pi.mul_apply, ← h, Fin.prod_univ_two]; ac_rfl)]

theorem Fracs.residues (h : Fracs 𝓕 N b P Z) (h' : Fracs 𝓕 N' b Q B) (v : 𝓕.Box V fun _ => t) (b0 : 0 < b) (η0 : 0 < η) (bt : b ≤ η ^ 2 * t) (s : 0 ≤ σ)
    (le : ∀ l : ℕ, σ * 𝓕.dim (V ^ 2 * B l * N ^ k) ≤ A + l * G) : σ * k * (𝓕.dot (𝓕.cls N) (𝓕.cls N') - 1120 * η * b ^ 2) ≤ G := by
  have key (L : ℕ) : σ * k * 𝓕.dim (V ^ 2 * Z L * B L) ≤ (k + L) * (A + L * G) := by
    have m (i) := ((v.mild.pow 2).mul (h'.mild L)).mul (h.norm.mild.pow i)
    grw [← le, mul_left_comm _ σ, mul_assoc σ]
    gcongr σ * ?_
    clear le
    induction k with
    | zero => simpa using mul_nonneg L.cast_nonneg (m 0).dim_nonneg
    | succ k ih =>
      have a := h.dim_le L (m k)
      have b := (m k).dim_le_mul h.norm.mild
      have c := (((v.mild.pow 2).mul (h.mild L)).mul (h'.mild L)).dim_le_mul (h.norm.mild.pow k)
      rw [show V ^ 2 * Z L * B L * N ^ k = V ^ 2 * B L * N ^ k * Z L by ac_rfl] at c
      rw [pow_succ N, ← mul_assoc]
      push_cast
      linarith [mul_le_mul_of_nonneg_left b k.cast_nonneg]
  by_contra! lt
  obtain ⟨g, lo, hi⟩ := exists_between lt
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).add_const 1).mul ((tendsto_const_div_atTop_nhds_zero_nat A).add_const G)
  have ev : ∀ᶠ L : ℕ in atTop, σ * k * 𝓕.dim (V ^ 2 * Z L * B L) < g * L ^ 2 := by
    filter_upwards [lim.eventually_lt_const (by simpa using lo), eventually_gt_atTop 0] with L lt L0
    exact (key L).trans_lt (lt_of_eq_of_lt (by field_simp) (mul_lt_mul_of_pos_right lt (by positivity)))
  obtain z | p := (by positivity : 0 ≤ σ * k).eq_or_lt
  · obtain ⟨L, lt⟩ := ev.exists
    rw [← z] at lt hi
    nlinarith
  obtain ⟨f, rfl⟩ : ∃ f, σ * k * b ^ 2 * f = g := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  linarith [mul_le_mul_of_nonneg_left (dot_le_of_points (f := f) h h' v b0 η0 bt (ev.mono fun L lt => lt_of_mul_lt_mul_left (by linarith) p.le)) p.le]

theorem exists_linear (x : 𝓕.NormLe N b) (y : 𝓕.NormLe N' b) (v : 𝓕.Box V fun _ => t) (b0 : 0 < b) (η0 : 0 < η) (bt : b ≤ η ^ 2 * t) :
    ∃ B : ℕ → ∀ n, Sys (Ω n), (∀ l, Mild 𝓕 (B l) ∧ ∀ᶠ n in 𝓕.𝒰, Linear (𝓕.const n) l (N' n) (B l n)) ∧ ∀ (k : ℕ) (σ A G : ℝ), 0 ≤ σ →
      (∀ l : ℕ, σ * 𝓕.dim (V * N ^ k * B l) ≤ A + l * G) → σ * k * (𝓕.dot (𝓕.cls N) (𝓕.cls N') - 2240 * η * b ^ 2) ≤ G := by
  obtain ⟨E, c, e, thin⟩ := exists_thin_const 𝓕
  obtain ⟨P, Z, h⟩ := exists_fracs (b := b) (by simpa using x.mul e.normLe) (thin N)
  obtain ⟨Q, B, h'⟩ := exists_fracs (b := b) (by simpa using y.mul e.normLe) (thin N')
  obtain ⟨W, w, half⟩ := exists_half v
  refine ⟨B, fun l => ⟨h'.mild l, ?_⟩, fun k σ A G s le => ?_⟩
  · filter_upwards [h'.linear l, y.rational.over] with n h o M Λ m p
    simpa only [Pi.mul_apply, ← mul_assoc, Sys.hull_mul_const (𝓕.term n).rich (m.mul o.top).1 (c n) p] using h m p
  have := h.residues (k := k) (A := A) (G := G) (η := 2 * η) h' w b0 (by positivity) (by linarith) s fun l => by
    have m := (v.mild.mul (x.mild.pow k)).mul (h'.mild l)
    grw [mul_assoc, half _ ((h'.mild l).mul (h.norm.mild.pow k)), ← le l]
    rw [show V * (B l * (N * E) ^ k) = V * N ^ k * B l * E ^ k by rw [mul_pow]; ac_rfl, ← dimOver_univ (m.over.mul (e.pow k).over),
      dimOver_mul_eq m.over (e.pow k).rational (by simp [(e.pow k).deg_eq]), dimOver_univ m.over]
  rw [cls_mul x.rational e.rational, cls_mul y.rational e.rational, cls_eq_zero (X := E) (by simp [e.deg_eq]), add_zero, add_zero] at this
  linarith

theorem _root_.Maass.Varieties.NormLe.le_growth (x : 𝓕.NormLe N b) (y : 𝓕.NormLe N' b) (v : 𝓕.Box V fun _ => t) (b0 : 0 < b) (η0 : 0 < η) (bt : b ≤ η ^ 2 * t)
    (m : Mild 𝓕 X) (s : 0 ≤ σ) (h : ∀ M, Mild 𝓕 M → σ * 𝓕.dim (V * N ^ k * M) ≤ 𝓕.dim (X * M)) :
    σ * k * (𝓕.dot (𝓕.cls N) (𝓕.cls N') - 2240 * η * b ^ 2) ≤ 𝓕.dim (X * N') - 𝓕.dim X :=
  have ⟨_, a, le⟩ := exists_linear x y v b0 η0 bt
  le k σ _ _ s fun l => (h _ (a l).1).trans (dim_le_of_linear (a l).2 m y.mild (a l).1)

end
end Maass.Varieties.Rate
