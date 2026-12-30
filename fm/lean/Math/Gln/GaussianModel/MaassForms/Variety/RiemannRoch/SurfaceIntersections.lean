import Gln.GaussianModel.MaassForms.Variety.Limit.VolumeSemicontinuity

namespace Maass.Varieties.Growth
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Z T T' : ∀ n, Sys (Ω n)} {ξ η ρ : 𝓕.Cl} {r β c q ε δ : ℝ} {a : ι → ℝ}

variable (𝓕) in
structure Small (ε : ℝ) (T : ∀ n, Sys (Ω n)) : Prop where
  rational : 𝓕.Rational T
  le : 𝓕.cls T ≤ ε • 𝓕.rulings

theorem Small.mul (h : Small 𝓕 ε T) (h' : Small 𝓕 δ T') : Small 𝓕 (ε + δ) (T * T') :=
  ⟨h.1.mul h'.1, by rw [cls_mul h.1 h'.1, add_smul]; exact add_le_add h.2 h'.2⟩

theorem small_box (h : 𝓕.Box T a) (l : ∀ i, a i ≤ ε) : Small 𝓕 ε T := ⟨h.even.rational, by
  rw [h.cls_eq, rulings, Finset.smul_sum]; exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (l i) (𝓕.nef_ruling i).nonneg⟩

def dot (ξ η : 𝓕.Cl) : ℝ := 𝓕.inter (ξ * η)

theorem dot_comm (ξ η : 𝓕.Cl) : dot ξ η = dot η ξ := by simp [dot, mul_comm]
@[simp] theorem dot_add : dot ξ (η + ρ) = dot ξ η + dot ξ ρ := by simp [dot, mul_add]
@[simp] theorem add_dot : dot (ξ + η) ρ = dot ξ ρ + dot η ρ := by simp [dot, add_mul]
@[simp] theorem dot_smul : dot ξ (c • η) = c * dot ξ η := by simp [dot]
@[simp] theorem smul_dot : dot (c • ξ) η = c * dot ξ η := by simp [dot]
theorem vol_eq (d : Fintype.card ι = 2) (ξ : 𝓕.Cl) : 𝓕.vol ξ = dot ξ ξ / 2 := by simp [Varieties.vol, d, dot, sq]

variable [Nonempty ι]

theorem dot_mono (h : Nef ξ) (l : η ≤ ρ) : dot ξ η ≤ dot ξ ρ := by
  rw [dot_comm ξ, dot_comm ξ]
  simpa [dot, sub_mul] using inter_mul_nonneg (sub_nonneg.2 l) (.of h)

theorem dot_mono_left (h : Nef ξ) (l : η ≤ ρ) : dot η ξ ≤ dot ρ ξ := by rw [dot_comm η, dot_comm ρ]; exact dot_mono h l
theorem dot_nonneg (h : Nef ξ) (h' : Nef η) : 0 ≤ dot ξ η := inter_mul_nonneg h.nonneg (.of h')

theorem Small.dot_le (t : Small 𝓕 ε T) (h : Nef ξ) : dot ξ (𝓕.cls T) ≤ ε * dot ξ 𝓕.rulings := by simpa using dot_mono h t.le

theorem deg_le_dot (d : Fintype.card ι = 2) (x : 𝓕.Rational X) (i) : 𝓕.deg X i ≤ dot 𝓕.rulings (𝓕.cls X) := by
  classical
  obtain ⟨j, e⟩ := Finset.card_eq_one.1 (show ({i}ᶜ : Finset ι).card = 1 by simp [Finset.card_compl, d])
  rw [← degree_cls x, degree_apply, e, Finset.prod_singleton, dot_comm]
  exact dot_mono (.cls X) (Finset.single_le_sum (fun i _ => (𝓕.nef_ruling i).nonneg) (Finset.mem_univ j))

theorem dot_deficit (d : Fintype.card ι = 2) (x : 𝓕.Rational X) (h : Nef ξ) (v : 𝓕.vol ξ = r ^ 2) (r0 : 0 < r) (b0 : 0 < β) (b1 : β ≤ 1) :
    β * (2 * r ^ 2 - dot ξ (𝓕.cls X)) ≤ 2 * ((β * r) ^ 2 - 𝓕.hull X ((β * r) ^ 2)) + (r ^ 2 - 𝓕.hull X (r ^ 2)) := by
  have D : 0 < β * (1 + β) * r := by positivity
  have b := bogomolov (s := .univ) (c := ![(β * (1 + β) * r)⁻¹, (β * (1 + β) * r)⁻¹ * β]) (Λ := ![(β * r) ^ 2, r ^ 2]) x
    (fun j _ => by fin_cases j <;> constructor <;> dsimp <;> positivity) fun s s0 => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, d]
      rw [mul_assoc _ β, ← mul_add, inv_mul_le_iff₀ D]
      obtain l | l := le_total s (β * r)
      · nlinarith [min_le_left (s ^ 2) ((β * r) ^ 2), min_le_left (s ^ 2) (r ^ 2), mul_nonneg s0 (sub_nonneg.2 l)]
      have := min_le_right (s ^ 2) ((β * r) ^ 2)
      obtain m | m := le_total s r
      · nlinarith [min_le_left (s ^ 2) (r ^ 2), mul_nonneg (sub_nonneg.2 m) (sub_nonneg.2 l)]
      · nlinarith [min_le_right (s ^ 2) (r ^ 2), mul_le_mul_of_nonneg_left m D.le]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, d] at b
  rw [mul_assoc _ β, ← mul_add, volume_eq_vol (.cls X), vol_eq d] at b
  have t : dot ξ ξ * dot (𝓕.cls X) (𝓕.cls X) ≤ dot ξ (𝓕.cls X) ^ 2 := by simpa [d, dot, sq] using teissier_inequality h (.cls X)
  have h₁ := price_hull_le_parameter₂ x.over (sq_nonneg (β * r))
  have h₂ := price_hull_le_parameter₂ x.over (sq_nonneg r)
  generalize 𝓕.hull X ((β * r) ^ 2) = p, 𝓕.hull X (r ^ 2) = q at *
  obtain ⟨s, e⟩ : ∃ s, p + β * q = β * (1 + β) * r * s := ⟨_, (mul_div_cancel₀ _ D.ne').symm⟩
  rw [e, inv_mul_cancel_left₀ D.ne'] at b
  rw [show dot ξ ξ = 2 * r ^ 2 by linarith [vol_eq d ξ]] at t
  have : 2 * r * s ≤ dot ξ (𝓕.cls X) := le_of_sq_le_sq (by nlinarith [sq_nonneg r]) (dot_nonneg h (.cls X))
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 + β by positivity)
  linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ β * (1 + β) by positivity), mul_nonneg b0.le (sub_nonneg.2 h₁),
    mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h₂)]

theorem incl_mono {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Y : Sys Ω} (h : Sys.Incl k δ X Y) (l : δ ≤ ε) : Sys.Incl k ε X Y := by
  obtain ⟨Q, N, A, N', A', a, b, c, d, e, f, g⟩ := h
  have := mul_le_mul_of_nonneg_right l Y.rank_nonneg
  exact ⟨Q, N, A, N', A', a, b, c, d, e, f.trans this, g.trans this⟩

theorem dot_le_of_near (d : Fintype.card ι = 2) (nef : Nef ξ) (c0 : 0 < c) (ample : c • 𝓕.rulings ≤ ξ) (z : 𝓕.Over Z)
    (h : ∀ ε > 0, ∃ M R, 𝓕.Over M ∧ 𝓕.Rational R ∧ (∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) ε (M n * Z n) (R n)) ∧ dot ξ (𝓕.cls R) ≤ q) :
    𝓕.Rational Z ∧ dot ξ (𝓕.cls Z) ≤ q := by
  choose M R m r i l using fun j : ℕ => h (1 / (j + 1)) (by positivity)
  have deg (j i) : 𝓕.deg (R j) i ≤ q / c := (deg_le_dot d (r j) i).trans <| (le_div_iff₀' c0).2 <| by
    simpa using (dot_mono_left (.cls (R j)) ample).trans (l j)
  have key (t : ℝ) (t0 : 0 ≤ t) : 𝓕.Rational Z ∧ t * dot ξ (𝓕.cls Z) ≤ t * q + (q / c) ^ 2 := by
    obtain ⟨L, x, e⟩ := (nef.smul t0).exists_cls
    have vol {R} (r : 𝓕.Rational R) : 𝓕.vol (𝓕.cls (R * L)) = 𝓕.vol (t • ξ) + t * dot ξ (𝓕.cls R) + 𝓕.vol (𝓕.cls R) := by
      simp [cls_mul r x, e, vol_eq d, dot_comm _ ξ]; ring
    have one : (𝓕.scale fun _ => 1) = 𝓕 := 𝓕.scale_one
    have := vol_diagonal (𝓕 := 𝓕) (X := fun j => R j * L) (u := fun _ _ => 1) (a := fun i => q / c + 𝓕.deg L i)
      (v := 𝓕.vol (t • ξ) + t * q + (q / c) ^ 2) <| .of_forall fun j => by
        rw [one, vol (r j)]
        refine ⟨(r j).mul x, fun i => by linarith [deg_mul (r j) x i, deg j i], add_le_add (by gcongr; exact l j) ((Nef.cls _).vol_le.trans ?_)⟩
        simp only [degree_cls (r j)]
        calc _ ≤ ∏ _ : ι, q / c := by gcongr with i; exacts [fun i _ => deg_nonneg _ i, deg j i]
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, d]
    rw [one] at this
    obtain ⟨k, ⟨y, -, v⟩, s, top⟩ := (this.and <| (slow_of_eventually (.of_forall fun j => (m j).and ((r j).over.and (i j)))).and slow_tendsto).exists
    have o : 𝓕.Over fun n => M (k n) n := s.mono fun _ h => h.1
    have y : 𝓕.Rational fun n => R (k n) n := Rational.of_mul (Y := L) y (s.mono fun _ h => h.2.1) x.over
    have i : 𝓕.Incl (Z * fun n => M (k n) n) fun n => R (k n) n := fun ε e => by
      filter_upwards [s, ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top).eventually_le_const e] with n s e
      rw [mul_comm]; exact incl_mono s.2.2 e
    have i := (incl_mul z o).trans i z (z.mul o) y.over
    have v := (vol y).ge.trans v
    exact ⟨i.rational z y, by
      linarith [mul_le_mul_of_nonneg_left (dot_mono nef (i.cls_le z y)) t0, (volume_nonneg (.cls _)).trans (volume_eq_vol (𝓕 := 𝓕) (.cls fun n => R (k n) n)).le]⟩
  refine ⟨(key 0 le_rfl).1, not_lt.1 fun n => ?_⟩
  obtain ⟨t, lt⟩ := exists_nat_gt ((q / c) ^ 2 / (dot ξ (𝓕.cls Z) - q))
  linarith [(div_lt_iff₀ (sub_pos.2 n)).1 lt, (key t t.cast_nonneg).2]

end
end Maass.Varieties.Growth
