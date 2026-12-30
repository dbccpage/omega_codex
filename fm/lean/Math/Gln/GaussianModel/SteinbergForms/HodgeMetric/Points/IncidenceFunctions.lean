import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.IntegralVanishing
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Approximation

noncomputable section

namespace SteinbergForms.Cover.Points

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Filter Topology Matrix
open Leaf.Roots (log unity fn)
open scoped NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y : Set (Pt n)} {z : Pt n} {ε : ℝ≥0}

theorem coords_wall (z : Pt n) (k j) : coords z k j = z.wall k (Pi.single j 1) := by fin_cases k <;> rfl

theorem coords_form (o : log z.base ≠ 0) (k j) : coords z k j = ‖z.form k (Pi.single j 1)‖₊ := by
  rw [coords_wall, Shtuka.wall_eq o]; congr 2; ext i; simp [Pi.single_apply]

theorem incidence_iff (o : log z.base ≠ 0) (j) {c} (l : z.base.blur ≤ c) :
    ‖z.incidence j‖₊ ≤ c ↔ ‖∑ i, toC (z.period i) ^ ℓ ^ j * z.base.sharp (z.kernel i)‖₊ ≤ c := by
  choose π P using fun i => untilt_surjective (toC (z.period i))
  have h := Shtuka.isDual_kernel o
  have c₁ := onCircle_leg Roots.unity_ne; have c₂ := onCircle_leg h.ne
  have p (i) : ‖π i ^ ℓ ^ j‖₊ ≤ 1 := (nnnorm_pow ..).trans_le (pow_le_one' (Shtuka.tilt_le P i) _)
  have q (i) := Leads.lead h.ne (h.le i)
  rw [Shtuka.incidence_le_iff h P j l, c₂.le_iff (c₂.sum fun i => c₂.mul (.teich (p i)) (q i)) (le_trans (by simp [Roots.blur]) l),
    ← c₁.le_iff (c₁.sum fun i => c₁.mul (.teich (p i)) (.teich (q i).1)) (le_trans (by simp [Roots.blur]) l), Roots.leg_unity_eq]
  simp only [map_sum, map_mul, theta_teich, ← P, ← map_pow untilt]; rfl

theorem nn_le_congr {a b : ℂ_[ℓ]} {c} (h : ‖a - b‖₊ ≤ c) : ‖a‖₊ ≤ c ↔ ‖b‖₊ ≤ c :=
  ⟨fun k => by simpa using NormedField.valuation.map_sub_le k h, fun k => by simpa using NormedField.valuation.map_add_le h k⟩

theorem exists_lifts (h : Bounded Y) (i : Fin 2 → Fin n) (p : 0 < ε) : ∃ (v : Fin 2 → Pt n → Cl) (H : ℕ → Pt n → Cl),
    (∀ k, Analytic Y (v k)) ∧ (∀ j, Analytic Y (H j)) ∧ ∀ z ∈ Y, (∀ k, max ε ‖v k z‖₊ = max ε (coords z k 0 * z.factor k (i k))) ∧
      ((∀ k, ε ≤ z.factor k (i k)) → ∀ j, ∀ c ≥ z.base.blur, ‖H j z‖₊ / (z.factor 0 (i 0) ^ ℓ ^ j * z.factor 1 (i 1)) ≤ c ↔ ‖z.incidence j‖₊ ≤ c) := by
  choose A a e using fun l => h.approx_column 1 (i 1) (Pi.single l 1) p
  have L (l) : (·.log (i 0) l) ∈ analytic Y := (a 0).imp fun s _ => h.analytic_log s _ _
  refine ⟨![(·.log (i 0) 0), A 0], fun j => ∑ l, (fun z : Pt n => z.log (i 0) l) ^ ℓ ^ j * A l, Fin.forall_fin_two.2 ⟨L 0, a 0⟩,
    fun j => (analytic Y).sum_mem fun l _ => mul_mem (pow_mem (L l) _) (a l), fun z m => ?_⟩
  have o := h.log_ne m
  obtain ⟨N, -, α, r⟩ := z.period_spec
  have f : z.factor 0 (i 0) = ‖α (i 0)‖₊ := by
    simp [Shtuka.factor, Shtuka.column, Shtuka.side, Shtuka.mat, Roots.leg_unity, show ∀ i j, log (z.entry i j) = _ from r, ← NNReal.mul_finset_sup,
      ← Pi.nnnorm_def, show ‖z.period‖₊ = 1 from NNReal.eq N]
  refine ⟨Fin.forall_fin_two.2 ⟨by simp [f, r, coords_first, mul_comm], ?_⟩, fun b j c l => ?_⟩
  · simpa [coords_form o, ← Shtuka.leg_column o] using max_eq_of_near (Roots.blur_lt_one (Roots.ne_of_log o)) ((e 0 z m).trans_eq (by rw [Roots.nnnorm_sharp]))
  have b' (k) := (p.trans_le (b k)).ne'
  obtain ⟨d, u, v⟩ := Shtuka.exists_ratio o (b' 1)
  rw [incidence_iff o j l, nn_le_congr (b := d * toC (∑ l, z.period l ^ ℓ ^ j * A l z))]
  · have := f ▸ b' 0
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, r, mul_pow, mul_assoc, ← Finset.mul_sum, nnnorm_mul, nnnorm_pow, nnnorm_toC, u, f]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ this), div_eq_inv_mul]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, map_mul, map_pow, mul_left_comm d, ← mul_sub]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun t _ => (nnnorm_mul ..).trans_le (mul_le_of_le_one_of_le
    (by simpa using pow_le_one' (z.nnnorm_period_le t) _) (le_trans ?_ l))
  have F : z.form 1 (Pi.single t 1) = z.base.sharp (z.kernel t) := by simp [Shtuka.form, Shtuka.side, Shtuka.vector]
  have F1 : ‖z.form 1 (Pi.single t 1)‖₊ ≤ 1 := by simpa [F] using (Shtuka.isDual_kernel o).le t
  refine (nn_le_congr ?_).2 ((v (Pi.single t 1)).trans (mul_le_of_le_one_right' F1))
  grw [F, sub_sub_sub_cancel_left, ← mul_sub, nnnorm_mul, e t z m, Shtuka.leg_column o, F1, one_mul, max_eq_right (b 1), u, mul_comm, mul_inv_cancel_right₀ (b' 1)]

theorem exists_charts (h : Bounded Y) : ∃ η > 0, ∀ ε > 0, ∃ (v : (Fin 2 → Fin n) → Pt n → Cl) (F : _ → ℕ → Pt n → Cl),
    (∀ z ∈ Y, ∃ i, η * ∏ k, coords z k 0 ≤ max ε ‖v i z‖₊) ∧ ∀ i, Analytic Y (v i) ∧ (∀ j, Analytic {z ∈ Y | ε ≤ ‖v i z‖₊} (F i j)) ∧
      ∀ z ∈ Y, ε ≤ ‖v i z‖₊ → ‖v i z‖₊ ≤ 1 ∧ (∀ k, ε ≤ coords z k 0) ∧
        ∀ j, ∀ c ≥ z.base.blur, ‖F i j z‖₊ * (coords z 0 0 ^ ℓ ^ j * coords z 1 0) ≤ c ↔ ‖z.incidence j‖₊ ≤ c := by
  obtain ⟨C, C0, up⟩ := (Gens.finsetSup (s := .univ) fun (p : Fin 2 × Fin n) _ => h.gens_factor p.1 p.2).exists_le
  obtain ⟨q, -, κ1⟩ := exists_negPower_between (inv_pos.2 C0)
  replace up {z} (m : z ∈ Y) (k i) : pw q * z.factor k i ≤ 1 := by
    grw [κ1, Finset.sup_le_iff.1 (up z m) (k, i) (by simp), inv_mul_le_one]
  have co {z} (m : z ∈ Y) (k) : coords z k 0 ≤ 1 := by simpa [coords_form (h.log_ne m), Shtuka.form] using Shtuka.leg_vector_le (h.log_ne m) k 0
  choose c c0 lo using h.le_factor
  refine ⟨∏ k, pw q * c k, by simp [c0], fun ε p => ?_⟩
  obtain ⟨δ, δ0, δ1⟩ := exists_pos_mul_lt (lt_min p one_pos) (pw q)
  rw [lt_min_iff] at δ1
  choose v H a b e using fun i => exists_lifts h i δ0
  have one {f : Fin 2 → ℝ≥0} (l : ∀ k, f k ≤ 1) (k) : ∏ k, f k ≤ f k := by
    simpa using Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ {k}) fun k _ _ => l k
  have w1 {z} (m : z ∈ Y) (k i) : pw q * (coords z k 0 * z.factor k i) ≤ coords z k 0 := by grw [mul_left_comm, up m, mul_one]
  have v1 {z} (m : z ∈ Y) (i k) : pw q * ‖v i k z‖₊ ≤ 1 := by
    grw [le_max_right δ ‖v i k z‖₊, (e i z m).1, mul_max, δ1.2, w1 m, co m, max_self]
  have big {f : Fin 2 → ℝ≥0} (l : ∀ k, pw q * f k ≤ 1) (u : ε ≤ ∏ k, pw q * f k) (k) : δ < f k := lt_of_mul_lt_mul_left' (δ1.1.trans_le (u.trans (one l k)))
  have eq {z} (m : z ∈ Y) {i} (u : ε ≤ ∏ k, pw q * ‖v i k z‖₊) (k) : ‖v i k z‖₊ = coords z k 0 * z.factor k (i k) := by
    have := big (v1 m i) u k; have := (e i z m).1 k; order
  have N (i z) : ‖(∏ k, scalar q • v i k) z‖₊ = ∏ k, pw q * ‖v i k z‖₊ := by rw [Finset.prod_apply, nnnorm_prod]; simp
  refine ⟨fun i => ∏ k, scalar q • v i k, fun i j => H i j * ((v i 0)⁻¹ ^ ℓ ^ j * (v i 1)⁻¹), fun z m => ?_,
    fun i => ⟨(analytic Y).prod_mem fun k _ => (analytic Y).smul_mem (a i k) _, fun j => ?_, fun z m => ?_⟩⟩ <;> simp only [N]
  · choose i l using fun k => lo k z m
    refine ⟨i, le_trans (b := ∏ k, pw q * (coords z k 0 * z.factor k (i k))) ?_ (le_max_iff.2 ((le_total ..).imp_right fun u => ?_))⟩
    · rw [← Finset.prod_mul_distrib]; exact Finset.prod_le_prod fun k _ => by grw [l, mul_assoc, mul_comm (coords ..)]
    gcongr with k
    have := big (fun k => (w1 m k _).trans (co m k)) u k; have := (e i z m).1 k; order
  · have I (k) : (v i k)⁻¹ ∈ analytic {z ∈ Y | ε ≤ ∏ k, pw q * ‖v i k z‖₊} :=
      (a i k).imp fun _ h => (h.subset (Set.sep_subset ..)).inv δ0 fun z m => (big (v1 m.1 i) m.2 k).le
    exact (analytic _).mul_mem ((b i j).imp fun _ h => h.subset (Set.sep_subset ..)) (mul_mem (pow_mem (I 0) _) (I 1))
  refine fun u => ⟨Finset.prod_le_one fun k _ => v1 m i k, fun k => by grw [u, one (v1 m i) k, eq m u, w1 m], fun j c l => ?_⟩
  have B (k) := eq m u k ▸ big (v1 m i) u k
  rw [← (e i z m).2 (fun k => by grw [B k, co m, one_mul]) j c l]
  obtain ⟨_, _⟩ := mul_ne_zero_iff.1 (B 0).ne_bot
  obtain ⟨_, _⟩ := mul_ne_zero_iff.1 (B 1).ne_bot
  convert Iff.rfl using 2
  simp [eq m u, mul_pow]; field_simp

theorem exists_cut {ι : Type} [Finite ι] {u : ι → Pt n → Cl} {v F : Pt n → Cl} {e : Cl} {B : Pt n → ℝ} {U : Set (Pt n)} (h : Affinoid Y) (e0 : e ≠ 0)
    (a : ∀ i Y, Analytic Y (u i)) (b : Analytic Y v) (f : Analytic {z ∈ Y | ‖e‖₊ ≤ ‖v z‖₊} F) (B0 : 0 ≤ B) (l : ∀ z ∈ U, (∀ i, ‖u i z‖₊ ≤ 1) → z ∈ Y) :
    let S := {z ∈ {z ∈ Y | ‖e‖₊ ≤ ‖v z‖₊} | ∀ i, ‖u i z‖₊ ≤ 1}
    (∀ z ∈ S, ‖v z‖₊ ≤ ‖e‖₊ ∨ (∃ i, 1 ≤ ‖u i z‖₊) → ‖F z‖ ≤ B z) → (∃ s : Stage, S.indicator F ∈ s.fns n) ∧ ∀ Ω, Affinoid Ω → Ω ⊆ U →
      ∃ t : Finset (Set (Pt n)), Ω ⊆ ⋃₀ t ∧ ∀ V ∈ t, Affinoid V ∧ (Analytic V (S.indicator F) ∨ ∀ z ∈ V, ‖S.indicator F z‖ ≤ B z) := by
  classical
  intro S small
  have const (Y : Set (Pt n)) (c : Cl) : Analytic Y fun _ => c := (analytic Y).algebraMap_mem c
  have ge {Y} (h : Affinoid Y) {v : Pt n → Cl} (b : Analytic Y v) {e : Cl} (e0 : e ≠ 0) : Affinoid {z ∈ Y | ‖e‖₊ ≤ ‖v z‖₊} := by
    simpa using h.sep b (fun _ : Unit => const Y e) (nnnorm_pos.2 e0) fun _ _ h => h ()
  have s : Affinoid S := by simpa only [nnnorm_one] using (ge h b e0).sep (const _ 1) (a · _) one_pos (by simp)
  obtain ⟨t, f⟩ := f
  replace f := f.subset (V := S) (Set.sep_subset ..)
  obtain ⟨t', fix, le⟩ := (s.fixes.and (eventually_ge_atTop t)).exists
  replace small (z) (k : ‖v z‖₊ ≤ ‖e‖₊ ∨ ∃ i, 1 ≤ ‖u i z‖₊) : ‖S.indicator F z‖ ≤ B z := by by_cases m : z ∈ S; exacts [by simpa [m] using small z m k, by simpa [m] using B0 z]
  have := Fintype.ofFinite ι
  refine ⟨⟨_, (f.mono le).indicator_mem fix⟩, fun Ω o m =>
    ⟨insert S (insert {z ∈ Y | ‖v z‖₊ ≤ ‖e‖₊} (Finset.univ.image fun i => {z ∈ Ω | 1 ≤ ‖u i z‖₊})), fun z i => ?_, ?_⟩⟩
  · by_cases! k : ∀ i, ‖u i z‖₊ ≤ 1
    · obtain w | w := le_total ‖e‖₊ ‖v z‖₊
      exacts [⟨S, by simp, ⟨l z (m i) k, w⟩, k⟩, ⟨{z ∈ Y | ‖v z‖₊ ≤ ‖e‖₊}, by simp, l z (m i) k, w⟩]
    exact k.elim fun j k => ⟨{z ∈ Ω | 1 ≤ ‖u j z‖₊}, by simp, i, k.le⟩
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
  exact ⟨⟨s, .inl ⟨t, f.congr Set.eqOn_indicator.symm⟩⟩, ⟨by simpa using h.sep (const Y e) (fun _ : Unit => b) (nnnorm_pos.2 e0) (by simp),
    .inr fun z m => small z (.inl m.2)⟩, fun i _ => ⟨by simpa using ge o (a i _) one_ne_zero, .inr fun z m => small z (.inr ⟨i, m.2⟩)⟩⟩

theorem exists_over (h : Bounded Y) {y} {q : ℚ} (l : ∀ z ∈ Y, ‖z.base - y‖₊ ≤ pw q) : ∃ V, Affinoid V ∧ Y ⊆ V ∧ ∀ z ∈ V, ‖z.base - y‖₊ ≤ pw q := by
  obtain ⟨V, a, s⟩ := h.exists_affinoid
  obtain ⟨r, r1, g⟩ := a.bounded.leading_tilt y
  obtain ⟨g, b, e⟩ := g _ (negPower_pos q)
  replace e (z) (m : z ∈ V) : ‖g z‖₊ ≤ pw q ↔ ‖z.base - y‖₊ ≤ pw q := by simpa using congr($(max_eq_of_near r1 (e z m)) ≤ pw q)
  exact ⟨_, a.sep ((analytic V).algebraMap_mem (scalar q)) (fun _ : Unit => b) (negPower_pos q) (by simp),
    fun z m => ⟨s m, by simpa [e z (s m)] using l z m⟩, fun z m => by simpa [e z m.1] using m.2⟩

end SteinbergForms.Cover.Points
