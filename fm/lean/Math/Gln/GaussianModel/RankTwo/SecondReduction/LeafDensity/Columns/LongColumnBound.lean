import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.ColumnCoordinate
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.TranslateLaws
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LevelLine
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.BezoutForPolynomials

noncomputable section
namespace RankTwoForms.Integers.Dense.Columns
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter MeasureTheory Finset
open ValuedField hiding move
open scoped MatrixGroups Topology Classical

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ : Levels W} {A A' : F.Pt → F.K.Sub Unit} {σ Θ v : ℝ}
  {M n r K : ℕ} {l : F.I → ℝ}

theorem mul_len_le {C : Slope F → F.K.Sub Unit} (o : ∀ c, On Λ.sitesᶜ (C c)) (rank : ∀ c, rk (C c) = 1 - σ) (p : 0 < Θ) (big : 4 ≤ n) {S : Finset _}
    (s : (S : Set (Slope F)).Pairwise Slope.Apart) (card : #S = n) {a : Slope F} {T : Finset _} (d : ∀ b ∈ T, a.Apart b) :
    n * (total Λ l n Θ (3 / 4) C (S ∪ {a}) - total Λ l n Θ (3 / 4) C S) ≤
      7 * (total Λ l n Θ 1 C (S ∪ T) - σ * Θ) + n * (total Λ l n Θ 1 C (T ∪ {a}) - total Λ l n Θ 1 C T) := by
  have : NeZero n := ⟨by omega⟩
  have pos : (0 : ℝ) < n := by positivity
  have full : Θ * σ ≤ total Λ l n Θ 1 C S := by
    have := (line F Λ l n).le_size p.le (by simpa using o) rank (by simpa using s) (by simp [card])
    rw [card] at this; simpa [pos] using this
  have := ((line F Λ l n).graded Θ S id C {()} (fun a _ => C a) (Class.top _) (by simpa using o) (by simpa using o)).mul_le
    (a := a) (T := T) (n := n - n / 4) (k := n / 4) (by simpa using d) (by simp; omega)
  simp only [Nat.sub_add_cancel (Nat.div_le_self ..), line_P, line_E, div_self pos.ne', inf_top_eq, inf_singleton, id] at this
  have key : (n / 4 : ℕ) * (total Λ l n Θ (3 / 4) C (S ∪ {a}) - total Λ l n Θ (3 / 4) C S) ≤
      (total Λ l n Θ 1 C (S ∪ T) - total Λ l n Θ 1 C S) + (n / 4 : ℕ) * (total Λ l n Θ 1 C (T ∪ {a}) - total Λ l n Θ 1 C T) := by
    simp only [total_union, van, inf_singleton]
    refine le_trans (mul_le_mul_of_nonneg_left (len_mono_left (inf_le_inf_right _ (lat_mono (polys_mono F Λ l ?_))) _) (by simp))
      (this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (len_mono_left (inf_le_inf_right _ inf_le_left) _) (by simp))))
    rw [div_le_div_iff₀ (by simp) pos]; norm_cast; omega
  have z : 0 ≤ total Λ l n Θ 1 C (S ∪ T) - total Λ l n Θ 1 C S := total_union.ge.trans' (len_nonneg ..)
  have k : (n : ℝ) ≤ 7 * (n / 4 : ℕ) := by norm_cast; omega
  have k' : (0 : ℝ) < (n / 4 : ℕ) := by linarith
  exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_left key pos.le, mul_le_mul_of_nonneg_right k z, mul_le_mul_of_nonneg_left full k'.le]) k'

@[simp] theorem mem_firsts {c} : c ∈ firsts F K ↔ ∃ j < K, (.ofNat fun _ => j) = c := by simp [firsts, Fin.exists_iff]

@[simp] theorem firsts_zero : firsts F 0 = ∅ := by ext; simp

@[simp] theorem points_zero (y : Fin 0 → F.I → ℕ) : points K y = firsts F K := by simp [points, lifted]

variable (F) in
def others (K : ℕ) : Finset (Slope F) := sampled fun (j : Fin K) _ => j + 1

@[simp] theorem mem_others {c} : c ∈ others F K ↔ ∃ j < K, (.ofNat fun _ => j + 1) = c := by simp [others, Fin.exists_iff]

theorem firsts_succ : firsts F (K + 1) = others F K ∪ {.ofNat fun _ => 0} := by
  ext; rw [mem_firsts, Nat.exists_lt_succ_left]; simp [eq_comm]

theorem total_others (h : IsPlain Λ.sites A σ) (p : 0 < Θ) (B) :
    total Λ l n Θ 1 (onColumn A B) (others F K) = total Λ l n Θ 1 (onColumn A (B * slide 1)) (firsts F K) := by
  simp only [others, firsts, sampled, total_image]
  refine (lenAt_moebius (y := fun j : Fin K => .ofNat fun _ => j) (fun _ => !![1, -1; 0, 1]) (by simp) (by simp) p.le (by simp) fun _ => h.off _).trans ?_
  simp [onColumn, mul_assoc, ← slide_add, add_comm]

theorem onRow_whole (h : IsKernel A) (g k) : onRow A g (whole k) = A fun i => (g * fricke, -(intEmb (F.p i).gen * (whole k).val i)) :=
  h.congr <| .of_forall fun i => ⟨.upper (-((F.p i).gen * k i)), by
    have : (slide (k i : Adele) : G) * fricke = fricke * upper (-toAdele (k i)) := by rw [fricke_mul_upper, neg_neg]
    simp [mul_assoc, dil_mul_upper, this, ← mul_assoc (F.p i).leg⁻¹.val], by simp⟩

theorem spread_lifted {y : Fin n → F.I → ℕ} (s : Spread ∅ y) : letI S := lifted (F := F) fun j i => y j i
    (S : Set (Slope F)).Pairwise Slope.Apart ∧ #S = n := by
  have : Pairwise (Slope.Apart.onFun fun j => whole fun i => short (F.p i) (y j i)) := by simpa [Function.onFun.eq_unfold, Slope.Apart] using s.distinct
  exact ⟨by simpa [lifted] using this.range_pairwise, (card_image_of_injective _ (Function.injective_iff_pairwise_ne.2 (this.mono fun _ _ h => h.ne))).trans (by simp)⟩

variable (h : IsPlain Λ.sites A σ) (h' : IsPlain Λ.sites A' σ) (mirror : Mirrors Λ A A')
include h h' mirror

theorem small_zero (p : 0 < Θ) (m : 0 < M) (o : 0 < n) {δ} (big : Θ < K * δ) (γ) : Small δ fun g =>
    total Λ (high F M) n Θ 1 (onColumn A (g * ofInt γ)) (firsts F (K + 1)) - total Λ (high F M) n Θ 1 (onColumn A (g * ofInt γ)) (others F K) := by
  let u (j γ g) := total Λ (low F M) n Θ 1 (onRow A' (g * ofInt γ)) (firsts F j)
  let ρ (j g) := total Λ (high F M) n Θ 1 (onColumn A (g * ofInt γ)) (firsts F (j + 1)) - total Λ (high F M) n Θ 1 (onColumn A (g * ofInt γ)) (others F j)
  have e (j g) : ρ j g = u (j + 1) γ g - u j (γ * .slide 1) g := by
    have (j : ℕ) (B : G) := mirror.same ⟨M, m⟩ ⟨n, o⟩ 1 j 0 B (by simp) Θ p
    simp at this; simp [ρ, u, total_others h p, this, mul_assoc]
  have c (j γ) : Continuous (u j γ) := (continuous_total h'.toIsKernel p).comp (continuous_mul_const _)
  have i (R j γ) : Integrable (u j γ) (boxLaw 0 R 1) := (bdd_total p ..).integrable (c ..).aestronglyMeasurable
  have le (g) : K * ρ K g ≤ Θ + ∑ j ∈ range K, (u j γ g - u j (γ * .slide 1) g) := by
    have := card_nsmul_le_sum (range K) (ρ · g) (ρ K g) fun j m => by
      simp only [ρ, firsts_succ, total_union]
      exact len_mono_left (inf_le_inf_left _ (inf_mono (fun _ h => mem_others.2 ((mem_others.1 h).imp fun _ => .imp_left (·.trans (mem_range.1 m)))))) _
        (Grid.within_inf (inf_le_left.trans inf_le_right))
    have s := sum_range_sub (u · γ g) K
    simp only [e, sum_sub_distrib, card_range, nsmul_eq_mul] at *
    linarith [show u K γ g ≤ Θ from (total_mem p).2, show 0 ≤ u 0 γ g from (total_mem p).1]
  have t := tendsto_finsetSum (range K) fun j _ => (mirror.forget M n j γ Θ p).sub (mirror.forget M n j (γ * .slide 1) Θ p)
  simp only [sub_sub_sub_cancel_right, sub_self, sum_const_zero] at t
  change Small δ (ρ K)
  refine ⟨funext (e K) ▸ ((c ..).sub (c ..)).measurable, (bdd_total p ..).sub (bdd_total p ..), fun g => by simpa only [ρ, firsts_succ, total_union] using len_nonneg .., ?_⟩
  filter_upwards [t.eventually_lt_const (sub_pos.2 big), eventually_gt_atTop 0] with R t r
  have := isProbability_box (c := 0) r one_pos
  have s (j) : Integrable (fun g => u j γ g - u j (γ * .slide 1) g) _ := (i R ..).sub (i ..)
  have s' := integrable_finsetSum (range K) fun j _ => s j
  have := integral_mono (f := fun g => K * ρ K g) (by simp only [e]; exact ((i R ..).sub (i ..)).const_mul _) ((integrable_const Θ).add s') le
  simp only [Pi.add_apply, integral_const_mul, integral_add (integrable_const Θ) s', integral_finsetSum _ fun j _ => s j, integral_sub (i ..) (i ..)] at this
  exact (lt_of_mul_lt_mul_left (by simp only [integral_const, probReal_univ, one_smul, u] at this; linarith) K.cast_nonneg).le

theorem Mirrors.longColumns : LongColumns Λ A σ := fun k Θ p δ d => by
  let γ : IntMat := .slide (k : FldInt) * .fricke
  obtain ⟨D, pos, law⟩ := integral_mul_le (ofInt γ)
  obtain ⟨C, c⟩ := exists_lt_nsmul (half_pos d) Θ
  have η : 0 < δ / 14 / D := by positivity
  filter_upwards [h'.leaf_bezout (C + 2) p η, eventually_gt_atTop 0] with M bezout m
  filter_upwards [bezout, eventually_ge_atTop 4] with n ⟨e, cont, bdd, nonneg, leaf, bezout⟩ big
  have o : 0 < n := by omega
  obtain ⟨a, b, z, s⟩ := small_zero h h' mirror p m o (K := C * n) (δ := δ / 2 / n) (c.trans_eq (by simp; field_simp)) γ
  have a' : Measurable fun g => e (g * ofInt γ) := by fun_prop
  refine ⟨_, ⟨(a'.const_mul 7).fun_add (a.const_mul n), ((Bdd.const _).mul (bdd.comp _)).add ((Bdd.const _).mul b),
    fun g => add_nonneg (mul_nonneg (by simp) (nonneg _)) (mul_nonneg (by simp) (z g)), ?_⟩, fun g x y => ?_⟩
  · filter_upwards [s, law e _ η cont.measurable bdd nonneg leaf] with R s t
    grw [integral_add (((bdd.comp _).integrable a'.aestronglyMeasurable).const_mul _) ((b.integrable a.aestronglyMeasurable).const_mul _),
      integral_const_mul, integral_const_mul, s, t]
    exact le_of_eq (by field_simp; ring)
  replace bezout (v : ℚ) (hv : (v : ℝ) ∈ Set.Icc 0 1) {K} (l : K ≤ C * n + 1) :
      (F.slope.pow n fun y => total Λ (high F M) n Θ v (onColumn A (g * ofInt γ)) (points K y)) ≤ σ * Θ * v + e (g * ofInt γ) := by
    refine (mirror.same ⟨M, m⟩ ⟨n, o⟩ v K n _ hv Θ p).trans_le (Weight.le_const _ (fun y => ?_) (bdd_total p ..))
    refine (congrArg (len _) (inf_congr rfl fun c m => ?_)).trans_le (bezout _ (points K y) id ((card_points y).trans (by nlinarith)) v hv)
    obtain ⟨k, rfl⟩ : ∃ k, whole k = c := by simp [points, lifted, ofNat_eq] at m; grind
    rw [onRow_whole h'.toIsKernel]; rfl
  have cross (v hv K l) := mean_cross (v := v) (r := n) (K := K) (γ := coord g * γ) h p m o hv (IntMat.mul_entry_ne (by simp [γ]; grind))
    (IntMat.mul_entry_ne (by simpa [γ] using x)) l (basis g)
  have row : ((coord g * γ) 0 0 / (coord g * γ) 1 0 : Fld) = rowOf g := by rw [IntMat.mul_entry_div]; simp [γ, rowOf, mul_div_mul_right]
  have column : ((coord g * γ) 0 1 / (coord g * γ) 1 1 : Fld) = columnOf g k := by rw [IntMat.mul_entry_div, ← neg_div_neg_eq]; simp [γ, columnOf, add_comm, mul_comm]
  simp only [row, column, map_mul, ← mul_assoc, basis_mul_coord] at cross
  have one := cross (3 / 4) (by norm_num) 1 le_rfl
  have zero (v hv) := cross v hv 0 (by simp)
  simp only [univ_eq_empty, image_empty, union_empty, univ_unique, image_singleton] at zero one
  constructor
  · have := bezout (1 / 2) (by norm_num) (Nat.zero_le _)
    push_cast at this
    rw [zero _ (by norm_num)]; linarith [mul_nonneg n.cast_nonneg (z g), nonneg (g * ofInt γ)]
  simp only [← total_union, Weight.map_sub, one, zero (3 / 4) (by norm_num)]
  have := (F.slope.pow n).mono_ae ((ae_spread ∅ n).mono fun y s => (mul_len_le (l := high F M) (C := onColumn A (g * ofInt γ))
    (a := .ofNat fun _ => 0) (T := others F (C * n)) (fun _ => h.off _) (fun _ => h.rk_eq _) p big (spread_lifted s).1 (spread_lifted s).2 fun b m => by
      obtain ⟨j, -, rfl⟩ := mem_others.1 m
      simpa [Slope.Apart, eq_comm] using eventually_cast_ne F (n := j + 1) (by omega))) (by fun_prop (disch := assumption)) (by fun_prop (disch := assumption))
  have le := ((F.slope.pow n).mono (f := fun y => total Λ (high F M) n Θ 1 (onColumn A (g * ofInt γ)) ((lifted fun j i => y j i) ∪ others F (C * n)))
    (fun y => by rw [Rat.cast_one, points, firsts_succ, ← union_assoc, ← sub_nonneg, total_union]; exact len_nonneg ..) (bdd_total p ..) (bdd_total p ..)).trans
    (bezout 1 (by simp) le_rfl)
  simp only [Weight.map_add, Weight.const_mul, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul, Rat.cast_one] at this le
  simp only [points, firsts_zero, firsts_succ, show others F 0 = ∅ by ext; simp, union_empty, empty_union]
  linarith

end RankTwoForms.Integers.Dense.Columns
