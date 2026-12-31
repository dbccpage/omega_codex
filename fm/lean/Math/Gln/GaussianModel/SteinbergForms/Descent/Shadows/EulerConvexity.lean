import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Uniform

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Real Finset Weight Shadow Filter Topology Kernel

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {I I' : Type} [DecidableEq I] [Fintype I]
  [DecidableEq I'] [Fintype I'] {w w' : Weight I} {G G' : Cx Ω (Finset I)} {P : Class Ω} {Z : Set Site} {ε : ℝ} {J S₀ : Finset I}

namespace Shadow.Nice

theorem null_table (T : Table I) {x : ℕ → I → ℝ} {u} (t : Tendsto x atTop (𝓝 u)) : Null fun i n => T.h n (x i) - T.h n u := fun ε e => by
  filter_upwards [t.eventually (eventually_imp_distrib_left.2 T.eventually_deg_eq), Metric.tendsto_nhds.1 ((T.affine.continuous.tendsto u).comp t).abs ε e] with i d l F
  rw [sum_congr rfl (g := fun n => if T.deg (x i) = n then dist |T.p (x i)| |T.p u| else 0) fun n _ => by simp only [Table.h, Real.dist_eq]; clear * - d; grind, sum_ite_eq]
  split; exacts [l.le, e.le]

theorem tendsto_alternating {f : ℕ → ℤ → ℝ} {g : ℤ → ℝ} (h : Null fun i n => f i n - g n) (a : ∀ i, (f i).support.Finite) (b : g.support.Finite) :
    Tendsto (fun i => ∑ᶠ k : ℕ, (-1) ^ k * f i (-1 - k)) atTop (𝓝 (∑ᶠ k : ℕ, (-1) ^ k * g (-1 - k))) := by
  have j : Function.Injective fun k : ℕ => (-1 - k : ℤ) := fun _ _ => by simp
  have s {g : ℤ → ℝ} (b : g.support.Finite) : (fun k : ℕ => (-1) ^ k * g (-1 - k)).support.Finite := (b.preimage j.injOn).subset fun _ => right_ne_zero_of_mul
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (h ε e).mono fun i h => ?_
  classical
  rw [Metric.mem_closedBall, Real.dist_eq, ← finsum_sub_distrib (s (a i)) (s b), finsum_def]; split
  · exact (abs_sum_le_sum_abs ..).trans ((show ∀ F : Finset ℕ, ∑ k ∈ F, |(-1) ^ k * f i (-1 - k) - (-1) ^ k * g (-1 - k)| ≤ ε from
      fun F => by simpa [← mul_sub] using h (F.map ⟨_, j⟩)) _)
  · simpa using e.le

end Shadow.Nice

theorem CoinSiteAssignment.χ_convex {C : CoinSiteAssignment Ω I} (s : w.IsStable) (g : G.In C.cls) {a b c : ℝ} (p : a ≤ b) (q : b ≤ c) (l : c < a + π) :
    sin (c - a) * C.χ w b G ≤ sin (c - b) * C.χ w a G + sin (b - a) * C.χ w c G := by
  obtain ⟨θ, a, b, c, rfl, rfl, rfl⟩ : ∃ θ x y z, θ + arctan x = a ∧ θ + arctan y = b ∧ θ + arctan z = c :=
    ⟨(a + c) / 2, tan (a - (a + c) / 2), tan (b - (a + c) / 2), tan (c - (a + c) / 2), by refine ⟨?_, ?_, ?_⟩ <;> rw [arctan_tan] <;> linarith⟩
  rw [add_le_add_iff_left, arctan_le_arctan_iff] at p q
  obtain ⟨R, r, o⟩ := Nice.exists_sites G
  have s' := s.turn 0 (inv_pos.2 (C.unit_pos univ)).le
  obtain ⟨T, t, e⟩ := s'.exists_pencil Ω univ θ
  choose v D so _ ne d using fun m => (eventually_near C t (L := .univ) (fun u u' e => by simp [funext (e · trivial)]) some univ m).exists.imp fun _ h => h R r
  have V : Tendsto v atTop atTop := tendsto_atTop_mono (ne · |>.lt.le) tendsto_id
  obtain ⟨M, m⟩ := Finite.exists_le fun S => |T.p (vertex S)|
  have N := natural_of_near ne tendsto_id fun _ => m
  let j (x : ℝ) (i) : Option I → ℤ := Function.update 0 none ⌊x * v i⌋
  have X (x) : Tendsto (fun i => pos (v i) (j x i)) atTop (𝓝 (·.elim x 0)) := tendsto_pi_nhds.2 <| by
    rintro (_ | l) <;> simp [j, pos]; exact (Seq.to_floor x).comp V
  have L (x) : Tendsto (fun i => ((value ((D i).test univ) G).twist (j x i)).below 0 ∅) atTop (𝓝 (√(1 + x ^ 2) * C.χ w (θ + arctan x) G)) := by
    have r := (X x).norm.eventually_le_const (lt_add_one _)
    have z := sqrt_nonneg (1 + x ^ 2)
    have A : Approx (fun _ => C) (fun _ => w.turn √(1 + x ^ 2) 0) (fun _ => θ + arctan x) D 1 univ (j x) ∅ := by
      refine ⟨fun _ => rfl, fun _ => s.turn 0 z, (Finite.exists_le _).imp fun _ h _ => h, ⟨_, so⟩, N, ⟨_, r.mono fun i => ((ne i).window (by positivity)).2⟩, by simp,
        fun S => ((null_of_near (S₀ := ∅) ne tendsto_id so r S).add (((Nice.null_table T ((X x).sub_const (∑ k ∈ univ \ S, Pi.single (some k) 1))).shift
          #(univ \ S)).mul (C.unit (univ \ S)))).congr fun i n => ?_⟩
      rw [show (fun l : Option I => l.elim x 0) - ∑ k ∈ univ \ S, Pi.single (some k) 1 = (·.elim x (vertex S)) by
          ext (_ | l) <;> simp [vertex, Pi.single_apply]; split <;> simp,
        Nice.h_add_eq_mul_bump (mul_nonneg z (Nice.weight_nonneg s' S)) ((e S S.subset_univ x).imp_left fun h => by
          rw [h, ← sub_sub, sin_sub _ (arctan x), sin_arctan, cos_arctan]; field)]
      have := C.unit_pos (univ \ S)
      simp [CoinSiteAssignment.table, Weight.turn, sub_sub, show C.unit univ = C.unit (univ \ S) * C.unit S from (prod_sdiff S.subset_univ).symm]; field
    convert Nice.tendsto_alternating (Nice.null A (Nice.isIn_off g o <| d ·)) (fun _ => Cx.finite_h _ _) (CoinSiteAssignment.finite_rank (s.turn 0 z) g _) using 2
    · rfl
    · simp only [Nice.rank_turn s g z, CoinSiteAssignment.χ, mul_finsum, sub_zero, mul_left_comm]
  have F (x) := (Seq.to_floor x).comp V
  have H := ge_of_tendsto (b := 0) (((((F c).sub (F b)).mul (L a)).add (((F b).sub (F a)).mul (L c))).sub (((F c).sub (F a)).mul (L b))) <| by
    filter_upwards [N.exact (|a| + |c| + 1)] with i h
    have z : (1 : ℝ) ≤ v i := mod_cast Nat.zero_lt_of_lt (ne i).lt
    have t : (value ((D i).test univ) G).Triple 0 none ⌊a * v i⌋ ⌊b * v i⌋ ⌊c * v i⌋ := by
      refine ⟨Int.floor_mono (by grw [p]), Int.floor_mono (by grw [q]), fun n x y => exact_value (exact_test _ _ fun k u => h _ (fun l => ?_) _) _⟩
      have e (k) : ((D i).s k).width = Pi.single (some k) (v i : ℤ) := by obtain ⟨_, e⟩ := (so i).form k (mem_univ k); rw [e]; simp [(ne i).vol]
      rw [← List.sum_toFinset _ (u.nodup (nodup_toList _))]
      have := mul_nonneg (abs_nonneg a) (v i).cast_nonneg; have := mul_nonneg (abs_nonneg c) (v i).cast_nonneg
      rcases l with _ | l <;> simp [e, Pi.single_apply, (ne i).vol]
      · have x := Int.floor_le_iff.1 x; have y := Int.le_floor.1 y.le
        grw [← neg_abs_le a] at x; grw [le_abs_self c] at y; rw [abs_le]; constructor <;> linarith
      · split <;> simp <;> linarith
    have := t.below 0 ∅
    simp only [gap, Function.comp, j] at this ⊢; linear_combination (v i : ℝ)⁻¹ * this
  simp only [add_sub_add_left_eq_sub, sin_sub, sin_arctan, cos_arctan]; field_simp; linarith

end SteinbergForms.Descent
