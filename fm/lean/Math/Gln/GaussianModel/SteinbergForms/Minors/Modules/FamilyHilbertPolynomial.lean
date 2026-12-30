import Gln.GaussianModel.SteinbergRankThree.Picard.IntersectionNumbers
import Gln.GaussianModel.SteinbergForms.Minors.Modules.TaylorAlternatingExponentials

namespace SteinbergForms.Minors.Modules
open GaussianFoundations SteinbergRankThree.Picard Finset Filter Topology IsNilpotent

variable {Λ S κ : Type} [AddCommMonoid Λ] [CommRing S] (C : Cox Λ S) [Fintype κ] [DecidableEq κ] {I : Type*}

def Imitates (Q : Λ → ℝ) (l : κ → Λ) {n : κ → ℕ} (x : ∀ j, Fin (n j) → S) (D : κ → ℕ) (η : ℝ) : Prop :=
  ∃ (E : Graded (fun a => C.sec (∑ j, a j • l j)) D) (A B : E.Sub) (h : B.obj ≤ A.obj), E.Regular x ∧ (∃ M, E.Kills 0 (C.ϖ ^ M)) ∧
    ∃ u > 0, A.graded.Regular x (u * η) ∧ (A.quot B h).Regular x (u * η) ∧ ∀ a ≤ D, |(rk (A.obj a) - rk (B.obj a)) / u - Q (∑ j, a j • l j)| ≤ η

variable {C} in
theorem Imitates.of_tendsto {L : Filter I} [L.NeBot] {Q : I → Λ → ℝ} {P : Λ → ℝ} {l n D : κ → _} {x : ∀ j, Fin (n j) → S} {η : ℝ}
    (t : ∀ a, Tendsto (Q · a) L (𝓝 (P a))) (p : 0 < η) (h : ∀ᶠ i in L, Imitates C (Q i) l x D (η / 2)) : Imitates C P l x D η := by
  obtain ⟨i, ⟨E, A, B, le, r, z, u, q, a, b, k⟩, near⟩ := (h.and <| (Set.finite_Iic D).eventually_all.2 fun a _ =>
    (t (∑ j, a j • l j)).eventually_mem (Metric.closedBall_mem_nhds _ (half_pos p))).exists
  have s := mul_le_mul_of_nonneg_left (half_le_self p.le) q.le
  exact ⟨E, A, B, le, r, z, u, q, fun j c m => (a j c m).trans s, fun j c m => (b j c m).trans s, fun c m =>
    (abs_sub_le ..).trans ((add_le_add (k c m) (near c m)).trans_eq (add_halves η))⟩

structure IsFamily (like : AddCon Λ) (L : Filter I) (v : I → ℕ) (Q : I → Λ → ℝ) : Prop where
  pos (i) : 0 < v i
  dvd {w} : 0 < w → ∀ᶠ i in L, w ∣ v i
  growth : ∃ (B : ℝ) (d : ℕ) (size : Λ →+ ℕ), ∀ i a, |Q i a| ≤ B * (1 + size a / v i) ^ d
  same (i) {a b} : like a b → Q i a = Q i b
  graded {κ : Type} [Fintype κ] [DecidableEq κ] {l n : κ → _} {x : ∀ j, Fin (n j) → S} (N : κ → ℕ) : (∀ j, C.IsNet (l j) (x j)) →
    ∀ᶠ i in L, ∀ D ≤ v i • N, ∀ η > 0, Imitates C (Q i) l x D η

structure Chow (like : AddCon Λ) where
  A : Type
  [ring : CommRing A]
  [real : Algebra ℝ A]
  [rat : Algebra ℚ A]
  D : Λ →+ A
  φ : A →ₗ[ℝ] ℝ
  nil (a) : IsNilpotent (D a)
  same {a b} : like a b → D a = D b
  uniform : ∃ N, ∀ a, D a ^ N = 0
  hilbert : C.IsHilbert fun a => φ (exp (D a))
  top : C.IsTop (φ ∘ₗ (MvPolynomial.aeval D).toLinearMap)

attribute [instance] Chow.ring Chow.real Chow.rat

variable {C} {like : AddCon Λ} {v : I → ℕ} {Q : I → Λ → ℝ}

theorem exists_chow {P : ℕ → Λ → ℝ} {d} (hilbert : ∀ w > 0, C.IsHilbert (P w)) (deg : C.DegLt d (P 1)) (scale : ∀ w > 0, ∀ a, P w (w • a) = P 1 a)
    (congr : ∀ a b, like a b → P 1 a = P 1 b) : ∃ R : Chow C like, ∀ w > 0, ∀ a ∈ C.cone, P w a = R.φ (exp ((w : ℝ)⁻¹ • R.D a)) := by
  obtain ⟨ν, nets⟩ := C.exists_net
  obtain ⟨A, _, _, D, φ, nil, eq, same⟩ := exists_taylor (W := C.cone) (ν := ν) (fun μ => AddSubmonoid.subset_closure (nets μ)) deg
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ ℝ)
  refine ⟨⟨A, D, φ, fun a => ⟨_, nil a⟩, fun l => same _ _ fun c => congr _ _ (like.add (like.refl c) l), ⟨_, nil⟩,
    (hilbert 1 one_pos).of_eqOn fun a m => by simpa [← eq a m, div_eq_inv_mul] using congrArg φ (exp_smul_eq (nil a) 1), by simp [add_mul], d + d,
    fun a n l => by simp [pow_eq_zero_of_le l (nil a)], Submodule.subset_span (Set.mem_ofPred.2 ((hilbert 1 one_pos).of_eqOn (by simpa using eq)))⟩,
      fun w p a m => ?_⟩
  obtain ⟨g, e⟩ := Cox.exists_ray (Submodule.subset_span (Set.mem_ofPred.2 (hilbert w p))) (zero_mem _) m
  have : g.comp (.C (w : ℝ) * .X) = ∑ n ∈ range (d + d), .monomial n (φ (D a ^ n) / n.factorial) :=
    Polynomial.eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem Nat.cast_injective fun n => by
      have := e (w * n)
      rw [zero_add, mul_smul, scale w p, ← eq _ (nsmul_mem m n)] at this
      simp only [map_nsmul, smul_pow] at this
      simpa [Polynomial.eval_finsetSum, div_mul_eq_mul_div, mul_comm ((n : ℝ) ^ _)] using this.symm
  refine .trans (by simpa [p.ne'] using e 1) (congr(($this).eval (w : ℝ)⁻¹).trans ?_)
  simp only [exp_smul_eq (nil a), Polynomial.eval_finsetSum, map_sum, map_smul, Polynomial.eval_monomial, smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem IsFamily.mono {L L' : Filter I} (h : IsFamily C like L v Q) (l : L' ≤ L) : IsFamily C like L' v Q :=
  { h with dvd p := l (h.dvd p), graded N k := l (h.graded N k) }

theorem IsFamily.exists_chow {𝒰 : Ultrafilter I} (h : IsFamily C like 𝒰 v Q) :
    ∃ R : Chow C like, ∀ w > 0, ∀ a ∈ C.cone, Tendsto (fun i => Q i ((v i / w) • a)) 𝒰 (𝓝 (R.φ (exp ((w : ℝ)⁻¹ • R.D a)))) := by
  obtain ⟨B, d, size, growth⟩ := h.growth
  choose! P mem t using fun (w : ℕ) (p : 0 < w) a => (isCompact_closedBall 0 (B * (1 + size a / w) ^ d)).ultrafilter_le_nhds'
    (𝒰.map fun i => Q i ((v i / w) • a)) (Ultrafilter.mem_map.2 <| (h.dvd p).mono fun i k => by
      refine mem_closedBall_zero_iff.2 ((growth ..).trans_eq ?_)
      have := h.pos i
      rw [map_nsmul, smul_eq_mul, Nat.cast_mul, Nat.cast_div_charZero k]; congr 3; field_simp)
  replace t : ∀ w > 0, ∀ a, Tendsto (fun i => Q i ((v i / w) • a)) 𝒰 (𝓝 (P w a)) := t
  have hilbert (w) (p : 0 < w) : C.IsHilbert (P w) := fun κ _ _ l n x nets N ε q => frequently_atTop.2 fun k => by
    obtain ⟨i, dvd, graded, near⟩ := ((h.dvd (mul_pos k.succ_pos p)).and <| (h.graded N nets).and <| (Set.finite_Iic N).eventually_all.2 fun a _ =>
      (t w p (∑ j, a j • l j)).eventually_mem (Metric.closedBall_mem_nhds _ (half_pos q))).exists
    refine ⟨v i / w, k.le_succ.trans ((Nat.le_div_iff_mul_le p).2 (Nat.le_of_dvd (h.pos i) dvd)), fun η o => ?_⟩
    obtain ⟨E, A, B, le, r, z, u, pos, a, b, rank⟩ := graded ((v i / w) • N) (fun j => Nat.mul_le_mul_right _ (Nat.div_le_self ..)) _ (lt_min o (half_pos q))
    have s := mul_le_mul_of_nonneg_left (min_le_left η (ε / 2)) pos.le
    refine ⟨E, A, B, le, r, z, u, pos, fun j c m => (a j c m).trans s, fun j c m => (b j c m).trans s, fun c m =>
      (abs_sub_le ..).trans ((add_le_add ?_ (near c m)).trans_eq (add_halves ε))⟩
    simpa only [Pi.smul_apply, smul_assoc, ← smul_sum] using (rank _ (nsmul_le_nsmul_right m _)).trans inf_le_right
  obtain ⟨R, e⟩ := Modules.exists_chow (like := like) hilbert ((hilbert 1 one_pos).degLt (d := d) fun a b => ⟨|B| * (1 + size a + size b) ^ d,
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)).mono fun n l => (mem_closedBall_zero_iff.1 (mem 1 one_pos _)).trans <| by
      rw [mul_assoc, ← mul_pow]; gcongr
      · exact le_abs_self B
      simp; nlinarith [(size a).cast_nonneg (α := ℝ)]⟩)
    (fun w p a => tendsto_nhds_unique_of_eventuallyEq (t w p _) (t 1 one_pos a) ((h.dvd p).mono fun i k => by simp [smul_smul, Nat.div_mul_cancel k]))
    fun a b l => tendsto_nhds_unique ((t 1 one_pos a).congr fun i => h.same i (like.nsmul _ l)) (t 1 one_pos b)
  exact ⟨R, fun w p a m => e w p a m ▸ t w p a⟩

end SteinbergForms.Minors.Modules
