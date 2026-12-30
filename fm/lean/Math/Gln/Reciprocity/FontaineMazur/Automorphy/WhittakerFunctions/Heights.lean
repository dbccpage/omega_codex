import Gln.Reciprocity.FontaineMazur.Automorphy.Adeles
import Gln.ForMathlib.Compatibility.MemLp

open NumberField Height

namespace FontaineMazurTheory.Automorphy.Forms

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} {n : ℕ} {N : ι → ℕ}

def IsPoly (N : ι → ℕ) (f : ι → ℝ) : Prop := ∃ c : ℕ, ∀ i, |f i| ≤ ((N i : ℝ) + 2) ^ c

namespace IsPoly

variable {f g : ι → ℝ}

theorem of_le (hg : IsPoly N g) (h : ∀ i, |f i| ≤ g i) : IsPoly N f :=
  hg.imp fun _ k i => (h i).trans (le_of_abs_le (k i))

theorem self : IsPoly N fun i => N i := ⟨1, by simp⟩

theorem const (a : ℝ) : IsPoly N fun _ => a :=
  (pow_unbounded_of_one_lt |a| one_lt_two).imp fun _ h _ => h.le.trans (by gcongr; simp)

theorem mul (hf : IsPoly N f) (hg : IsPoly N g) : IsPoly N fun i => f i * g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun i => by grw [abs_mul, ha, hb, pow_add]⟩

theorem add (hf : IsPoly N f) (hg : IsPoly N g) : IsPoly N fun i => f i + g i := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun i => ?_⟩
  have two : (2 : ℝ) ≤ N i + 2 := by simp
  grw [abs_add_le, ha, hb, pow_le_pow_right₀ (by linarith) (a.le_add_right b),
    pow_le_pow_right₀ (by linarith) (b.le_add_left a), ← mul_two, pow_succ]
  gcongr

theorem prod (s : Finset κ) {f : κ → ι → ℝ} (h : ∀ k, IsPoly N (f k)) : IsPoly N fun i => ∏ k ∈ s, f k i := by
  simpa only [Finset.prod_fn] using Finset.prod_induction (s := s) f (IsPoly N) (fun _ _ => mul) (const 1) fun k _ => h k

theorem sum (s : Finset κ) {f : κ → ι → ℝ} (h : ∀ k, IsPoly N (f k)) : IsPoly N fun i => ∑ k ∈ s, f k i := by
  simpa only [Finset.sum_fn] using Finset.sum_induction (s := s) f (IsPoly N) (fun _ _ => add) (const 0) fun k _ => h k

theorem pow (hf : IsPoly N f) (e : ℕ) : IsPoly N fun i => f i ^ e := by
  simpa using prod (Finset.range e) fun _ => hf

theorem natMul {M M' : ι → ℕ} (h : IsPoly N fun i => M i) (h' : IsPoly N fun i => M' i) :
    IsPoly N fun i => (M i * M' i : ℕ) := by
  simpa using h.mul h'

theorem exists_nat (hf : IsPoly N f) : ∃ M : ι → ℕ, (IsPoly N fun i => M i) ∧ ∀ i, 0 < M i ∧ f i ≤ M i := by
  obtain ⟨c, h⟩ := hf
  exact ⟨fun i => (N i + 2) ^ c, by simpa using (self.add (const 2)).pow c,
    fun i => ⟨by positivity, by simpa using le_of_abs_le (h i)⟩⟩

theorem exists_pow (hf : IsPoly N f) (hN : ∀ i, 2 ≤ N i) : ∃ c : ℕ, ∀ i, f i ≤ N i ^ c := by
  obtain ⟨c, h⟩ := hf
  refine ⟨2 * c, fun i => (le_of_abs_le (h i)).trans ?_⟩
  have : (2 : ℝ) ≤ N i := mod_cast hN i
  rw [pow_mul]; gcongr; nlinarith

end IsPoly

variable (K N) in
def small : Subring (ι → K) where
  carrier := {q | IsPoly N fun i => mulHeight₁ (q i)}
  zero_mem' := IsPoly.const (mulHeight₁ (0 : K))
  one_mem' := IsPoly.const (mulHeight₁ (1 : K))
  neg_mem' := by simp
  mul_mem' a b := (IsPoly.mul a b).of_le fun _ => (abs_of_pos (mulHeight₁_pos _)).trans_le (mulHeight₁_mul_le ..)
  add_mem' a b := (((IsPoly.const (2 ^ totalWeight K)).mul a).mul b).of_le fun _ =>
    (abs_of_pos (mulHeight₁_pos _)).trans_le (mulHeight₁_add_le ..)

variable {q : ι → K}

theorem mem_small : q ∈ small K N ↔ IsPoly N fun i => mulHeight₁ (q i) := Iff.rfl

theorem const_mem_small (a : K) : (fun _ => a) ∈ small K N := IsPoly.const _

theorem inv_mem_small (h : q ∈ small K N) : q⁻¹ ∈ small K N := by
  simpa only [mem_small, Pi.inv_apply, mulHeight₁_inv] using h

theorem intCast_mem_small {z : ι → ℤ} (h : IsPoly N fun i => z i) : (fun i => (z i : K)) ∈ small K N := by
  have abs : IsPoly N fun i => |(z i : ℝ)| := by simpa only [IsPoly, abs_abs] using h
  refine (IsPoly.prod Finset.univ fun w : InfinitePlace K => (abs.add (.const 1)).pow w.mult).of_le fun i => ?_
  have fin (v : FinitePlace K) : max (v (z i : K)) 1 = 1 :=
    max_eq_right (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one (show IsNonarchimedean v.val from FinitePlace.add_le v))
  rw [abs_of_pos (mulHeight₁_pos _), NumberField.mulHeight₁_eq, finprod_eq_one_of_forall_eq_one fin, mul_one]
  gcongr with w
  simp [InfinitePlace.map_intCast, Int.norm_eq_abs]

theorem det_mem_small {A : ι → Matrix (Fin n) (Fin n) K} (h : ∀ a b, (fun i => A i a b) ∈ small K N) :
    (fun i => (A i).det) ∈ small K N := by
  let B : Matrix (Fin n) (Fin n) (small K N) := .of fun a b => ⟨_, h a b⟩
  convert B.det.2 using 1
  ext i
  exact (((Pi.evalRingHom _ i).comp (small K N).subtype).map_det B).symm

private theorem norm_arch_le (x : K) : ‖(LocalHarmonicAnalysis.FlathNumberField.φK K x).1‖ ≤ mulHeight₁ x := by
  classical
  have le (w : InfinitePlace K) : w x ≤ mulHeight₁ x := by
    rw [NumberField.mulHeight₁_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_finprod fun _ => le_max_right ..))
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right ..)))
    exact (le_max_left ..).trans (le_self_pow₀ (le_max_right ..) w.mult_ne_zero)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;> refine (pi_norm_le_iff_of_nonneg (mulHeight₁_pos x).le).2 fun w => ?_
  · exact (InfinitePlace.norm_embedding_of_isReal w.2 x).trans_le (le _)
  · exact (w.1.norm_embedding_eq x).trans_le (le _)

theorem norm_at_integer_le (v : Place K) (x : 𝓞 K) : ‖at_ v (LocalHarmonicAnalysis.FlathNumberField.φK K x)‖ ≤ 1 :=
  FinitePlace.norm_le_one K v x

private theorem exists_sizeLE {A : ι → Matrix (Fin n) (Fin n) K} (h : ∀ a b, (fun i => A i a b) ∈ small K N) :
    ∃ M : ι → ℕ, (IsPoly N fun i => M i) ∧ ∀ i, 0 < M i ∧ ∀ M' > 0, M i ∣ M' → SizeLE M' ((A i).map (LocalHarmonicAnalysis.FlathNumberField.φK K)) := by
  choose d d0 le int using exists_nat_le_mulHeight₁ (K := K)
  obtain ⟨R, pR, hR⟩ := (IsPoly.sum .univ fun a => .sum .univ fun b => mem_small.1 (h a b)).exists_nat
  refine ⟨fun i => R i * ∏ p : Fin n × Fin n, d (A i p.1 p.2), pR.natMul ?_, fun i =>
    ⟨mul_pos (hR i).1 (Finset.prod_pos fun _ _ => (d0 _).bot_lt), fun M' pos dvd => ⟨fun v a b => ?_, ?_⟩⟩⟩
  · push_cast
    exact .prod _ fun p => (mem_small.1 (h p.1 p.2)).of_le fun i => by simpa using le _
  · obtain ⟨e, rfl⟩ := (Finset.dvd_prod_of_mem _ (Finset.mem_univ (a, b))).trans (dvd_of_mul_left_dvd dvd)
    obtain ⟨y, hy⟩ : ∃ y : 𝓞 K, (y : K) = d (A i a b) * A i a b := ⟨⟨_, int _⟩, rfl⟩
    rw [Matrix.smul_apply, Matrix.map_apply, ← map_nsmul]
    convert norm_at_integer_le v (e * y) using 4
    push_cast [hy, nsmul_eq_mul, map_natCast]; ring
  · refine (pi_norm_le_iff_of_nonneg M'.cast_nonneg).2 fun a => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ ((hR i).2.trans (Nat.cast_le.2 (Nat.le_of_dvd pos (dvd_of_mul_right_dvd dvd))))
    exact (Finset.sum_le_sum fun b _ => norm_arch_le (A i a b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, mulHeight₁ (A i a b)) (fun _ _ => by positivity) (Finset.mem_univ a))

theorem exists_rat_mem_ball {γ : ι → GL (Fin n) K} (h : ∀ a b, (fun i => (γ i).val a b) ∈ small K N) :
    ∃ M : ι → ℕ, (IsPoly N fun i => M i) ∧ ∀ i, 0 < M i ∧ rat K (γ i) ∈ ball K n (M i) := by
  obtain ⟨M, p, hM⟩ := exists_sizeLE h
  obtain ⟨M', p', hM'⟩ := exists_sizeLE (N := N) (A := fun i => ((γ i)⁻¹).val) fun a b => by
    simp only [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, Matrix.adjugate_apply]
    refine mul_mem (inv_mem_small (det_mem_small h)) (det_mem_small fun r s => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [const_mem_small _, h r s]
  have pos (i) := mul_pos (hM i).1 (hM' i).1
  exact ⟨_, p.natMul p', fun i => ⟨pos i, (hM i).2 _ (pos i) (dvd_mul_right ..), (hM' i).2 _ (pos i) (dvd_mul_left ..)⟩⟩

end FontaineMazurTheory.Automorphy.Forms
