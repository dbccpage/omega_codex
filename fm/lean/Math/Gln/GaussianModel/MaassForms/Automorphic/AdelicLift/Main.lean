import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.MultiplicityOne
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.Level
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Eigenvalues
import Gln.GaussianModel.MaassForms.Automorphic.Defs

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic Statement Series InnerProductSpace Finset
open scoped RealInnerProductSpace UpperHalfPlane
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} (n : ¬ℓ ∣ M) {v : H ℓ} {f : ℍ → ℝ} {k : ℝ → ℝ} {μ ε : ℝ} {b : ℕ → ℝ}

theorem smoothed_bounded_eigenfunction_of_weak [Decay ℓ] (t : Test k) (h : Classic M v f) (e : selberg n (radial k) v = μ • selberg n k v) : BoundedLaplaceEigenfunction M μ (selberg n k v) (smear k f) := by
  obtain ⟨s, l⟩ := lap_comp (t.isSmooth h.1.continuous) Complex.ofRealCLM
  rw [t.lap_smear h.1.continuous, ((h.classical_selberg_convolution n t.rad).1.eq_iff ((h.classical_selberg_convolution n t).1.smul μ)).1 e] at l
  obtain ⟨C, c⟩ := Decay.value_le (smooth_kern n t) 0
  exact ⟨h.classical_selberg_convolution n t, ⟨isSmooth_iff.1 s, fun z => by simpa [lap] using! congrFun l z⟩, C * ‖v‖, fun z => by
    rw [← shadow_eq n t h.1 h.2]; exact (c v _).trans (by simp)⟩

def Weak (μ : ℝ) (v : H ℓ) : Prop := ∀ ⦃k⦄, Test k → selberg n (radial k) v = μ • selberg n k v

theorem Classic.radial_comm (h : Classic M v f) {j} (s : Test j) (t : Test k) : selberg n (radial j) (selberg n k v) = selberg n j (selberg n (radial k) v) :=
  (((h.classical_selberg_convolution n t).classical_selberg_convolution n s.rad).1.eq_iff ((h.classical_selberg_convolution n t.rad).classical_selberg_convolution n s).1).2 (by rw [← s.smear_lap (t.isSmooth h.1.continuous), t.lap_smear h.1.continuous])

theorem Eigen.eigen_selberg (e : Eigen M b ε v) (h : Classic M v f) (t : Test k) : Eigen M b ε (selberg n k v) :=
  ⟨fun p d => (acts_hecke p d).elim fun _ a => a.1.eigen n t h (e.hecke p d), fun p d => (acts_shift fun k => n (k.trans d)).eigen n t h (e.shift p d),
    acts_mirror.eigen n t h e.mirror⟩

theorem exists_near [Decay ℓ] (s : ∀ q, q.Prime → q ∣ M → q ^ 2 ∣ M) (h : Classic M v f) (w : Weak n μ v) (e : Eigen M b ε v) (z : v ≠ 0) :
    ∃ k u, Test k ∧ ‖selberg n k u‖ = 1 ∧ Eigen M b ε (selberg n k u) ∧ ∀ c : ℝ, Near (smoothOps ℓ M) (c • rankOne ℝ (selberg n k u) (selberg n k u)) := by
  obtain ⟨δ, p⟩ := (h.positive n z).exists
  have t := test_bump δ
  have y := selberg_symm n t
  have m := selberg_mem n t
  set B := selberg n (bump δ)
  have step {v} : (∃ f, Classic M v f) ∧ Weak n μ v ∧ Eigen M b ε v → (∃ f, Classic M (B v) f) ∧ Weak n μ (B v) ∧ Eigen M b ε (B v) := fun ⟨⟨f, h⟩, w, e⟩ =>
    ⟨⟨_, h.classical_selberg_convolution n t⟩, fun j s => by rw [h.radial_comm n s t, w t, map_smul], e.eigen_selberg n h t⟩
  have o {v} (z : B v ≠ 0) : B (B v) ≠ 0 := fun k => z (by simpa [k] using y v (B v))
  replace z : B v ≠ 0 := fun k => by simp [k] at p
  obtain ⟨u, r, a⟩ : ∃ u, ‖B (B u)‖ = 1 ∧ (∃ f, Classic M u f) ∧ Weak n μ u ∧ Eigen M b ε u :=
    ⟨‖B (B v)‖⁻¹ • v, by simp [norm_smul, o z], ⟨_, h.smul _⟩, fun j s => by rw [map_smul, map_smul, w s, smul_comm], e.smul _⟩
  have a₂ := step (step a)
  have a₄ := step (step a₂)
  refine ⟨_, B u, t, r, a₂.2.2, near_rankOne (by rintro _ ⟨φ, a, -, rfl⟩; exact Decay.isHilbertSchmidt a) (mul_mem m m) (fun _ _ => (y _ _).trans (y _ _)) r
    (o (o fun k => by simp [k] at r)) fun x k => ?_⟩
  have l {A} {c : ℝ} (a : A * B ∈ smoothOps ℓ M) (e : A (B (B (B (B u)))) = c • B (B (B (B u)))) : A (B (B x)) = c • B (B x) :=
    sub_eq_zero.1 (k _ (mul_mem (sub_mem a (SMulMemClass.smul_mem c m)) m) (sub_eq_zero.2 e))
  obtain ⟨⟨g, h⟩, w, -⟩ := step a
  exact a₂.2.2.line ⟨fun p d => l (heckeOp_mem n t p d) (a₄.2.2.hecke p d), fun p d => l ((stable_shift n (s _ p d)).mem n t) (a₄.2.2.shift p d),
    l (by simpa using stable_mirror.mem n t) a₄.2.2.mirror⟩ n (smoothed_bounded_eigenfunction_of_weak n t h (w t)) (smoothed_bounded_eigenfunction_of_weak n t (classic_shadow n t x)
    (sub_eq_zero.1 (k _ (mul_mem (sub_mem (selberg_mem n t.rad) (SMulMemClass.smul_mem μ m)) m) (sub_eq_zero.2 ((step a₂).2.1 t))))) fun k => by simp [k] at r

theorem Acts.step {A T} (a : Acts A T) (h : Classic M v f) (w : Weak n μ v) (x : Fixed M (A v)) (c : ℝ) :
    ∃ g, Classic M (v + c • A v) g ∧ Weak n μ (v + c • A v) ∧ ∀ m y, cf g m y = cf f m y + c * cf (T f) m y :=
  have l := (a h.1).1
  ⟨_, h.add (.smul ⟨l, (l.fixed_iff n).1 x⟩ c), fun k t => by simp only [map_add, map_smul, ← a.comm n t h x, ← a.comm n t.rad h x, w t]; module,
    fun m y => by rw [fourierCoeff_add h.1.continuous (l.smul c).continuous, fourierCoeff_smul₃]⟩

theorem exists_sieve (h : Classic M v f) (w : Weak n μ v) (s : Finset ℕ) (d : ∀ q ∈ s, q ^ 2 ∣ M) :
    ∃ u g, Classic M u g ∧ Weak n μ u ∧ ∀ m y, cf g m y = if ∀ q ∈ s, ¬(q : ℤ) ∣ m then cf f m y else 0 := by
  induction s using cons_induction with
  | empty => exact ⟨v, f, h, w, by simp⟩
  | cons q s _ i =>
    rw [forall_mem_cons] at d
    obtain ⟨u, g, h, w, e⟩ := i d.2
    have l : ¬ℓ ∣ q := fun k => n ((k.pow two_ne_zero).trans d.1)
    obtain ⟨g', a, b, c⟩ := (acts_shift l).step n h w ((stable_shift n d.1).fixed (h.fixed n)) (-(q : ℝ)⁻¹)
    exact ⟨_, g', a, b, fun m y => by rw [c, h.fourierCoeff_shiftSum (ne_zero l)]; by_cases k : (q : ℤ) ∣ m <;> simp [k, ne_zero l, ← e]⟩

theorem exists_eigen (s : ∀ q, q.Prime → q ∣ M → q ^ 2 ∣ M) (h : Classic M v f) (w : Weak n μ v) (e : ∀ p, p.Prime → ¬p ∣ M * ℓ → heckeOp ℓ M p v = b p • v)
    {y} (z : cf f 1 y ≠ 0) : ∃ u g ε, Classic M u g ∧ Weak n μ u ∧ Eigen M b ε u ∧ u ≠ 0 := by
  obtain ⟨u, g, k, w, c⟩ := exists_sieve n h w M.primeFactors fun q m => s q (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m)
  have i (m : ℤ) : (∀ q ∈ M.primeFactors, ¬(q : ℤ) ∣ m) ↔ M.Coprime m.natAbs := by
    rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]; simp [ne_zero n, Int.natCast_dvd]
  simp only [i] at c
  obtain ⟨ε, o, z⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ cf g 1 y + ε * cf (g <| UpperHalfPlane.J • ·) 1 y ≠ 0 := by
    contrapose! z
    have a := z 1 (by simp)
    have b := z (-1) (by simp)
    simp [c] at a b
    linear_combination (a + b) / 2
  obtain ⟨F, a, w, q⟩ := acts_mirror.step n k w (by simpa using stable_mirror.fixed (k.fixed n)) ε
  have r m y (l : 0 < y) : cf F m y = if M.Coprime m.natAbs then cf f m y + ε * cf f (-m) y else 0 := by
    rw [q, k.coeff_comp_J_eq_coeff_neg m l, c, c, Int.natAbs_neg]; split_ifs <;> simp
  refine ⟨_, F, ε, a, w, ⟨fun {p} t d => (a.hecke_iff t d).2 fun m y l => ?_, fun {p} t d => ?_, ?_⟩, fun x => z ?_⟩
  · have := t.pos
    have j := (h.hecke_iff t d).1 (e p t d)
    have x (m : ℤ) : M.Coprime (m * p).natAbs ↔ M.Coprime m.natAbs := by
      rw [Int.natAbs_mul, Nat.coprime_mul_iff_right]; exact and_iff_left (t.coprime_iff_not_dvd.2 (mt (·.mul_right _) d)).symm
    have A := j m y l
    have B := j (-m) y l
    simp only [onCoeff, dvd_neg, neg_mul] at A B
    rw [onCoeff, r _ _ l, r _ _ (by positivity), r _ _ (by positivity)]
    by_cases D : (p : ℤ) ∣ m
    · simp only [x, ← x (m / p), Int.ediv_mul_cancel D, D, ite_true, Int.neg_ediv_of_dvd D] at A B ⊢
      split_ifs
      · linear_combination A + ε * B
      · simp
    · simp only [x, D, ite_false] at A B ⊢
      split_ifs
      · linear_combination A + ε * B
      · simp
  · have l := (acts_shift (fun k => n (k.trans d)) a.1).1
    refine (l.eq_iff (a.1.smul 0)).2 (eq_of_fourierCoeff_eq (Classic.periodic ⟨l, (l.fixed_iff n).1 ((stable_shift n (s p t d)).fixed (a.fixed n))⟩) (a.smul 0).periodic fun m y l => ?_)
    rw [a.fourierCoeff_shiftSum t.ne_zero, fourierCoeff_smul₃, r m y l]
    split_ifs with A B <;> first | cases (i m).2 B p (t.mem_primeFactors d (ne_zero n)) A | simp
  · have : mirror ℓ * mirror ℓ = 1 := by ext : 2; simp [mirror, Matrix.one_fin_two]
    rw [map_add, map_smul, ← mul_apply_eq_comp, ← map_mul, ← map_mul, this]
    simp [smul_smul, o, add_comm]
  · rw [← q, (a.1.eq_iff .zero).1 x]; simp [cf, coeff, co]

theorem form_of_isLift [Series] [Decay ℓ] [NullProfiles ℓ] {f a} (n : ¬ℓ ∣ M) (h : IsEigenform (M * ℓ) f a) (new : ∀ l : ℂ →L[ℝ] ℝ, ∃ v : H ℓ, IsLift v (l ∘ f)) :
    ∃ F : Form ℓ, Lists (M * ℓ) a F.a := by
  have z := mul_ne_zero (ne_zero n) (NeZero.ne ℓ)
  have n' : ¬ℓ ∣ M ^ 2 := mt (Nat.Prime.dvd_of_dvd_pow Fact.out) n
  have same {p} (q : p.Prime) : p ∣ M ^ 2 * ℓ ↔ p ∣ M * ℓ := by simp [sq, q.dvd_mul]
  choose V l using fun c => new (Complex.reCLM.comp (.mul ℝ ℂ c))
  replace l c : Classic (M ^ 2) (V c) fun z => (c * f z).re := ⟨l c, (Invariant.map h.invariant fun x => (c * x).re).of_dvd ⟨M, by ring⟩⟩
  have r {p} (q : p.Prime) (d : ¬p ∣ M ^ 2 * ℓ) := real_hecke n' l h.ne_zero q d (μ := a p * √p) fun z => by
    have := congrFun (h.eigen p q.pos) z
    rw [hecke_eq q (mt (same q).2 d), div_eq_iff (by simp [q.ne_zero])] at this
    simp [this, mul_right_comm]
  let b p := if p ∣ M * ℓ then 0 else (a p).re
  have L : Lists (M * ℓ) a b := fun p q => by
    by_cases d : p ∣ M * ℓ <;> simp [b, d, Complex.ext_iff]
    symm; simpa [q.ne_zero] using (r q (mt (same q).1 d)).1
  obtain ⟨c, y, o⟩ : ∃ c y, cf (fun z => (c * f z).re) 1 y ≠ 0 := by
    obtain ⟨ε, y, -, o⟩ := h.exists_unit z
    contrapose! o
    have k := h.isPeriodic.1
    rw [show f = (fun z => ((1 * f z).re : ℂ)) - Complex.I • fun z => ((.I * f z).re : ℂ) by ext; apply Complex.ext <;> simp,
      coeff_sub (by fun_prop) (by fun_prop), coeff_smul, ← cf, ← cf]
    obtain rfl | rfl := Int.units_eq_one_or ε <;> simp only [Units.val_neg, Units.val_one, fourierCoeff_neg_index, o] <;> simp
  have s q (p : q.Prime) (d : q ∣ M ^ 2) := pow_dvd_pow_of_dvd (p.dvd_of_dvd_pow d) 2
  obtain ⟨v, g, ε, x, w, e, o⟩ := exists_eigen n' s (l c) (fun _ => real_laplace n' l h.ne_zero h.hasEigenvalue.choose_spec c) (fun p q d => (r q d).2 c) o
  obtain ⟨k, u, t, o, e, m⟩ := exists_near n' s x w e o
  obtain ⟨C, i⟩ := (smooth_kern n' t).lipschitz
  exact ⟨{
    M := M ^ 2, not_dvd := n', a := b, e := selberg n' k u, norm_e := o
    fixed := fun x m => (classic_shadow n' t u).fixed n' x (U_le m)
    lipschitz := ⟨C * ‖u‖, fun r => (ContinuousLinearMap.le_of_opNorm_le _ (i r) u).trans_eq (mul_right_comm ..)⟩
    hecke := fun q d => by simp [e.hecke q d, b, mt (same q).2 d]
    limit := fun c => (m c).profile ((isHilbertSchmidt_rankOne _ _).smul c) (by simp)
    rankin := Series.rankin z h L }, L⟩

theorem exists_form [Series] [Decay ℓ] [NullProfiles ℓ] {f a} (n : ¬ℓ ∣ M) (h : IsNewform (M * ℓ) f a) : ∃ F : Form ℓ, Lists (M * ℓ) a F.a :=
  form_of_isLift n h.1 (exists_isLift n h)

theorem lifts [Series] (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Spectral ℓ) : Lifts := ⟨fun ℓ _ d n k => by
  obtain ⟨M, rfl⟩ := exists_eq_mul_left_of_dvd d
  exact exists_form (fun d => n (sq ℓ ▸ mul_dvd_mul_right d ℓ)) k⟩

end Maass.Automorphic.Lift
