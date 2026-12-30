import Gln.GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.AnalyticContinuation
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.LocalTerms

noncomputable section

namespace SteinbergRankThree.Full.Input

open Complex Filter NumberField ComplexConjugate AutomorphicGLn AutomorphicGLn.Statement AutomorphicGLn.Input
open Automorphic (IsChar ind localSum)

variable {G k : Type} [Group G] [TopologicalSpace G] [Field k] [NumberField k] {d e N : ℕ} {f : G → ℂ} {H : Subgroup G} {φ : H → ℂ}

theorem exists_roots (h : IsChar d f) (g : G) : ∃ t : Multiset ℂ, t.card = d ∧ (∀ z ∈ t, ‖z‖ = 1) ∧ ∀ j : ℕ, f (g ^ j) = (t.map (· ^ j)).sum := by
  obtain ⟨ρ, -, u, e⟩ := h
  refine ⟨(ρ g).charpoly.roots, by simp [← (IsAlgClosed.splits _).natDegree_eq_card_roots], fun z m => ?_, by simp [← e, GaussianFoundations.Motives.Induction.trace_pow]⟩
  open scoped Matrix.Norms.L2Operator in
  exact spectrum.norm_eq_one_of_unitary (u g) (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))

theorem reducible_of_ind (two : H.index = 2) (h : IsChar N φ) (k : IsChar d f) (lt : d < N) (one : IsChar e (f * ind φ - 1)) :
    ∃ e, IsChar e (φ * star φ - 2) := reducible h (k.comp H.subtype continuous_subtype_val) lt fun zero => by
  have normal := H.normal_of_index_eq_two two
  let _ := H.fintypeOfIndexNeZero (by omega)
  obtain ⟨m, -, a, -⟩ := exists_mean (one.comp H.subtype continuous_subtype_val)
  refine m.cast_add_one_ne_zero ((a.add (mean_const 1)).unique ?_)
  convert Finset.univ.sum_induction _ (Mean · 0) (fun _ _ a b => by simpa using a.add b) (mean_const 0)
    fun (c : G ⧸ H) _ => zero.comp (MulAut.conjNormal c.out).symm
  ext g
  simp only [Pi.add_apply, Function.comp, Pi.sub_apply, Pi.one_apply, sub_add_cancel, Pi.mul_apply, ind, finsum_eq_sum_of_fintype, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => (mul_comm (f g) _).trans (congrArg₂ _ ?_ ?_)
  · exact (dite_eq_left (normal.conj_mem' _ g.2 c.out)).trans (congrArg φ (Subtype.ext (by simp)))
  simpa using (k.map_conj g c.out⁻¹).symm

open Classical in
theorem isChar_ind_sub [IsTopologicalGroup G] (two : H.index = 2) (o : IsOpen (H : Set G)) (h : IsChar e (ind (φ - 2))) : IsChar (e + 1 + 1) (ind φ - 2) := by
  have normal := H.normal_of_index_eq_two two
  let _ := H.fintypeOfIndexNeZero (by omega)
  have η : IsChar 1 fun g => if g ∈ H then (1 : ℂ) else -1 := Automorphic.isChar_one_iff.2 ⟨continuous_const.if
    (by simp [IsClopen.frontier_eq ⟨H.isClosed_of_isOpen o, o⟩]) continuous_const, fun g => by split_ifs <;> simp, fun a b => by
      by_cases x : a ∈ H <;> by_cases y : b ∈ H <;> simp [H.mul_mem_iff_of_index_two two, x, y]⟩
  refine ((h.add η).add η).of_eq rfl fun g => ?_
  have c : Fintype.card (G ⧸ H) = 2 := Fintype.card_eq_nat_card.trans two
  have mem (x : G) : x⁻¹ * g * x ∈ H ↔ g ∈ H := by rw [normal.mem_comm_iff, mul_inv_cancel_left]
  by_cases m : g ∈ H <;> simp [ind, finsum_eq_sum_of_fintype, mem, m, c] <;> ring

variable [MeasurableSpace G] (W : Motivic G)

theorem isChar_exp_pos_mul_I (τ : ℝ) : IsChar 1 fun g => exp (τ * W.pos g * I) := (Automorphic.Conductor.matches_power W.toWeil τ).1

theorem agree_ind {Fr : Place k → H} {M : Power k → ℂ} (a : Above W.frob H Fr) (h : IsChar N φ)
    (e : ∀ᶠ v in cofinite, ∀ j : ℕ+, φ (Fr v ^ (j : ℕ)) = M (v, j)) : Agree (fun p j => ind φ (W.frob p ^ j)) (induced M) := by
  filter_upwards [a.induce h, (eventually_all_finite e).2 fun v _ => eventually_ne_atTop (below v)] with p eq large hp j pos
  refine mul_left_cancel₀ (ofReal_ne_zero.2 (Real.log_pos (Nat.one_lt_cast.2 hp.one_lt)).ne') ?_
  rw [eq hp j pos, Automorphic.Local.localSum_eq, Automorphic.Local.powerSum_eq, induced,
    finsum_cond_eq_sum_of_cond_iff (t := GaussianFoundations.HeckeCharacters₂.powers k (p ^ j)) _ fun _ => by exact GaussianFoundations.HeckeCharacters₂.mem_powers.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n m => ?_
  rw [not_not.1 (fun b => large n.1 b ((size_eq_iff hp).1 (GaussianFoundations.HeckeCharacters₂.mem_powers.1 m)).1.symm) n.2, Nat.cast_pow, Real.log_pow]
  push_cast; ring

variable [IsTopologicalGroup G] [OpensMeasurableSpace G] [IsImaginaryQuadratic k]

variable (k) in
theorem exists_twists [NeZero d] (h : IsChar d f) (lt : d < N) : ∃ K, ∀ T : Twist k N, ∃ χ, IsChar (2 * N) χ ∧ W.poles (f * χ) = 0 ∧
    |W.scale (f * χ)| ≤ (d + 1) * (Real.log T.f + 4 * N * Real.log T.archConductor) + K ∧
    ∀ p, p.Prime → ¬p ∣ (discr k).natAbs → ¬p ∣ T.f → ∀ j, 0 < j → term W (f * χ) p j = term W f p j * induced (powerSums T.α) p j := by
  obtain ⟨H, Fr, above, pure⟩ := W.systems k
  obtain ⟨C, scale⟩ := exists_scale_le W h (e := 2 * N) (by omega) (-8 * N ^ 2)
  obtain ⟨K, standard⟩ := fits_standard k N
  have two := above.index.trans IsImaginaryQuadratic.degree
  refine ⟨C + (d + 1) * (K + 2 * N), fun T => ?_⟩
  obtain ⟨φ, c, values⟩ := pure (α := T.α) ⟨((eventually_all_finset T.f.divisors).2 fun p _ => (placesOver k p).eventually_cofinite_notMem).mono
    fun v h z m => (T.tempered v z m).2 fun dvd => h _ (Nat.mem_divisors.2 ⟨dvd, (conductor_pos T).ne'⟩) (by simp), T.galois⟩
  have a := agree_ind W (M := powerSums T.α) above c (values.mono fun _ e j => e j)
  have i : IsChar (2 * N) (ind φ) := IsImaginaryQuadratic.degree (k := k) ▸ above.isChar c
  obtain ⟨_, x, fits, -, near⟩ := exists_fits W i
  obtain ⟨_, y, fits', -, near'⟩ := exists_fits W (i.mul i.star)
  obtain ⟨le, first⟩ := standard T fits ((agree W i).trans a)
  obtain ⟨ge, second⟩ := fits_square T fits' ((agree W (i.mul i.star)).trans (a.mono fun p e hp j pos => congrArg (fun z => z * conj z) (e hp j pos)))
  push_cast at near near'
  refine ⟨_, i, Multiset.eq_zero_of_forall_notMem fun τ m => ?_, ?_, fun p hp hk hf j pos => ?_⟩
  · have ψ := above.isChar (c.mul c.star)
    obtain ⟨_, _, simple, -⟩ := exists_fits W ψ
    rw [fits_dual T simple ((agree W ψ).trans (agree_ind W above (c.mul c.star) (values.mono fun _ e j => congrArg (fun z => z * conj z) (e j))))] at simple
    have pole := W.pole ((h.mul i).of_eq (Nat.sub_one_add_one (mul_ne_zero (NeZero.ne d) (by omega))).symm fun _ => rfl) m
    obtain ⟨_, r⟩ := reducible_of_ind two c (h.mul (isChar_exp_pos_mul_I W (-τ))) (by simpa) ((pole.mul (isChar_exp_pos_mul_I W (-τ))).of_eq rfl fun g => by
      simp [exp_neg]; field_simp)
    exact not_isChar_sub_two W ψ simple (isChar_ind_sub two above.isOpen (above.isChar r))
  · grw [scale i (by linarith [abs_le.1 near']), show |W.conductor (ind φ) 10| ≤ |x| + 2 * N by grind, le]
    linarith
  · rw [term_mul W i (by rw [first p hp j pos, second p hp hk hf j pos]), first p hp j pos]

theorem isNice [NeZero d] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses) (h : IsChar d f) {S : Finset ℕ} {t : ℕ → Multiset ℂ}
    (e : ∀ p, p.Prime → p ∉ S → ∀ j, 0 < j → term W f p j = ((t p).map (· ^ j)).sum) (le : ∀ p j, ‖((t p).map (· ^ j)).sum‖ ≤ d) :
    F.IsNice (baseChange S t) (S ∪ (discr k).natAbs.primeFactors) := by
  refine ⟨1 / 4, by norm_num, 6 * (d + 1), by positivity, (Nat.frequently_odd.and_eventually (eventually_gt_atTop d)).mono fun N ⟨odd, lt⟩ => ⟨odd, fun bad sub => ?_⟩⟩
  obtain ⟨K, twists⟩ := exists_twists k W h lt
  obtain ⟨c, continues⟩ := exists_continuation (d * (2 * N)) bad
  obtain ⟨b, b₁, b₂, b₃⟩ := ((eventually_ge_atTop (|c| * Real.exp (6 * K))).and <| (eventually_ge_atTop (3 * (d * (2 * N) : ℕ) : ℝ)).and <|
    eventually_ge_atTop (24 * (d + 1) * N + (600 * (d * (2 * N)) : ℕ) : ℝ)).exists
  refine ⟨b, ?_⟩
  rintro σ ⟨regular, rfl, primes⟩
  obtain ⟨T, α, cond, arch⟩ := P.regular σ regular
  rw [← cond] at primes
  rw [Forms.seq, ← α, ← cond, show F.archConductor σ = T.archConductor by simp [Forms.archConductor, Twist.archConductor, arch, sq]]
  obtain ⟨χ, i, free, scale, terms⟩ := twists T
  obtain ⟨Λ, done⟩ := W.completed (h.mul i)
  have bdd (n) : ‖(baseChange S t * powerSums T.α : Power k → ℂ) n‖ ≤ d * F.rank σ :=
    norm_mul_le_of_le (by unfold baseChange; split_ifs; exacts [by simp, le _ _]) (norm_twist_le T n)
  obtain ⟨L, eq, an, bound, fe⟩ := continues (induced (baseChange S t * powerSums T.α)) (free ▸ done) (norm_terms_le W (h.mul i)) fun p hp j pos =>
    ⟨(norm_induced_le bdd hp j).trans_eq (by push_cast; ring), fun good => by
      obtain ⟨out, un⟩ := Finset.notMem_union.1 (mt (@sub p) good)
      rw [induced_baseChange hp out, ← e p hp out j pos]
      exact terms p hp (by simpa [hp, discr_ne_zero] using un) (fun d => good (primes (hp.mem_primeFactors d (conductor_pos T).ne'))) j pos⟩
  refine ⟨L, ⟨fun s l => (eq s l).trans (euler_eq bdd l).symm, an.mono fun s (l : _ ≤ s.re) => lt_of_lt_of_le (by norm_num) l, fun s l => ?_⟩,
    fe.symm, fun φ h₁ h₂ h₃ => (fe.transform φ h₁ h₂ h₃).imp_right fun h => h.trans (by gcongr)⟩
  have R := add_le_add (one_le_archConductor T).1 (abs_im_le_norm s)
  have one : 1 ≤ T.archConductor + ‖s‖ := by linarith [abs_nonneg s.im]
  have b₀ : 0 ≤ b := le_trans (by positivity) b₁
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right b₁ (by positivity)) (Real.rpow_le_rpow_of_exponent_le one b₃) (by positivity) (by positivity))
  rw [Real.rpow_add_natCast (by positivity), Real.rpow_def_of_pos (Nat.cast_pos.2 (conductor_pos T)), Real.rpow_def_of_pos (by positivity), ← mul_assoc _ _ (_ ^ _),
    mul_assoc |c|, mul_assoc |c|, ← Real.exp_add, ← Real.exp_add]
  refine (bound s (by linarith)).trans ?_
  gcongr ?_ * Real.exp ?_ * ?_ ^ _
  · exact le_abs_self c
  grw [scale, Real.log_le_log (one_pos.trans_le (one_le_archConductor T).1) (le_add_of_nonneg_right (norm_nonneg s))]
  linarith

end SteinbergRankThree.Full.Input
