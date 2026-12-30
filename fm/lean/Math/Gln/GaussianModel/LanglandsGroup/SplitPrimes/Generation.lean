import Gln.GaussianModel.LanglandsGroup.SplitPrimes.SheetAction
import Gln.GaussianModel.LanglandsGroup.SplitPrimes.MeritInvariant

namespace LanglandsGroupTheory.Split
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Rules Maass Filter Topology MeasureTheory Hard Equiv

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {M : Cover Θ Z} (S : Low M) (P : Letters Z) {R n : ℕ} {φ : Z → ℝ} {g z : Z}

def Central (φ : Z → ℝ) : Prop := ∀ u z, φ (u * z) = φ (z * u)

theorem Central.shift (h : Central φ) (t : ℝ) : Central (Z.shift (Z.real t) φ) := fun u z => by
  simp only [Flow.shift, ← Z.real_neg]; rw [mul_assoc, h, mul_assoc, mul_assoc, Z.real_comm]

theorem Central.pull (h : Central φ) (t : ℝ) : Central (Z.pullback (Z.real t) φ) := fun u z => by
  simpa only [Flow.pullback, Flow.shift, Z.real_neg, inv_inv, Z.real_comm t] using congrArg (Z.exp (Z.real t) * ·) (h.shift (-t) u z)

theorem bump_shift (h : IsBump φ) (u : Z) : IsBump (Z.shift u φ) :=
  ⟨fun z => h.nonneg (z * u⁻¹), h.continuous.comp (continuous_mul_const _), h.compact.comp_homeomorph (.mulRight u⁻¹)⟩

theorem mass_shift (u : Z) (φ : Z → ℝ) : mass (Z.shift u φ) = mass φ := integral_mul_right_eq_self φ u⁻¹

variable (n) in
noncomputable def profiles (t : Option (Fin R) → ℝ) (k : Option (Letter R n)) : Z → ℝ :=
  Z.shift (Z.real (t (k.map (·.1.1)))) (k.elim ((2 * √(R / n)) • P.word fun _ : Fin n => true) fun k => P.ψ n k.1.2 k.2)

variable {t : Option (Fin R) → ℝ}

theorem central_profiles : ∀ k, Central (profiles P n t k)
  | none => .shift (fun u z => by simp only [Option.elim, Pi.smul_apply, P.word_apply, P.central _ _ _ u z]) _
  | some _ => .shift (P.central _ _ _) _

theorem spaced_profiles (h : Pairwise fun i j => 1 ≤ |t i - t j|) : Spaced (profiles P n t) := by
  refine ⟨fun k => bump_shift ?_ _, fun {k k' z z'} a b e => ?_⟩
  · have w := P.bump_word fun _ : Fin n => true
    cases k
    exacts [⟨smul_nonneg (by positivity) w.nonneg, w.continuous.const_smul _, w.compact.mul_left (f := fun _ => _)⟩, P.bump ..]
  have mem {k z} (a : profiles P n t k z ≠ 0) : Z.pos z + -t (k.map (·.1.1)) ∈ Set.Ioo 0 1 := by
    rw [← Z.pos_real (t _), ← Z.pos_inv, ← Z.pos_mul]
    cases k
    exacts [P.pos_word _ (right_ne_zero_of_mul a), P.pos_mem a]
  have slot : k.map (·.1.1) = k'.map (·.1.1) := h.eq <| not_le.2 <| abs_lt.2 ⟨by linarith [(mem a).2, (mem b).1], by linarith [(mem a).1, (mem b).2]⟩
  rcases k with _ | ⟨⟨i, l⟩, s⟩ <;> rcases k' with _ | ⟨⟨i', l'⟩, s'⟩ <;> cases slot
  · rfl
  obtain ⟨rfl, rfl⟩ : l = l' ∧ s = s' := P.disjoint a b (by simp [Z.pos_mul, e])
  rfl

variable (Q : Partition L (Perm (Fin R))) (y : Fin R → Fin n → Bool) (U : L.Sub Unit)

def Fits (ε : ℝ) : Prop := ∃ t : Fin R → ℝ, (Pairwise fun i j => 1 ≤ |t i - t j|) ∧ ∃ X, Bdl X ∧ dist X U ≤ ε ∧
  -(ε * √(R / n)) ≤ latDeg (halves Q y) (fun k => S.J (Z.shift (Z.real (t k.1.1)) (P.ψ n k.1.2 k.2))) X + R * rk X

noncomputable def generator (t : Option (Fin R) → ℝ) : L.Sub Unit := latStep (spaces Q y U) (fun k => S.J (profiles P n t k)) (-(R + √(R / n)))

variable {S P Q y U} (q : Q.In Neutral) (u : Neutral U) (hn : 0 < n)

include hn in
theorem ddeg_profiles_none_eq (h : Spaced (profiles P n t)) : ddeg (S.J (profiles P n t none)) = 2 * √(R / n) := by
  rw [S.degree_eq_mass (h.bump _), profiles, mass_shift]
  exact (integral_const_mul ..).trans (by rw [← mass, P.mass_word _ hn, mul_one])

include q u hn

theorem Fits.le_correctedLatticeDegree {ε} (h : Fits S P Q y U ε) (r : 0 < R) : ∃ t, Spaced (profiles P n t) ∧
    -(2 * ε * √(R / n)) ≤ correctedLatticeDegree Q y U (fun k => S.J (profiles P n t k)) (generator S P Q y U t) := by
  obtain ⟨t, far, X, x, near, deg⟩ := h
  obtain ⟨T, l⟩ := Finite.exists_le t
  have s : Spaced (profiles P n (Option.elim · (T + 1) t)) := spaced_profiles P fun i j ne => by
    rcases i with _ | i <;> rcases j with _ | j <;> simp only [Option.elim]
    exacts [(ne rfl).elim, le_abs.2 (.inl (by linarith [l j])), le_abs.2 (.inr (by linarith [l i])), far (mt (congrArg some) ne)]
  refine ⟨_, s, le_trans (b := correctedLatticeDegree Q y U (fun k => S.J (profiles P n (Option.elim · (T + 1) t) k)) X) ?_ ?_⟩
  · have p : PosDiv (S.J (profiles P n (Option.elim · (T + 1) t) none)) := ⟨S.J_nonneg (s.bump _), by rw [ddeg_profiles_none_eq hn s]; positivity⟩
    rw [correctedLatticeDegree_eq p (ddeg_profiles_none_eq hn s)]
    exact le_trans (le_of_eq (by ring)) (sub_le_sub deg (mul_le_mul_of_nonneg_left ((distAt_le_dist p X U).trans near) (Real.sqrt_nonneg _)))
  · have := (latBest_latStep (fun k => (spaces_mem (y := y) q u k).1) (separate S s) (-(R + √(R / n)))).2 X x
    simp only [neg_mul, sub_neg_eq_add] at this
    exact sub_le_sub_right this _

variable [Integers.Large L]

theorem correctedLatticeDegree_le_of_fixed {C} {X : L.Sub Unit} (r : 0 < R) (c : 1 ≤ C) (wide : 1 / C ≤ meanWidth Q y U) (s : Spaced (profiles P n t))
    (p : Z.pos g = 0) (pos : 0 ≤ P.ρ g) (m : M.field X) (x : Bdl X) (fix : M.act g X = X) :
    correctedLatticeDegree Q y U (fun k => S.J (profiles P n t k)) X ≤ -(P.ρ g / (64 * C ^ 2) * √(R / n)) := by
  have b := s.bump
  have b' := (s.pull g).bump
  have e (k : Letter R n) : mass (profiles P n t (some k)) = 1 / n := (mass_shift ..).trans (P.mass_eq ..)
  refine Differ.correctedLatticeDegree_le (Δ' := fun k => S.J (Z.pullback g (profiles P n t (some k)))) q r hn
    ⟨?_, fun _ => S.J_nonneg (b _), fun _ => S.J_nonneg (b' _), fun k => (S.degree_eq_mass (b _)).trans (e k), fun k => ?_, fun k => ?_⟩
    u c wide (S.J_nonneg (b _)) (ddeg_profiles_none_eq hn s) pos x ?_
  · have h := separate S (s.add_pull p)
    refine separate_of_le (J := fun k => S.J (profiles P n t (some k) + Z.pullback g (profiles P n t (some k))))
      ⟨fun _ => h.nonneg _, fun _ _ ne => h.inf (mt Option.some.inj ne)⟩ (fun _ => le_sup_of_le_left (S.J_nonneg (b _))) fun k => ?_
    rw [S.J_add (b _) (b' _)]
    exact sup_le (le_add_of_nonneg_right (S.J_nonneg (b' _))) (le_add_of_nonneg_left (S.J_nonneg (b _)))
  · rw [S.degree_eq_mass (b' _), pullback_of_pos p, ← e k]; exact integral_mul_left_eq_self _ g
  · rw [← S.J_inf (b _) (b' _), S.degree_eq_mass (bump_min (b _) (b' _).nonneg (b' _).continuous), mul_one_div, ← P.mass_inf n k.1.2 k.2 p, pullback_of_pos p]
    refine .trans (congrArg mass (funext fun z => ?_)) (mass_shift (Z.real (t (some k.1.1))) _)
    simp only [profiles, Flow.shift, Pi.inf_apply, Option.elim, Option.map, mul_assoc]
  · have := latDeg_act M (Y := halves Q y) (fun k => spaces_mem q u (some k)) (fun _ => S.J_nonneg (b _)) (fun _ => S.J_nonneg (b' _))
      (fun k => S.divMap (b (some k)) g) m x
    rwa [fix, Flow.exp, p, Real.exp_zero, one_mul] at this

omit q u hn in
variable (S P) in
theorem generates {C : ℝ} (lie : Z.Lie) (c : 1 ≤ C) : ∃ ε > 0, ∀ ⦃R n⦄ ⦃Q : Partition L (Perm (Fin R))⦄ ⦃y : Fin R → Fin n → Bool⦄ ⦃U⦄,
    Q.In Neutral → Neutral U → 0 < n → 0 < R → 1 / C ≤ meanWidth Q y U → Fits S P Q y U ε →
      ∃ t, Spaced (profiles P n t) ∧ ∀ g, Z.pos g = 0 → M.act g (generator S P Q y U t) = generator S P Q y U t → g = 1 := by
  obtain ⟨V, v, small⟩ := lie
  obtain ⟨δ, pos, l⟩ := (Z.isCompact_ker.diff (isOpen_interior (s := V))).exists_forall_le' P.continuous_ρ.continuousOn (a := 0) fun g m =>
    P.ρ_pos m.1 fun e => m.2 (e ▸ mem_interior_iff_mem_nhds.2 v)
  refine ⟨δ / (64 * C ^ 2) / 4, by positivity, fun R n Q y U q u hn r wide fits => ?_⟩
  obtain ⟨t, s, high⟩ := fits.le_correctedLatticeDegree q u hn r
  have m : M.field (generator S P Q y U t) := step_mem S (spaces_mem q u) s _
  have x : Bdl (generator S P Q y U t) := (latBest_latStep (fun k => (spaces_mem q u k).1) (separate S s) _).1
  refine ⟨t, s, ?_⟩
  generalize generator S P Q y U t = X at high m x
  let H : Subgroup Z :=
    { carrier := {g | M.act g X = X}
      one_mem' := M.act.one_apply m
      mul_mem' := fun {g h} (a : _ = _) (b : _ = _) => show _ = _ by rw [M.act.mul_apply g h m, a, b]
      inv_mem' := fun {g} (a : _ = _) => show _ = _ by conv_lhs => rw [← a, ← M.act.mul_apply _ _ m, mul_inv_cancel, M.act.one_apply m] }
  refine fun g p fix => (Subgroup.eq_bot_iff_forall _).1 (small (Z.ker ⊓ H) fun g ⟨p, fix⟩ => ?_) g ⟨Z.mem_ker.2 p, fix⟩
  replace p := Z.mem_ker.1 p
  by_contra far
  have big := l g ⟨p, fun m => far (interior_subset m)⟩
  have h₁ := le_of_mul_le_mul_right (neg_le_neg_iff.1 (high.trans (correctedLatticeDegree_le_of_fixed q u hn r c wide s p (pos.le.trans big) m x fix))) (by positivity)
  have h₂ : δ / (64 * C ^ 2) ≤ P.ρ g / (64 * C ^ 2) := by gcongr
  have h₃ : 0 < δ / (64 * C ^ 2) := by positivity
  linarith only [h₁, h₂, h₃]

end LanglandsGroupTheory.Split
