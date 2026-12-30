import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology
open scoped Real

namespace TangentVectorRigidity
variable {g n d : ℕ}

lemma eq_zero_of_grid {q : ℕ} (hq : 2 ≤ q) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ j : Fin g → ℕ, f (fun i => ((q : ℂ)⁻¹) ^ j i) = 0) (z : Fin g → ℂ) : f z = 0 := by
  classical
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have ht : Tendsto (fun j : ℕ => ((q : ℂ)⁻¹) ^ j) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_,
      Eventually.of_forall fun j => pow_ne_zero _ (inv_ne_zero hq0)⟩
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)
  have key : ∀ s : Finset (Fin g), ∀ x : Fin g → ℂ, (∀ i ∉ s, ∃ j : ℕ, x i = ((q : ℂ)⁻¹) ^ j) → f x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      choose j hj using fun i => hx i (Finset.notMem_empty i)
      rw [show x = fun i => ((q : ℂ)⁻¹) ^ j i from funext hj]
      exact h j
    | insert k s _ ih =>
      intro x hx
      have hd : Differentiable ℂ fun t : ℂ => f (Function.update x k t) :=
        hf.comp fun t => (hasFDerivAt_update x t).differentiableAt
      have ha : AnalyticOnNhd ℂ (fun t : ℂ => f (Function.update x k t)) Set.univ := fun t _ => hd.analyticAt t
      have hz : ∃ᶠ t in 𝓝[≠] (0 : ℂ), f (Function.update x k t) = 0 := by
        refine ht.frequently (Frequently.of_forall fun j => ih _ fun i hi => ?_)
        by_cases hik : i = k
        · subst hik; exact ⟨j, by simp⟩
        · rw [Function.update_of_ne hik]
          exact hx i (by simp [hik, hi])
      have := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) hz
        (Set.mem_univ (x k))
      simpa using this
  exact key Finset.univ z fun i hi => (hi (Finset.mem_univ i)).elim

lemma pos_add (τ : sym g) (a b : HomologyBasisIndex g → ℝ) : pos τ (a + b) = pos τ a + pos τ b := by
  funext i
  simp only [pos, Pi.add_apply, ofReal_add, mul_add, Finset.sum_add_distrib]
  ring

lemma pos_inl (τ : sym g) (j : Fin g) : pos τ (Pi.single (.inl j) 1) = τ.1 j := by
  funext i
  simp [pos, Pi.single_apply, apply_ite ofReal, τ.2 i j]

lemma pos_inr (τ : sym g) (j : Fin g) : pos τ (Pi.single (.inr j) 1) = Pi.single j 1 := by
  funext i
  simp [pos, Pi.single_apply, apply_ite ofReal]

lemma liouville {τ : sym g} (hτ : Function.Surjective (pos τ)) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h1 : ∀ j z, f (z + Pi.single j 1) = f z) (h2 : ∀ j z, f (z + τ.1 j) = f z) (z w : Fin g → ℂ) : f z = f w := by
  classical
  have hp : ∀ i : HomologyBasisIndex g, Function.Periodic (fun a => f (pos τ a)) (Pi.single i (1 : ℝ)) := by
    rintro (j | j) a
    · simp only [pos_add, pos_inl, h2]
    · simp only [pos_add, pos_inr, h1]
  have hs : ∀ (k : HomologyBasisIndex g → ℤ) (s : Finset (HomologyBasisIndex g)),
      Function.Periodic (fun a => f (pos τ a)) (∑ i ∈ s, k i • (Pi.single i (1 : ℝ) : HomologyBasisIndex g → ℝ)) := by
    intro k s
    induction s using Finset.induction_on with
    | empty => intro a; simp
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact ((hp i).zsmul _).add_period ih
  have hc : Continuous fun a => f (pos τ a) := hf.continuous.comp (by unfold pos; fun_prop)
  refine hf.apply_eq_apply_of_bounded (((isCompact_Icc (a := (0 : HomologyBasisIndex g → ℝ)) (b := 1)).image hc).isBounded.subset ?_) z w
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, rfl⟩ := hτ x
  refine ⟨fun i => Int.fract (a i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩
  refine (hs (fun i => ⌊a i⌋) Finset.univ _).symm.trans ?_
  congr 2
  funext i
  rcases i with i | i <;> simp [Finset.sum_apply, Pi.single_apply]

lemma const_of_periods {τ : sym g} (hτ : Function.Surjective (pos τ)) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    {c : Fin g → ℂ} (h1 : ∀ j z, f (z + Pi.single j 1) = f z) (h2 : ∀ j z, f (z + τ.1 j) = f z + c j) (z : Fin g → ℂ) :
    f z = f 0 := by
  have hadd : ∀ y x, f (x + y) - f x = f (0 + y) - f 0 := fun y x =>
    liouville hτ (f := fun x => f (x + y) - f x) (by fun_prop)
      (fun j x => by rw [add_right_comm, h1, h1]) (fun j x => by rw [add_right_comm, h2, h2]; ring) x 0
  have hder : ∀ x, HasFDerivAt f (fderiv ℂ f 0) x := fun x => by
    have e : f = fun y => f (y - x) + (f x - f 0) := by
      funext y
      have := hadd (y - x) x
      rw [add_sub_cancel, zero_add] at this
      linear_combination this
    have h0 : HasFDerivAt f (fderiv ℂ f 0) (x - x) := by rw [sub_self]; exact (hf 0).hasFDerivAt
    have := (HasFDerivAt.comp x (g := f) (f := fun y => y - x) h0 ((hasFDerivAt_id x).sub_const x)).add_const (f x - f 0)
    rw [ContinuousLinearMap.comp_id] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall (congrFun e))
  set l := fderiv ℂ f 0
  have hlin : ∀ x, f x - l x = f 0 - l 0 := fun x =>
    is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun x => f x - l x) (by fun_prop)
      (fun y => ((hder y).sub l.hasFDerivAt).fderiv.trans (sub_self l)) x 0
  have hl : ∀ j, l (Pi.single j 1) = 0 := fun j => by
    have := hlin (0 + Pi.single j 1)
    rw [h1, zero_add, map_zero] at this
    linear_combination -this
  have hz : l z = 0 := by
    rw [pi_eq_sum_univ' z]
    simp [map_sum, hl]
  have := hlin z
  rw [hz, map_zero] at this
  linear_combination this

lemma line {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {G : V → W}
    {x : V} (h : DifferentiableAt ℂ G x) (y : V) : HasDerivAt (fun t : ℂ => G (x + t • y)) (fderiv ℂ G x y) 0 :=
  h.hasFDerivAt.hasLineDerivAt y

lemma key {ι : Type} [Fintype ι] {τ : sym g} (hτ : Function.Surjective (pos τ)) (hd : 0 < d) {u w : Fin g → ℂ}
    {P Q : (Fin g → ℂ) → ι → ℂ} (hP : ∀ i, IsClassicalThetaFunction d τ u fun z => P z i) (hQ : ∀ i, IsClassicalThetaFunction d τ u fun z => Q z i)
    (hP' : Differentiable ℂ fun z => fderiv ℂ P z w) (h0 : ∀ z, P z ≠ 0)
    (h : ∀ z i k, (Q z + fderiv ℂ P z w) i * P z k = (Q z + fderiv ℂ P z w) k * P z i) :
    w = 0 ∧ ∃ c : ℂ, ∀ z, Q z = c • P z := by
  have dP : Differentiable ℂ P := differentiable_pi.2 fun i => (hP i).diff
  have dQ : Differentiable ℂ Q := differentiable_pi.2 fun i => (hQ i).diff
  have hex : ∀ z, ∃ c : ℂ, Q z + fderiv ℂ P z w = c • P z := fun z => by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (h0 z)
    have hk' : P z k ≠ 0 := hk
    refine ⟨(Q z + fderiv ℂ P z w) k / P z k, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk', h]
  choose l hl using hex
  have dl : Differentiable ℂ l := fun z => by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (h0 z)
    have hk' : P z k ≠ 0 := hk
    have dR : Differentiable ℂ fun z => (Q z + fderiv ℂ P z w) k := differentiable_pi.1 (dQ.add hP') k
    refine (((dR z).mul (((hP k).diff z).inv hk'))).congr_of_eventuallyEq ?_
    filter_upwards [(hP k).diff.continuous.continuousAt.eventually_ne hk'] with y hy
    simp only [Pi.mul_apply, Pi.inv_apply, hl y, Pi.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_right₀ hy]
  have l1 : ∀ j z, l (z + Pi.single j 1) = l z := fun j z => by
    have p1 : ∀ z, P (z + Pi.single j 1) = P z := fun z => funext fun i => (hP i).one j z
    have q1 : Q (z + Pi.single j 1) = Q z := funext fun i => (hQ i).one j z
    have r1 : fderiv ℂ P (z + Pi.single j 1) w = fderiv ℂ P z w := by
      refine (line (dP _) w).unique ?_
      simp only [add_right_comm z (Pi.single j 1), p1]
      exact line (dP z) w
    refine smul_left_injective ℂ (h0 z) ?_
    have := hl (z + Pi.single j 1)
    rw [p1, q1, r1, hl] at this
    exact this.symm
  have l2 : ∀ j z, l (z + τ.1 j) = l z + -(2 * π * I * d * w j) := fun j z => by
    set e : (Fin g → ℂ) → ℂ := fun z => exp (-(π * I * d * τ.1 j j) - 2 * π * I * d * (z j + u j)) with he
    have p1 : ∀ z, P (z + τ.1 j) = e z • P z := fun z => funext fun i => (hP i).tau j z
    have q1 : Q (z + τ.1 j) = e z • Q z := funext fun i => (hQ i).tau j z
    have de : HasDerivAt (fun t : ℂ => e (z + t • w)) (e z * -(2 * π * I * d * w j)) 0 := by
      have := (((((hasDerivAt_mul_const (x := (0 : ℂ)) (w j)).const_add (z j)).add_const (u j)).const_mul
        (2 * π * I * d : ℂ)).const_sub (-(π * I * d * τ.1 j j))).cexp
      simpa [he] using this
    have r1 : fderiv ℂ P (z + τ.1 j) w = e z • fderiv ℂ P z w + (e z * -(2 * π * I * d * w j)) • P z := by
      refine (line (dP _) w).unique ?_
      simp only [add_right_comm z (τ.1 j), p1]
      have := de.smul (line (dP z) w)
      simp only [zero_smul, add_zero] at this
      exact this
    have := hl (z + τ.1 j)
    rw [p1, q1, r1, ← add_assoc, ← smul_add, hl, smul_smul, smul_smul, ← add_smul] at this
    have := smul_left_injective ℂ (h0 z) this
    refine mul_left_cancel₀ (exp_ne_zero _ : e z ≠ 0) ?_
    linear_combination -this
  have hc := const_of_periods hτ dl l1 l2
  have hw : w = 0 := funext fun j => by
    have := l2 j 0
    rw [hc] at this
    have h2 : (2 * π * I * d : ℂ) * w j = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_pi_I_ne_zero (Nat.cast_ne_zero.2 hd.ne'))
  refine ⟨hw, l 0, fun z => ?_⟩
  have := hl z
  rwa [hw, map_zero, add_zero, hc] at this

lemma isClassicalThetaFunction_Pz_coord (m : Par g n d) (h : ∀ c, IsClassicalThetaFunction d m.1 m.2.1 fun z => classicalThetaSeries d c m.1 (z + m.2.1)) (i : Fin (n + 1)) :
    IsClassicalThetaFunction d m.1 m.2.1 fun z => ProjectiveMapComplex m z i where
  diff := Differentiable.fun_sum fun c _ => (h c).diff.const_mul _
  one j z := Finset.sum_congr rfl fun c _ => congrArg _ ((h c).one j z)
  tau j z := by
    simp only [ProjectiveMapComplex, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [(h c).tau j z]; ring

def G (p : Par g n d × (Fin g → ℂ)) : Fin (n + 1) → ℂ := ProjectiveMapComplex p.1 p.2

lemma analytic_G (hS : StSeries) (hd : 0 < d) {m : Par g n d} (hm : m.1 ∈ siegel g) (z : Fin g → ℂ) :
    AnalyticAt ℂ G (m, z) := by
  have a1 : AnalyticAt ℂ (fun p : Par g n d × (Fin g → ℂ) => p.1.1) (m, z) := analyticAt_fst.comp analyticAt_fst
  have a2 : AnalyticAt ℂ (fun p : Par g n d × (Fin g → ℂ) => p.1.2) (m, z) := analyticAt_snd.comp analyticAt_fst
  have a3 : AnalyticAt ℂ (fun p : Par g n d × (Fin g → ℂ) => p.1.2.1) (m, z) := analyticAt_fst.comp a2
  have a4 : AnalyticAt ℂ (fun p : Par g n d × (Fin g → ℂ) => p.1.2.2) (m, z) := analyticAt_snd.comp a2
  refine analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ fun c _ =>
    AnalyticAt.mul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 a4 i) c) ?_
  exact AnalyticAt.comp (g := fun p : sym g × (Fin g → ℂ) => classicalThetaSeries d c p.1 p.2)
    (f := fun p : Par g n d × (Fin g → ℂ) => (p.1.1, p.2 + p.1.2.1)) (((hS g).2.2 d c hd).1 _ hm)
    (a1.prod (analyticAt_snd.add a3))

section
variable {m : Par g n d} (aG : ∀ z, AnalyticAt ℂ G (m, z))
include aG

lemma diff_fderiv (y : Par g n d × (Fin g → ℂ)) : Differentiable ℂ fun z => fderiv ℂ G (m, z) y := fun z =>
  (DifferentiableAt.comp z (g := fderiv ℂ G) (f := fun z => (m, z)) (aG z).fderiv.differentiableAt
    ((differentiableAt_const m).prodMk differentiableAt_id)).clm_apply (differentiableAt_const y)

lemma fderiv_point (dP : Differentiable ℂ (ProjectiveMapComplex m)) (z w : Fin g → ℂ) :
    fderiv ℂ G (m, z) (0, w) = fderiv ℂ (ProjectiveMapComplex m) z w := by
  refine (line (aG z).differentiableAt _).unique ?_
  simpa [G] using line (dP z) w

omit aG in
lemma diff_pos (a : HomologyBasisIndex g → ℝ) : Differentiable ℂ fun τ : sym g => pos τ a := by
  have hs : Differentiable ℂ fun τ : sym g => (τ : Fin g → Fin g → ℂ) := (sym g).subtypeL.differentiable
  refine differentiable_pi.2 fun i => ?_
  simp only [pos]
  exact (Differentiable.fun_sum fun j _ => (differentiable_pi.1 (differentiable_pi.1 hs i) j).mul_const _).add_const _

omit aG in
lemma pos_line (τ σ : sym g) (t : ℂ) (a : HomologyBasisIndex g → ℝ) :
    pos (τ + t • σ) a = pos τ a + t • fun i => ∑ j, σ.1 i j * a (.inl j) := by
  funext i
  simp only [pos, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

lemma fderiv_Pt (v : Par g n d) (a : HomologyBasisIndex g → ℝ) : fderiv ℂ (fun μ => Pt μ a) m v =
    fderiv ℂ G (m, pos m.1 a) (v, fun i => ∑ j, v.1.1 i j * a (.inl j)) := by
  have hp : Differentiable ℂ fun μ : Par g n d => pos μ.1 a := (diff_pos a).comp differentiable_fst
  have hdiff : DifferentiableAt ℂ (fun μ : Par g n d => Pt μ a) m := by
    have := DifferentiableAt.comp m (g := G) (f := fun μ : Par g n d => (μ, pos μ.1 a)) (aG _).differentiableAt
      (differentiableAt_id.prodMk (hp m))
    simpa only [Function.comp_def, G, Pt] using this
  refine (line hdiff v).unique ?_
  have := line (aG (pos m.1 a)).differentiableAt (v, fun i => ∑ j, v.1.1 i j * a (.inl j))
  simpa only [G, Pt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, pos_line] using this

lemma fderiv_frame (dP : Differentiable ℂ (ProjectiveMapComplex m)) (u' : Fin g → ℂ) (γ' : Fin (n + 1) → (Fin g → Fin d) → ℂ) (z : Fin g → ℂ) :
    fderiv ℂ G (m, z) ((0, u', γ'), 0) = ProjectiveMapComplex (m.1, m.2.1, γ') z + fderiv ℂ (ProjectiveMapComplex m) z u' := by
  have h2 : (((0, u', γ'), 0) : Par g n d × (Fin g → ℂ)) = ((0, 0, γ'), 0) + ((0, u', 0), 0) := by simp
  rw [h2, map_add]
  congr 1
  · refine (line (aG z).differentiableAt _).unique ?_
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (ProjectiveMapComplex (m.1, m.2.1, γ') z)).const_add (ProjectiveMapComplex m z)
    rw [one_smul] at this
    convert this using 2 with t
    funext i
    simp [G, ProjectiveMapComplex, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · refine (line (aG z).differentiableAt _).unique ?_
    convert line (dP z) u' using 2 with t
    funext i
    simp [G, ProjectiveMapComplex, add_assoc, add_comm m.2.1]

lemma wedge {q : ℕ} (hq : 2 ≤ q) (hP : ∀ i, IsClassicalThetaFunction d m.1 m.2.1 fun z => ProjectiveMapComplex m z i) {v : Par g n d}
    (H : ∀ (j : ℕ) (a : HomologyBasisIndex g → ℤ), ∃ c : ℂ,
      fderiv ℂ (fun μ => Pt μ fun i => a i / q ^ j) m v = c • Pt m fun i => a i / q ^ j)
    (b : Fin g → ℤ) (z : Fin g → ℂ) (i k : Fin (n + 1)) :
    fderiv ℂ G (m, z) (v, fun i => ∑ j, v.1.1 i j * b j) i * ProjectiveMapComplex m z k =
      fderiv ℂ G (m, z) (v, fun i => ∑ j, v.1.1 i j * b j) k * ProjectiveMapComplex m z i := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have dD := diff_fderiv aG
  set y : Par g n d × (Fin g → ℂ) := (v, fun i => ∑ j, v.1.1 i j * b j) with hy
  set z₀ : Fin g → ℂ := fun i => ∑ j, m.1.1 i j * b j with hz₀
  have df : Differentiable ℂ fun z => fderiv ℂ G (m, z) y i * ProjectiveMapComplex m z k - fderiv ℂ G (m, z) y k * ProjectiveMapComplex m z i :=
    ((differentiable_pi.1 (dD y) i).mul (hP k).diff).sub ((differentiable_pi.1 (dD y) k).mul (hP i).diff)
  have := eq_zero_of_grid hq (df.comp (differentiable_id.const_add z₀)) (fun j => ?_) (z - z₀)
  · simpa [sub_eq_zero] using this
  obtain ⟨c, hc⟩ := H (∑ i, j i) (Sum.elim (fun i => b i * q ^ ∑ i, j i) fun i => q ^ (∑ i, j i - j i))
  have hb : ∀ i, ((((b i * q ^ ∑ i, j i : ℤ) : ℝ) / (q : ℝ) ^ ∑ i, j i : ℝ) : ℂ) = b i := fun i => by
    push_cast
    field_simp
  have hj : ∀ i, (((((q : ℤ) ^ (∑ i, j i - j i) : ℤ) : ℝ) / (q : ℝ) ^ ∑ i, j i : ℝ) : ℂ) = ((q : ℂ)⁻¹) ^ j i := fun i => by
    push_cast
    rw [pow_sub₀ _ hq0 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)), inv_pow]
    field_simp
  rw [fderiv_Pt aG, Pt] at hc
  have hpos : (pos m.1 fun i => ((Sum.elim (fun i => b i * q ^ ∑ i, j i) (fun i => q ^ (∑ i, j i - j i)) i : ℤ) : ℝ) /
      (q : ℝ) ^ ∑ i, j i) = z₀ + fun i => ((q : ℂ)⁻¹) ^ j i := by
    funext i
    simp only [pos, Sum.elim_inl, Sum.elim_inr, hb, hj, hz₀, Pi.add_apply]
  rw [hpos] at hc
  simp only [Sum.elim_inl, hb] at hc
  simp only [Function.comp_apply, id, hy, hc, Pi.smul_apply, smul_eq_mul]
  ring

end
end TangentVectorRigidity
open TangentVectorRigidity

theorem rigid : AppellHumbertInputs → StSeries → StBasis → StNoBase → StRigid := by
  intro _ hS hB hN g n d q m v hd2 hq hn hm H
  have hd : 0 < d := by omega
  have hτ := (((hS g).2.2 d (fun _ => ⟨0, hd⟩) hd).2 _ hm.1).1.2
  have hcl := fun c => (((hS g).2.2 d c hd).2 _ hm.1).2 m.2.1
  have h0 := hN g n d m hd2 hn hm
  have aG : ∀ z, AnalyticAt ℂ G (m, z) := analytic_G hS hd hm.1
  have hP := isClassicalThetaFunction_Pz_coord m hcl
  have dP : Differentiable ℂ (ProjectiveMapComplex m) := differentiable_pi.2 fun i => (hP i).diff
  have e1 := fderiv_point aG dP
  have dP' : ∀ w, Differentiable ℂ fun z => fderiv ℂ (ProjectiveMapComplex m) z w := fun w => by
    simpa only [e1] using diff_fderiv aG (0, w)
  have W := wedge aG hq hP H
  have W0 : ∀ z i k, fderiv ℂ G (m, z) (v, 0) i * ProjectiveMapComplex m z k = fderiv ℂ G (m, z) (v, 0) k * ProjectiveMapComplex m z i := fun z i k => by
    have := W 0 z i k
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero] at this
    exact this
  have hv1 : v.1 = 0 := by
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    have := (key hτ hd (u := m.2.1) (w := fun i => v.1.1 i j) (P := ProjectiveMapComplex m) (Q := 0) hP
      (fun i => ⟨by fun_prop, fun _ _ => rfl, fun _ _ => by simp⟩) (dP' _) h0 fun z i k => ?_).1
    · exact congrFun this i
    have h1 := W (Pi.single j 1) z i k
    have h2 : ((v, fun i => ∑ j', v.1.1 i j' * ((Pi.single j 1 : Fin g → ℤ) j' : ℤ)) : Par g n d × (Fin g → ℂ)) =
        (v, 0) + (0, fun i => v.1.1 i j) := by
      simp [Pi.single_apply]
    rw [h2, map_add, e1] at h1
    simp only [Pi.add_apply, Pi.zero_apply, zero_add] at h1 ⊢
    linear_combination h1 - W0 z i k
  obtain ⟨τ', u', γ'⟩ := v
  obtain rfl : τ' = 0 := hv1
  have e3 := fderiv_frame aG dP u' γ'
  obtain ⟨hu, c, hc⟩ := key hτ hd (u := m.2.1) (w := u') (P := ProjectiveMapComplex m) (Q := ProjectiveMapComplex (m.1, m.2.1, γ')) hP
    (isClassicalThetaFunction_Pz_coord (m.1, m.2.1, γ') hcl) (dP' _) h0 fun z i k => by rw [← e3]; exact W0 z i k
  refine ⟨c, Prod.ext rfl (Prod.ext hu (funext fun i => funext fun s => ?_))⟩
  have := Fintype.linearIndependent_iff.1 (hB g d m.1 m.2.1 hd hm.1).1 (fun s => γ' i s - c * m.2.2 i s) (by
    funext z
    have := congrFun (hc z) i
    simp only [ProjectiveMapComplex, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, this, mul_assoc,
      sub_self]) s
  exact sub_eq_zero.1 this

end AbelianMotives.ClassicalResults₂.SiegelFamily
