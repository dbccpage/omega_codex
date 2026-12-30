import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.QuasiLogarithmExpansion
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.PeriodicCurves
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Main

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open NumberField MvPowerSeries Formal QPlace Function Matrix
open scoped NNReal Classical
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} [A.Algebraic] {α : A.Power κ M} {φ : Qbar →+* Qbar} {P : QPlace} {θ : (M →+* Qbar) → ℕ → Qbar} {Ω : (M →+* Qbar) → Qbar}
  {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {X : Model A Λ P} {b : κ → V} {ε : ℝ≥0}

section
variable (H : α.Host P) (s : P.Separates M) (f : P.Frobenius 1 φ)
include H s f

theorem Host.exists_near (h : 0 < ε) : ∃ c : (M →+* Qbar) → ℕ → Qbar, ∀ i, c (α.type i) ∈ numbers ℕ ∧ α.Top φ P (α.type i) (c (α.type i)) ∧
    ∀ j k, turn φ j (α.type i) = α.type k → P.v (c (α.type i) j - c (α.type k) 0) ≤ ε * P.v (c (α.type k) 0) := by
  obtain ⟨N, le⟩ := NNReal.exists_pow_lt_of_lt_one h P.v_lt
  obtain ⟨_ | r, p, o⟩ := exists_turn M φ; · omega
  have := α.nonempty
  choose θ q using fun i => H.exists_periodic s f (IsPeriodicPt.minimalPeriod_pos p (o (α.type i))) (isPeriodicPt_minimalPeriod ..) N
  obtain ⟨ρ, a, b⟩ : ∃ ρ : (M →+* Qbar) → ι, (∀ σ ∈ Set.range α.type, ∃ l, turn φ l (α.type (ρ σ)) = σ) ∧ ∀ j σ, ρ (turn φ j σ) = ρ σ :=
    ⟨fun σ => Classical.epsilon fun i => ∃ l, turn φ l (α.type i) = σ, fun σ ⟨i, h⟩ => Classical.epsilon_spec (p := fun i => ∃ l, turn φ l (α.type i) = σ) ⟨i, 0, h⟩,
      fun j σ => congrArg _ (funext fun i => propext ⟨fun ⟨l, h⟩ => ⟨r * j + l, by rw [turn_add, h, ← turn_add, ← add_one_mul, turn_mul (o _)]⟩,
        fun ⟨l, h⟩ => ⟨j + l, by rw [turn_add, h]⟩⟩)⟩
  choose! l a using a
  replace a i := a _ ⟨i, rfl⟩
  refine ⟨fun σ j => θ (ρ σ) (j + l σ), fun i => ⟨numbers_comp (q _).field _, H.top_shift s f (q _).1 (a i), fun j k e => ?_⟩⟩
  have c : ρ (α.type i) = ρ (α.type k) := by rw [← e, b]
  have t := H.top_shift s f (q _).1 (a k)
  have key {x y} (u : turn φ x (α.type (ρ (α.type k))) = α.type k) (w : turn φ y (α.type (ρ (α.type k))) = α.type k) :
      P.v (θ (ρ (α.type k)) y - θ (ρ (α.type k)) x) ≤ ε * P.v (θ (ρ (α.type k)) (0 + l (α.type k))) := by
    wlog g : x ≤ y generalizing x y
    · rw [P.v.map_sub_swap]; exact this w u (by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le g
    obtain ⟨d, rfl⟩ := IsPeriodicPt.minimalPeriod_dvd (turn_injective x (((turn_add ..).symm.trans w).trans u.symm))
    have m := H.periodic_shift s f ((q _).mul (isPeriodicPt_minimalPeriod ..) d) u
    simpa [add_comm x] using m.near.trans (mul_le_mul' ((pow_le_pow_of_le_one zero_le P.v_lt.le N.le_succ).trans le.le) (t.le _ m.mem))
  simpa [c] using key (a k) (y := j + l (α.type i)) (by rw [turn_add, ← c, a, e])

theorem Host.exists_twisted (h : 0 < ε) (l : ε < 1) : ∃ θ Ω, α.Twisted φ P θ Ω ∧ ∀ σ j, P.v (θ σ j - 1) ≤ ε := by
  obtain ⟨c, h⟩ := H.exists_near s f h
  choose n t h using h
  have z i := H.top_ne_zero s f (t i)
  obtain ⟨S, n⟩ := (Filter.eventually_all.2 fun i => eventually_closure (n i)).exists
  obtain ⟨K, sub, nor⟩ := QPlace.exists_normal S
  let g σ j (x : Qbar) := if σ ∈ Set.range α.type ∧ turn φ j σ ∈ Set.range α.type then c σ j / c (turn φ j σ) 0 else x
  let θ σ : ℕ → Qbar := Nat.rec (g σ 0 1) fun j x => g σ (j + 1) (φ x)
  let R x := x ∈ Subfield.closure (K : Set Qbar) ∧ P.v (x - 1) ≤ ε
  have a σ j {x} (r : R x) : R (g σ j x) := by
    simp only [g]; split_ifs with m; swap; · exact r
    obtain ⟨⟨i, rfl⟩, k, e⟩ := m
    rw [← e]
    exact ⟨Subfield.closure_mono (Finset.coe_subset.2 sub) (div_mem (n i j) (n k 0)), by
      rw [div_sub_one (z k), map_div₀]; exact div_le_of_le_mul₀ zero_le zero_le (h i j k e.symm)⟩
  have b σ j : R (θ σ j) := j.rec (a _ _ (by simp [R])) fun j r => a _ _ ⟨(Subfield.closure_le (t := (Subfield.closure (K : Set Qbar)).comap φ)).2
    (fun x m => Subfield.subset_closure (nor φ x m)) r.1, by simpa using (f.v_eq _).trans_le r.2⟩
  refine ⟨θ, fun σ => if σ ∈ Set.range α.type then c σ 0 else 1, ⟨fun σ j => by simpa using P.v.map_one_add_of_lt ((b σ j).2.trans_lt l), ⟨K, (b · · |>.1)⟩,
    fun σ => ?_, fun i j m => ite_eq_right (m ·.2), fun i => (t i).of_le (good_congr (t i).mem fun j ⟨k, e⟩ => ?_) (by simp [θ, g, z])⟩, (b · · |>.2)⟩
  · obtain ⟨i, rfl⟩ | m := em (σ ∈ Set.range α.type); exacts [by simp [z], by rw [ite_eq_right m]; simp]
  · obtain ⟨x, w⟩ : ∃ x, θ (α.type i) j = g (α.type i) j x := by cases j <;> exact ⟨_, rfl⟩
    simp [w, g, ← e, mul_div_cancel₀ _ (z k)]

theorem Twisted.exists_normal (t : α.Twisted φ P θ Ω) : ∃ X : Model A H.Λ P, α.Normal φ X H.b (α.twisted φ P θ Ω) :=
  H.exists_normal s f (c := fun σ j => Ω (turn φ j σ) * θ σ j) t.top fun _ =>
    numbers_mul ⟨.image Ω .univ, fun _ => Subfield.subset_closure (by simp)⟩ (t.field.imp fun _ h => h _)

theorem Twisted.shift (t : α.Twisted φ P θ Ω) {r} (o : ∀ σ : M →+* Qbar, turn φ r σ = σ) : α.Twisted φ P (fun σ j => θ σ (j + r)) Ω :=
  ⟨fun _ _ => t.unit .., t.field.imp fun _ h _ _ => h _ _, t.ne_zero, fun i j m => by
    rw [add_right_comm]; exact t.twist i _ (by rwa [add_right_comm, turn_add, o]), fun i => by simpa only [turn_add, o] using H.top_shift s f (t.top i) (o _)⟩

end

variable (t : α.Twisted φ P θ Ω) (n : α.Normal φ X b (α.twisted φ P θ Ω))
include t n

theorem Twisted.pull_eq (g : Matrix κ κ M) {ψ} (l : X.Lifts X (α.base (fun l => ∑ k, α.act (g k l) (b k)) * (α.base b)⁻¹) ψ) (i k) :
    (ψ.map P.ring.subtype).pull (α.quasi φ P.p θ (α.type i) k) = ∑ l, α.type i (g k l) • α.quasi φ P.p θ (α.type i) l := by
  have e := congr($((n.lifts_base (a := fun l => ∑ k, α.act (g k l) (b k))
    (U := .of fun i j => if α.type j = α.type i then α.type i (g (α.col i) (α.col j)) else 0) (by
    ext i j; refine .trans ?_ (α.base_mulVec ..).symm; simp [base, mul_comm])).1 l) (α.idx i k))
  rw [Germ.ofMatrix_comp_apply] at e
  simp only [Germ.comp_apply, of_apply, ite_smul, zero_smul, ← sum_idx, normalLog_apply, series_twisted, type_idx, col_idx, map_smul,
    smul_comm (α.type i _), ← Finset.smul_sum] at e
  exact smul_right_injective _ (t.ne_zero _) e

theorem Twisted.pull_scalar {x ψ} (l : X.Lifts X (diagonal (α.type · x)) ψ) (i k) :
    (ψ.map P.ring.subtype).pull (α.quasi φ P.p θ (α.type i) k) = α.type i x • α.quasi φ P.p θ (α.type i) k := by
  simpa [apply_ite (α.type i)] using t.pull_eq n (.of fun k l => if k = l then x else 0) (ψ := ψ) (by
    simpa [apply_ite α.act, DFunLike.ite_apply, base_act, mul_nonsing_inv_cancel_right _ _ (n.isUnit.1.map detMonoidHom)]) i k

theorem Twisted.congr_of_quasi {ψ χ : Germ ι ι P.ring} (h : ∀ i k, (ψ.map P.ring.subtype).pull (α.quasi φ P.p θ (α.type i) k) -
    (χ.map P.ring.subtype).pull (α.quasi φ P.p θ (α.type i) k) ∈ P.ball ι (P.v P.p)) (i d) : P.v (coeff d (ψ i - χ i)).1 ≤ P.v P.p := by
  obtain ⟨δ, e⟩ : ∃ δ : X.law.Pt ι, δ = ⟨ψ⟩ - ⟨χ⟩ := ⟨_, rfl⟩
  replace h i : X.ev δ (α.quasi φ P.p θ (α.type i) (α.col i)) ∈ P.ball ι (P.v P.p) := by
    have q := congr((Germ.ofMatrix (α.base b)⁻¹).comp $(α.normal_iff.1 n) i)
    rw [← Germ.comp_assoc, Germ.ofMatrix_comp, nonsing_inv_mul _ (n.isUnit.1.map detMonoidHom), Germ.ofMatrix_one, Germ.id_comp,
      normalLog_apply, series_twisted, ← inv_smul_eq_iff₀ (t.ne_zero _), Germ.ofMatrix_comp_apply] at q
    have l : X.law.IsLog P.ring.subtype (α.quasi φ P.p θ (α.type i) (α.col i)) := by simp [← q, Law.IsLog, X.log_add, Finset.sum_add_distrib]
    rw [← l.pt_apply, e, map_sub, l.pt_apply, l.pt_apply]; exact h _ _
  have small m : ∀ i (d : ι →₀ ℕ), d.degree ≤ m → P.v (coeff d (δ.germ i)).1 ≤ P.v P.p := by
    induction m with
    | zero => simp [Finsupp.degree_eq_zero_iff]
    | succ m ih =>
      obtain ⟨y, c⟩ : ∃ y : Germ ι ι Qbar, ∀ i d, coeff d (y i) = if d.degree ≤ m then (coeff d (δ.germ i)).1 else 0 :=
        ⟨⟨fun i d => if d.degree ≤ m then (coeff d (δ.germ i)).1 else 0, fun i =>
          (ite_eq_left (e := (0 : Qbar)) (Nat.zero_le m)).trans (congrArg Subtype.val (δ.germ.const i))⟩, fun _ _ => rfl⟩
      have b i : y i ∈ P.ball ι (P.v P.p) := fun d => by rw [c]; split_ifs with l; exacts [ih i d l, by simp]
      intro i d l
      have u : P.v (coeff d (y.pull (α.quasi φ P.p θ (α.type i) (α.col i)))) ≤ P.v P.p := by
        rw [Germ.coeff_pull]; refine P.v.map_sum_le fun x _ => ?_
        by_cases z : coeff x (α.quasi φ P.p θ (α.type i) (α.col i)) = 0; · simp [z]
        obtain ⟨k, j, rfl, g⟩ := t.lacunary _ _ x z
        have w r : y k ^ r ∈ P.ball ι (P.v P.p ^ r) := by
          induction r with
          | zero => rw [pow_zero, pow_zero]; exact (P.unitBall ι).one_mem
          | succ r w => simpa only [pow_succ] using mul_mem_ball w (b k)
        rw [map_mul, Germ.mono_single]
        refine (mul_le_mul' le_rfl ((w _ d).trans (pow_le_pow_of_le_one zero_le P.v_lt.le (Nat.lt_pow_self P.prime.one_lt)))).trans ?_
        rw [pow_succ, ← mul_assoc]; exact mul_le_of_le_one_left' g
      have z := mem_deep.1 (Germ.pull_sub_mem (x := δ.germ.map P.ring.subtype) (y := y) (n := m) (fun i => mem_deep.2 fun d l => by simp [c, Nat.le_of_lt_succ l])
        (deep_anti P.prime.two_le (α.normalLog_sub_mem (φ := φ) (c := fun σ j => θ σ j / P.p ^ α.steps φ σ j) i))) d (by omega)
      rw [normalLog_apply, ← quasi] at z
      simp only [map_sub, map_smul, Germ.pull_X, Germ.map_apply, coeff_map, Subring.subtype_apply, steps_zero, pow_zero, div_one, smul_eq_mul] at z
      have : P.v (θ (α.type i) 0 * ((coeff d (δ.germ i)).1 - coeff d (y i))) ≤ P.v P.p :=
        le_of_eq_of_le (congrArg P.v (by linear_combination -z)) (P.v.map_sub_le (h i d) u)
      rw [map_mul, t.unit, one_mul] at this
      simpa using P.v.map_add_le this (b i d)
  let I : Ideal P.ring := ⟨⟨⟨{x | P.v x ≤ P.v P.p}, P.v.map_add_le⟩, by simp⟩, fun c x h => by simpa using mul_le_mul' (P.v_le c) h⟩
  have z : X.law.mapPt (Ideal.Quotient.mk I) δ = 0 := Law.Pt.ext <| Germ.ext fun i => MvPowerSeries.ext fun d => Ideal.Quotient.eq_zero_iff_mem.2 (small _ i d le_rfl)
  rw [e, map_sub, sub_eq_zero] at z
  exact (Ideal.Quotient.eq (I := I) (x := coeff d (ψ i)) (y := coeff d (χ i))).1 (by simpa using congr(coeff d (($z).germ i)))

omit n in
theorem Twisted.exists_sharp (H : α.Host P) (s : P.Separates M) (f : P.Frobenius 1 φ) : ∃ (π : M) (r m : ℕ), 0 < r ∧ IsIntegral ℤ π ∧
    π * IsCMField.complexConj M π = P.p ^ r ∧ (∀ σ : M →+* Qbar, turn φ r σ = σ) ∧ ∀ i k, α.type i π • α.quasi φ P.p (fun σ j => θ σ (j + r * m)) (α.type i) k -
      (Germ.pow (P.p ^ r)).pull (α.quasi φ P.p (fun σ j => θ σ (j + r * m)) (α.type i) k) ∈ P.ball ι (P.v P.p) := by
  obtain ⟨X, n⟩ := t.exists_normal H s f
  obtain ⟨π, r, h, o⟩ : ∃ π r, α.IsFrobenius X π r ∧ ∀ σ : M →+* Qbar, turn φ r σ = σ :=
    let ⟨π, r, h⟩ := exists_isFrobenius α X H.frame; let ⟨q, p, o⟩ := exists_turn M φ; ⟨_, _, h.pow p, fun σ => mul_comm q _ ▸ turn_mul (o σ) _⟩
  obtain ⟨ψ, l, e⟩ := h.exists_germ
  choose C q using fun i => t.mem f n (α.type i) (α.col i)
  obtain ⟨m, le⟩ := (Filter.eventually_all.2 fun i => ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one P.v_lt).const_mul (C i)).eventually_le_const
    (u := P.v P.p) (by simpa using P.v_p_pos)).exists
  refine ⟨π, r, m, h.pos, h.integral, h.mul_conj, o, fun i k d => ?_⟩
  have c (Q : MvPowerSeries ι Qbar) i j : coeff (.single i (P.p ^ (j + r))) ((Germ.pow (P.p ^ r)).pull Q) = coeff (.single i (P.p ^ j)) Q := by
    rw [Germ.pow_pull, ← coeff_expand_smul (P.p ^ r) (NeZero.ne _) Q]; simp [pow_add, mul_comm]
  obtain ⟨a, j, rfl⟩ | z := em (∃ a j, Finsupp.single a (P.p ^ (j + r)) = d)
  · have b := (q (α.idx i k)).congr ⟨ψ⟩ ⟨.pow (P.p ^ r)⟩ (by simpa) (.single a (P.p ^ (j + r * m + r)))
    simp only [Model.ev, type_idx, col_idx, t.pull_scalar n l, Germ.map_pow, map_sub, c, coeff_smul, coeff_quasi, turn_add, o, turn_mul (o _)] at b ⊢
    split_ifs at b ⊢; swap; · simp
    have g : m ≤ α.steps φ (α.type a) (r * m) := by
      rw [α.steps_mul (o _), ← Nat.sub_add_cancel h.pos, steps_add, steps_type]; nlinarith
    refine le_of_eq_of_le ?_ ((mul_le_mul' b (pow_le_pow_of_le_one zero_le P.v_lt.le g)).trans (le _))
    rw [← map_pow, ← map_mul, add_right_comm]; congr 1
    simp only [steps_add, o, turn_mul (o _), pow_add]; field_simp [P.p_ne_zero]
  rw [map_sub, show coeff d ((Germ.pow (P.p ^ r)).pull (α.quasi φ P.p (fun σ j => θ σ (j + r * m)) (α.type i) k)) = 0 from by_contra fun h => by
    obtain ⟨e, g, rfl⟩ := support_expand_subset _ (NeZero.ne _) _ h
    obtain ⟨i, j, rfl⟩ : ∃ i j, Finsupp.single i (P.p ^ j) = e := 
      by_contra fun n => g (α.coeff_quasi_eq_zero (φ := φ) (θ := fun σ j => θ σ (j + r * m)) n (α.type i) k)
    exact z ⟨i, j, by simp [pow_add, mul_comm]⟩, sub_zero, coeff_smul]
  obtain ⟨a, j, rfl⟩ | w := em (∃ a j, Finsupp.single a (P.p ^ j) = d); swap; · simp [coeff_quasi_eq_zero w]
  rw [coeff_quasi]; split_ifs with w; swap; · simp
  obtain ⟨x, g⟩ : ∃ x, r = x + 1 + j := ⟨r - j - 1, by_contra fun g => z ⟨a, j - r, by congr; omega⟩⟩
  rw [map_mul, α.shimura_taniyama s f H.frame h o, ← w.2, α.steps_turn (o _), map_div₀, t.unit, g, steps_add, w.2, steps_add, steps_type, map_pow,
    mul_one_div, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ P.v_p_pos.ne')]
  exact pow_le_of_le_one zero_le P.v_lt.le (by omega)

end SteinbergForms.Abelian.Torus.Power
