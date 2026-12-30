import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Ample
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.JacobiCriterion

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open Filter IsLocalRing MvPowerSeries

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H H' : Matrix ι ι ℂ} {Λ : Submodule ℤ V} {f g σ : Fn ι} {q m n : ℕ}
  {O : ValuationSubring ℂ} {a : V}

theorem differentiable_tr (d : Differentiable ℂ f) (a) : Differentiable ℂ (tr A H a f) := differentiable_shift d _
theorem jet_eq : A.jet H f a = taylor (tr A H a f) := rfl
theorem hasTaylor_jet (d : Differentiable ℂ f) (a) : HasTaylor (tr A H a f) (A.jet H f a) := hasTaylor_taylor (differentiable_tr d a)
theorem constantCoeff_jet (d : Differentiable ℂ f) : constantCoeff (A.jet H f a) = val A H f a := by rw [(hasTaylor_jet d a).constantCoeff_eq, val_apply]
@[simp] theorem jet_one : A.jet 0 1 a = 1 := by simp [jet_eq]
@[simp] theorem jet_zero : A.jet H 0 a = 0 := by simp [jet_eq]

theorem jet_mul (d : Differentiable ℂ f) (e : Differentiable ℂ g) : A.jet (H + H') (f * g) a = A.jet H f a * A.jet H' g a := by
  rw [jet_eq, tr_mul, ((hasTaylor_jet d a).mul (hasTaylor_jet e a)).taylor_eq]

theorem jet_pow (d : Differentiable ℂ f) : A.jet (n • H) (f ^ n) a = A.jet H f a ^ n := by rw [jet_eq, tr_pow, ((hasTaylor_jet d a).pow n).taylor_eq]

theorem jet_add (d : Differentiable ℂ f) (e : Differentiable ℂ g) : A.jet H (f + g) a = A.jet H f a + A.jet H g a := by
  rw [jet_eq, map_add, ((hasTaylor_jet d a).add (hasTaylor_jet e a)).taylor_eq]

theorem jet_smul (d : Differentiable ℂ f) (c : ℂ) : A.jet H (c • f) a = c • A.jet H f a := by rw [jet_eq, map_smul, ((hasTaylor_jet d a).smul c).taylor_eq]

theorem eq_of_jet (d : Differentiable ℂ f) (e : Differentiable ℂ g) (h : A.jet H f a = A.jet H g a) : f = g := by
  rw [← sub_eq_zero, ← tr_eq_zero (A := A) (H := H) (a := a), map_sub, eq_of_taylor (differentiable_tr d a) (differentiable_tr e a) h, sub_self]

theorem one_mem_integralSections : 1 ∈ integralSections A 0 Λ O := ⟨⟨differentiable_const _, fun a _ => tr_one a⟩, fun _ => by simp⟩

variable (A Λ O a) in
def ratios : Set (MvPowerSeries ι ℂ) :=
  {u | ∃ H, A.Ample Λ H ∧ ∃ f ∈ integralSections A H Λ O, ∃ g ∈ integralSections A H Λ O, O.valuation (val A H g a) = 1 ∧ A.jet H f a = u * A.jet H g a}

variable [Λ.IsLattice ℚ]

theorem ratios_subset (a b) : ratios A Λ O a ⊆ ratios A Λ O b := by
  rintro u ⟨H, am, f, i, g, j, one, e⟩
  obtain ⟨_ | n, p, m⟩ := exists_nsmul Λ (a - b)
  · omega
  have big := am.nsmul p
  have d : a - b ∈ dual A ((n + 1) • H) Λ := fun l h => by simpa only [Torus.nsmul_form, form_nsmul] using am.2.int m h
  rw [succ_nsmul'] at big d
  have p := Pos.of big
  obtain ⟨c, -, k⟩ := p.tr_tr b (a - b)
  have key {f} (i : f ∈ integralSections A H Λ O) : A.jet (H + n • H) (tr A (H + n • H) (a - b) (f * g ^ n)) b = c • (A.jet H f a * A.jet (n • H) (g ^ n) a) := by
    rw [jet_eq, k, add_sub_cancel, ← map_smul, ← jet_eq, jet_smul (i.1.1.mul (j.1.1.pow n)), jet_mul i.1.1 (j.1.1.pow n)]
  refine ⟨_, big, _, p.translate_mem_integralSections (mul_mem_integralSections i (pow_mem_integralSections j n)) d, _, p.translate_mem_integralSections (mul_mem_integralSections j (pow_mem_integralSections j n)) d, ?_, ?_⟩
  · rw [p.val_tr, val_mul, val_pow]; simp [one]
  · rw [key i, key j, e, mul_smul_comm, mul_assoc]

omit [Λ.IsLattice ℚ] in
theorem div_mem_ratios (am : A.Ample Λ H) (i : f ∈ integralSections A H Λ O) (j : g ∈ integralSections A H Λ O) (one : O.valuation (val A H g a) = 1) (c : O) :
    A.jet H f a * (A.jet H g a)⁻¹ + C c.1 ∈ ratios A Λ O a := by
  refine ⟨H, am, f + c.1 • g, add_mem i (Submodule.smul_mem _ c j), g, j, one, ?_⟩
  rw [jet_add i.1.1 (j.1.1.const_smul _), jet_smul j.1.1, add_mul, mul_assoc, MvPowerSeries.inv_mul_cancel, mul_one, smul_eq_C_mul]
  rw [constantCoeff_jet j.1.1]; intro z; simp [z] at one

variable [DecidableEq ι]

variable (A Λ O) in
structure Coord (log : Germ ι ι ℂ) : Prop where
  isUnit : IsUnit (jacobian log)
  int {a : V} : ∀ u ∈ ratios A Λ O a, log.pull u ∈ series ι O.toSubring
  onto (i : ι) : ∃ u ∈ ratios A Λ O 0, log.pull u = X i

section
variable {ρ Ω : Type} [Field Ω] [Algebra (ResidueField O) Ω] (π : (V → ResidueField O) →ₐ[ResidueField O] Ω) (b : ρ → Fn ι) {P Q : MvPolynomial ρ O}

variable (A H Λ σ) in
structure Rep (n : ℕ) (f : Fn ι) (P : MvPolynomial ρ O) : Prop where
  mem : f ∈ integralSections A (n • H) Λ O
  jet (a : V) : val A H σ a ≠ 0 → A.jet (n • H) f a = P.aeval (fun j => A.jet H (b j) a * (A.jet H σ a)⁻¹) * A.jet H σ a ^ n
  red : π (red A (n • H) O f) = (P.map (residue O)).aeval (fun j => π (red A H O (b j)) / π (red A H O σ)) * π (red A H O σ) ^ n

variable {π b}
omit [Λ.IsLattice ℚ] [DecidableEq ι]

theorem Rep.const (c : O) : Rep A H Λ σ π b 0 (c • 1) (.C c) := by
  constructor <;> rw [zero_nsmul]
  · exact Submodule.smul_mem _ c one_mem_integralSections
  · exact fun a _ => (jet_smul (f := 1) (differentiable_const _) c).trans (by simp [Algebra.algebraMap_eq_smul_one]; rfl)
  · rw [red_smul c (one_mem_integralSections (Λ := Λ)).2, red_one, map_smul]; simp [Algebra.smul_def]

theorem Rep.one : Rep A H Λ σ π b 0 1 1 := by simpa using Rep.const (A := A) (H := H) (Λ := Λ) (σ := σ) (π := π) (b := b) 1

theorem Rep.mul (x : Rep A H Λ σ π b n f P) (y : Rep A H Λ σ π b m g Q) : Rep A H Λ σ π b (n + m) (f * g) (P * Q) := by
  constructor <;> rw [add_nsmul]
  · exact mul_mem_integralSections x.1 y.1
  · intro a h; rw [jet_mul x.1.1.1 y.1.1.1, x.2 a h, y.2 a h, map_mul]; ring
  · rw [red_mul x.1.2 y.1.2, map_mul, x.3, y.3, map_mul, map_mul]; ring

theorem Rep.add (x : Rep A H Λ σ π b n f P) (y : Rep A H Λ σ π b n g Q) : Rep A H Λ σ π b n (f + g) (P + Q) :=
  ⟨add_mem x.1 y.1, fun a h => by rw [jet_add x.1.1.1 y.1.1.1, x.2 a h, y.2 a h, map_add, add_mul],
    by rw [red_add x.1.2 y.1.2, map_add, x.3, y.3, map_add, map_add, add_mul]⟩

theorem Rep.base (s : σ ∈ integralSections A H Λ O) : Rep A H Λ σ π b 1 σ 1 := by constructor <;> simp [s]

theorem Rep.var {j} (s : σ ∈ integralSections A H Λ O) (n : π (Reduction.red A H O σ) ≠ 0) (i : b j ∈ integralSections A H Λ O) : Rep A H Λ σ π b 1 (b j) (.X j) :=
  ⟨by simpa, fun a h => by simp [mul_assoc, constantCoeff_jet s.1.1, h], by simp [n]⟩

theorem Rep.mono (x : Rep A H Λ σ π b n f P) (s : σ ∈ integralSections A H Λ O) (l : n ≤ m) : ∃ g, Rep A H Λ σ π b m g P := by
  induction m, l using Nat.le_induction with
  | base => exact ⟨f, x⟩
  | succ m _ ih => exact let ⟨g, y⟩ := ih; ⟨_, by simpa using y.mul (.base s)⟩

end

namespace Good
variable (G : Good A q O) {ρ : Type} [Fintype ρ] {b : ρ → Fn ι}
include G

omit [DecidableEq ι] in
theorem finrank_red {Ω : Type} [Field Ω] [Algebra (ResidueField O) Ω] (π : (V → ResidueField O) →ₐ[ResidueField O] Ω) (am : A.Ample Λ H) {x : ρ → Ω}
    (i : LinearIndependent (ResidueField O) x) (h : ∀ j, ∃ f ∈ integralSections A H Λ O, π (red A H O f) = x j) : Fintype.card ρ ≤ A.vol Λ H := by
  classical
  obtain ⟨r, b, a, e, int⟩ := G.exists_basis am
  rw [← Torus.finrank_theta am.1 am.even, Module.finrank_eq_card_basis b, Nat.cast_le]
  refine (linearIndependent_le_span_aux' x i (Set.range fun i => π (red A H O (b i))) (Set.range_subset_iff.2 fun j => ?_)).trans (Fintype.card_range_le _)
  obtain ⟨f, m, k⟩ := h j
  rw [← k]
  refine red_mem (s := Set.range fun i => (b i).1) (Set.range_subset_iff.2 fun i => (int i).2) (Set.forall_mem_range.2 fun i => Submodule.subset_span ⟨i, rfl⟩) ?_
  rw [eq_sum e m.1]
  exact sum_mem fun i _ => smul_mem_of_le (mem_bdd.1 m.2 _) (Submodule.subset_span ⟨i, rfl⟩)

omit [DecidableEq ι] [Fintype ρ] in
theorem eventually_relation (am : A.Ample Λ H) (span : Submodule.span O (Set.range b) = integralSections A H Λ O) (pow : ∀ n > 0, integralSections A (n • H) Λ O ≤ integralSections A H Λ O ^ n)
    (mσ : σ ∈ integralSections A H Λ O) (one : nrm A q O H σ = 1) {s : Finset ρ} (big : Fintype.card ι < s.card) : ∀ᶠ a in generic A q O,
    let x (j) := A.jet H (b j) a * (A.jet H σ a)⁻¹
    ∃ P : MvPolynomial ρ O, P.aeval x = 0 ∧ (∃ j, O.valuation (constantCoeff ((P.pderiv j).aeval x)) = 1) ∧
      ∀ j ∉ s, O.valuation (constantCoeff ((P.pderiv j).aeval x)) < 1 := by
  classical
  obtain ⟨Ω, _, _, π, gen⟩ := G.exists_isGeneric
  have ne := gen.ne_zero (.of am mσ.1) one
  have var (j) : Rep A H Λ σ π b 1 (b j) (.X j) := .var mσ ne (span.le (Submodule.subset_span ⟨j, rfl⟩))
  have rep (P) : ∃ n > 0, ∃ f, Rep A H Λ σ π b n f P := by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨1, one_pos, (Rep.const c).mono mσ zero_le⟩
    | mul_X P j h => exact let ⟨n, _, f, x⟩ := h; ⟨_, n.succ_pos, _, x.mul (var j)⟩
    | add P Q h k =>
      obtain ⟨n, p, f, x⟩ := h
      obtain ⟨m, -, g, y⟩ := k
      exact ⟨n + m, by omega, _, (x.mono mσ le_self_add).choose_spec.add (y.mono mσ le_add_self).choose_spec⟩
  obtain ⟨P, zero, j, nz⟩ := exists_pderiv_ne (k := ResidueField O) (x := fun j : s => π (red A H O (b j)) / π (red A H O σ)) fun ind => by
    obtain ⟨N, large⟩ := exists_nat_gt (s.card ^ Fintype.card ι * A.vol Λ H)
    have pos : 0 < N := Nat.cast_pos.1 (lt_of_le_of_lt (by have := A.vol_pos (Λ := Λ) am.1; positivity) large)
    let E (e : s → Fin N) : s →₀ ℕ := Finsupp.equivFunOnFinite.symm (e ·)
    have le := G.finrank_red π (am.nsmul (k := s.card * N) (Nat.mul_pos (by omega) pos))
      (((MvPolynomial.basisMonomials s (ResidueField O)).linearIndependent.comp E fun _ _ h => funext fun i => Fin.ext congr($h i)).map'
        (LinearMap.mulRight _ (π (red A H O σ) ^ (s.card * N)) ∘ₗ (MvPolynomial.aeval _).toLinearMap)
        (LinearMap.ker_eq_bot.2 ((mul_left_injective₀ (pow_ne_zero _ ne)).comp ind))) fun e => by
      obtain ⟨f, r⟩ := (rel_prod (R := Rep A H Λ σ π b) .one .mul (fun j : s => var j) (e ·) .univ).mono mσ (m := s.card * N)
        (by simpa using Finset.sum_le_card_nsmul .univ (fun j => (e j).1) N fun j _ => (e j).2.le)
      exact ⟨f, r.1, r.3.trans (by simp [MvPolynomial.aeval_monomial, E])⟩
    have : (N : ℝ) ^ (Fintype.card ι + 1) ≤ N ^ s.card := pow_le_pow_right₀ (by exact_mod_cast pos) big
    rw [Torus.vol_nsmul] at le
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Nat.cast_mul, mul_pow, pow_succ] at le this
    nlinarith [mul_lt_mul_of_pos_left large (pow_pos (Nat.cast_pos.2 pos) (Fintype.card ι))]
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (residue O) residue_surjective P
  obtain ⟨n, p, f, x⟩ := rep (P.rename (↑))
  obtain ⟨m, p', g, y⟩ := rep ((P.rename (↑)).pderiv j.1)
  have sf := Sec.of (am.nsmul p) x.1.1
  have sg := Sec.of (am.nsmul p') y.1.1
  have lt : nrm A q O (n • H) f < 1 := ((G.nrm_le_one sf).2 x.1.2).lt_of_ne fun e => gen.ne_zero sf e <| by
    rw [x.3, MvPolynomial.map_rename, MvPolynomial.aeval_rename]; exact mul_eq_zero_of_left zero _
  have unit : nrm A q O (m • H) g = 1 := ((G.nrm_le_one sg).2 y.1.2).eq_of_not_lt fun l => mul_ne_zero nz (pow_ne_zero m ne) <| by
    have e := y.3
    rwa [show red A (m • H) O g = 0 from funext fun a => not_not.1 (by rw [red_apply]; exact res_ne_zero.not.2 ((G.le_nrm sg a).trans_lt l).ne),
      map_zero, MvPolynomial.pderiv_rename Subtype.val_injective, MvPolynomial.map_rename, MvPolynomial.aeval_rename, ← MvPolynomial.pderiv_map, eq_comm] at e
  obtain ⟨c, small, k, mk, rfl⟩ : ∃ c : O, O.valuation c < 1 ∧ ∃ k ∈ integralSections A (n • H) Λ O, f = c.1 • k := by
    obtain rfl | z := eq_or_ne f 0
    · exact ⟨0, by simp, 0, zero_mem _, by simp⟩
    obtain ⟨c, e⟩ := O.valuation_surjective (nrm A q O (n • H) f)
    have z : c ≠ 0 := by simpa [← e, -nsmul_eq_mul] using G.nrm_ne_zero sf z
    exact ⟨⟨c, O.mem_of_valuation_le_one _ (e.trans_le lt.le)⟩, e.trans_lt lt, c⁻¹ • f,
      ⟨(A.theta ..).smul_mem _ x.1.1, (G.nrm_le_one (sf.smul _)).1 (by rw [G.nrm_smul sf, ← e]; simp [z])⟩, (smul_inv_smul₀ z f).symm⟩
  obtain ⟨Q, z⟩ : ∃ Q, Rep A H Λ σ π b n k Q := by
    refine Submodule.pow_induction_on_right' (C := fun n k _ => ∃ Q, Rep A H Λ σ π b n k Q) _ 
      (fun c => ⟨.C c, by rw [Algebra.algebraMap_eq_smul_one]; exact .const c⟩)
      (fun _ _ _ _ _ ⟨_, x⟩ ⟨_, y⟩ => ⟨_, x.add y⟩) (fun n k _ ⟨Q, x⟩ u h => ?_) (pow n p mk)
    suffices ∃ R, Rep A H Λ σ π b 1 u R from let ⟨_, y⟩ := this; ⟨_, x.mul y⟩
    replace h := span.ge h
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact ⟨_, var j⟩
    | zero => exact ⟨_, by simpa using (Rep.const (π := π) (b := b) 0).mul (.base mσ)⟩
    | add _ _ _ _ x y => exact ⟨_, x.choose_spec.add y.choose_spec⟩
    | smul c _ _ x => exact ⟨_, by simpa using (Rep.const c).mul x.choose_spec⟩
  filter_upwards [sg.eventually, (Sec.of am mσ.1).eventually] with a ga sa u
  rw [one] at sa
  have s0 : val A H σ a ≠ 0 := fun e => by simp [e] at sa
  have size {n f P} (r : Rep A H Λ σ π b n f P) : O.valuation (constantCoeff (P.aeval u)) = O.valuation (val A (n • H) f a) := by
    rw [← constantCoeff_jet r.1.1.1, r.2 a s0]; simp [constantCoeff_jet mσ.1.1, sa, u]
  have tiny (j) : O.valuation (constantCoeff (((.C c * Q).pderiv j).aeval u)) < 1 := by
    obtain ⟨n, -, f, r⟩ := rep (Q.pderiv j)
    rw [MvPolynomial.pderiv_C_mul, map_mul, map_mul, map_mul, size r, MvPolynomial.aeval_C]
    exact (mul_le_of_le_one_right' (mem_bdd.1 r.1.2 a)).trans_lt small
  refine ⟨P.rename (↑) - .C c * Q, ?_, ⟨j, ?_⟩, fun i h => ?_⟩
  · rw [map_sub, sub_eq_zero]
    refine mul_right_cancel₀ (pow_ne_zero n fun e => s0 (by rw [← constantCoeff_jet mσ.1.1, e, map_zero]) : A.jet H σ a ^ n ≠ 0) ?_
    rw [← x.2 a s0, jet_smul mk.1.1, z.2 a s0, map_mul, MvPolynomial.aeval_C, smul_eq_C_mul, mul_assoc, MvPowerSeries.algebraMap_apply]; rfl
  · rw [map_sub, map_sub, map_sub, Valuation.map_sub_eq_of_lt_left] <;> rw [size y, ga, unit]
    exact tiny j
  · rw [map_sub, MvPolynomial.pderiv_eq_zero_of_notMem_vars fun m => let ⟨k, _, e⟩ := MvPolynomial.mem_vars_rename _ _ m; h (e ▸ k.2),
      zero_sub, map_neg, map_neg, Valuation.map_neg]
    exact tiny i

theorem exists_coord (am : A.Ample Λ H) (span : Submodule.span O (Set.range b) = integralSections A H Λ O) (pow : ∀ n > 0, integralSections A (n • H) Λ O ≤ integralSections A H Λ O ^ n)
    (mσ : σ ∈ integralSections A H Λ O) (one : nrm A q O H σ = 1) : ∃ a ∈ powAddr q Λ, O.valuation (val A H σ a) = 1 ∧ ∃ (J : ι → ρ) (log : Germ ι ι ℂ), Coord A Λ O log ∧
    ∀ i, log.pull (A.jet H (b (J i)) a * (A.jet H σ a)⁻¹) = C (val A H (b (J i)) a / val A H σ a) + X i := by
  obtain ⟨a, m, sa, rel⟩ := ((G.frequently Λ).and_eventually ((Sec.of am mσ.1).eventually.and
    (eventually_all.2 fun s => eventually_all.2 (G.eventually_relation (s := s) am span pow mσ one)))).exists
  rw [one] at sa
  have s0 : constantCoeff (A.jet H σ a) ≠ 0 := fun e => by simp [← constantCoeff_jet mσ.1.1, e] at sa
  have mem (j) := span.le (Submodule.subset_span ⟨j, rfl⟩)
  let x (j) := A.jet H (b j) a * (A.jet H σ a)⁻¹
  have const (j) : constantCoeff (x j) = val A H (b j) a / val A H σ a := by simp [x, constantCoeff_jet mσ.1.1, constantCoeff_jet (mem j).1.1, div_eq_mul_inv]
  have int (j) : constantCoeff (x j) ∈ O := O.mem_of_valuation_le_one _ (by simpa [const, sa] using mem_bdd.1 (mem j).2 a)
  let S := Algebra.adjoin O (Set.range x)
  let M (n : ℕ) : Submodule O (Fn ι) :=
    { carrier := {f | Differentiable ℂ f ∧ ∃ u ∈ S, A.jet (n • H) f a = u * A.jet H σ a ^ n}
      zero_mem' := ⟨differentiable_const _, 0, by simp⟩
      add_mem' := fun ⟨d, u, i, e⟩ ⟨d', v, j, k⟩ => ⟨d.add d', _, add_mem i j, by rw [jet_add d d', e, k, add_mul]⟩
      smul_mem' := fun c _ ⟨d, u, i, e⟩ => ⟨d.const_smul c.1, c.1 • u, S.smul_mem i c, (jet_smul d c).trans (by rw [e, smul_mul_assoc])⟩ }
  have le (n) : integralSections A H Λ O ^ n ≤ M n := by
    simpa using rel_pow (R := fun n U (_ : ℕ) => U ≤ M n) (c := 1) (a := 1) (b := integralSections A H Λ O) (Submodule.one_le.2 ⟨differentiable_const _, 1, one_mem _, by simp⟩)
      (fun x y => Submodule.mul_le.2 fun f i g j => let ⟨d, u, i, e⟩ := x i; let ⟨d', v, j, k⟩ := y j
        ⟨d.mul d', _, mul_mem i j, by rw [add_nsmul, jet_mul d d', e, k]; ring⟩)
      (span.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨(mem j).1.1, _, Algebra.subset_adjoin ⟨j, rfl⟩, by simp [x, mul_assoc, s0]⟩))) n
  have loc {c u} (h : u ∈ ratios A Λ O c) : ∃ v ∈ S, O.valuation (constantCoeff v) = 1 ∧ u * v ∈ S := by
    obtain ⟨K, ak, f, i, g, j, unit, e⟩ := ratios_subset c a h
    obtain ⟨n, an, p⟩ := ((am.eventually_sub ak.1.1 ak.2).and (eventually_gt_atTop 0)).exists
    obtain ⟨k, l, one⟩ := G.exists_one (.of an) (an.2.of_dvd (by decide)) a
    have key {f} (i : f ∈ integralSections A K Λ O) : ∃ v ∈ S, A.jet K f a * A.jet (n • H - K) k a = v * A.jet H σ a ^ n := by
      have := mul_mem_integralSections i l
      rw [← jet_mul i.1.1 l.1.1]; rw [add_sub_cancel] at this ⊢
      exact (le n (pow n p this)).2
    obtain ⟨v, mv, ev⟩ := key j
    obtain ⟨w, mw, ew⟩ := key i
    refine ⟨v, mv, ?_, (mul_right_cancel₀ (pow_ne_zero n (ne_zero_of_map s0)) (by rw [← ew, e, mul_assoc, ev, mul_assoc]) : w = u * v) ▸ mw⟩
    simpa [constantCoeff_jet mσ.1.1, constantCoeff_jet j.1.1, constantCoeff_jet l.1.1, one, sa, unit, -nsmul_eq_mul] using congr(O.valuation (constantCoeff $ev)).symm
  obtain ⟨J, log, u, base, all⟩ := exists_integral_coords (x := x) int (by
    let D : MvPowerSeries ι ℂ →ₗ[ℂ] ι → ℂ := .pi fun i => coeff (.single i 1)
    have mul (u v) : D (u * v) = constantCoeff u • D v + constantCoeff v • D u := funext (coeff_single_mul u v)
    have sub {u} (h : u ∈ S) : D u ∈ Submodule.span ℂ (Set.range (D ∘ x)) := by
      induction h using Algebra.adjoin_induction with
      | mem _ h => obtain ⟨j, rfl⟩ := h; exact Submodule.subset_span ⟨j, rfl⟩
      | algebraMap r => convert Submodule.zero_mem _; ext; simp [D, MvPowerSeries.algebraMap_apply, coeff_C]
      | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
      | mul _ _ _ _ a b => rw [mul]; exact add_mem (Submodule.smul_mem _ _ b) (Submodule.smul_mem _ _ a)
    have top : ⊤ ≤ Submodule.span ℂ (Set.range (D ∘ x)) := fun c _ => by
      obtain ⟨f, m, z, e⟩ := am.exists_fderiv (dotProductEquiv ℂ ι c)
      have a2 := am.nsmul two_pos
      have e : D (A.jet (2 • H) f 0) = c := funext fun i => ((hasTaylor_jet m.1 0).coeff_single i).trans (by simp [e])
      obtain rfl | n := eq_or_ne f 0
      · simp [← e]
      obtain ⟨r, k⟩ := G.exists_norm_one (.of a2 m) n
      obtain ⟨g, i, one⟩ := G.exists_one (.of a2) (a2.2.of_dvd (by decide)) 0
      obtain ⟨v, -, unit, h⟩ := loc (div_mem_ratios a2 ⟨(A.theta ..).smul_mem r m, (G.nrm_le_one ((Sec.of a2 m).smul r)).1 k.le⟩ i (by rw [one, map_one]) 0)
      have v0 : constantCoeff v ≠ 0 := fun z => by simp [z] at unit
      have r0 : r ≠ 0 := fun z => by rw [G.nrm_smul (.of a2 m)] at k; simp [z] at k
      rw [val_zero] at one
      simpa [mul, jet_smul m.1, constantCoeff_jet m.1, constantCoeff_jet i.1.1, z, one, e, Submodule.smul_mem_iff _ v0, Submodule.smul_mem_iff _ r0, -nsmul_eq_mul] using sub h
    let B := Module.Basis.ofSpan top
    let E := B.indexEquiv (Pi.basisFun ℂ ι)
    choose J hJ using fun i => Module.Basis.ofSpan_subset top ⟨E.symm i, rfl⟩
    refine ⟨J, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
    convert B.linearIndependent.comp _ E.symm.injective
    exact funext hJ) rel
  have pull {u} (h : u ∈ S) : log.pull u ∈ series ι O.toSubring := by
    induction h using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact all j
    | algebraMap r => rw [MvPowerSeries.algebraMap_apply, Germ.pull_C]; exact C_mem_series r.2
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  refine ⟨a, m, sa, J, log, ⟨u, fun u h => ?_, fun i => ⟨_, ratios_subset a 0 (div_mem_ratios am (mem (J i)) mσ sa (-⟨_, int (J i)⟩)), ?_⟩⟩, fun i => const (J i) ▸ base i⟩
  · obtain ⟨v, i, one, j⟩ := loc h
    exact mem_series_of_mul (map_mul log.pull u v ▸ pull j) (pull i) (fun z => by simp_all only [Germ.constantCoeff_pull, map_zero, zero_ne_one])
      (O.mem_of_valuation_le_one _ (by simp [one]))
  · rw [map_add, base i, Germ.pull_C, NegMemClass.coe_neg, map_neg, add_neg_cancel_comm]

end Good
end SteinbergForms.Abelian.Reduction
