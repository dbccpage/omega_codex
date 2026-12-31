import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.GlobalApproximation

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H κ : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [MulAction Γ H]
  [IsLamination P Γ H] [LeafAction P Γ] {p : Polarisation P Γ} {ν μ : Line P Γ H} {w : ℝ} {η : ℝ≥0}

theorem pow_sub_pow_le {x y : Cl} {b : ℝ≥0} (h : ‖x - y‖₊ ≤ η * b) (k : ‖y‖₊ ≤ b) (l : η ≤ 1) : ∀ n : ℕ, ‖x ^ n - y ^ n‖₊ ≤ η * b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [show x ^ (n + 1) - y ^ (n + 1) = (x ^ n - y ^ n) * (x - y + y) + (x - y) * y ^ n by ring]; apply ultra_add <;> rw [nnnorm_mul]
    · grw [pow_sub_pow_le h k l n, ultra_add (h.trans (mul_le_of_le_one_left' l)) k, pow_succ, mul_assoc]
    · grw [h, nnnorm_pow, k, pow_succ', mul_assoc]

theorem sum_pow_of_subsingleton {t : κ → Cl} (h : t.support.Subsingleton) (F : Finset κ) {n : ℕ} (o : n ≠ 0) :
    (∑ a ∈ F, t a) ^ n = ∑ a ∈ F, t a ^ n := by
  by_cases! k : ∀ a ∈ F, t a = 0
  · simp +contextual [k, o]
  obtain ⟨a, m, k⟩ := k
  have (b) (_ : b ∈ F) (n : b ≠ a) : t b = 0 := by_contra fun x => n (h x k)
  rw [Finset.sum_eq_single_of_mem a m this, Finset.sum_eq_single_of_mem a m (by simp_all)]

variable (σ H p)

private theorem unit_aux (R T) (def_η : η = (ℓ : ℝ≥0)⁻¹ ^ (T : ℕ)) : ∀ᶠ R' in atTop, ∀ j > (0 : ℕ), ∀ ν ξ μ : Line P Γ H,
    ξ = ν + j • .polar H p + j • .polar H p → μ.factor = ξ.factor → (∀ g z, η ^ j * ξ.ω g z ≤ (ℓ : ℝ≥0)⁻¹ * μ.ω g z) → ∀ Z C, IsCompact C → Z ⊆ C →
      MeasurableSet Z → Bundles.Alone P Γ R Z → ∀ u : P → Cl, IsFn ⊥ u → (∀ g ∈ Z, ∀ z ∈ region P R, ‖u z‖₊ ≤ ξ.ω g z) →
        (∀ g ∈ Z, ∀ z ∈ region P R', z ∉ region P R → ‖u z‖₊ ≤ η ^ j * ξ.ω g z) → (∀ g ∈ Z, ∀ z ∈ region P R, ‖u z‖₊ ≤ μ.ω g z) →
          Line.Unit σ 0 μ {x ∈ Z ×ˢ region P R | ‖u x.2‖₊ = μ.ω x.1 x.2} := by
  classical
  have pos : 0 < η := def_η ▸ pow_pos inv_ell_pos T
  obtain ⟨D₀, n₀, l₀, e₀, d₀⟩ := exists_cutoff p.ample R
  obtain ⟨R₁, ge, far⟩ := ((eventually_ge_atTop R).and (d₀ _ pos)).exists
  filter_upwards [eventually_ge_atTop R₁, exists_isSect σ H p R₁ pos, runge_pow p.ample R₁ pos]
    with R' ge' h fixed j j0 ν ξ μ e fac deep Z C c s m alone u fn big small le w o
  obtain ⟨D₁, n₁, l₁, e₁, d₁⟩ := exists_cutoff p.ample R'
  have inv (x) : η * x ≤ x := mul_le_of_le_one_left' (def_η ▸ pow_le_one' inv_ell_lt_one.le T)
  let D (z : P) := D₀ z ⊔ η * D₁ z
  have nef : Nef ⊥ D := n₀.sup (.mul (by simpa [def_η] using Nef.ell (-T)) n₁)
  have l (z) : D z ≤ p.ω z := max_le (l₀ z) ((inv _).trans (l₁ z))
  have eq (g z) : ξ.ω g z = ν.ω g z * p.ω z ^ j * p.ω z ^ j := by simp [e]
  have bound (n : ℕ) : ∀ g ∈ Z, ∀ z ∈ region P R', ‖u z ^ n‖₊ ≤ (ν.ω g z * D z ^ j * p.ω z ^ j) ^ n := fun g m z r => by
    rw [nnnorm_pow]; gcongr; simp only [D]; by_cases n : z ∈ region P R
    · grw [big g m z n, eq, ← le_max_left, e₀ n]
    · grw [small g m z r n, eq, ← le_max_right, e₁ r]; exact le_of_eq (by ring)
  obtain ⟨f, ψ, sect, zero, bdd, near, conv⟩ := h j j0 ν ξ e Z C c s m D nef l
    (fun η o => ((d₀ η o).and (d₁ η o)).mono fun _ h z n => max_le (h.1 z n) ((inv _).trans (h.2 z n))) w o (fun _ i z => u z ^ expo w i) (.const _)
    (fun _ _ => fn.pow _) fun g m => mem_bounded.2 <| .of_forall fun i => bound _ g m
  let v (g : H) (z : P) := if g ∈ Z ∧ z ∈ region P R then u z else 0
  have key {g z x} {n : ℕ} (m : g ∈ Z) (o : n ≠ 0) (a : ‖x‖₊ ≤ (ν.ω g z * D z ^ j * p.ω z ^ j) ^ n)
      (b : z ∈ region P R₁ → ‖x - u z ^ n‖₊ ≤ (η ^ j * (ν.ω g z * D z ^ j * p.ω z ^ j)) ^ n) : ‖x - v g z ^ n‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ * μ.ω g z) ^ n := by
    grw [← deep]; simp only [v, m, true_and]; by_cases r : z ∈ region P R₁
    · specialize b r; grw [l, ← eq] at b; split; exact b
      simpa [o] using ultra_add (y := u z ^ n) b (by grw [nnnorm_pow, small g m z (region_mono ge' r) ‹_›])
    · grw [ite_eq_right (mt (region_mono ge ·) r), zero_pow o, sub_zero, a, show D z ≤ _ from max_le (far z r) (by grw [l₁]), eq]; exact le_of_eq (by ring)
  let V (F : Finset Γ) (g : H) (z : P) := ∑ γ ∈ F, μ.factor γ z * v (γ⁻¹ • g) (γ⁻¹ • z)
  have one {g z} {γ δ : Γ} (a : v (γ⁻¹ • g) (γ⁻¹ • z) ≠ 0) (b : δ⁻¹ • g ∈ Z ∧ δ⁻¹ • z ∈ region P R) : γ = δ :=
    have a := (ite_ne_right_iff.1 a).1
    inv_mul_eq_one.1 (alone _ _ b.1 (by simp [mul_smul, a]) _ b.2 (by simp [mul_smul, a]))
  have total {F : Finset Γ} {g z} {n : ℕ} {x : Γ → Cl} (o : n ≠ 0)
      (h : ∀ γ ∈ F, ‖x γ - v (γ⁻¹ • g) (γ⁻¹ • z) ^ n‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ * μ.ω (γ⁻¹ • g) (γ⁻¹ • z)) ^ n) :
      ‖∑ γ ∈ F, μ.factor γ z ^ n * x γ - V F g z ^ n‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ * μ.ω g z) ^ n := by
    rw [sum_pow_of_subsingleton (fun γ a δ b => one (right_ne_zero_of_mul a) (ite_ne_right_iff.1 (right_ne_zero_of_mul b)).1) F o, ← Finset.sum_sub_distrib]
    exact ultra_sum fun γ m => by rw [mul_pow, ← mul_sub]; exact Line.factor_le (h γ m)
  choose r maps using fun γ : Γ => (LeafAction.isFn (P := P) γ⁻¹).exists_mapsTo
  have approx (R g) : ∀ᶠ F in atTop, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i g z - V F g z ^ expo w i‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * μ.ω g z ^ expo w i := by
    filter_upwards [conv R g] with F h
    filter_upwards [mem_bounded.1 h, scaledExponent_pos o, F.eventually_all.2 fun γ _ => (mem_bounded.1 (bdd (r γ R) (γ⁻¹ • g))).and
      (eventually_imp_distrib_left.2 fun m => mem_bounded.1 (near (γ⁻¹ • g) m))] with i h o k z r
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, Finset.sum_apply, Line.move_apply, ← fac] at h k
    have := total (F := F) (g := g) (z := z) (x := fun γ => ψ (γ⁻¹ • g) i (γ⁻¹ • z)) o.ne' fun γ m => by
      by_cases n : γ⁻¹ • g ∈ Z; exacts [key n o.ne' ((k γ m).1 _ (maps γ R r)) ((k γ m).2 n _), by simp [v, zero, n, o.ne']]
    grw [← pow_le_of_le_one zero_le inv_ell_lt_one.le o.ne', ← mul_pow]; simpa only [sub_add_sub_cancel] using
      ultra_add ((h z r).trans (pow_le_pow_left' (deep g z) _)) this
  have size (F g z) (n : ℕ) : ‖V F g z ^ n‖₊ ≤ μ.ω g z ^ n := (nnnorm_pow ..).trans_le <| pow_le_pow_left' (ultra_sum fun γ _ => by
    rw [nnnorm_mul, ← μ.keeps γ g z]; gcongr; simp only [v]; split_ifs with m; exacts [le _ m.1 _ m.2, by simp]) n
  refine ⟨f, ⟨⟨sect.1, fun R g => (approx R g).exists.elim fun F h => h.mono fun i h z r => ?_, fac ▸ sect.smul⟩, fun T g => ?_⟩, ?_⟩
  · simpa using ultra_add ((h z r).trans (mul_le_of_le_one_left' inv_ell_lt_one.le)) (size F g z _)
  · obtain ⟨F, h⟩ := (approx T g).exists
    have (γ : Γ) : ∀ᶠ n : ℕ in atTop, ∃ q : P → Cl, IsFn ⊥ q ∧
        ∀ z ∈ region P (r γ T), ‖q z - v (γ⁻¹ • g) z ^ n.factorial‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ * μ.ω (γ⁻¹ • g) z) ^ n.factorial := by
      by_cases m : γ⁻¹ • g ∈ Z; swap; exact .of_forall fun n => ⟨_, isFn_zero, by simp [v, m, n.factorial_ne_zero]⟩
      obtain ⟨k, o, h⟩ := fixed j j0 _ le_rfl _ ((ν.nef (γ⁻¹ • g)).mul (nef.pow j).semiample) (r γ T)
      filter_upwards [eventually_ge_atTop k] with n l
      exact (h _ n.factorial_pos (Nat.dvd_factorial o l) _ (fn.pow n.factorial) (bound _ _ m)).imp fun q h =>
        ⟨h.1, fun z r => key m n.factorial_ne_zero (h.2.1 z r) (h.2.2 z)⟩
    obtain ⟨n, k⟩ := (F.eventually_all.2 fun γ _ => this γ).exists
    choose! q a b using k
    refine ⟨_, n.factorial_pos, _, inv_ell_lt_one, _,
      .sum fun γ (m : γ ∈ F) => ((μ.unit γ).1.pow n.factorial).mul ((a γ m).comp (LeafAction.isFn γ⁻¹)), ?_⟩
    filter_upwards [h, eventually_dvd_exponent w n.factorial_ne_zero] with i h d z r
    have x := total n.factorial_ne_zero fun γ m => b γ m _ (maps γ T r)
    grw [mul_pow, pow_le_of_le_one zero_le inv_ell_lt_one.le n.factorial_ne_zero] at x
    have := pow_sub_pow_le x (size ..) inv_ell_lt_one.le (expo w i / n.factorial)
    simp only [← pow_mul, Nat.mul_div_cancel' d] at this
    simpa using ultra_sub (h z r) this
  rintro ⟨g, z⟩ ⟨⟨m : g ∈ Z, r : z ∈ _⟩, k : ‖u z‖₊ = μ.ω g z⟩
  obtain ⟨F, n, h⟩ := ((eventually_ge_atTop {1}).and (approx R g)).exists
  have : V F g z = u z := (Finset.sum_eq_single_of_mem 1 (n (by simp)) fun γ _ n =>
    mul_eq_zero_of_right _ (by_contra fun x => n (one x (by simp [m, r])))).trans (by simp [v, m, r])
  refine h.mono fun i h => ?_
  specialize h z r; rw [this, ← k, ← nnnorm_pow] at h
  simp only [Line.zero_ω, one_pow, mul_one]; rw [← k, ← nnnorm_pow]
  obtain e | p := eq_zero_or_pos ‖u z ^ expo w i‖₊
  · rw [e, mul_zero, nonpos_iff_eq_zero, nnnorm_eq_zero, sub_eq_zero] at h; rw [h]
  have lt := h.trans_lt (mul_lt_of_lt_one_left p inv_ell_lt_one)
  simpa only [sub_add_cancel, max_eq_right lt.le] using IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm lt.ne

theorem exists_unit (R T : ℕ) : ∀ᶠ R' in atTop, ∀ m > (0 : ℕ), ∀ ν μ ξ : Line P Γ H, μ = ν + m • .polar H p → ξ.factor = μ.factor →
    (∀ g z, ℓ * (((ℓ : ℝ≥0)⁻¹ ^ T) ^ m * μ.ω g z) ≤ ξ.ω g z) → ∀ Z C, IsCompact C → Z ⊆ C → MeasurableSet Z → Bundles.Alone P Γ R Z →
      ∀ u : P → Cl, IsFn ⊥ u → (∀ g ∈ Z, ∀ z ∈ region P R, ‖u z‖₊ ≤ μ.ω g z) →
        (∀ g ∈ Z, ∀ z ∈ region P R', z ∉ region P R → ‖u z‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ ^ T) ^ m * μ.ω g z) → (∀ g ∈ Z, ∀ z ∈ region P R, ‖u z‖₊ ≤ ξ.ω g z) →
          Line.Unit σ 0 ξ {x ∈ Z ×ˢ region P R | ‖u x.2‖₊ = ξ.ω x.1 x.2} := by
  filter_upwards [unit_aux σ H p R (T * 2) (pow_mul ..).symm] with R' h j j0 ν μ ξ e fac deep Z C c s m a u fn big small le
  refine .of_nsmul ?_ two_pos; rw [smul_zero]
  refine (h j j0 (2 • ν) (2 • μ) _ (by rw [e]; module) (by ext; simp [fac]) (fun g z => ?_) Z C c s m a _ (fn.pow 2)
    (fun g m z r => ?_) (fun g m z r n => ?_) fun g m z r => ?_).mono fun x h => ⟨h.1, by simp [h.2]⟩ <;> simp only [nnnorm_pow, Line.nsmul_ω]
  · grw [pow_right_comm, ← mul_pow, (le_inv_mul_iff₀ ell_pos).2 (deep g z), mul_pow, pow_le_of_le_one zero_le inv_ell_lt_one.le two_ne_zero]
  · grw [big g m z r]
  · grw [small g m z r n, mul_pow, pow_right_comm]
  · grw [le g m z r]

variable {H p}

theorem Line.Wide.exists_isNet (h : μ.Wide p) : ∃ m, ∀ w > 0, ∃ q : Fin m → σ → H → P → Cl, IsNet μ w q := by
  lamination_instances P Γ H
  obtain ⟨n, pos, ν, e⟩ := h
  obtain ⟨C, R₀, c, cover⟩ := Bundles.exists_bounded P Γ H
  obtain ⟨_, k⟩ := p.ample.2
  obtain ⟨s, peak, sup⟩ := k R₀
  obtain ⟨R, ge, far⟩ := ((eventually_ge_atTop R₀).and (s.eventually_all.2 fun θ m => (peak θ m).eventually_mem inv_ell_pos)).exists
  obtain ⟨R', ge', h⟩ := ((eventually_ge_atTop R).and (exists_unit σ H p R 1)).exists
  replace h (ν μ e) := h 1 one_pos ν μ μ e rfl (by simp [ell_pos.ne'])
  simp only [one_smul, pow_one] at h
  obtain ⟨j, Z, -, rfl, k⟩ := Bundles.exists_fine_partition ((Bundles.fine_alone P Γ H R).and (ν.step R').fine) c subset_rfl c.measurableSet
  have (a : Fin j) : ∃ (m : ℕ) (t : Finset (P → Cl)), t.Nonempty ∧ (∀ u ∈ t, IsFn ⊥ u) ∧ ∀ g ∈ Z a, ∀ z ∈ region P R', maxNorm t z = ν.ω g z ^ (m + 1) := by
    obtain ⟨-, ⟨x, i⟩, -, e⟩ := k a
    obtain ⟨_ | m, o, t, fn, h⟩ := ν.nef x R'; cases o
    classical exact ⟨m, insert 0 t, by simp, Finset.forall_mem_insert .. |>.2 ⟨isFn_zero, fn⟩,
      fun g n z r => by simpa [maxNorm] using (h r).trans (congrArg (· ⟨z, r⟩ ^ (m + 1)) (e x i g n))⟩
  choose m t ne fn gen using this
  have le (x : Σ a, s × t a) {g z} (i : g ∈ Z x.1) (r : z ∈ region P R') {c} (o : c ≤ 1) (l : ‖x.2.1.1 z‖₊ ≤ c * p.ω z) :
      ‖x.2.2.1 z * x.2.1.1 z ^ (m x.1 + 1)‖₊ ≤ c * (((m x.1 + 1) * n) • μ).ω g z := by
    grw [nnnorm_mul, nnnorm_pow, l, (Finset.le_sup (f := (‖· z‖₊)) x.2.2.2).trans (gen _ g i z r).le, mul_smul, e, mul_pow,
      pow_le_of_le_one zero_le o (by simp)]; simp [mul_pow, mul_left_comm]
  have big (x : Σ a, s × t a) (g i z) (r : z ∈ region P R) := (le x (g := g) i (region_mono ge' r) le_rfl (by simpa using (peak _ x.2.1.2).le z)).trans_eq (one_mul _)
  have unit (x : Σ a, s × t a) := (h ((m x.1 + 1) • ν + m x.1 • .polar H p) (((m x.1 + 1) * n) • μ) (by rw [mul_smul, e]; module) _ _ c
    (subset_iUnion Z x.1) (k _).1 (k _).2.2.1 _ ((fn _ _ x.2.2.2).mul ((peak _ x.2.1.2).isFn.pow (m x.1 + 1))) (big x)
    (fun g i z r n => le x i r inv_ell_lt_one.le (not_lt.1 (mt (far _ x.2.1.2 z) n))) (big x)).orbit
  refine ⟨Fintype.card (Σ a, s × t a), fun w o => ?_⟩
  have root {n A} (h : Line.Unit σ 0 (n • μ) A) : 0 < n → Line.Unit σ 0 μ A := Unit.of_nsmul (by rwa [smul_zero])
  refine (Line.exists_isNet (fun x => root (unit x) (by positivity)) ?_ o).elim fun q h => ⟨_, h.comp (Fintype.equivFin _).symm.surjective⟩
  intro (g, z)
  obtain ⟨γ, i, r⟩ := cover g z
  obtain ⟨a, i⟩ := mem_iUnion.1 i
  obtain ⟨θ, b, x⟩ := (Finset.le_sup_iff (p.pos (γ • z))).1 (sup r).ge
  obtain ⟨u, d, y⟩ := Finset.exists_mem_eq_sup _ (ne a) (‖· (γ • z)‖₊)
  replace r := region_mono ge r
  refine ⟨⟨a, ⟨θ, b⟩, u, d⟩, γ, ⟨i, r⟩, ?_⟩
  simp only [mul_smul, e]; simp [← y.symm.trans (gen a _ i _ (region_mono ge' r)), mul_pow, x.antisymm ((peak θ b).le _)]

end SteinbergRankThree.Picard
