import Gln.Reciprocity.FontaineMazur.Local.Infinity.BoxFamily
import Gln.Reciprocity.FontaineMazur.Local.Infinity.ComplexCharacters

noncomputable section

open MeasureTheory Real FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open FontaineMazurTheory.Local.Lattice (levels RealDigits mild_const)
open scoped Matrix ComplexConjugate

namespace FontaineMazurTheory.Local.Infinity

section

variable {I N : Type} {S : Scale I} {P : I → Traces.Points} {β : ∀ i, (P i).Pairing} (E : Elements S β) {V C : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (C i)] [S.Moderate V] [S.Moderate C] (L : N → E.El V →+ E.El C) [∀ n, E.IsDefHom (L n)]

theorem entropy_le_dim_add (s : Finset N) : E.entropy V ≤ E.dim (s.inf fun n => (L n).ker) + ∑ n ∈ s, E.rank (L n) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons n s _ ih =>
    have : E.dim ((s.inf fun n => (L n).ker).map (L n)) ≤ E.rank (L n) := E.dim_mono (AddSubgroup.map_le_range ..)
    rw [Finset.inf_cons, Finset.sum_cons, inf_comm]
    linarith [E.dim_map_add (s.inf fun n => (L n).ker) (L n)]

theorem dim_add_le_dim (Z : AddSubgroup (E.El V)) [E.IsDef Z] (t : N → E.El C →+ E.El C) [∀ n, E.IsDefHom (t n)]
    (h : ∀ n y, ∃ z ∈ Z, L n z = t n y ∧ ∀ m ≠ n, L m z = 0) (s : Finset N) :
    E.dim (Z ⊓ s.inf fun n => (L n).ker) + ∑ n ∈ s, E.rank (t n) ≤ E.dim Z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons n s new ih =>
    have : E.rank (t n) ≤ E.dim ((Z ⊓ s.inf fun n => (L n).ker).map (L n)) := E.dim_mono <| by
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, m, e, zero⟩ := h n y
      exact ⟨z, ⟨m, by simpa [Finset.inf_eq_iInf] using fun k (hk : k ∈ s) => zero k (ne_of_mem_of_not_mem hk new)⟩, e⟩
    rw [Finset.inf_cons, Finset.sum_cons, inf_comm (L n).ker, ← inf_assoc]
    linarith [E.dim_map_add (Z ⊓ s.inf fun n => (L n).ker) (L n)]

end

theorem isMild_character {I : Type} {S : Scale I} {a : I → ℂ × ℂ} {R : ℝ} (bound : ∀ i, ‖a i‖ ≤ R) {s : I → ℂ} {σ : ℂ} {r : ℝ}
    (h : ∀ i, dist (s i) σ ≤ r) : IsMild S fun i => character (a i) (s i) :=
  let ⟨_, le⟩ := ((isCompact_closedBall 0 R).prod (isCompact_closedBall σ r)).exists_bound_of_continuousOn
    (show Continuous fun p : (ℂ × ℂ) × ℂ => character p.1 p.2 by unfold character; fun_prop).continuousOn
  isMild_of_le fun i => le (a i, s i) ⟨mem_closedBall_zero_iff.2 (bound i), h i⟩

theorem isMild_jet {I : Type} {S : Scale I} {a : I → ℂ × ℂ} {R : ℝ} (bound : ∀ i, ‖a i‖ ≤ R) (p : ℕ × ℕ) :
    IsMild S fun i => (a i).1 ^ p.1 * (a i).2 ^ p.2 :=
  ((isMild_of_le fun i => (norm_fst_le _).trans (bound i)).pow _).mul ((isMild_of_le fun i => (norm_snd_le _).trans (bound i)).pow _)

theorem isMild_inv {I : Type} {S : Scale I} (P : I → ℕ) : IsMild S fun i => (P i : ℂ)⁻¹ :=
  isMild_of_le (C := 1) fun i => by simpa using Nat.cast_inv_le_one (α := ℝ) (P i)

theorem comb_character_eq_zero {I N : Type} [Fintype N] {S : Scale I} {Q : I → Traces.Points} {β : ∀ i, (Q i).Pairing} [∀ i, (β i).IsLocal]
    (E : Elements S β) {M P : I → ℕ} [∀ i, NeZero (M i)] [S.Moderate fun i => ZMod (M i)] {w : ℕ} (pos : ∀ i, 0 < P i)
    (eq : ∀ i, M i = P i ^ (w + 1)) {a : I → N → ℂ × ℂ} {R : N → ℝ} (bound : ∀ n i, ‖a i n‖ ≤ R n)
    {y : N → E.El fun i => RealDigits (M i)} {s : I → ℂ} (near : ∀ i, ‖s i‖ ≤ 2 / P i)
    (jets : ∀ p : triangle w, comb E (fun i n => (P i : ℂ)⁻¹ ^ (p.1.1 + p.1.2) * ((a i n).1 ^ p.1.1 * (a i n).2 ^ p.1.2)) y = 0) :
    comb E (fun i n => character (a i n) (s i)) y = 0 := by
  have P0 i : (0 : ℝ) < P i := mod_cast pos i
  have le i : P i * ‖s i‖ ≤ 2 := (le_div_iff₀' (P0 i)).1 (near i)
  have coeff (p : triangle w) : IsMild S fun i => (P i * s i) ^ p.1.1 * (P i * conj (s i)) ^ p.1.2 * (p.1.1.factorial * p.1.2.factorial : ℂ)⁻¹ :=
    (((isMild_of_le (C := 2) (by simpa using le)).pow _).mul ((isMild_of_le (C := 2) (by simpa using le)).pow _)).mul (isMild_const _)
  have jet (p : triangle w) n := ((isMild_inv (S := S) P).pow (p.1.1 + p.1.2)).mul (isMild_jet (bound n) p.1)
  have zero := comb_comb E y coeff jet
  simp only [jets, comb_zero] at zero
  refine (Finset.sum_congr rfl fun n _ => ?_).trans zero.symm
  obtain ⟨C, taylor⟩ := norm_character_sub_le (R n) w
  refine times_congr E _ (isMild_character (bound n) (σ := 0) (r := 2) fun i => ?_) (isMild_sum _ fun p => (coeff p).mul (jet p n)) <| (mild_const C).mono fun i => ?_
  · simpa using (near i).trans (div_le_self zero_le_two (mod_cast pos i))
  have := taylor _ (s i) (P i)⁻¹ (bound n i) (near i) (Nat.cast_inv_le_one _)
  rw [inv_pow, le_mul_inv_iff₀' (pow_pos (P0 i) _), ← Finset.sum_coe_sort] at this
  rw [eq, Nat.cast_pow]
  refine (congrArg (fun x => (P i : ℝ) ^ (w + 1) * ‖character (a i n) (s i) - x‖) (Finset.sum_congr rfl fun p _ => ?_)).trans_le this
  have : (P i : ℂ) ≠ 0 := mod_cast (pos i).ne'
  simp only [mul_pow, pow_add, inv_pow]; field_simp

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {M : ℕ → ℕ} [∀ k, NeZero (M k)] {H : Subgroup Gal(Ω/ℚ)}

variable (T) in
structure IsPlane (h : ℂ → Pt K) : Prop where
  map_neg : ∀ s, h (-s) = (h s)⁻¹
  u_eq : ∀ s, (h s).u = 2 * s.re
  gal_eq : ∀ s, T.gal (h s).sheet = 1

structure IsEigenform {ι : Type} [Fintype ι] (ρ : Pt K → Matrix ι ι ℂ) (h : ℂ → Pt K) (a : ℂ × ℂ) (w : ℕ) (l : ι → ℂ) : Prop where
  plane : ∀ s, l ᵥ* ρ (h s) = character a s • l
  central : ∀ t : ℝ, l ᵥ* ρ (.central t) = ((exp (w / 2 * t) : ℝ) : ℂ) • l

namespace Family

variable (F : Family T M H) {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] {a : N → ℂ × ℂ} {wt : N → ℕ} {σ : J → ℂ} {η m : ℝ}

variable (a wt σ η m) in
structure Witness (v : T.Place) where
  h : ℂ → Pt K
  plane : IsPlane T h
  l : N → F.ι → ℂ
  e : N → F.ι → ℂ
  b : N → ℂ × ℂ
  near : ∀ n, dist (b n) (a n) < η
  eigen : ∀ n, IsEigenform F.ρ h (b n) (wt n) (l n)
  dual : ∀ n n', l n ⬝ᵥ e n' = if n = n' then 1 else 0
  l_le : ∀ n i, ‖l n i‖ ≤ m⁻¹
  e_le : ∀ n i, ‖e n i‖ ≤ m⁻¹
  disc : ∀ j, .ofReal m ≤ T.kernel v (h '' Metric.ball (σ j) η)
  shell : ∀ t > 0, .ofReal m ≤ T.kernel v {φ | φ.u ∈ Set.Icc t (t + 1) ∧ T.gal φ.sheet = 1}

variable [levels.Moderate fun k => ZMod (M k)] [BoundedPrimes fun k => ZMod (M k)]

set_option maxHeartbeats 800000 in
theorem count (conductor : T.LogConductor) {P : ℕ → ℕ} {w : ℕ} (pos : ∀ k, 0 < P k) (eq : ∀ k, M k = P k ^ (w + 1))
    (nested : F.IsNested fun k => 2 * log (P k)) (m0 : 0 < m) (η1 : η ≤ 1) (right : ∀ j, 2 ≤ (σ j).re) {C : ℝ}
    (separate : ∀ b : N → ℂ × ℂ, (∀ n, dist (b n) (a n) < η) → ∀ s : J → ℂ, (∀ j, dist (s j) (σ j) < η) → ∃ B : N → J → ℂ, (∀ n j, ‖B n j‖ ≤ C) ∧
      ∀ n n', ∑ j, B n j * character (b n') (s j) = if n = n' then 1 else 0)
    (ne : volume {v | Nonempty (F.Witness a wt σ η m v)} ≠ 0) :
    ∃ δ, ∀ E : Model (atDepth G δ), ∑ n, E.rank (times (M := M) E fun k => (P k : ℂ)⁻¹ ^ wt n) ≤
      ∑ p : triangle w, E.rank (times (M := M) E fun k => (P k : ℂ)⁻¹ ^ (p.1.1 + p.1.2)) := by
  set q := fun k => 2 * log (P k)
  have q0 k : 0 ≤ q k := by positivity
  have P0 k : (0 : ℝ) < P k := mod_cast pos k
  obtain ⟨R, hR⟩ := Finite.exists_le fun j => 2 * ((σ j).re + 1)
  obtain ⟨l, δ₀, far, deep, pick⟩ := exists_places F.regular conductor ne (fun b k => bif b then q k else 0) F.start
    (fun k => max (q k + 2) R) (m := m / 9) (by positivity)
  replace far : F.IsFar fun k => .central (l k) := far
  obtain ⟨Z, wide⟩ := nested _ far
  have crude := (F.sharp far).1
  obtain ⟨δ, v, wit, inj, obeys⟩ := pick ((injects_sum wide.levelsIsCrude (crude.sum crude)).2 ⟨wide.injects deep,
    (injects_sum crude crude).2 ⟨F.injects_adic far deep, F.injects_coords far deep⟩⟩) (wide.levelsIsCrude.sum (crude.sum crude))
  rw [injects_sum wide.levelsIsCrude (crude.sum crude), injects_sum crude crude] at inj
  have D k : F.Witness a wt σ η m (v k) := (wit k).some
  have bound n k : ‖(D k).b n‖ ≤ ‖a n‖ + η := (norm_lt_of_mem_ball ((D k).near n)).le
  have add k : (.central (l k) * .central (q k) : Pt K) = .central (l k + q k) := by ext <;> simp
  have graph := inj.1.mono wide.le
  have size := wide.exists_coord (by simpa using obeys false) far q0 (fun k => le_max_left _ R)
    (fun k => (ENNReal.ofReal_le_ofReal (show m / 9 ≤ m by linarith)).trans ((D k).shell _ (by linarith [q0 k]))) inj.1 inj.2.1 inj.2.2
  simp only [add] at graph size
  have far' : F.IsFar fun k => .central (l k + q k) := fun k => (far k).trans (le_add_of_nonneg_right (q0 k))
  have := (F.sharp far').1
  have ml n i : IsMild levels fun k => (D k).l n i := isMild_of_le fun k => (D k).l_le n i
  have me n i : IsMild levels fun k => (D k).e n i := isMild_of_le fun k => (D k).e_le n i
  have mixed {c : ℕ → N → ℂ} (h : ∀ n, IsMild levels (c · n)) i : IsMild levels fun k => ∑ n, c k n * (D k).l n i :=
    isMild_sum _ fun n => (h n).mul (ml n i)
  have expand {β : ℕ → G.points.Pairing} [∀ k, (β k).IsLocal] (E : Model β) {c : ℕ → N → ℂ} (h : ∀ n, IsMild levels (c · n)) z :
      F.form E (fun k i => ∑ n, c k n * (D k).l n i) z = comb E c fun n => F.form E (fun k => (D k).l n) z := by
    simp only [form_apply]; exact (comb_comb E _ h ml).symm
  have jet (p : triangle w) n := ((isMild_inv (S := levels) P).pow (p.1.1 + p.1.2)).mul (isMild_jet (bound n) p.1)
  obtain ⟨W, sharp, part⟩ := F.exists_part far' fun p => mixed (jet p)
  have := sharp.1
  refine ⟨δ, fun E => ?_⟩
  have top : Obeys F.point (fun k => T.kernel (v k)) δ (fun k => l k + q k) (fun k => max (q k + 2) R) fun k => m / 9 / P k ^ 2 := by
    have e k : m / 9 * exp (-q k) = m / 9 / P k ^ 2 := by simp [q, exp_neg, two_mul, exp_add, exp_log (P0 k), sq, div_eq_mul_inv]
    simpa only [cond_true, e] using obeys true
  choose s near mass using fun k j => exists_small_disc _ _ η1 m0 ((D k).disc j) (pos k)
  have value j n : IsMild levels fun k => character ((D k).b n) (s k j) := isMild_character (bound n) fun k => le_of_lt (near k j)
  have small z (mem : z ∈ E.group W) j : (comb E (fun k n => character ((D k).b n) (s k j)) fun n => F.form E (fun k => (D k).l n) z) = 0 := by
    obtain ⟨z', mem', zero, e⟩ := F.lifts (N := Unit) (x := fun k => .central (l k + q k))
      (c := fun k _ i => ∑ n, character ((D k).b n) (s k j) * (D k).l n i) top far' far' graph sharp (graph.mono fun E => (part E).1) (fun E => (part E).1)
      (fun k => (D k).h '' (Metric.ball (σ j) η ∩ Metric.closedBall (s k j) (2 / P k))) (mass · j) R
      (by
        rintro k _ ⟨t, ⟨ball, -⟩, rfl⟩
        have := abs_le.1 ((Complex.abs_re_le_norm _).trans ((mem_ball_iff_norm.1 ball).le.trans η1))
        rw [Complex.sub_re] at this
        rw [(D k).plane.u_eq, (D k).plane.gal_eq]
        refine ⟨⟨by linarith [right j], le_max_of_le_right (by linarith [hR j])⟩, by simp, ?_⟩
        change |l k + q k - (l k + q k + _)| ≤ R
        rw [abs_le]; constructor <;> linarith [right j, hR j])
      (fun _ => mixed (value j))
      (fun φ hφ E z mem _ => by
        choose t ht e using hφ
        have close k : ‖s k j + -t k‖ ≤ 2 / P k := by rw [← sub_eq_add_neg]; exact mem_closedBall_iff_norm'.1 (ht k).2
        have := comb_character_eq_zero E pos eq bound close fun p => (expand E (jet p) z).symm.trans ((part E).2.1 z mem p)
        rw [← expand E fun n => isMild_character (bound n) (σ := 0) (r := 2) fun k => by
          simpa using (close k).trans (div_le_self zero_le_two (mod_cast pos k))] at this
        refine Eq.trans (congrArg (F.form E · z) ?_) this
        funext k
        have sum (c : N → ℂ) : (fun i => ∑ n, c n * (D k).l n i) = ∑ n, c n • (D k).l n := by ext; simp
        simp only [sum, mul_inv_rev, inv_mul_cancel_right, ← e, ← (D k).plane.map_neg, Matrix.sum_vecMul, Matrix.smul_vecMul,
          ((D k).eigen _).plane, character_add, mul_smul]) E z mem
    obtain rfl := graph.eq mem' ((part E).1 mem) e
    exact (expand E (value j) _).symm.trans (zero ())
  have vanish : E.group W ≤ Finset.univ.inf fun n => (F.form E fun k => (D k).l n).ker := Finset.le_inf fun n _ z mem => by
    choose B le inv using fun k => separate _ (D k).near (s k) (near k)
    have := comb_comb E (fun n => F.form E (fun k => (D k).l n) z) (fun j => isMild_of_le (le · n j)) value
    simpa only [small z mem, comb_zero, inv, comb_single, one_times, AddMonoidHom.mem_ker] using this.symm
  have lower := dim_add_le_dim E (fun n => F.form E fun k => (D k).l n) (E.group (F.box fun k => .central (l k + q k)))
    (fun n => times E fun k => (P k : ℂ)⁻¹ ^ wt n) (fun n y => by
      obtain ⟨z, mem, real⟩ := size E fun i => times E (fun k => (D k).e n i) y
      have key n' : F.form E (fun k => (D k).l n') z = times E (fun k => (P k : ℂ)⁻¹ ^ wt n' * if n' = n then 1 else 0) y := by
        have scale k j : ∑ i, (D k).l n' i * F.ρ (.central (-q k)) i j = (P k : ℂ)⁻¹ ^ wt n' * (D k).l n' j := by
          refine (congrFun (((D k).eigen n').central _) j).trans ?_
          rw [show wt n' / 2 * -q k = wt n' * -log (P k) by ring, exp_nat_mul, exp_neg, exp_log (P0 k)]; simp
        have mild j := ((isMild_inv P).pow (wt n')).mul (ml n' j)
        simp only [form_apply, real]
        rw [comb_comb E _ (ml n') (F.isMild (C := 0) (by simp) (by simpa using q0))]
        simp only [scale, comb, times_times E _ (mild _) (me n _)]
        rw [← sum_times E _ _ fun j => (mild j).mul (me n j)]
        refine congrArg (times E · y) (funext fun k => ?_)
        simp only [← (D k).dual, dotProduct, Finset.mul_sum, mul_assoc]
      exact ⟨z, mem, by simp [key], fun n' ne => by simp [key, ne]⟩) Finset.univ
  have upper := entropy_le_dim_add E (fun p : triangle w => F.form E fun k i =>
    ∑ n, (P k : ℂ)⁻¹ ^ (p.1.1 + p.1.2) * (((D k).b n).1 ^ p.1.1 * ((D k).b n).2 ^ p.1.2) * (D k).l n i) Finset.univ
  rw [Finset.inf_univ_eq_iInf] at upper
  have arith {W e Z Y X A B : E.Dim} (h₁ : W + e = Z + Y) (h₂ : X + A ≤ Z) (h₃ : e ≤ Y + B) (h₄ : W ≤ X) : A ≤ B := by
    linarith only [h₁, h₂, h₃, h₄]
  refine (arith (part E).2.2 lower upper (E.dim_mono (le_inf (part E).1 vanish))).trans (Finset.sum_le_sum fun p _ => ?_)
  unfold Elements.rank
  refine E.dim_mono ?_
  rintro _ ⟨z, rfl⟩
  rw [expand E (jet p) z, ← times_comb E (c := fun k n => ((D k).b n).1 ^ p.1.1 * ((D k).b n).2 ^ p.1.2) _ ((isMild_inv P).pow _) fun n => isMild_jet (bound n) p.1]
  exact ⟨_, rfl⟩

end Family

end FontaineMazurTheory.Local.Infinity
