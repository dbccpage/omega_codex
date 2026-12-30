import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.VirtualLatticeRanks
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.Polynomials
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.CharacteristicPolynomial

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Speed
open Polynomial Filter Module

variable {I : Index}

namespace ModPoly
variable {f g u : I → ℤ[X]}

theorem coeff (h : ModPoly f) (k : ℕ) : I.Moderate fun i => (f i).coeff k :=
  let ⟨_, _, m, e⟩ := h; m.of_le (e.mono fun _ a => a.2 k)

theorem degree (h : ModPoly f) : ∃ n, ∀ᶠ i in I.𝒰, (f i).natDegree ≤ n := let ⟨n, _, _, e⟩ := h; ⟨n, e.mono fun _ a => a.1⟩

theorem const (p : ℤ[X]) : ModPoly fun _ : I => p := of_coeff (.of_forall fun _ => le_rfl) fun _ => .const _

theorem sub (h : ModPoly f) (k : ModPoly g) : ModPoly fun i => f i - g i := by
  obtain ⟨n, a⟩ := h.degree
  obtain ⟨n', b⟩ := k.degree
  exact of_coeff ((a.and b).mono fun _ e => natDegree_sub_le_of_le e.1 e.2) fun j => by
    simpa using (h.coeff j).sub (k.coeff j)

theorem mul (h : ModPoly f) (k : ModPoly g) : ModPoly fun i => f i * g i := by
  obtain ⟨n, a⟩ := h.degree
  obtain ⟨n', b⟩ := k.degree
  refine of_coeff ((a.and b).mono fun _ e => natDegree_mul_le_of_le e.1 e.2) fun j => ?_
  simp only [coeff_mul, Int.cast_sum, Int.cast_mul]
  exact .sum fun _ _ => (h.coeff _).mul (k.coeff _)

theorem reduce {n : ℕ} (h : ∀ᶠ i in I.𝒰, (f i).natDegree ≤ n) {Q : I → ℤ} (m : I.Moderate fun i => Q i) (pos : ∀ i, 0 < Q i) :
    ∃ g, ModPoly g ∧ ∀ i, C (Q i) ∣ f i - g i := by
  let g i : ℤ[X] := ∑ k ∈ (f i).support, monomial k ((f i).coeff k % Q i)
  have e (i k) : (g i).coeff k = (f i).coeff k % Q i := by simp +contextual [g, coeff_monomial]
  refine ⟨g, ⟨n, _, m, h.mono fun i h => ⟨natDegree_le_iff_coeff_eq_zero.2 fun k lt => ?_, fun k => ?_⟩⟩,
    fun i => (C_dvd_iff_dvd_coeff _ _).2 fun k => ?_⟩
  · rw [e, coeff_eq_zero_of_natDegree_lt (h.trans_lt lt), Int.zero_emod]
  · rw [e, ← Int.cast_abs, abs_of_nonneg (Int.emod_nonneg _ (pos i).ne')]
    exact Int.cast_le.2 (Int.emod_lt_of_pos _ (pos i)).le
  · rw [coeff_sub, e]; exact Int.dvd_self_sub_emod

theorem of_mem (hu : ModPoly u) (hg : ModPoly g) (hf : ModPoly f) {Q : I → ℤ} (m : I.Moderate fun i => Q i) (pos : ∀ i, 0 < Q i)
    (h : ∀ᶠ i in I.𝒰, (f i).Monic ∧ u i ∈ Ideal.span {C (Q i), g i, f i}) :
    ∃ α β γ : I → ℤ[X], ModPoly α ∧ ModPoly β ∧ ∀ᶠ i in I.𝒰, u i = C (Q i) * α i + g i * β i + γ i * f i := by
  obtain ⟨n, d⟩ := hf.degree
  obtain ⟨β₀, h₀⟩ := I.skolem (α := fun _ => ℤ[X])
    (P := fun i β => β.natDegree ≤ n ∧ ∃ α γ, u i = C (Q i) * α + g i * β + γ * f i) (by
    filter_upwards [h, d] with i ⟨mon, e⟩ d
    obtain ⟨α, β, γ, e⟩ := Submodule.mem_span_triple.1 e
    exact ⟨β %ₘ f i, (natDegree_modByMonic_le _ mon).trans d, α, γ + g i * (β /ₘ f i), by
      simp only [smul_eq_mul] at e; linear_combination -e - g i * modByMonic_add_div β (f i)⟩)
  obtain ⟨β, hβ, eβ⟩ := reduce (h₀.mono fun _ => And.left) m pos
  have hw := hu.sub (hg.mul hβ)
  obtain ⟨n', d'⟩ := hw.degree
  obtain ⟨γ, hγ, eγ⟩ := reduce (f := fun i => (u i - g i * β i) /ₘ f i) (n := n')
    ((d'.and h).mono fun i e => by rw [natDegree_divByMonic _ e.2.1]; omega) m pos
  obtain ⟨α, eα⟩ := I.skolem (α := fun _ => ℤ[X]) (P := fun i α => u i - g i * β i - γ i * f i = C (Q i) * α) (by
    filter_upwards [h, h₀] with i ⟨mon, _⟩ ⟨_, a, c, e⟩
    obtain ⟨v, hv⟩ := eβ i
    obtain ⟨v', hv'⟩ := eγ i
    have k : (u i - g i * β i) %ₘ f i = C (Q i) * ((a + g i * v) %ₘ f i) := by
      rw [C_mul', ← smul_modByMonic, ← C_mul']
      exact modByMonic_eq_of_dvd_sub mon ⟨c, by linear_combination e + g i * hv⟩
    exact ⟨(a + g i * v) %ₘ f i + v' * f i, by
      linear_combination k + f i * hv' - modByMonic_add_div (u i - g i * β i) (f i)⟩)
  obtain ⟨n, H, hH, e⟩ := hw.sub (hγ.mul hf)
  refine ⟨α, β, γ, ⟨n, H, hH, ?_⟩, hβ, eα.mono fun i e => by linear_combination e⟩
  filter_upwards [e, eα] with i ⟨a, b⟩ e
  simp only [e, natDegree_C_mul (pos i).ne', coeff_C_mul, Int.cast_mul, abs_mul] at a b
  exact ⟨a, fun k => (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs (pos i).ne')).trans (b k)⟩

end ModPoly

variable {R M : Type} {H : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup H] [Module (I → End R M) H]

def ev (A : I → End R M) : (I → ℤ[X]) →+* (I → End R M) :=
  RingHom.pi fun i => (aeval (R := ℤ) (A i)).toRingHom.comp (Pi.evalRingHom _ i)

@[simp] theorem ev_apply (A : I → End R M) (u : I → ℤ[X]) (i : I) : ev A u i = aeval (A i) (u i) := rfl

structure FilteredSubgroupSystem.Arith (Z : FilteredSubgroupSystem (I → End R M) H) : Prop where
  rank : Z.r = finrank R M
  sized {m : I → ℤ} {a} : I.SizeLE (fun i => m i) a → Sized Z.N (fun i => (m i : End R M)) a
  isInt {m : I → ℤ} {a} : I.HasSize (fun i => |(m i : ℝ)|) a → Z.IsInt (fun i => (m i : End R M)) a
  congr {x x' : I → End R M} : (∀ᶠ i in I.𝒰, x i = x' i) → ∀ y : H, x • y = x' • y
  dim_range {x : I → End R M} {b τ} {n : ℕ} : Sized Z.N x b → (∀ᶠ i in I.𝒰, finrank R (x i).range ≤ n) → 0 ≤ τ + b →
    Z.dim ((Z.N τ).map (op H x)) ≤ n * (τ + b)

namespace FilteredSubgroupSystem.Arith
variable {Z : FilteredSubgroupSystem (I → End R M) H} (h : Z.Arith) {A B : I → End R M} {u f g : I → ℤ[X]} {a b : ℝ} {q : I → ℕ}
include h

theorem sized_ev (hA : Sized Z.N A b) (b0 : 0 ≤ b) {n : ℕ} {s} (d : ∀ᶠ i in I.𝒰, (u i).natDegree ≤ n)
    (c : ∀ k, I.SizeLE (fun i => (u i).coeff k) s) : Sized Z.N (ev A u) (s + n * b) := fun τ y hy => by
  have p (k : ℕ) : Sized Z.N (A ^ k) (k * b) := by
    induction k with
    | zero => simpa using sized_one
    | succ k ih => rw [pow_succ]; exact (ih.mul hA).mono (by push_cast; linarith)
  rw [h.congr (x' := ∑ k ∈ .range (n + 1), (fun i => ((u i).coeff k : End R M)) * A ^ k)
    (d.mono fun i d => by simp [aeval_eq_sum_range' (Nat.lt_succ_of_le d)]), Finset.sum_smul]
  exact sum_mem fun k hk => ((h.sized (c k)).mul (p k)).mono (by gcongr; exact Finset.mem_range_succ_iff.1 hk) τ y hy

theorem ev_mem (hA : A ∈ Z.ops) (hu : ModPoly u) : ev A u ∈ Z.ops := by
  obtain ⟨b, hA⟩ := hA
  obtain ⟨n, _, ⟨s, hs⟩, e⟩ := hu
  exact ⟨_, h.sized_ev (hA.mono (le_max_left b 0)) (le_max_right _ _) (e.mono fun _ => And.left)
    fun k => hs.of_le (e.mono fun _ e => e.2 k)⟩

theorem eq_zero (hf : ModPoly f) (hg : ModPoly g) (c : ∀ᶠ i in I.𝒰, 0 < (f i).natDegree ∧ Apart (f i) (g i)) {τ y}
    (hy : y ∈ Z.N τ) (a : ev A f • y = 0) (b : ev A g • y = 0) : y = 0 := by
  obtain ⟨m, u, v, hm, e⟩ := hf.bezout hg c
  obtain ⟨_, -, hm⟩ := hm.exists_hasSize_int (e.mono fun _ => And.left)
  refine (h.isInt hm).eq_zero hy ?_
  rw [h.congr (x' := ev A (u * f + v * g)) (e.mono fun i e => (map_intCast (aeval (R := ℤ) (A i)) (m i)).symm.trans (congrArg _ e.2.symm)),
    map_add, map_mul, map_mul, add_smul, mul_smul, mul_smul, a, b, smul_zero, smul_zero, add_zero]

theorem isInt_pow (hq : I.HasSize (fun i => q i) a) (j : ℕ) : Z.IsInt ((fun i => (q i : End R M)) ^ j) (j * a) := by
  convert h.isInt (m := fun i => q i ^ j) (by simpa using hq.pow j) using 1
  funext i; simp

variable [IsDomain R] [CharZero R] [Free R M] [Module.Finite R M] {χ : I → ℤ[X]}

omit h in
def Large (Z : FilteredSubgroupSystem (I → End R M) H) (A : I → End R M) (q : I → ℕ) (g : I → ℤ[X]) (d k : ℝ) : Prop :=
  ∃ c, ∀ j : ℕ, ∀ᶠ τ in atTop, ∃ P, Z.D P ∧ P ≤ Z.N τ ∧ P ≤ (op H (ev A g)).ker ∧
    P ≤ (Z.mult ((fun i => (q i : End R M)) ^ j)).comap (op H (A ^ j)) ∧ d * τ - j * k - c ≤ Z.dim P

variable (hA : A ∈ Z.ops) (hB : B ∈ Z.ops) (pr : ∀ i, (q i).Prime) (hq : I.HasSize (fun i => q i) a)
  (idem : ∀ i, A i * A i - A i = q i * B i) (ch : ∀ i, IsChar (A i) (χ i)) (ss : ∀ i, IsGeometricallySemisimple (A i))
include hA hB pr hq idem ch ss

theorem large_irreducible (hf : ModPoly f) {n m k : ℕ} (n0 : 0 < n)
    (e : ∀ᶠ i in I.𝒰, (f i).Monic ∧ Irreducible (f i) ∧ f i ^ m ∣ χ i ∧ (f i).natDegree = n ∧ ones (q i) (f i) = k) :
    Large Z A q f (m * n) (m * k * a) := by
  have of := h.ev_mem hA hf
  have ⟨bf, sf⟩ := of
  obtain ⟨b, b0, sA⟩ : ∃ b ≥ 0, Sized Z.N A b := let ⟨b, s⟩ := hA; ⟨_, le_max_right b 0, s.mono (le_max_left _ _)⟩
  have rk : ∀ᶠ i in I.𝒰, finrank R (ev A f i).range + m * n ≤ Z.r := e.mono fun i ⟨a, _, c, d, _⟩ => by
    rw [h.rank, ← d]; exact (ch i).finrank_range (ss i) a c
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left _ _).trans rk.exists.choose_spec)
  refine ⟨m * n * (n * b) + r * bf, fun j => ?_⟩
  have n0' : (0 : ℝ) < n := by simpa
  let θ : ℝ := j * k / n
  obtain ⟨u, hu⟩ := I.skolem (α := fun _ => ℤ[X]) (e.mono fun i ⟨a, _, _, d, o⟩ =>
    exists_small a (pr i) j (T := ⌊(q i : ℝ) ^ θ⌋₊) o (by
      rw [d, ← Nat.cast_lt (α := ℝ)]; push_cast
      refine lt_of_eq_of_lt ?_ (pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) n0.ne')
      rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ n0'.ne', ← pow_mul]; norm_cast))
  have bd : ∀ᶠ i in I.𝒰, (u i).natDegree ≤ n ∧ ∀ k, |((u i).coeff k : ℝ)| ≤ (q i : ℝ) ^ θ := by
    filter_upwards [e, hu] with i ⟨_, _, _, d, _⟩ ⟨_, a, b, _⟩
    exact ⟨by omega, fun k => le_trans (by exact_mod_cast b k) (Nat.floor_le (by positivity))⟩
  have mu : ModPoly u := ⟨n, _, (hq.rpow θ).moderate, bd⟩
  have su := h.sized_ev sA b0 (bd.mono fun _ => And.left) fun k => (hq.rpow θ).sizeLE.of_le (bd.mono fun _ e => e.2 k)
  obtain ⟨α, β, γ, hα, hβ, eu⟩ := mu.of_mem (.const ((X - 1) ^ j)) hf (Q := fun i => q i ^ j)
    (by simpa using hq.moderate.pow j) (fun i => by have := (pr i).pos; positivity)
    ((e.and hu).mono fun i e => ⟨e.1.1, by simpa using e.2.2.2.2⟩)
  filter_upwards [eventually_ge_atTop (θ * a + n * b), eventually_ge_atTop (θ * a + n * b - bf)] with τ t1 t2
  have K := loc_ker of (Z.ball (τ - (θ * a + n * b)))
  refine ⟨_, Z.map K su, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; simpa using su _ _ hy.1
  · rintro _ ⟨y, ⟨-, hy : ev A f • y = 0⟩, rfl⟩
    change ev A f • ev A u • y = 0
    rw [smul_smul, ← map_mul, mul_comm, map_mul, mul_smul, hy, smul_zero]
  · rintro _ ⟨y, ⟨hy, z : ev A f • y = 0⟩, rfl⟩
    obtain ⟨_, s⟩ := add_mem (mul_mem (pow_mem hA j) (h.ev_mem hA hα)) (mul_mem (pow_mem hB j) (h.ev_mem hA hβ))
    refine mem_mult.2 ⟨_, ⟨_, s _ _ hy⟩, ?_⟩
    change _ = A ^ j • ev A u • y
    rw [smul_smul, smul_smul, ← add_zero (_ • y), ← smul_zero (A ^ j * ev A γ), ← z, smul_smul, ← add_smul]
    refine h.congr (eu.mono fun i e => ?_) y
    have k : X ^ j * u i = (q i : ℤ[X]) ^ j * (X ^ j * α i) + (X * X - X) ^ j * β i + X ^ j * γ i * f i := by
      rw [e, ← mul_sub_one, mul_pow, C_pow, C_eq_natCast]; ring
    simpa [idem, (Nat.cast_commute (q i) (B i)).mul_pow, mul_add, mul_assoc] using (congrArg (aeval (A i)) k).symm
  · have x := Z.dim_map K su
    have y := Z.dim_map (Z.ball (τ - (θ * a + n * b))) sf
    have z := h.dim_range (τ := τ - (θ * a + n * b)) (n := r) sf (rk.mono fun _ _ => by omega) (by linarith)
    rw [show Z.N (τ - (θ * a + n * b)) ⊓ (op H (ev A f)).ker ⊓ (op H (ev A u)).ker = ⊥ from
      eq_bot_iff.2 fun y k => h.eq_zero hf mu (by
      filter_upwards [e, hu] with i ⟨a, ir, _, d, _⟩ ⟨ne, lt, _⟩
      exact ⟨by omega, apart_of_not_dvd a ir (not_dvd_of_natDegree_lt ne lt)⟩) k.1.1 k.1.2 k.2, dim_bot] at x
    rw [Z.dim_ball (by linarith), hr] at y
    have : (m : ℝ) * n * (θ * a) = j * (m * k * a) := by simp only [θ]; field_simp
    push_cast at y; linarith

theorem large (hχ : ModPoly χ) {d k : ℕ} (e : ∀ᶠ i in I.𝒰, (g i).Monic ∧ g i ∣ χ i ∧ (g i).natDegree = d ∧ ones (q i) (g i) = k) :
    Large Z A q g d (k * a) := by
  have a0 : 0 ≤ a := by simpa using (h.isInt_pow hq 1).nonneg
  induction d using Nat.strong_induction_on generalizing g k with
  | _ d ih =>
  rcases d.eq_zero_or_pos with rfl | d0
  · exact ⟨0, fun j => .of_forall fun τ => ⟨⊥, Z.bot, bot_le, bot_le, bot_le, by simp [dim_bot]; positivity⟩⟩
  have mod {u : I → ℤ[X]} (k : ∀ᶠ i in I.𝒰, u i ∣ g i) : ModPoly u :=
    hχ.of_dvd ((e.and k).mono fun i e => ⟨(ch i).monic.ne_zero, e.2.trans e.1.2.1⟩)
  obtain ⟨f, p⟩ := I.skolem (α := fun _ => ℤ[X]) (e.mono fun i e => exists_primary e.1 (e.2.2.1 ▸ d0))
  obtain ⟨g', p⟩ := I.skolem (α := fun _ => ℤ[X]) p
  obtain ⟨m', p⟩ := I.skolem (α := fun _ => ℕ) p
  have dg : ∀ᶠ i in I.𝒰, d = m' i * (f i).natDegree + (g' i).natDegree := by
    filter_upwards [e, p] with i ⟨_, _, x, _⟩ ⟨a, _, _, b, _, c, _⟩
    rw [← x, c, (a.pow _).natDegree_mul b, natDegree_pow]
  obtain ⟨m, hm⟩ := exists_const (x := m') (n := d) ((p.and dg).mono fun i e => by have := e.1.2.2.1; nlinarith [e.2])
  obtain ⟨n, hn⟩ := exists_const (x := fun i => (f i).natDegree) (n := d)
    ((p.and dg).mono fun i e => by have := e.1.2.2.2.2.1; nlinarith [e.2])
  obtain ⟨d', hd⟩ := exists_const (x := fun i => (g' i).natDegree) (n := d) (dg.mono fun i e => by omega)
  obtain ⟨kf, hk⟩ := exists_const ((p.and hn).mono fun i e => (ones_le (pr i) e.1.1).trans e.2.le)
  obtain ⟨k', hk'⟩ := exists_const ((p.and hd).mono fun i e => (ones_le (pr i) e.1.2.2.2.1).trans e.2.le)
  replace p := (p.and hm).mono fun i e => e.2 ▸ e.1
  obtain ⟨-, n0, m0, rfl, rfl⟩ := Eventually.exists (f := (I.𝒰 : Filter I))
    (p := fun _ => 0 < n ∧ 0 < m ∧ d = m * n + d' ∧ k = m * kf + k') (by
    filter_upwards [e, p, dg, hm, hn, hd, hk, hk'] with i ⟨_, _, _, o⟩ ⟨a, _, x, b, y, c, _⟩ dg hm hn hd hk hk'
    exact ⟨hn ▸ x, y, by rw [dg, hm, hn, hd], by rw [← o, c, ones_mul (pr i) (a.pow _) b, ones_pow (pr i) a, hk, hk']⟩)
  have d1 : ∀ᶠ i in I.𝒰, f i ^ m ∣ g i := p.mono fun i e => ⟨_, e.2.2.2.2.2.1⟩
  have d2 : ∀ᶠ i in I.𝒰, g' i ∣ g i := p.mono fun i e => Dvd.intro_left _ e.2.2.2.2.2.1.symm
  obtain ⟨c, L⟩ := h.large_irreducible hA hB pr hq idem ch ss (mod (d1.mono fun i => (dvd_pow_self _ m0.ne').trans))
    (m := m) (k := kf) n0 (by filter_upwards [e, p, d1, hn, hk] with i e p d a b using ⟨p.1, p.2.1, d.trans e.2.1, a, b⟩)
  obtain ⟨c', L'⟩ := ih d' (by have := Nat.mul_pos m0 n0; omega) (g := g') (k := k')
    (by filter_upwards [e, p, d2, hd, hk'] with i e p d a b using ⟨p.2.2.2.1, d.trans e.2.1, a, b⟩)
  refine ⟨c + c', fun j => ?_⟩
  filter_upwards [L j, L' j] with τ ⟨P, D, x, y, z, w⟩ ⟨P', D', x', y', z', w'⟩
  have ker {u v : I → ℤ[X]} (d : ∀ᶠ i in I.𝒰, u i ∣ v i) : (op H (ev A u)).ker ≤ (op H (ev A v)).ker := fun y e => by
    obtain ⟨w, d⟩ := I.skolem (α := fun _ => ℤ[X]) d
    refine (h.congr (x' := ev A (w * u)) (d.mono fun i d => congrArg (aeval (A i)) (d.trans (mul_comm _ _))) y).trans ?_
    rw [map_mul, mul_smul, show ev A u • y = 0 from e, smul_zero]
  replace y := y.trans (ker (v := fun i => f i ^ m) (.of_forall fun _ => dvd_pow_self _ m0.ne'))
  refine ⟨_, Z.sup D D', sup_le x x', sup_le (y.trans (ker d1)) (y'.trans (ker d2)), sup_le z z', ?_⟩
  have := Z.modular D D'
  rw [show P ⊓ P' = ⊥ from eq_bot_iff.2 fun t k => h.eq_zero (mod d1) (mod d2) (p.mono fun i p =>
    ⟨by rw [natDegree_pow]; exact Nat.mul_pos m0 p.2.2.1, by rw [Apart, Polynomial.map_pow]; exact p.2.2.2.2.2.2.pow_left⟩)
    (x k.1) (y k.1) (y' k.2), dim_bot] at this
  push_cast; linarith

end FilteredSubgroupSystem.Arith

variable [IsDomain R] [CharZero R] [Free R M] [Module.Finite R M]

def TrMod (q : I → ℕ) (A : I → End R M) (n : ℤ) : Prop :=
  ∀ᶠ i in I.𝒰, ∃ t : ℤ, LinearMap.trace R M (A i) = t ∧ t ≡ n [ZMOD q i]

theorem TrMod.unique {q : I → ℕ} {A : I → End R M} {n n' : ℤ} (h : TrMod q A n) (k : TrMod q A n')
    (hq : Tendsto (fun i => (q i : ℝ)) I.𝒰 atTop) : n = n' := by
  obtain ⟨i, ⟨t, a, b⟩, ⟨t', a', b'⟩, lt⟩ := (h.and (k.and (hq.eventually_gt_atTop (|n' - n| : ℤ)))).exists
  obtain rfl : t = t' := Int.cast_injective (a.symm.trans a')
  have := Int.eq_zero_of_abs_lt_dvd (b.symm.trans b').dvd (by exact_mod_cast lt)
  omega

structure Family (Z : FilteredSubgroupSystem (I → End R M) H) {S : Type*} [CommRing S] (π : S →+* (I → End R M)) (q : I → ℕ) (Q : S) (a : ℝ) :
    Prop where
  arith : Z.Arith
  ops (s) : π s ∈ Z.ops
  integral (s) : IsIntegral (Zm I) (π s)
  ss (s i) : IsGeometricallySemisimple (π s i)
  rat (s i) : IsRat (LinearMap.trace R M (π s i))
  prime (i) : (q i).Prime
  size : I.HasSize (fun i => q i) a
  pos : 0 < a
  eq : π Q = fun i => (q i : End R M)

namespace Family
variable {Z : FilteredSubgroupSystem (I → End R M) H} {S : Type*} [CommRing S] {π : S →+* (I → End R M)} {q : I → ℕ} {Q A : S} {a : ℝ}
  (h : Family Z π q Q a)
include h

theorem isInt (j : ℕ) : Z.IsInt (π (Q ^ j)) (j * a) := by rw [map_pow, h.eq]; exact h.arith.isInt_pow h.size j

theorem isInt_one : Z.IsInt (π Q) a := by simpa using h.isInt 1

theorem rank_shift (j k : ℕ) (x : S) :
    Z.rank (π (Q ^ (j + k))) ((j + k : ℕ) * a) (π (Q ^ j * x)) = Z.rank (π (Q ^ k)) (k * a) (π x) := by
  rw [pow_add, map_mul, map_mul, Nat.cast_add, add_mul, (h.isInt j).rank_mul (h.isInt k) (h.ops x)]

theorem le_rank_pow (x : S) (j : ℕ) : j * Z.rank (π Q) a (π x) ≤ Z.rank (π (Q ^ j)) (j * a) (π x) := by
  induction j with
  | zero => simp [FilteredSubgroupSystem.rank, FilteredSubgroupSystem.gap, Z.zero]
  | succ j ih =>
    obtain ⟨ρ, r, e⟩ := (h.isInt (j + 1)).exists_rank π h.ops
    have := r.frob (x := Ideal.Quotient.mk _ (Q ^ 1 * x)) (y := Ideal.Quotient.mk _ (Q ^ j)) (z := Ideal.Quotient.mk _ x)
      (map_dvd _ (dvd_mul_left _ _)) (by rw [← map_mul, Ideal.Quotient.eq_zero_iff_dvd]; exact ⟨x, by ring⟩)
    have s := h.rank_shift 1 j x
    rw [add_comm 1 j] at s
    rw [← map_mul, e, e, e, mul_comm x, h.rank_shift, s, pow_one, Nat.cast_one, one_mul] at this
    push_cast at this ⊢; linarith

theorem rank_le (d : Q ∣ A * A - A) : ∃ k : ℕ, TrMod q (π A) k ∧ Z.rank (π Q) a (π A) ≤ k * a := by
  have ⟨B, e⟩ := d
  have idem (i) : π A i * π A i - π A i = q i * π B i := by simpa [h.eq] using congrFun (congrArg π e) i
  choose χ ch using fun i => exists_isChar (isIntegral_apply (h.integral A) i) fun n => by simpa using h.rat (A ^ n) i
  obtain ⟨k, hk⟩ := exists_const (I := I) (.of_forall fun i => (ones_le (h.prime i) (ch i).monic).trans (ch i).natDegree.le)
  refine ⟨k, hk.mono fun i e => e ▸ (ch i).trace_ones (h.prime i) (isIntegral_apply (h.integral B) i) (idem i), ?_⟩
  obtain ⟨p, mon, z⟩ := h.integral A
  have mχ : ModPoly χ := (modPoly_map (p ^ finrank R M)).of_dvd (.of_forall fun i => ⟨((mon.pow _).map _).ne_zero, by
    rw [Polynomial.map_pow]; exact (ch i).dvd ((aeval_apply _ p i).symm.trans (congrFun z i))⟩)
  obtain ⟨c, L⟩ := h.arith.large (h.ops A) (h.ops B) h.prime h.size idem ch (h.ss A) mχ
    (hk.mono fun i e => ⟨(ch i).monic, dvd_rfl, (ch i).natDegree, e⟩)
  obtain ⟨ρ, -, eρ⟩ := h.isInt_one.exists_rank π h.ops
  have id : IsIdempotentElem (Ideal.Quotient.mk (Ideal.span {Q}) A) :=
    (map_mul _ _ _).symm.trans (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d))
  by_contra! lt
  obtain ⟨j, hj⟩ := exists_lt_nsmul (sub_pos.2 lt) c
  obtain ⟨τ, ⟨P, D, x, -, y, w⟩, t⟩ := ((L (j + 1)).and (eventually_ge_atTop ((j + 1 : ℕ) * a))).exists
  have u := h.le_rank_pow (A ^ (j + 1)) (j + 1)
  rw [← h.eq, ← map_pow, ← map_pow] at y
  have v := Z.dim_mono D ((h.isInt (j + 1)).loc.comap (h.ops _) (Z.ball τ)) (le_inf x y)
  rw [← eρ, map_pow (Ideal.Quotient.mk _), id.pow_succ_eq, eρ, ← (h.isInt _).gap_eq (h.ops _) t, FilteredSubgroupSystem.gap,
    Z.dim_ball ((h.isInt _).nonneg.trans t), h.arith.rank] at u
  rw [nsmul_eq_mul] at hj
  push_cast at u w; linarith

theorem rank_eq (d : Q ∣ A * A - A) {n : ℤ} (t : TrMod q (π A) n) : Z.rank (π Q) a (π A) = n * a := by
  obtain ⟨k, x, u⟩ := h.rank_le d
  obtain ⟨k', x', v⟩ := h.rank_le (A := 1 - A) (by convert d using 1; ring)
  have top := h.size.tendsto_atTop h.pos
  obtain rfl := t.unique x top
  have e : (k' : ℝ) = finrank R M - k := by
    exact_mod_cast x'.unique (n' := finrank R M - k) (x.mono fun i ⟨t, a, b⟩ => ⟨_ - t, by simp [a], b.sub_left _⟩) top
  obtain ⟨ρ, r, eρ⟩ := h.isInt_one.exists_rank π h.ops
  have := r.add (Ideal.Quotient.mk _ A) (Ideal.Quotient.mk _ (1 - A))
  rw [← map_add, eρ, eρ, eρ, add_sub_cancel, map_one, h.isInt_one.rank_one, h.arith.rank] at this
  rw [e] at v
  push_cast; linarith

theorem rank_four {x y σ : Fin 4 → S} (xy : ∀ k, x k * y k = Q) (u : ∀ k, Q ∣ (x k + y k) * σ k - 1) {n n' : ℤ}
    {a₁ b₁ a₂ b₂ : S} (ha₁ : a₁ = x 0 * σ 0 * (x 1 * σ 1)) (hb₁ : b₁ = y 0 * σ 0 * (y 1 * σ 1))
    (ha₂ : a₂ = x 2 * σ 2 * (x 3 * σ 3)) (hb₂ : b₂ = y 2 * σ 2 * (y 3 * σ 3))
    (t : TrMod q (π (a₁ * a₂)) n) (t' : TrMod q (π ((1 - a₁ - b₁) * a₂ + a₁ * (1 - a₂ - b₂))) n') :
    Z.rank (π (Q ^ 2)) ((2 : ℕ) * a) (π (∏ k, x k)) = (2 * n + n') * a := by
  obtain ⟨ρ, r, e⟩ := (h.isInt 2).exists_rank π h.ops
  obtain ⟨ρ₁, -, e₁⟩ := h.isInt_one.exists_rank π h.ops
  let f := Ideal.Quotient.mk (Ideal.span {Q ^ 2})
  let g := Ideal.Quotient.mk (Ideal.span {Q})
  have sh (z) : ρ (f Q * f z) = ρ₁ (g z) := by
    rw [← map_mul, e, e₁]; simpa only [pow_one, Nat.cast_one, one_mul] using h.rank_shift 1 1 z
  have key := r.four (q := f Q) (x := fun k => f (x k)) (y := fun k => f (y k)) (σ := fun k => f (σ k))
    (by rw [← map_mul, Ideal.Quotient.eq_zero_iff_dvd, sq])
    (by rw [← mul_one (f Q), ← map_one f, sh, e, e₁, map_one, (h.isInt 2).rank_one, h.isInt_one.rank_one]; push_cast; ring)
    (fun k => by rw [← map_mul, xy]) fun k => by simpa using map_dvd f (u k)
  have c (k) : g (y k * σ k) = 1 - g (x k * σ k) := by
    rw [eq_sub_iff_add_eq', ← map_add, ← add_mul]; exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (u k))
  have id (k) : IsIdempotentElem (g (x k * σ k)) := by
    refine (sub_eq_zero.1 ?_).symm
    rw [← mul_one_sub, ← c, ← map_mul, Ideal.Quotient.eq_zero_iff_dvd]
    exact ⟨σ k ^ 2, by rw [← xy k]; ring⟩
  have rk {A n} (i : IsIdempotentElem (g A)) (t : TrMod q (π A) n) : ρ₁ (g A) = n * a :=
    (e₁ _).trans (h.rank_eq (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ((map_mul g _ _).trans i))) t)
  obtain ⟨ε, hε⟩ : ∃ ε : Fin 4 → _, ∀ k, g (x k * σ k) = ε k := ⟨_, fun _ => rfl⟩
  simp only [hε] at c id
  have A₁ : g a₁ = ε 0 * ε 1 := by rw [ha₁, map_mul, hε, hε]
  have A₂ : g a₂ = ε 2 * ε 3 := by rw [ha₂, map_mul, hε, hε]
  have B₁ : g b₁ = (1 - ε 0) * (1 - ε 1) := by rw [hb₁, map_mul, c, c]
  have B₂ : g b₂ = (1 - ε 2) * (1 - ε 3) := by rw [hb₂, map_mul, c, c]
  have E : g ((1 - a₁ - b₁) * a₂ + a₁ * (1 - a₂ - b₂)) = IsRank.once ε (1 - ε) := by
    simp only [map_add, map_mul, map_sub, map_one, A₁, A₂, B₁, B₂, IsRank.once, Pi.sub_apply, Pi.one_apply]; ring
  have r₁ := rk (by rw [map_mul, A₁, A₂]; exact ((id 0).mul (id 1)).mul ((id 2).mul (id 3))) t
  have r₂ := rk (by
    have a : _ * _ = _ := id 0; have b : _ * _ = _ := id 1; have c : _ * _ = _ := id 2; have d : _ * _ = _ := id 3
    rw [E, IsIdempotentElem]; simp only [IsRank.once, Pi.sub_apply, Pi.one_apply]
    clear * - a b c d; grind) t'
  rw [E, show IsRank.once ε (1 - ε) = g (IsRank.once (x * σ) (1 - x * σ)) by simp [IsRank.once, ← hε], ← sh] at r₂
  rw [← sh, show a₁ * a₂ = ∏ k, x k * σ k by rw [Fin.prod_univ_four, ha₁, ha₂]; ring] at r₁
  rw [← e, map_prod, key, add_mul, mul_assoc, ← r₁, ← r₂]
  simp [IsRank.once]

end Family
end ShtukaTheory.Speed
