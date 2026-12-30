import Gln.GaussianModel.Varieties.Pascal.Liouville
import Gln.GaussianModel.Varieties.Pascal.Lucas
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology Matrix RankTwoForms.Planes Real
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] (W : AllFields τ L) {M : Width τ} {n k : ℕ} {b t : ℝ}

def widthOf {n : τ → ℕ} (p : ∀ i, 0 < n i) (r : (Width.N τ).Ratio n b) (pos : 0 < b) : Width τ :=
  ⟨n, p, (Short.of_ratio r).elim fun C => ((Scale.Poly.const C).mul (Width.N τ).poly).mono, tendsto_natCast_atTop_iff (R := ℝ).1 <| (r.pos_mul_atTop pos (Width.N τ).tendsto_cast).congr fun i => div_mul_cancel₀ _ (Width.cast_pos _ i).ne'⟩

open scoped Nat in
variable (τ) in
theorem exists_width (pos : 0 < b) : ∃ (M : Width τ) (_ : M.Linear), M.scale = b ∧ ∀ n > 0, ∀ᶠ i in τ.𝒰, n ∣ M i := by
  let k i := Nat.findGreatest (fun k => k ! * k ≤ τ.N i) (τ.N i)
  have lim : Tendsto k τ.𝒰 atTop := tendsto_atTop.2 fun n => (τ.tendsto_N.eventually_ge_atTop (n ! * n + n)).mono fun i l => Nat.le_findGreatest (by omega) (by omega)
  have r : (Width.N τ).Ratio (fun i => (k i)! - ⌊b * τ.N i⌋₊ % (k i)!) 0 :=
    squeeze_zero' (.of_forall fun _ => by positivity) ((lim.eventually_gt_atTop 0).mono fun i p => (div_le_div_iff₀ (Width.cast_pos _ i) (Nat.cast_pos.2 p)).2 <| by
      norm_cast; beta_reduce; grw [Nat.sub_le, one_mul]; exact Nat.findGreatest_spec (P := fun k => k ! * k ≤ τ.N i) (Nat.zero_le _) (by simp)) (tendsto_one_div_atTop_nhds_zero_nat.comp lim)
  replace r := add_zero b ▸ (Width.N τ).ratio_add ((Width.N τ).ratio_floor pos.le) r
  have lt i := Nat.mod_lt ⌊b * τ.N i⌋₊ (k i).factorial_pos
  exact ⟨widthOf (fun i => by have := lt i; omega) r pos, ⟨.of_ratio r⟩, r.limUnder_eq, fun n p => (lim.eventually_ge_atTop n).mono fun i l =>
    (Nat.dvd_factorial p l).trans ⟨⌊b * τ.N i⌋₊ / (k i)! + 1, by have := lt i; have := Nat.div_add_mod ⌊b * τ.N i⌋₊ (k i)!; simp only [widthOf, Width.N_val, mul_add]; omega⟩⟩

@[irreducible] def levels : Levels W := (Levels.exists_fresh W Set.countable_empty).choose

def line (ξ : ℝ) : Mark → L.Sub Unit := step ((levels W).frame (exp ξ)).toActs

variable {W} (F : Frame W M)

theorem Alike.zero {μ} {A B : μ → Ω.Sub Unit} (c) (h : ∀ ε ∈ Set.Ioc 0 1, Alike (c * ε) A B) : Alike 0 A B := by
  have key {x y n : ℝ} (h : ∀ ε ∈ Set.Ioc 0 1, x ≤ y + n * (c * ε)) : x ≤ y + n * 0 :=
    ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_of_mem (Ioc_mem_nhdsGT one_pos) h)
  exact ⟨fun _ _ m k K => key fun ε e => (h ε e).1 m k K, fun _ _ m k K => key fun ε e => (h ε e).2 m k K⟩

theorem alike_line_point [M.Linear] (x : Point L Ω) (exact : Exact (constants L) x.toSpec) {ξ} (e : M.scale = exp ξ) :
    Alike 0 (fun m => x (step F.toActs m)) fun m => x (line W ξ m) :=
  have s := (levels W).scale_width (exp_pos ξ)
  .zero 12 fun _ m => alike_frames F _ x exact (s.symm ▸ exp_pos ξ) m (by simp [s, e, m.1.le])

theorem alike_line [M.Linear] {ξ} (e : M.scale = exp ξ) : Alike 0 (step F.toActs) (line W ξ) := alike_line_point F (SitedFieldEmbedding.id L).toPoint (fun _ _ _ _ _ _ _ => rfl) e

theorem step_eq_check [M.Linear] (o : Option Qbar) {n} (r : M.Ratio n t) :
    Entries Adm (fun i => matrixOf (M i) (check o (n i))) ∧ step F.toActs (o, t) = (F.act fun i => matrixOf (M i) (check o (n i))).ker := by
  suffices IsOper Adm (fun i => check o (n i)) ∧ step F.toActs (o, t) = (F.oper Unit Unit fun i => check o (n i)).ker by
    rw [this.2, Acts.oper, RankTwoForms.Integers.Pascal.Intrinsic.op_eq_act F (fun _ => Fin.cast (by simp)) fun i _ u => by
      simp [Space.monomials, Fin.ext_iff, Nat.mod_eq_of_lt (show u < M i by simpa using u.2)]]
    exact ⟨this.1.entries Width.Linear.short, rfl⟩
  obtain _ | b := o
  · rw [show (fun i => ⇑(check (none : Option Qbar) (n i))) = fun i p => p - p %ₘ .X ^ n i by ext1; ext1; simp [check]]
    refine ⟨IsOper.id.sub (.cut n), ?_⟩
    rw [F.oper_sub .id (.cut n), ← Acts.rem, F.rem_X_pow r]
    ext x; simp [step, Acts.mem_polys, sub_eq_zero, @eq_comm _ x]
  refine ⟨(IsMonic.pow (.adm b) r).rem, ?_⟩
  rw [step, Option.elim, F.kernel_eq (.adm b) (M.ratio_nonneg r), Acts.multiples, F.polys_eq_top (by simp), top_inf_eq, ← F.rem_pow (.adm b) r]; rfl

theorem size_spread (c : Matrix (Fin n) (Fin n) Qbar) : Entries (W.Size 0) fun i => spread (M i) c := fun x m => by
  obtain ⟨y, e⟩ := Ultrafilter.eventually_exists_iff.1 (m.mono (q := fun i => ∃ y : Option (Fin n × Fin n), y.elim 0 (fun y => c y.1 y.2) = x i) fun i ⟨u, v, e⟩ => by
    simp only [spread, of_apply] at e; split at e; exacts [⟨some (_, _), e⟩, ⟨none, e⟩])
  exact (AllFields.SizeOn.const _).congr e

def packing (d : ∀ᶠ i in τ.𝒰, n ∣ M i) : Matrix (Fin n) (Fin n) Qbar →+* L.Map Unit Unit :=
  have adm (c : Matrix (Fin n) (Fin n) Qbar) := (size_spread (W := W) (M := M) c).adm
  .mk' ⟨⟨fun c => F.act fun i => spread (M i) c, (F.act_congr (adm 1) (d.mono fun i ⟨q, e⟩ => by rw [e]; simp [spread_eq])).trans F.act_one⟩,
    fun a b => (F.act_congr (adm _) (d.mono fun i ⟨q, e⟩ => by rw [e]; simp [spread_eq, ← mul_kronecker_mul])).trans (F.act_mul (adm a) (adm b))⟩
    fun a b => (F.act_congr (adm _) (d.mono fun i ⟨q, e⟩ => by rw [e]; simp [spread_eq, add_kronecker, submatrix_add])).trans (F.act_add (adm a) (adm b))

section
variable (d : ∀ᶠ i in τ.𝒰, n ∣ M i)

theorem neutral_packing (c) : Neutral (packing F d c).graph := Lin.Map.mor_zero_iff.1 (F.mor_act (size_spread c))

theorem on_packing (c) : On F.sites (packing F d c).graph := F.on_act (size_spread (W := W) c).adm

theorem packing_smul (x : Qbar) : packing F d (x • 1) = F.act fun _ => x • 1 :=
  F.act_congr (size_spread (W := W) _).adm (d.mono fun i ⟨q, e⟩ => by rw [e]; simp [spread_eq, smul_kronecker, submatrix_smul])

end

def packed (φ : Matrix (Fin n) (Fin n) Qbar →+* Ω.Map Unit Unit) (m : Mark) : Ω.Sub Unit := (φ (matrixOf n (check m.1 ⌈clamp m.2 * n⌉₊))).ker

theorem alike_packed (φ ψ : Matrix (Fin n) (Fin n) Qbar →+* Ω.Map Unit Unit) (c : ∀ a b, Commute (ψ a) (φ b)) (e : ∀ x : Qbar, φ (x • 1) = ψ (x • 1)) :
    Alike 0 (packed φ) (packed ψ) := by
  let u := ∑ p, ∑ q, φ (single p q 1) * ψ (single q p 1)
  have mul (p q r s : Fin n) (x y : Qbar) : single p q x * single r s y = if q = r then single p s (x * y) else 0 := by split <;> simp [*]
  have pair a b a' b' : φ a * ψ b * (φ a' * ψ b') = φ (a * a') * ψ (b * b') := by simp [(c ..).mul_mul_mul_comm]
  have inv : u * u = 1 := by
    simp only [u, Finset.sum_mul, Finset.mul_sum, pair, mul]
    simp [apply_ite φ, apply_ite ψ, ← Finset.sum_mul, ← map_sum, sum_single_one]
  have swap a : u * (φ a * ψ 1) = φ 1 * ψ a * u := by
    induction a using Matrix.induction_on' with
    | h_zero => simp
    | h_add a b p q => simp only [map_add, mul_add, add_mul, p, q]
    | h_std_basis r s x =>
      have h a b : φ (a * x • 1) * ψ b = φ a * ψ (x • 1 * b) := by rw [map_mul, map_mul, e, mul_assoc]
      simp only [u, Finset.sum_mul, Finset.mul_sum, pair, mul]
      simpa [apply_ite φ, apply_ite ψ] using Fintype.sum_congr _ _ fun p => h (single p s 1) (single r p 1)
  have inj := Function.Involutive.injective (f := u) (DFunLike.congr_fun inv)
  refine (Alike.of_map (ε := 0) (δ := 0) u (by simp [u.injective_iff.1 inj]) fun m => dist_le_zero.2 ?_).mono (by simp)
  simp only [map_one, mul_one, one_mul] at swap
  ext x; simp only [packed, Lin.Map.mem_preimage, ← Lin.Map.mul_apply, ← swap]; simp [map_eq_zero_iff u inj]

theorem rk_packed [M.Linear] (pos : 0 < n) (d : ∀ᶠ i in τ.𝒰, n ∣ M i) (m : Mark) : rk (packed (packing F d) m) = rk (step F.toActs (m.1, ⌈clamp m.2 * n⌉₊ / n)) := by
  rw [packed]; generalize ⌈clamp m.2 * n⌉₊ = k
  have r : M.Ratio (fun i => k * (M i / n)) (k / n) := tendsto_const_nhds.congr' <| d.mono fun i d => by have := M.pos i; simp [d, field]
  have e : ∀ᶠ i in τ.𝒰, spread (M i) (matrixOf n (remainder (0 : Qbar) k)) = matrixOf (M i) (remainder 0 (k * (M i / n))) := d.mono fun i ⟨q, e⟩ => by
    rw [e, spread_eq, remainder_zero, remainder_zero, ← diagonal_one, diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
    congr; ext u; simp [pos, Nat.div_lt_iff_lt_mul u.modNat.pos]
  have zero : rk (packing F d (matrixOf n (remainder 0 k))).ker = 1 - clamp (k / n) :=
    congr(rk (Lin.Map.ker $(F.act_congr (size_spread (W := W) _).adm e))).trans (congr(rk $((step_eq_check F (some 0) r).2)).symm.trans (rk_step ..))
  generalize packing F d = φ at *
  have mul a b x : φ (matrixOf n (remainder a k)) (φ (matrixOf n (remainder b k)) x) = _ := congr($((map_mul φ ..).symm.trans (congrArg φ (remainder_mul a b))) x)
  have size a := (φ (matrixOf n (remainder a k))).rk_ker_add_range
  obtain ⟨_ | b, t⟩ := m <;> simp only [rk_step, check, Option.elim, Nat.card_unique, Nat.cast_one] at size ⊢
  · rw [show (φ (matrixOf n (1 - remainder 0 k))).ker = (φ (matrixOf n (remainder 0 k))).range by ext; simp [matrixOf_one_sub, sub_eq_zero]; grind]
    linarith [size 0]
  have : (φ (matrixOf n (remainder b k))).range = (φ (matrixOf n (remainder 0 k))).range := by
    ext; simp only [Lin.Map.mem_image]; constructor <;> rintro ⟨x, -, rfl⟩ <;> exact ⟨_, trivial, mul ..⟩
  linarith [size 0, size b, congrArg rk this]

variable (τ) in
def wide : Width τ := (exists_width τ one_pos).choose

variable (W) in
def somePacking (pos : 0 < n) : Matrix (Fin n) (Fin n) Qbar →+* L.Map Unit Unit := packing (anyFrame W (wide τ)) ((exists_width τ one_pos).choose_spec.2.2 n pos)

variable (W) in
def finiteLine (n : ℕ) : Mark → L.Sub Unit := if h : 0 < n then packed (somePacking W h) else ⊥

theorem alike_finiteLine (pos : 0 < n) (d : ∀ᶠ i in τ.𝒰, n ∣ M i) : Alike 0 (packed (packing F d)) (finiteLine W n) := by
  obtain ⟨g, apart⟩ := Site.exists_disjoint F.finite.countable (anyFrame W (wide τ)).finite.countable
  rw [finiteLine, dite_eq_left pos, ← Alike.along_left (e := g.toEmbedding)]
  simp only [along_perm, packed.eq_1 (packing F d), Hom.map_preimage, Lax.map_bot]
  exact alike_packed (packing (F.move g) d) _ (fun _ b => commute_diag (On.indep (on_packing (F.move g) d b) (on_packing ..) (by simpa using apart.symm)))
    fun x => (packing_smul ..).trans ((Frame.scalar_eq _ _ (.const x)).trans (packing_smul ..).symm)

end GaussianVarieties.Pascal
