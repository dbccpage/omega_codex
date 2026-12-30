import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.WittGaussNorms

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
namespace Curve
variable [SteinbergRankThree.Datum] {S : Type} {ρ r : ℝ} {v : Valuation Formal ℝ≥0} {ε C : ℝ≥0}

theorem exists_nat {c : ℚ_[ℓ]} (h : ‖c‖₊ ≤ 1) (n : ℕ) : ∃ (z : ℕ) (d : ℚ_[ℓ]), ‖d‖₊ ≤ 1 ∧ c = z + ℓ ^ n * d := by
  obtain ⟨c, rfl⟩ : ∃ z : ℤ_[ℓ], z = c := ⟨⟨c, h⟩, rfl⟩
  obtain ⟨d, e⟩ := Ideal.mem_span_singleton.1 (c.appr_spec n)
  exact ⟨c.appr n, d, d.2, by nth_rw 1 [eq_add_of_sub_eq' e]; simp⟩
theorem eventually_int (c : ℚ_[ℓ]) : ∀ᶠ k : ℕ in atTop, ‖ℓ ^ k * c‖₊ ≤ 1 := by
  simpa [nnnorm_ell] using eventually_geometric (powNeg_lt_one_iff.2 one_pos) ‖c‖₊ one_pos

theorem Fit.smul (h : Fit ρ v) (c : ℚ_[ℓ]) (x) : v (c • x) = ‖c‖₊ ^ ρ * v x := by rw [Algebra.smul_def, map_mul, h.scalar]
theorem Fit.ell (h : Fit ρ v) : v ℓ = pw ρ := by rw [← map_natCast (algebraMap ℚ_[ℓ] _), h.scalar, nnnorm_ell, negPower_rpow, one_mul]
theorem Fit.zpow (h : Fit ρ v) (i : ℤ) (x) : v ((ℓ : ℚ_[ℓ]) ^ i • x) = pw (i * ρ) * v x := by rw [h.smul, nnnorm_ell_zpow, negPower_rpow]

variable (S) in
structure Nice where
  alg : Subalgebra Tilted (S → Tilted)
  root {a} : a ^ ℓ ∈ alg → a ∈ alg
  bdd {a} : a ∈ alg → ∃ C, ∀ s, ‖a s‖₊ ≤ C

def syms : (S → Tilted) →* S → Formal := sym.compLeft S
@[simp] theorem symbols_apply (a : S → Tilted) (s) : syms a s = sym (a s) := rfl

def tiny (r : ℝ) (ε : ℝ≥0) : AddSubgroup (S → Formal) where
  carrier := {g | ∀ s ρ v, r ≤ ρ → Fit ρ v → v (g s) ≤ ε}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b s ρ v l h := v.map_add_le (a s ρ v l h) (b s ρ v l h)
theorem eventually_tiny (p : 0 < r) (e : 0 < ε) (c : ℚ_[ℓ]) (C) :
    ∀ᶠ n : ℕ in atTop, ∀ g : S → Formal, (∀ s ρ v, Fit ρ v → v (g s) ≤ pw ρ ^ n * C) → c • g ∈ tiny r ε := by
  have t := geometric (powNeg_lt_one_iff.2 one_pos) ‖c‖₊
  filter_upwards [t.eventually_le_const one_pos, ((t.nnrpow (tendsto_const_nhds (x := r)) (.inr p)).mul_const C).eventually_le_const (u := ε)
    (by simpa [p.ne'])] with n a b g k s ρ v l h
  grw [Pi.smul_apply, h.smul, k s ρ v h, ← b, ← mul_assoc]; gcongr
  refine le_trans ?_ (show _ ^ ρ ≤ _ from Real.rpow_le_rpow_of_exponent_ge' (NNReal.coe_nonneg (pw 1 ^ n * ‖c‖₊)) a p.le l)
  simp [NNReal.mul_rpow, negPower_pow, negPower_rpow, mul_comm]

namespace Nice
variable (R : Nice S) {a : S → Tilted} {g : S → Formal}

theorem const (a : Tilted) : (fun _ => a) ∈ R.alg := R.alg.algebraMap_mem a
theorem root_pow (n : ℕ) (h : a ^ ℓ ^ n ∈ R.alg) : a ∈ R.alg := by
  induction n with
  | zero => simpa using h
  | succ n i => exact i (R.root (by rwa [← pow_mul]))
theorem exists_root (h : a ∈ R.alg) (n : ℕ) : ∃ b ∈ R.alg, b ^ ℓ ^ n = a :=
  have : (fun s => (a s).root n) ^ ℓ ^ n = a := funext fun s => (a s).root_pow n
  ⟨_, R.root_pow n (this.symm ▸ h), this⟩
def point : Nice Unit := ⟨⊤, fun _ => trivial, fun {a} _ => ⟨‖a ()‖₊, fun _ => le_rfl⟩⟩

def formal : Subalgebra ℚ_[ℓ] (S → Formal) := (MonoidAlgebra.lift ℚ_[ℓ] _ R.alg (syms.comp R.alg.val.toMonoidHom)).range
theorem syms_mem_formal (h : a ∈ R.alg) : syms a ∈ R.formal := ⟨_, MonoidAlgebra.lift_of _ (⟨a, h⟩ : R.alg)⟩
theorem const_mem (x : Formal) : (fun _ => x) ∈ R.formal :=
  x.induction_on (motive := fun x => (fun _ => x) ∈ R.formal) (fun a => R.syms_mem_formal (R.const a)) (fun _ _ => R.formal.add_mem) fun c _ h => R.formal.smul_mem h c

def ball (C : ℝ≥0) : AddSubgroup (S → Tilted) where
  carrier := {a | a ∈ R.alg ∧ ∀ s, ‖a s‖₊ ≤ C}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun s => NormedField.valuation.map_add_le (a.2 s) (b.2 s)⟩
def sums (C : ℝ≥0) : AddSubgroup (S → Formal) := .closure (syms '' R.ball C)
theorem mem_sums (h : a ∈ R.ball C) : syms a ∈ R.sums C := AddSubgroup.subset_closure ⟨a, h, rfl⟩

theorem exists_digit (p : 0 < r) (e : 0 < ε) (c : ℚ_[ℓ]) (m : g ∈ R.sums C) :
    ∃ a ∈ R.alg, ∃ g' ∈ R.sums C, c • (g - syms a - ℓ * g') ∈ tiny r ε := by
  let H := (tiny r ε).comap (DistribSMul.toAddMonoidHom _ c) ⊔ (R.sums C).map (.mulLeft (ℓ : S → Formal))
  suffices ∃ a ∈ R.ball C, (g : _ ⧸ H) = syms a by
    obtain ⟨a, m, k⟩ := this
    obtain ⟨x, t, _, ⟨g', n, rfl⟩, k⟩ := AddSubgroup.mem_sup.1 (QuotientAddGroup.eq_iff_sub_mem.1 k)
    exact ⟨a, m.1, g', n, by simpa [← k] using t⟩
  have add {a b} (ha : a ∈ R.ball C) (hb : b ∈ R.ball C) : (syms (a + b) : _ ⧸ H) = (syms a + syms b : S → Formal) := by
    obtain ⟨n, t⟩ := (eventually_tiny (S := S) p e c C).exists
    obtain ⟨a, ma, rfl⟩ := R.exists_root ha.1 n
    obtain ⟨b, mb, rfl⟩ := R.exists_root hb.1 n
    have l (s) : max ‖a s‖₊ ‖b s‖₊ ^ ℓ ^ n ≤ C := by simpa [max_pow] using And.intro (ha.2 s) (hb.2 s)
    rw [QuotientAddGroup.eq_iff_sub_mem, ← sub_add_sub_cancel _ ((syms a + syms b) ^ ℓ ^ n)]; refine add_mem ?_ ?_
    · refine AddSubgroup.mem_sup_left (t _ fun s ρ v h => ?_)
      have o := negPower_le_one.2 h.pos.le
      simp only [Pi.sub_apply, symbols_apply, Pi.add_apply, Pi.pow_apply, ← add_pow_char_pow, map_pow]
      grw [val_pow_pow_sub v (by rw [h.val]; exact IsUltrametricDist.nnnorm_add_le_max ..) (by grw [v.map_add, h.val, h.val]) h.ell.le o (h.add ..), l]
      exact mul_le_mul' le_rfl (mul_le_of_le_one_left' o)
    · rw [add_pow_prime_pow_eq' prime, map_pow, map_pow, add_sub_cancel_left]
      refine AddSubgroup.mem_sup_right ⟨_, AddSubgroup.sum_mem _ fun k m => ?_, rfl⟩
      rw [← nsmul_eq_mul', ← map_pow, ← map_pow, ← map_mul]
      refine nsmul_mem (R.mem_sums ⟨mul_mem (pow_mem ma _) (pow_mem mb _), fun s => le_trans ?_ (l s)⟩) _
      rw [← pow_mul_pow_sub (max ..) (Finset.mem_Ioo.1 m).2.le]
      simp only [Pi.mul_apply, Pi.pow_apply, nnnorm_mul, nnnorm_pow]; gcongr <;> simp
  let f : R.ball C →+ _ ⧸ H := .mk' (fun a => syms a.1) fun a b => add a.2 b.2
  obtain ⟨a, k⟩ := (AddSubgroup.closure_le (f.range.comap (QuotientAddGroup.mk' H))).2 (by rintro _ ⟨a, m, rfl⟩; exact ⟨⟨a, m⟩, rfl⟩) m
  exact ⟨a, a.2, k.symm⟩

theorem exists_digits (p : 0 < r) (e : 0 < ε) (m : g ∈ R.formal) :
    ∃ (I : Finset ℤ) (a : ℤ → R.alg), g - ∑ i ∈ I, (ℓ : ℚ_[ℓ]) ^ i • syms (a i).1 ∈ tiny r ε := by
  have near (c : ℚ_[ℓ]) : ∀ᶠ k : ℕ in atTop, ∃ f ∈ R.sums k, c • g - (ℓ : ℚ_[ℓ]) ^ (-k : ℤ) • f ∈ tiny r ε := by
    obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).1 m; clear m
    induction g using MonoidAlgebra.induction_on generalizing c with
    | of a =>
      obtain ⟨C, b⟩ := R.bdd a.2
      filter_upwards [eventually_int c, tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with k i l
      obtain ⟨n, t⟩ := (eventually_tiny (S := S) p e (ℓ ^ (-k : ℤ)) C).exists
      obtain ⟨z, d, o, q⟩ := exists_nat i n
      refine ⟨_, nsmul_mem (R.mem_sums ⟨a.2, fun s => (b s).trans l⟩) z, ?_⟩
      convert t ((ℓ : ℚ_[ℓ]) ^ (n : ℤ) • d • syms a.1) fun s ρ v h => ?_ using 1
      · rw [MonoidAlgebra.lift_of, smul_smul _ d, zpow_natCast, eq_sub_of_add_eq' q.symm, sub_smul, smul_sub, smul_smul, Nat.cast_smul_eq_nsmul]
        simp [ell_ne, -nsmul_eq_mul]
      · grw [Pi.smul_apply, h.zpow, Pi.smul_apply, h.smul, NNReal.rpow_le_one o h.pos.le, symbols_apply, h.val, b]; simp [negPower_pow, mul_comm]
    | add x y a b =>
      filter_upwards [a c, b c] with k ⟨f, m, a⟩ ⟨f', m', b⟩
      exact ⟨_, add_mem m m', by simpa only [map_add, smul_add, add_sub_add_comm] using add_mem a b⟩
    | smul d x a => simpa only [map_smul, smul_smul] using a (c * d)
  obtain ⟨C, f, m, t⟩ := (near 1).exists
  obtain ⟨n, l⟩ := (eventually_tiny (S := S) p e 1 C).exists
  suffices ∀ k ≤ (n : ℤ), ∀ f ∈ R.sums C, ∃ a : ℤ → R.alg, (ℓ : ℚ_[ℓ]) ^ k • f - ∑ i ∈ .Ico k n, (ℓ : ℚ_[ℓ]) ^ i • syms (a i).1 ∈ tiny r ε by
    obtain ⟨a, k⟩ := this (-C) (by omega) f m
    exact ⟨_, a, by simpa only [sub_add_sub_cancel, one_smul] using add_mem t k⟩
  refine Int.leInductionDown (fun f m => ⟨0, ?_⟩) fun k o i f m => ?_
  · rw [Finset.Ico_self, Finset.sum_empty, sub_zero, ← one_smul ℚ_[ℓ] (_ • f)]
    refine l _ fun s ρ v h => ?_
    rw [Pi.smul_apply, h.zpow, negPower_pow, mul_comm ρ]; refine mul_le_mul' le_rfl ?_
    induction m using AddSubgroup.closure_induction with
    | mem _ m => obtain ⟨a, m, rfl⟩ := m; exact (h.val _).trans_le (m.2 s)
    | zero => simp
    | add _ _ _ _ a b => exact v.map_add_le a b
    | neg => simpa
  obtain ⟨a, ma, f', m, t⟩ := R.exists_digit p e (ℓ ^ (k - 1)) m
  obtain ⟨b, u⟩ := i f' m
  refine ⟨Function.update b (k - 1) ⟨a, ma⟩, ?_⟩
  convert add_mem t u using 1
  rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega), Finset.sum_insert (by simp), sub_add_cancel, Function.update_self,
    Finset.sum_congr rfl fun i m => by rw [Function.update_of_ne (by grind)], ← nsmul_eq_mul, zpow_sub_one₀ ell_ne]
  match_scalars <;> simp [ell_ne]
end Nice

theorem Formal.exists_digits (p : 0 < r) (e : 0 < ε) (x : Formal) :
    ∃ (I : Finset ℤ) (a : ℤ → Tilted), ∀ ρ v, r ≤ ρ → Fit ρ v → v (x - ∑ i ∈ I, (ℓ : ℚ_[ℓ]) ^ i • sym (a i)) ≤ ε :=
  have ⟨I, a, h⟩ := Nice.point.exists_digits p e (Nice.const_mem _ x)
  ⟨I, fun i => (a i).1 (), by simpa using h ()⟩

def pre (p : 0 < ρ) : Valuation Formal ℝ≥0 := (exists_gaussNorm_nnnorm_digit_le p).choose
theorem digitExpansion_fit_of_pos (p : 0 < ρ) : Fit ρ (pre p) := (exists_gaussNorm_nnnorm_digit_le p).choose_spec.1
theorem pre_sum_le (p : 0 < ρ) {I : Finset ℤ} {a : ℤ → Tilted} :
    pre p (∑ i ∈ I, (ℓ : ℚ_[ℓ]) ^ i • sym (a i)) ≤ C ↔ ∀ i ∈ I, pw (i * ρ) * ‖a i‖₊ ≤ C := by
  have h := digitExpansion_fit_of_pos p
  refine ⟨fun l => ?_, fun l => Valuation.map_sum_le _ (by simpa only [h.zpow, h.val])⟩
  induction I using Finset.induction_on_min with
  | empty => simp
  | insert k I m i =>
    rw [Finset.sum_insert fun n => (m k n).false] at l
    obtain ⟨x, n, e⟩ : ∑ i ∈ I, (ℓ : ℚ_[ℓ]) ^ i • sym (a i) ∈ (AddSubmonoid.closure (Set.range sym)).map (DistribSMul.toAddMonoidHom _ ((ℓ : ℚ_[ℓ]) ^ (k + 1))) := by
      refine sum_mem fun i n => ?_
      obtain ⟨d, rfl⟩ := Int.le.dest (Int.add_one_le_of_lt (m i n))
      exact ⟨ℓ ^ d • sym (a (k + 1 + d)), nsmul_mem (AddSubmonoid.subset_closure (by simp)) _, by
        rw [zpow_add₀ ell_ne _ d, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]]; simp⟩
    have : pw (k * ρ) * ‖a k‖₊ ≤ C := by
      grw [← l, ← e, DistribSMul.toAddMonoidHom_apply, zpow_add_one₀ ell_ne, mul_smul, ← smul_add, h.zpow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      exact mul_le_mul' le_rfl ((exists_gaussNorm_nnnorm_digit_le p).choose_spec.2 _ x n)
    exact (Finset.forall_mem_insert ..).2 ⟨this, i (by simpa using (pre p).map_sub_le (y := (ℓ : ℚ_[ℓ]) ^ k • sym (a k)) l (by rwa [h.zpow, h.val]))⟩
theorem Fit.le (h : Fit ρ v) (x) : v x ≤ pre h.pos x := le_of_eps fun ε e => by
  obtain ⟨I, a, l⟩ := Formal.exists_digits h.pos e x
  refine val_le _ _ (le_max_of_le_right (l ρ v le_rfl h)) (v.map_sum_le ?_)
  simp only [h.zpow, h.val, ← pre_sum_le h.pos]
  exact val_le _ x (by rw [Valuation.map_sub_swap]; exact le_max_of_le_right (l ρ _ le_rfl (digitExpansion_fit_of_pos _))) (le_max_left ..)

end Curve
end SteinbergForms.Leaf
