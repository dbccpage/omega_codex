import Gln.GaussianModel.SteinbergRankThree.Adic.Defs

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Half Filter Matrix
open scoped Kronecker

variable {σ : Scale} {ι κ ι' κ' : σ → Type}

theorem bounded_iff_pow {W : Type} [SeminormedAddCommGroup W] {a : ∀ i, Matrix (ι i) (κ i) W} :
    Adic.Bounded a ↔ ∃ r > (0 : ℝ), ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ r ^ σ.N i :=
  ⟨fun ⟨C, h⟩ => ⟨_, Real.exp_pos C, by simpa only [← Real.exp_nat_mul, mul_comm] using h⟩,
    fun ⟨r, p, h⟩ => ⟨r.log, by simpa only [mul_comm r.log, Real.exp_nat_mul, Real.exp_log p] using h⟩⟩

section
variable {F : Type} [NormedField F] {a b : ∀ i, Matrix (ι i) (κ i) F}

abbrev NullMatrix (a : ∀ i, Matrix (ι i) (κ i) F) : Prop := Adic.Null fun i (p : ι i × κ i) => a i p.1 p.2

theorem nullMatrix_iff : NullMatrix a ↔ ∀ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ Real.exp (C * σ.N i) := by simp [NullMatrix, Adic.Null]

namespace NullMatrix

theorem bounded (h : NullMatrix a) : Adic.Bounded a := Adic.bounded_iff.2 h.moderate

theorem zero : NullMatrix fun i => (0 : Matrix (ι i) (κ i) F) := Adic.Null.zero

theorem congr (h : NullMatrix a) (e : ∀ᶠ i in σ.𝒰, a i = b i) : NullMatrix b := Adic.Null.congr h (e.mono fun _ e => by rw [e])

theorem add (h : NullMatrix a) (k : NullMatrix b) : NullMatrix fun i => a i + b i := Adic.Null.add h k

theorem neg (h : NullMatrix a) : NullMatrix fun i => -a i := Adic.Null.neg h

theorem sub (h : NullMatrix a) (k : NullMatrix b) : NullMatrix fun i => a i - b i := Adic.Null.sub h k

theorem submatrix (h : NullMatrix a) (e : ∀ i, ι' i → ι i) (f : ∀ i, κ' i → κ i) : NullMatrix fun i => (a i).submatrix (e i) (f i) :=
  h.comp fun i => Prod.map (e i) (f i)

theorem transpose (h : NullMatrix a) : NullMatrix fun i => (a i)ᵀ := h.comp fun _ => Prod.swap

theorem kronecker {b : ∀ i, Matrix (ι' i) (κ' i) F} (h : NullMatrix a) : Adic.Bounded b → NullMatrix fun i => a i ⊗ₖ b i
  | ⟨C, k⟩ => nullMatrix_iff.2 fun B => by
    filter_upwards [nullMatrix_iff.1 h (B - C), k] with i h k u v
    grw [kroneckerMap_apply, norm_mul, h, k, ← Real.exp_add, ← add_mul, sub_add_cancel]

theorem kronecker_left {b : ∀ i, Matrix (ι' i) (κ' i) F} (h : NullMatrix a) (k : Adic.Bounded b) : NullMatrix fun i => b i ⊗ₖ a i :=
  ((h.kronecker k).submatrix (fun _ => Prod.swap) fun _ => Prod.swap).congr (.of_forall fun _ => Matrix.ext fun _ _ => mul_comm ..)

variable [IsUltrametricDist F]

theorem mul [∀ i, Fintype (κ i)] {b : ∀ i, Matrix (κ i) (κ' i) F} (h : NullMatrix a) : Adic.Bounded b → NullMatrix fun i => a i * b i
  | ⟨C, k⟩ => nullMatrix_iff.2 fun B => by
    filter_upwards [nullMatrix_iff.1 h (B - C), k] with i h k u v
    rw [← sub_add_cancel B C, add_mul, Real.exp_add]; exact Adic.norm_dotProduct_le (Real.exp_nonneg _) (Real.exp_nonneg _) (h u) (k · v)

theorem mul_left [∀ i, Fintype (ι i)] {b : ∀ i, Matrix (ι' i) (ι i) F} (h : NullMatrix a) (k : Adic.Bounded b) : NullMatrix fun i => b i * a i :=
  (h.transpose.mul k.transpose).transpose.congr (by simp)

end NullMatrix
end

variable [Datum] {c d : σ → Cl} {a b : ∀ i, Matrix (ι i) (κ i) Cl}

@[fun_prop] structure OrdScalar (c : σ → Cl) : Prop where
  bounded : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ‖c i‖ ≤ Real.exp (C * σ.N i)
  coef : ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, c i ∈ 𝕜

attribute [fun_prop] Ordinary

namespace Ordinary

theorem eventually_coef (h : Ordinary a) : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰, ∀ u v, a i u v ∈ 𝕜 :=
  let ⟨𝕜, h⟩ := h.coef
  (eventually_ge_atTop 𝕜).mono fun _ l => h.mono fun _ h u v => l (h u v)

theorem congr (h : Ordinary a) (e : ∀ᶠ i in σ.𝒰, a i = b i) : Ordinary b :=
  ⟨h.1.congr e, h.2.imp fun _ h => by filter_upwards [h, e] with i h e; rwa [← e]⟩

theorem eventually_lift (h : Ordinary a) :
    ∀ᶠ 𝕜 : Coef in atTop, ∃ b : ∀ i, Matrix (ι i) (κ i) 𝕜.field, Adic.Bounded b ∧ ∀ᶠ i in σ.𝒰, a i = (b i).map (algebraMap 𝕜.field Cl) := by
  filter_upwards [h.eventually_coef] with 𝕜 m
  obtain ⟨b, e⟩ := skolem.1 (m.mono fun i m => show ∃ b : Matrix (ι i) (κ i) 𝕜.field, a i = b.map (algebraMap 𝕜.field Cl) from ⟨.of fun u v => ⟨_, m u v⟩, rfl⟩)
  exact ⟨b, (h.congr e).1, e⟩

theorem of_le {r : ℝ} (𝕜 : Coef) (h : ∀ᶠ i in σ.𝒰, ∀ u v, a i u v ∈ 𝕜 ∧ ‖a i u v‖ ≤ r ^ σ.N i) : Ordinary a :=
  ⟨bounded_iff_pow.2 ⟨|r| + 1, by positivity, h.mono fun i h u v => by grw [(h u v).2, le_abs_self (r ^ _), abs_pow]; gcongr; simp⟩,
    𝕜, h.mono fun _ h u v => (h u v).1⟩

theorem of_int (𝕜 : Coef) (h : ∀ i u v, a i u v ∈ 𝕜.int) : Ordinary a :=
  ⟨.of_le_one fun i u v => (h i u v).2, 𝕜, .of_forall fun i u v => (h i u v).1⟩

theorem exists_le (h : Ordinary a) : ∃ r > (0 : ℝ), ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ r ^ σ.N i := bounded_iff_pow.1 h.1

theorem of_entries₂ {α β : σ → Type} {b : ∀ i, Matrix (ι' i) (κ' i) Cl} {m : ∀ i, Matrix (α i) (β i) Cl} (h : Ordinary a) (k : Ordinary b)
    (e : ∀ i (p : Cl → Prop), p 0 → (∀ u v, p (a i u v)) → (∀ u v, p (b i u v)) → ∀ u v, p (m i u v)) : Ordinary m where
  bounded := (h.1.eventually.and k.1.eventually).exists.imp fun C h => (h.1.and h.2).mono fun i h =>
    e i (‖·‖ ≤ Real.exp (C * σ.N i)) (by simp [Real.exp_nonneg]) h.1 h.2
  coef := (h.eventually_coef.and k.eventually_coef).exists.imp fun 𝕜 h => (h.1.and h.2).mono fun i h => e i (· ∈ 𝕜) (zero_mem _) h.1 h.2

theorem of_entries {b : ∀ i, Matrix (ι' i) (κ' i) Cl} (h : Ordinary a) (e : ∀ i (p : Cl → Prop), p 0 → (∀ u v, p (a i u v)) → ∀ u v, p (b i u v)) :
    Ordinary b := h.of_entries₂ h fun i p z h _ => e i p z h

@[simp, fun_prop] theorem zero : Ordinary fun i => (0 : Matrix (ι i) (κ i) Cl) := of_int ⊥ fun _ _ _ => zero_mem _

@[simp, fun_prop] theorem one [∀ i, DecidableEq (ι i)] : Ordinary fun i => (1 : Matrix (ι i) (ι i) Cl) :=
  of_int ⊥ fun _ _ _ => by rw [one_apply]; split_ifs <;> simp

@[fun_prop] theorem add (h : Ordinary a) (k : Ordinary b) : Ordinary fun i => a i + b i :=
  ⟨h.1.add k.1, (h.eventually_coef.and k.eventually_coef).exists.imp fun _ h => (h.1.and h.2).mono fun _ h u v => add_mem (h.1 u v) (h.2 u v)⟩

@[fun_prop] theorem neg (h : Ordinary a) : Ordinary fun i => -a i := ⟨h.1.neg, h.2.imp fun _ h => h.mono fun _ h u v => neg_mem (h u v)⟩

@[fun_prop] theorem sub (h : Ordinary a) (k : Ordinary b) : Ordinary fun i => a i - b i := by simpa only [sub_eq_add_neg] using h.add k.neg

@[fun_prop] theorem mul [∀ i, Fintype (κ i)] {b : ∀ i, Matrix (κ i) (κ' i) Cl} (h : Ordinary a) (k : Ordinary b) : Ordinary fun i => a i * b i :=
  ⟨h.1.mul k.1, (h.eventually_coef.and k.eventually_coef).exists.imp fun _ h => (h.1.and h.2).mono fun _ h u v =>
    sum_mem fun w _ => mul_mem (h.1 u w) (h.2 w v)⟩

@[fun_prop] theorem pow [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {a : ∀ i, Matrix (ι i) (ι i) Cl} (h : Ordinary a) (n : ℕ) :
    Ordinary fun i => a i ^ n := by
  induction n with
  | zero => exact one
  | succ n k => exact k.mul h

@[fun_prop] theorem sum {α : Type*} {s : Finset α} {a : α → ∀ i, Matrix (ι i) (κ i) Cl} (h : ∀ j ∈ s, Ordinary (a j)) :
    Ordinary fun i => ∑ j ∈ s, a j i := by
  simpa only [Finset.sum_fn] using Finset.sum_induction a Ordinary (fun _ _ => add) zero h

@[fun_prop] theorem kronecker {b : ∀ i, Matrix (ι' i) (κ' i) Cl} (h : Ordinary a) (k : Ordinary b) : Ordinary fun i => a i ⊗ₖ b i :=
  ⟨h.1.kronecker k.1, (h.eventually_coef.and k.eventually_coef).exists.imp fun _ h => (h.1.and h.2).mono fun _ h _ _ => mul_mem (h.1 ..) (h.2 ..)⟩

@[fun_prop] theorem transpose (h : Ordinary a) : Ordinary fun i => (a i)ᵀ := h.of_entries fun _ _ _ h _ _ => h ..

@[fun_prop] theorem submatrix (h : Ordinary a) (e : ∀ i, ι' i → ι i) (f : ∀ i, κ' i → κ i) : Ordinary fun i => (a i).submatrix (e i) (f i) :=
  h.of_entries fun _ _ _ h _ _ => h ..

@[fun_prop] theorem fromRows {b : ∀ i, Matrix (ι' i) (κ i) Cl} (h : Ordinary a) (k : Ordinary b) : Ordinary fun i => fromRows (a i) (b i) :=
  h.of_entries₂ k fun _ _ _ h k => by simp [h, k]

@[fun_prop] theorem fromCols {b : ∀ i, Matrix (ι i) (κ' i) Cl} (h : Ordinary a) (k : Ordinary b) : Ordinary fun i => fromCols (a i) (b i) :=
  h.of_entries₂ k fun _ _ _ h k => by simp [h, k]

@[fun_prop] theorem fromBlocks {b : ∀ i, Matrix (ι i) (κ' i) Cl} {c : ∀ i, Matrix (ι' i) (κ i) Cl} {d : ∀ i, Matrix (ι' i) (κ' i) Cl}
    (ha : Ordinary a) (hb : Ordinary b) (hc : Ordinary c) (hd : Ordinary d) : Ordinary fun i => fromBlocks (a i) (b i) (c i) (d i) := by
  simpa only [fromRows_fromCols_eq_fromBlocks] using (ha.fromCols hb).fromRows (hc.fromCols hd)

theorem blocks {α β : Type} [Finite α] [Finite β] {a : α → β → ∀ i, Matrix (ι i) (κ i) Cl} (h : ∀ j k, Ordinary (a j k)) :
    Ordinary fun i => Matrix.of fun (u : α × ι i) (v : β × κ i) => a u.1 v.1 i u.2 v.2 where
  bounded := by
    obtain ⟨C, h⟩ := (eventually_all.2 fun j : α × β => (h j.1 j.2).1.eventually).exists
    exact ⟨C, by filter_upwards [eventually_all.2 h] with i h u v using h (u.1, v.1) u.2 v.2⟩
  coef := by
    obtain ⟨𝕜, h⟩ := (eventually_all.2 fun j : α × β => (h j.1 j.2).eventually_coef).exists
    exact ⟨𝕜, by filter_upwards [eventually_all.2 h] with i h u v using h (u.1, v.1) u.2 v.2⟩

@[fun_prop] theorem incl [∀ i, DecidableEq (ι i)] (e : ∀ i, κ i ↪ ι i) : Ordinary fun i => Adic.incl Cl (e i) := one.submatrix _ _

end Ordinary

namespace OrdScalar

theorem iff_ordinary : OrdScalar c ↔ Ordinary fun i => Matrix.of fun _ _ : Unit => c i :=
  ⟨fun h => ⟨by simpa [Adic.Bounded] using h.1, by simpa using h.2⟩, fun h => ⟨by simpa [Adic.Bounded] using h.1, by simpa using h.2⟩⟩

@[fun_prop] theorem _root_.SteinbergRankThree.Ordinary.smul (k : OrdScalar c) (h : Ordinary a) : Ordinary fun i => c i • a i :=
  ((iff_ordinary.1 k).kronecker h).of_entries fun _ _ _ h u v => h ((), u) ((), v)

@[simp, fun_prop] theorem const (c : Cl) : OrdScalar fun _ : σ => c :=
  ⟨by simpa [Adic.Moderate] using Adic.Moderate.of_le (σ := σ) (x := fun _ (_ : Unit) => c) (.of_forall fun _ _ => le_rfl),
    (Coef.eventually_mem c).exists.imp fun _ h => .of_forall fun _ => h⟩

theorem of_int (𝕜 : Coef) (h : ∀ i, c i ∈ 𝕜.int) : OrdScalar c := iff_ordinary.2 (.of_int 𝕜 fun i _ _ => h i)

@[fun_prop] theorem natCast (n : σ → ℕ) : OrdScalar fun i => (n i : Cl) := of_int ⊥ fun _ => natCast_mem ..

@[fun_prop] theorem intCast (n : σ → ℤ) : OrdScalar fun i => (n i : Cl) := of_int ⊥ fun _ => intCast_mem ..

@[fun_prop] theorem add (h : OrdScalar c) (k : OrdScalar d) : OrdScalar fun i => c i + d i := iff_ordinary.2 ((iff_ordinary.1 h).add (iff_ordinary.1 k))

@[fun_prop] theorem sub (h : OrdScalar c) (k : OrdScalar d) : OrdScalar fun i => c i - d i := iff_ordinary.2 ((iff_ordinary.1 h).sub (iff_ordinary.1 k))

@[fun_prop] theorem neg (h : OrdScalar c) : OrdScalar fun i => -c i := iff_ordinary.2 (iff_ordinary.1 h).neg

@[fun_prop] theorem mul (h : OrdScalar c) (k : OrdScalar d) : OrdScalar fun i => c i * d i := iff_ordinary.2 ((iff_ordinary.1 k).smul h)

@[fun_prop] theorem pow (h : OrdScalar c) (n : ℕ) : OrdScalar fun i => c i ^ n := by
  induction n with
  | zero => simp
  | succ n k => simpa only [pow_succ] using k.mul h

theorem zpow (c : Cl) {n : σ → ℤ} (C : ℝ) (h : ∀ᶠ i in σ.𝒰, |(n i : ℝ)| ≤ C * σ.N i) : OrdScalar fun i => c ^ n i := by
  obtain rfl | z := eq_or_ne c 0
  · exact of_int ⊥ fun i => by rw [_root_.zero_zpow_eq]; split_ifs <;> simp
  refine ⟨⟨|‖c‖.log| * C, h.mono fun i h => ?_⟩, (Coef.eventually_mem c).exists.imp fun _ h => .of_forall fun _ => zpow_mem h _⟩
  rw [norm_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos (norm_pos_iff.2 z)]
  grw [mul_assoc, ← h, ← abs_mul, ← le_abs_self]

end OrdScalar

def ellPow (t : ℝ) (i : σ) : Cl := (ℓ : Cl) ^ ⌊t * σ.N i⌋

theorem abs_floor_mul_N (t : ℝ) (i : σ) : |(⌊t * σ.N i⌋ : ℝ)| ≤ (|t| + 1) * σ.N i := by
  have n : (1 : ℝ) ≤ σ.N i := mod_cast σ.N_pos i
  exact abs_le.2 ⟨by nlinarith [Int.lt_floor_add_one (t * σ.N i), neg_abs_le t], by nlinarith [Int.floor_le (t * σ.N i), le_abs_self t]⟩

@[simp] theorem ellPow_ne_zero (t : ℝ) (i : σ) : ellPow t i ≠ 0 := zpow_ne_zero _ (mod_cast (Fact.out : ℓ.Prime).ne_zero)

@[simp] theorem ellPow_mem (t : ℝ) (i : σ) (𝕜 : Coef) : ellPow t i ∈ 𝕜 := zpow_mem (natCast_mem ..) _

@[simp, fun_prop] theorem OrdScalar.ellPow (t : ℝ) : OrdScalar fun i : σ => ellPow t i := .zpow _ _ (.of_forall (abs_floor_mul_N t))

@[simp, fun_prop] theorem OrdScalar.ellPow_inv (t : ℝ) : OrdScalar fun i : σ => (SteinbergRankThree.ellPow t i)⁻¹ := by
  simp only [SteinbergRankThree.ellPow, ← _root_.zpow_neg]; exact .zpow _ _ (.of_forall fun i => by simpa using abs_floor_mul_N t i)

theorem Ordinary.const {m n : Type} [Finite m] [Finite n] (a : Matrix m n Cl) : Ordinary fun _ : σ => a :=
  (blocks fun u v => OrdScalar.iff_ordinary.1 (.const (a u v))).of_entries fun _ _ _ h u v => h (u, ()) (v, ())

end SteinbergRankThree
