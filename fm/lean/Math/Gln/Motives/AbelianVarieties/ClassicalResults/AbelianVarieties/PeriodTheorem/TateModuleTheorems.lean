import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open scoped Matrix.Norms.Elementwise

namespace AdicAux
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

def inc : Matrix ι ι ℤ_[ℓ] →+* Matrix ι ι ℚ_[ℓ] := PadicInt.Coe.ringHom.mapMatrix

theorem toQ_eq (ρ : Matrix ι ι ℤ_[ℓ]) : toQ ρ = inc ρ := rfl

theorem inc_injective : Function.Injective (inc (ι := ι) (ℓ := ℓ)) := Matrix.map_injective Subtype.val_injective

theorem inc_intMat (u : Matrix ι ι ℤ) : inc (intMat ℤ_[ℓ] u) = intMat ℚ_[ℓ] u := by ext; simp [inc]

theorem mem_of_near (D : Submodule ℚ_[ℓ] (Matrix ι ι ℚ_[ℓ])) {x : Matrix ι ι ℚ_[ℓ]}
    (h : ∀ m : ℕ, ∃ y ∈ D, ∃ w : Matrix ι ι ℤ_[ℓ], x = y + ℓ ^ m • inc w) : x ∈ D := by
  have one : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  refine D.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one)
  obtain ⟨y, hy, w, rfl⟩ := h m
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], norm_smul, Nat.cast_pow, norm_pow, Padic.norm_p]
  exact (mul_le_of_le_one_right (by positivity) ((Matrix.norm_le_iff zero_le_one).2 fun a b => (w a b).2)).trans_lt hm

variable (c : ι × ι → Matrix ι ι ℤ)

def comm : Matrix ((ι × ι) × ι × ι) (ι × ι) ℤ := of fun p s =>
  (if p.2.2 = s.2 then c p.1 p.2.1 s.1 else 0) - if p.2.1 = s.1 then c p.1 s.2 p.2.2 else 0

theorem comm_mulVec {R : Type} [CommRing R] (u : Matrix ι ι R) (p) : (intMat R (comm c) *ᵥ fun s => u s.1 s.2) p =
    (intMat R (c p.1) * u - u * intMat R (c p.1)) p.2.1 p.2.2 := by
  simp only [mulVec, dotProduct, comm, map_apply, of_apply, Int.cast_sub, Int.cast_ite, Int.cast_zero, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Fintype.sum_prod_type, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]

theorem commute_iff {R : Type} [CommRing R] (u : Matrix ι ι R) :
    (∀ p, Commute (intMat R (c p)) u) ↔ (intMat R (comm c) *ᵥ fun s => u s.1 s.2) = 0 :=
  ⟨fun h => funext fun p => by rw [comm_mulVec, (h _).eq, sub_self]; rfl,
    fun h p => sub_eq_zero.1 (Matrix.ext fun a b => (comm_mulVec c u (p, a, b)).symm.trans (congrFun h _))⟩

omit [DecidableEq ι] in
theorem mem_span_of_rat {u : Matrix ι ι ℤ} (h : intMat ℚ u ∈ Submodule.span ℚ (Set.range fun i => intMat ℚ (c i))) :
    intMat ℚ_[ℓ] u ∈ Submodule.span ℚ_[ℓ] (Set.range fun i => intMat ℚ_[ℓ] (c i)) := by
  obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => a i, Matrix.ext fun i j => ?_⟩
  have := congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun₂ e i j)
  simpa [Matrix.sum_apply] using this

omit [DecidableEq ι] in
theorem nondeg_extend (h : ∀ x ∈ Submodule.span ℚ (Set.range fun i => intMat ℚ (c i)),
      (∀ y ∈ Submodule.span ℚ (Set.range fun i => intMat ℚ (c i)), (x * y).trace = 0) → x = 0)
    {x} (hx : x ∈ Submodule.span ℚ_[ℓ] (Set.range fun i => intMat ℚ_[ℓ] (c i))) (z : ∀ p, (x * intMat ℚ_[ℓ] (c p)).trace = 0) : x = 0 := by
  obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  ext i j
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_
  have m (t : ℚ_[ℓ]) (n : ℤ) : l (t * n) = l t * n := by rw [mul_comm, mul_comm (l t), ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  refine congrFun₂ (h (x.map l) ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun p => l (a p), ?_⟩) fun y hy => ?_) i j
  · ext; simp [← e, Matrix.sum_apply, m]
  · obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
    have (p : ι × ι) : (x.map l * intMat ℚ (c p)).trace = 0 := by simpa [trace, Matrix.mul_apply, m] using congrArg l (z p)
    simp [Finset.mul_sum, trace_sum, this]

theorem intMat_mul {α β γ : Type} [Fintype β] (R : Type) [CommRing R] (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    intMat R (A * B) = intMat R A * intMat R B := Matrix.map_mul (f := Int.castRingHom R)

variable {c} {b : ℕ} {B : Matrix (ι × ι) ((ι × ι) × ι × ι) ℤ} (hB : comm c * B * comm c = b • comm c)
include hB

theorem inverse (R : Type) [CommRing R] (v : ι × ι → R) :
    intMat R (comm c) *ᵥ intMat R B *ᵥ intMat R (comm c) *ᵥ v = intMat R (comm c) *ᵥ (b • v) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← intMat_mul, ← intMat_mul, hB, mulVec_smul, ← smul_mulVec]
  congr 1
  ext; simp

theorem exists_commute {R : Type} [CommRing R] (n : ℕ) (u : Matrix ι ι R) (h : ∀ p, ∃ w, intMat R (c p) * u - u * intMat R (c p) = n • w) :
    ∃ w, ∀ p, Commute (intMat R (c p)) (b • u + n • w) := by
  choose y hy using h
  have e : (intMat R (comm c) *ᵥ fun s => u s.1 s.2) = n • fun p => y p.1 p.2.1 p.2.2 := funext fun p => by rw [comm_mulVec, hy]; rfl
  refine ⟨of fun i j => -(intMat R B *ᵥ fun p => y p.1 p.2.1 p.2.2) (i, j), (commute_iff c _).2 ?_⟩
  have := inverse hB R fun s => u s.1 s.2
  rw [e, mulVec_smul, eq_comm, ← sub_eq_zero, ← mulVec_sub] at this
  refine Eq.trans (congrArg _ (funext fun s => ?_)) this
  exact (congrArg (b • u s.1 s.2 + ·) (smul_neg n _)).trans (sub_eq_add_neg _ _).symm

theorem mem_span_commutant (pos : 0 < b) (v : Matrix ι ι ℚ_[ℓ]) (h : ∀ p, Commute (intMat ℚ_[ℓ] (c p)) v) :
    v ∈ Submodule.span ℚ_[ℓ] (intMat ℚ_[ℓ] '' {f | ∀ p, Commute (c p) f}) := by
  let P : Matrix (ι × ι) (ι × ι) ℤ := b • 1 - B * comm c
  have z : comm c * P = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, hB, Matrix.mul_smul, Matrix.mul_one, sub_self]
  have e : (intMat ℚ_[ℓ] P *ᵥ fun s => v s.1 s.2) = (b : ℚ_[ℓ]) • fun s => v s.1 s.2 := by
    have : intMat ℚ_[ℓ] P = (b : ℚ_[ℓ]) • 1 - intMat ℚ_[ℓ] (B * comm c) := by
      ext s t; by_cases k : s = t <;> simp [P, k, Matrix.natCast_apply]
    rw [this, sub_mulVec, intMat_mul, ← mulVec_mulVec, (commute_iff c v).1 h, mulVec_zero, sub_zero, smul_mulVec, one_mulVec]
  have : (b : ℚ_[ℓ]) • v = ∑ s : ι × ι, v s.1 s.2 • intMat ℚ_[ℓ] (of fun i j => P (i, j) s) := by
    ext i j
    simpa [mulVec, dotProduct, Matrix.sum_apply, mul_comm] using (congrFun e (i, j)).symm
  rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 pos.ne' : (b : ℚ_[ℓ]) ≠ 0), this]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  exact (commute_iff c (of fun i j => P (i, j) s)).2 (funext fun p => congrFun₂ z p s)

end AdicAux
open AdicAux

theorem adic (h : LInverse) : AdicTheoremsOfGaloisSpan := by
  intro ι _ _
  obtain ⟨κ, hκ⟩ := h ((ι × ι) × ι × ι) (ι × ι)
  refine ⟨2 * κ, fun Γ R c Y nn le core ex dvd => ?_⟩
  obtain ⟨b, B, pos, lt, hB⟩ := hκ (comm c) (2 * Y) (by positivity) fun p s => by
    have k (q : Prop) [Decidable q] (p i j) : |((if q then c p i j else 0 : ℤ) : ℝ)| ≤ Y := by
      split_ifs
      · exact le p i j
      · simpa using nn
    rw [AdicAux.comm, of_apply, Int.cast_sub, two_mul]
    exact (abs_sub _ _).trans (add_le_add (k ..) (k ..))
  refine ⟨b, pos, lt.trans (by rw [pow_mul]; gcongr; nlinarith), fun ℓ hℓ r hr => ?_⟩
  have approx (m : ℕ) (p) : ∃ t ∈ AddSubgroup.closure (Set.range r), ∃ w, intMat ℤ_[ℓ] (c p) = t + ℓ ^ m • w := by
    have := core.mem _ p (pow_pos hℓ.out.pos m)
    generalize c p = x at this
    induction this using AddSubgroup.closure_induction with
    | mem x k =>
      obtain ⟨σ, k⟩ := k
      obtain ⟨w, e⟩ := hr σ m x k
      exact ⟨r σ, AddSubgroup.subset_closure ⟨σ, rfl⟩, -w, by rw [e, smul_neg, add_neg_cancel_right]⟩
    | zero => exact ⟨0, zero_mem _, 0, by ext; simp⟩
    | add x y _ _ k k' =>
      obtain ⟨t, a, w, e⟩ := k
      obtain ⟨t', a', w', e'⟩ := k'
      exact ⟨t + t', add_mem a a', w + w', by rw [smul_add, add_add_add_comm, ← e, ← e']; ext; simp⟩
    | neg x _ k =>
      obtain ⟨t, a, w, e⟩ := k
      exact ⟨-t, neg_mem a, -w, by rw [smul_neg, ← neg_add, ← e]; ext; simp⟩
  have eq : Submodule.span ℚ_[ℓ] (toQ '' Set.range r) = Submodule.span ℚ_[ℓ] (Set.range fun i => intMat ℚ_[ℓ] (c i)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      obtain ⟨e, he, k⟩ := core.cong
      refine mem_of_near _ fun m => ?_
      have p := pow_pos hℓ.out.pos m
      obtain ⟨u, hu⟩ := ex σ _ (mul_pos he p)
      obtain ⟨w, e₁⟩ := hr σ m u (dvd σ _ _ u (mul_pos he p) (dvd_mul_left _ _) hu)
      obtain ⟨n, hn⟩ := k _ p u ⟨σ, hu⟩
      refine ⟨_, mem_span_of_rat c hn, w - intMat ℤ_[ℓ] n, ?_⟩
      rw [toQ_eq, ← inc_intMat, ← map_nsmul, ← map_add, e₁]
      congr 1
      ext
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, map_apply]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · rintro _ ⟨p, rfl⟩
      refine mem_of_near _ fun m => ?_
      obtain ⟨t, a, w, e⟩ := approx m p
      refine ⟨inc t, ?_, w, by rw [← map_nsmul, ← map_add, ← e, inc_intMat]⟩
      exact (AddSubgroup.closure_le ((Submodule.span ℚ_[ℓ] (toQ '' Set.range r)).toAddSubgroup.comap inc.toAddMonoidHom)).2
        (fun x k => Submodule.subset_span ⟨x, k, rfl⟩) a
  have span {s : Set (Matrix ι ι ℚ_[ℓ])} {v x} (k : ∀ y ∈ s, Commute y v) (m : x ∈ Submodule.span ℚ_[ℓ] s) : Commute x v := by
    induction m using Submodule.span_induction with
    | mem y a => exact k y a
    | zero => exact Commute.zero_left _
    | add y z _ _ a a' => exact a.add_left a'
    | smul n y _ a => exact a.smul_left n
  have mem (p) : intMat ℚ_[ℓ] (c p) ∈ Submodule.span ℚ_[ℓ] (toQ '' Set.range r) := eq ▸ Submodule.subset_span ⟨p, rfl⟩
  refine ⟨fun j u hu => ?_, fun v hv => mem_span_commutant hB pos v fun p => span (Set.forall_mem_image.2 hv) (mem p),
    fun x hx z => nondeg_extend c core.nondeg (eq ▸ hx) fun p => z _ (mem p)⟩
  obtain ⟨w, hw⟩ := exists_commute hB (ℓ ^ j) u fun p => by
    obtain ⟨t, a, w, e⟩ := approx j p
    obtain ⟨y, hy⟩ : ∃ y, t * u - u * t = ℓ ^ j • y := by
      clear e
      induction a using AddSubgroup.closure_induction with
      | mem x k => exact hu x k
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ k k' =>
        obtain ⟨z, e⟩ := k
        obtain ⟨z', e'⟩ := k'
        exact ⟨z + z', by rw [smul_add, ← e, ← e', add_mul, mul_add]; abel⟩
      | neg x _ k =>
        obtain ⟨z, e⟩ := k
        exact ⟨-z, by rw [smul_neg, ← e, neg_mul, mul_neg]; abel⟩
    exact ⟨y + (w * u - u * w), by rw [e, smul_add, ← hy, smul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; abel⟩
  refine ⟨w, fun ρ m => inc_injective ?_⟩
  rw [map_mul, map_mul]
  refine span (Set.forall_mem_range.2 fun p => ?_) (eq ▸ Submodule.subset_span ⟨ρ, m, rfl⟩ :
    inc ρ ∈ Submodule.span ℚ_[ℓ] (Set.range fun i => intMat ℚ_[ℓ] (c i)))
  exact inc_intMat (ℓ := ℓ) (c p) ▸ (hw p).map inc

end AbelianMotives.ClassicalResults₂.PeriodTheorem
