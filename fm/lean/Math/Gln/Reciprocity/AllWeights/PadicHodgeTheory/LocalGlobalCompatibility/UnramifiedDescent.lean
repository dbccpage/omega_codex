import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Points
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Basis

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.LocalGlobalCompatibility.Descent

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

theorem isWeil_pow {f : ℕ} {g : GalK ℚ_[ℓ]} (h : IsWeil f g) (k : ℕ) : IsWeil (f * k) (g ^ k) := fun a pos ζ root => by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', _root_.mul_inv_rev, AlgEquiv.mul_apply, h a pos ζ root, map_pow, ih, ← pow_mul, ← pow_add, mul_add, mul_one]

theorem exists_pow_mem (K : Subgroup (GalK ℚ_[ℓ])) (near : ∀ᶠ g in 𝓝 1, g ∈ K) (g : GalK ℚ_[ℓ]) : ∃ m, g ^ (m + 1) ∈ K := by
  have := K.quotient_finite_of_isOpen (K.isOpen_of_mem_nhds near)
  obtain ⟨m, pos, -, mem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := K) Subgroup.index_ne_zero_of_finite g
  exact ⟨m - 1, by rwa [Nat.sub_add_cancel pos]⟩

structure Generates (Γ : Subgroup (GalK ℚ_[ℓ])) (I : Set (GalK ℚ_[ℓ])) (f : ℕ) (Φ : GalK ℚ_[ℓ]) : Prop where
  pos : 0 < f
  mem : Φ ∈ Γ
  weil : IsWeil f Φ
  inertia : ∀ g ∈ I, g ∈ Γ ∧ IsWeil 0 g ∧ Φ⁻¹ * g * Φ ∈ I
  le : ∀ K : Subgroup (GalK ℚ_[ℓ]), (∀ᶠ g in 𝓝 1, g ∈ K) → Φ ∈ K → (∀ g ∈ I, g ∈ K) → Γ ≤ K

def stabilizer (c : 𝔹) : Subgroup (GalK ℚ_[ℓ]) where
  carrier := {g | act g c = c}
  one_mem' := by simp
  mul_mem' {a b} (h : _ = _) (k : _ = _) := show _ = _ by rw [← act_act, k, h]
  inv_mem' {a} (h : _ = _) := show _ = _ by
    conv_lhs => rw [← h]
    simp [act_act]

theorem eq_top {I f Φ} (G : Generates (ℓ := ℓ) ⊤ I f Φ) {η : 𝔹} (mem : η ∈ constants ℓ) (val : value ℓ η = 1) {J : Ideal 𝔹}
    (h : ∀ j, (frob ℓ ^ j) η ∈ J) : (1 : 𝔹) ∈ J := by
  obtain ⟨m, hm : act _ η = η⟩ := exists_pow_mem (stabilizer η) mem Φ⁻¹
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝔹, ∀ k, u k = 1 - act (Φ⁻¹ ^ k) η := ⟨_, fun _ => rfl⟩
  have const (k) : u k ∈ constants ℓ := hu k ▸ sub_mem (one_mem _) (act_mem mem _)
  have all : ∏ k ∈ Finset.range (m + 1), u k ∈ constants ℓ := prod_mem fun k _ => const k
  have first : u 0 = 1 - η := by simp [hu]
  have shift (k) : act Φ⁻¹ (u k) = u (k + 1) := by rw [hu, hu, map_sub, map_one, act_act, pow_succ']
  have zero : ∏ k ∈ Finset.range (m + 1), u k = 0 := by
    refine eq_zero_of_value (fun g _ => G.le (stabilizer _) all (inv_mem_iff.1 (show _ = _ from ?_)) (fun g k => show _ = _ from ?_) (Subgroup.mem_top g)) ?_
    · rw [map_prod, Finset.prod_congr rfl fun k _ => shift k, Finset.prod_range_succ, Finset.prod_range_succ' u, first, hu (m + 1), hm]
    · rw [← weil_zero]; exact (G.inertia g k).2.1.constant all
    · rw [Finset.prod_range_succ' u, value_mul (prod_mem fun k _ => const _) (const 0), first, map_sub, value_one, val, sub_self, mul_zero]
  have one (k) : Ideal.Quotient.mk J (u k) = 1 := by
    have e := congrArg (act (Φ⁻¹ ^ k)) ((isWeil_pow G.weil k).constant mem)
    rw [weil, AlgHom.mul_apply, act_act, inv_pow, inv_mul_cancel, FontaineMazurTheory.Local.Parameters.AtEll.act_one, AlgHom.one_apply, ← inv_pow] at e
    rw [hu, ← e, map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.2 (h _), sub_zero]
  have := congrArg (Ideal.Quotient.mk J) zero
  rw [map_prod, Finset.prod_eq_one fun k _ => one k, map_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_one, this])

variable {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)} {A : Matrix n n (PeriodRing ℓ)}

theorem exists_right_inverse (F : Frame ρ) (smooth : ∀ᶠ g in 𝓝 1, Fixes ρ g A)
    (free : ∀ η ∈ constants ℓ, value ℓ η = 1 → ∀ y : n → 𝕜, η • (A * up (replicateCol Unit y)) = 0 → y = 0) :
    ∃ ε ∈ constants ℓ, value ℓ ε = 1 ∧ ∃ B : Matrix n n 𝔹, A * B = ε • (1 : Matrix n n 𝔹) := by
  have near := F.right.and (F.left.and smooth)
  obtain ⟨ε, mem, val, scalar⟩ := exists_idempotent (ℓ := ℓ) near
  have key {m : Type} (Z : Matrix n m 𝔹) (h : ∀ g, Fixes ρ g F.U ∧ Fixes ρ g A → Fixes ρ g Z) : ε • Z = ε • (F.U * up ((F.V * Z).map (value ℓ))) := by
    have : ε • (F.V * Z) = ε • up ((F.V * Z).map (value ℓ)) := Matrix.ext fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm, scalar _ fun g k => k.1.act_mul (h g k.2) a b, Algebra.smul_def, mul_comm]; rfl
    rw [← Matrix.mul_smul, ← this, Matrix.mul_smul, ← Matrix.mul_assoc, F.mul_eq, Matrix.one_mul]
  have fix {m : Type} (Z : Matrix n m 𝔹) (h : ∀ᶠ g in 𝓝 1, Fixes ρ g Z) :
      (F.V * F.U).map (value ℓ) * (F.V * Z).map (value ℓ) = (F.V * Z).map (value ℓ) := by
    have square : F.V * F.U * (F.V * Z) = F.V * Z := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc F.U, F.mul_eq, Matrix.one_mul]
    refine Matrix.ext fun a b => ?_
    conv_rhs => rw [← square, map_apply, mul_apply, map_sum]
    exact Finset.sum_congr rfl fun c _ => (value_mul (F.mul_mem F.left ..) (F.mul_mem h ..)).symm
  obtain ⟨X, Y, XY, -⟩ := exists_factor (n := n) (fix F.U F.left)
    (by rw [← AddMonoidHom.map_trace, trace_mul_comm, F.mul_eq, trace_one, ← map_natCast (algebraMap 𝕜 𝔹), value_algebraMap])
  have hA := key A fun _ k => k.2
  have hU := key F.U fun _ k => k.1
  have fixA := fix A smooth
  generalize (F.V * A).map (value ℓ) = C at hA fixA
  rw [← XY] at hU fixA
  rw [Matrix.mul_assoc] at fixA
  obtain ⟨W, right, -⟩ := isUnit_iff_exists.1 (mulVec_injective_iff_isUnit (A := Y * C).1 fun y z e => sub_eq_zero.1 <|
    free ε (fixed_le near mem) val _ <| by
      have zero : C * replicateCol Unit (y - z) = 0 := by
        rw [← replicateCol_mulVec, ← fixA, ← mulVec_mulVec, mulVec_sub, e, sub_self, mulVec_zero]; rfl
      rw [← Matrix.smul_mul, hA, Matrix.smul_mul, Matrix.mul_assoc, ← up_mul, zero, map_zero, Matrix.mul_zero, smul_zero])
  have eq : X = C * W := by rw [← fixA, Matrix.mul_assoc, right, Matrix.mul_one]
  refine ⟨ε, fixed_le near mem, val, ε • (up (W * Y) * F.V), ?_⟩
  have last : ε • (1 : Matrix n n 𝔹) = (ε • (F.U * up (X * Y))) * F.V := by rw [← hU, Matrix.smul_mul, F.mul_eq]
  rw [last, Matrix.mul_smul, ← Matrix.smul_mul ε A, hA, eq]
  simp only [up_mul, Matrix.smul_mul, Matrix.mul_assoc]

variable (ρ) in
def op (g : GalK ℚ_[ℓ]) : Matrix n n 𝔹 →+ Matrix n n 𝔹 where
  toFun Z := up (ρ g) * Z.map (act g)
  map_zero' := by simp
  map_add' Z Z' := by rw [Matrix.map_add _ (map_add (act g)), Matrix.mul_add]

theorem op_apply (g) (Z : Matrix n n 𝔹) : op ρ g Z = up (ρ g) * Z.map (act g) := rfl

theorem op_smul (g) (c : 𝔹) (Z : Matrix n n 𝔹) : op ρ g (c • Z) = act g c • op ρ g Z := by rw [op_apply, map_smul_alg, Matrix.mul_smul, op_apply]

theorem der_op (g) {Z : Matrix n n 𝔹} (h : Z.map (der ℓ) = 0) : (op ρ g Z).map (der ℓ) = 0 := by
  have : (Z.map (act g)).map (der ℓ) = 0 := Matrix.ext fun a b => (der_act ..).trans ((congrArg (act g) (congrFun₂ h a b)).trans (map_zero _))
  rw [op_apply, map_up_mul, this, Matrix.mul_zero]

variable {Γ : Subgroup (GalK ℚ_[ℓ])} (one : ρ 1 = 1) (mul : ∀ g ∈ Γ, ∀ h ∈ Γ, ρ (g * h) = ρ g * ρ h)

include one in
theorem op_one (Z : Matrix n n 𝔹) : op ρ 1 Z = Z := by
  rw [op_apply, one, up_one, Matrix.one_mul, FontaineMazurTheory.Local.Parameters.AtEll.act_one]; rfl

include mul in
theorem op_op {g h} (a : g ∈ Γ) (b : h ∈ Γ) (Z : Matrix n n 𝔹) : op ρ g (op ρ h Z) = op ρ (g * h) Z := by
  rw [op_apply, op_apply, op_apply, map_mul_alg, map_up, mul g a h b, up_mul, Matrix.mul_assoc, FontaineMazurTheory.Local.Parameters.AtEll.act_mul]; rfl

def fixing (Z : Matrix n n 𝔹) : Subgroup (GalK ℚ_[ℓ]) where
  carrier := {g | g ∈ Γ ∧ op ρ g Z = Z}
  one_mem' := ⟨one_mem _, op_one one Z⟩
  mul_mem' h k := ⟨mul_mem h.1 k.1, by rw [← op_op mul h.1 k.1, k.2, h.2]⟩
  inv_mem' h := ⟨inv_mem h.1, by
    conv_lhs => rw [← h.2]
    rw [op_op mul (inv_mem h.1) h.1, inv_mul_cancel, op_one one]⟩

include one mul in
theorem exists_invariant {I f Φ} (G : Generates Γ I f Φ) (smooth : ∀ᶠ g in 𝓝 1, g ∈ Γ ∧ Fixes ρ g A) (unr : ∀ g ∈ I, Fixes ρ g A)
    (flat : A.map (der ℓ) = 0) : ∃ T : Matrix n n 𝔹, (∀ g ∈ Γ, Fixes ρ g T) ∧ T.map (der ℓ) = 0 ∧ ∃ ε ∈ constants ℓ, value ℓ ε = 1 ∧ ε • T = ε • A := by
  obtain ⟨m, -, hm⟩ := exists_pow_mem (fixing one mul A) smooth Φ
  obtain ⟨η, mem, val, split⟩ := exists_splitting (ℓ := ℓ) (Nat.mul_pos G.pos m.succ_pos)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Matrix n n 𝔹, ∀ k, u k = op ρ (Φ ^ k) (η • A) := ⟨_, fun _ => rfl⟩
  have first : u 0 = η • A := by rw [hu, pow_zero, op_one one]
  have shift (k) : op ρ Φ (u k) = u (k + 1) := by rw [hu, hu, op_op mul G.mem (pow_mem G.mem k), pow_succ']
  have step (k) {g} (h : Φ⁻¹ * g * Φ ∈ fixing one mul (u k)) : g ∈ fixing one mul (u (k + 1)) := by
    have m : g ∈ Γ := (mul_mem_cancel_left (inv_mem G.mem)).1 ((mul_mem_cancel_right G.mem).1 h.1)
    refine ⟨m, ?_⟩
    rw [← shift]
    conv_rhs => rw [← h.2]
    rw [op_op mul m G.mem, op_op mul G.mem h.1, mul_assoc, mul_inv_cancel_left]
  have near (k) : ∀ᶠ g in 𝓝 1, g ∈ fixing one mul (u k) := by
    induction k with
    | zero => exact (smooth.and mem).mono fun g h => ⟨h.1.1, by rw [first, op_smul, h.2, show op ρ g A = A from h.1.2]⟩
    | succ k ih => exact ((tendsto_conj Φ).eventually ih).mono fun g => step k
  have inertia (k) : ∀ g ∈ I, g ∈ fixing one mul (u k) := by
    induction k with
    | zero => exact fun g h => ⟨(G.inertia g h).1, by
        rw [first, op_smul, ← weil_zero, (G.inertia g h).2.1.constant mem, show op ρ g A = A from unr g h]⟩
    | succ k ih => exact fun g h => step k (ih _ (G.inertia g h).2.2)
  have sum {g} (h : ∀ k ∈ Finset.range (m + 1), g ∈ fixing one mul (u k)) : g ∈ fixing one mul (∑ k ∈ Finset.range (m + 1), u k) :=
    ⟨(h 0 (by simp)).1, by rw [map_sum]; exact Finset.sum_congr rfl fun k e => (h k e).2⟩
  have close : ∀ᶠ g in 𝓝 1, ∀ k ∈ Finset.range (m + 1), act g (act (Φ ^ k) η) = act (Φ ^ k) η :=
    (eventually_all_finset _).2 fun k _ => act_mem mem _
  obtain ⟨ε, fixes, val', scalar⟩ := exists_idempotent (ℓ := ℓ) close
  refine ⟨∑ k ∈ Finset.range (m + 1), u k, fun g h => (G.le (fixing one mul _) (((eventually_all_finset _).2 fun k _ => near k).mono fun _ => sum)
    ⟨G.mem, ?_⟩ (fun g h => sum fun k _ => inertia k g h) h).2, ?_, ε, fixed_le close fixes, val', ?_⟩
  · rw [map_sum, Finset.sum_congr rfl fun k _ => shift k, Finset.sum_range_succ, Finset.sum_range_succ' u, first, hu (m + 1), op_smul, hm,
      (split _ _ (isWeil_pow G.weil (m + 1))).1 dvd_rfl]
  · have base : (η • A).map (der ℓ) = 0 := Matrix.ext fun a b => by
      rw [map_apply, Matrix.smul_apply, smul_eq_mul, der_mul, der_constant mem, show der ℓ (A a b) = 0 from congrFun₂ flat a b]; simp
    refine Matrix.ext fun a b => ?_
    rw [map_apply, Matrix.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [hu]; exact congrFun₂ (der_op _ base) a b
  · have each (k) (lt : k ∈ Finset.range (m + 1)) : ε • u k = value ℓ (act (Φ ^ k) η) • ε • op ρ (Φ ^ k) A := by
      rw [hu, op_smul, smul_smul, mul_comm, scalar _ fun g h => h k lt, smul_assoc]
    rw [Finset.smul_sum, Finset.sum_congr rfl each, Finset.sum_eq_single_of_mem 0 (by simp) fun k lt ne => ?_]
    · rw [pow_zero, op_one one, FontaineMazurTheory.Local.Parameters.AtEll.act_one, AlgHom.one_apply, val, one_smul]
    · rw [(split _ _ (isWeil_pow G.weil k)).2 fun d => ne (Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_left G.pos d) (Finset.mem_range.1 lt)),
        zero_smul]

include one mul in
theorem span_eq_top {I f Φ I' f' Φ'} (G : Generates Γ I f Φ) (G' : Generates (ℓ := ℓ) ⊤ I' f' Φ') (F : Frame ρ)
    (smooth : ∀ᶠ g in 𝓝 1, g ∈ Γ ∧ Fixes ρ g A) (unr : ∀ g ∈ I, Fixes ρ g A) (flat : A.map (der ℓ) = 0)
    (free : ∀ η ∈ constants ℓ, value ℓ η = 1 → ∀ y : n → 𝕜, η • (A * up (replicateCol Unit y)) = 0 → y = 0) :
    Submodule.span 𝔹 {d : n → 𝔹 | monodromy ℓ n d = 0 ∧ ∀ g, g ∈ Γ → weilAction ρ 0 g d = d} = ⊤ := by
  obtain ⟨ε, mem, val, B, inv⟩ := exists_right_inverse F (smooth.mono fun _ h => h.2) free
  obtain ⟨T, fixes, flat', η, mem', val', eq⟩ := exists_invariant one mul G smooth unr flat
  have prod : T * (η • B) = (η * ε) • (1 : Matrix n n 𝔹) := by rw [Matrix.mul_smul, ← Matrix.smul_mul, eq, Matrix.smul_mul, inv, smul_smul]
  refine eq_top_iff.2 fun y _ => ?_
  generalize hS : Submodule.span 𝔹 {d : n → 𝔹 | monodromy ℓ n d = 0 ∧ ∀ g, g ∈ Γ → weilAction ρ 0 g d = d} = S
  suffices (1 : 𝔹) ∈ S.comap (LinearMap.toSpanSingleton 𝔹 _ y) by simpa using this
  refine eq_top G' (mul_mem mem' mem) (by rw [value_mul mem' mem, val, val', one_mul]) fun j => ?_
  have same : frob ℓ ^ j = weil j 1 := by rw [weil, FontaineMazurTheory.Local.Parameters.AtEll.act_one, one_mul]
  have e := congrArg (fun Z : Matrix n n 𝔹 => Z.map (weil j 1) *ᵥ y) prod
  simp only [map_mul_alg, map_smul_alg (weil j 1) (η * ε), Matrix.map_one (weil j (1 : GalK ℚ_[ℓ])) (map_zero _) (map_one _), smul_mulVec, one_mulVec,
    ← mulVec_mulVec] at e
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, same, ← e, ← hS]
  refine Submodule.span_mono ?_ ((range_mulVecLin (T.map (weil j 1))).le ⟨_, rfl⟩)
  rintro _ ⟨b, rfl⟩
  refine ⟨funext fun a => ?_, fun g h => funext fun a => ?_⟩
  · change der ℓ (weil j 1 (T a b)) = 0
    rw [der_weil, show der ℓ (T a b) = 0 from congrFun₂ flat' a b, map_zero, smul_zero]
  · rw [weilAction_apply]
    refine .trans ?_ (congrArg (weil j 1) (congrFun₂ (fixes g h) a b))
    rw [mul_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ρ g a c • weil 0 g (weil j 1 (T c b)) = weil j 1 (algebraMap _ _ (ρ g a c) * act g (T c b))
    rw [← Algebra.smul_def, map_smul, weil_zero, act_weil, inv_one, one_mul, mul_one]

end ReciprocityAllWeights.LocalGlobalCompatibility.Descent
