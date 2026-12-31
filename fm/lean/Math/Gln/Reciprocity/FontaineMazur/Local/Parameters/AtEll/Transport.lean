import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.InertiaAverage
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.CrystallineReading
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.EigenvalueBound
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Functor
import Gln.Reciprocity.FontaineMazur.Character.Means.Multiplicity

noncomputable section

open PeriodRingTheory Filter Topology Matrix MeasureTheory NumberField FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters.AtEll

open Periods (Bmax)
open scoped FontaineMazurTheory.Local.Periods

variable {ℓ r d w : ℕ} [hℓ : Fact ℓ.Prime] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

namespace Crystal

variable {B : AdicBase ℓ} {z : PeriodRing ℓ}

variable (B z) in
def IsOver : Prop :=
  ∀ ψ : Bmax ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∃ y ∈ Algebra.adjoin ℚ_[ℓ] (Set.range B.toCl), ∀ l, ψ (readMax l z) = l y

theorem eventually_isOver (h : z ∈ entire ℓ) : ∀ᶠ B in largeBases ℓ, IsOver B z := by
  obtain ⟨s, a, rfl⟩ := mem_entire.1 h
  filter_upwards [(eventually_all_finset s).2 fun b _ => eventually_fraction (a b)] with B k ψ
  refine ⟨∑ b ∈ s, ψ b • a b, sum_mem fun b m => Subalgebra.smul_mem _ ?_ _, fun l => by
    simp only [map_sum, readMax_pure, map_smul, smul_eq_mul, mul_comm]⟩
  obtain ⟨x, y, ne, e⟩ := k b m
  rw [← inv_mul_cancel_left₀ ((map_ne_zero_iff _ B.toCl_injective).2 ne) (a b), ← e]
  exact mul_mem ((Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) (B.toCl y)).inv_mem (Algebra.subset_adjoin ⟨y, rfl⟩)) (Algebra.subset_adjoin ⟨x, rfl⟩)

theorem IsOver.sum {z : m → 𝔹} (h : ∀ i, IsOver B (z i)) (a : m → B.Adic) : IsOver B (∑ i, B.toCl (a i) • z i) := fun ψ => by
  choose y mem e using (h · ψ)
  exact ⟨∑ i, B.toCl (a i) * y i, sum_mem fun i _ => mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mem i),
    fun l => by simp only [map_sum, readMax_smul, e]; rfl⟩

theorem IsOver.eq_zero (h : IsOver B z) (mem : z ∈ entire ℓ) {l : 𝕜 →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (one : l 1 = 1)
    (zero : ∀ a, readMax l (B.toCl a • z) = 0) : z = 0 :=
  eq_zero_of_readMax mem fun l' => (Module.forall_dual_apply_eq_zero_iff ℚ_[ℓ] _).1 fun ψ => by
    obtain ⟨y, m, e⟩ := h ψ
    have le : (Algebra.adjoin ℚ_[ℓ] (Set.range B.toCl)).toSubmodule ≤ LinearMap.ker (l ∘ₗ .mulRight _ y) := by
      rw [Algebra.adjoin_toSubmodule_le, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
      rintro _ ⟨a, rfl⟩
      exact (e (l ∘ₗ .mulLeft _ (B.toCl a))).symm.trans (by rw [← readMax_smul, zero, map_zero])
    have : l (y⁻¹ * y) = 0 := le ((Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) y).inv_mem m)
    obtain rfl : y = 0 := by_contra fun ne => by simp [ne, one] at this
    rw [e, map_zero]

omit [DecidableEq n] [Fintype m] in
theorem up_mul_mem {l : Type} {Z : Matrix n m 𝔹} (h : ∀ a i, Z a i ∈ entire ℓ) (X : Matrix l n 𝕜) (a i) : (up X * Z) a i ∈ entire ℓ :=
  sum_mem fun b _ => (Algebra.smul_def (X a b) (Z b i)).subst (motive := (· ∈ entire ℓ)) (Submodule.smul_mem _ _ (h b i))

theorem tt_mul_mem (h : z ∈ entire ℓ) : tt ℓ * z ∈ entire ℓ := (readMax_mul 0 h _).1

end Crystal

namespace IsCrystalline

open Crystal

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {e : Ω →+* PadicAlgCl ℓ}

theorem conj {ρ : GalK ℚ_[ℓ] → Matrix n n 𝕜} {Z : Matrix n m 𝔹} {Φ} (h : IsCrystalline ρ Z Φ) (P : GL n 𝕜) :
    IsCrystalline (fun g => P.val * ρ g * P⁻¹.val) (up P.val * Z) Φ where
  fixes g := (h.fixes g).mul_left (Units.inv_mul_cancel_right ..).symm
  flat := by rw [map_up_mul, h.flat, Matrix.mul_zero]
  frobenius := by rw [map_mul_alg, map_up, h.frobenius, Matrix.mul_assoc]
  independent X zero := h.independent X <| by
    simpa only [← Matrix.mul_assoc, ← up_mul, Units.inv_mul, up_one, Matrix.one_mul, Matrix.mul_zero] using congrArg (up P⁻¹.val * ·) zero

theorem exists_isSystem {B : AdicBase ℓ} {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {Φ : Matrix m m B.Adic} {Z : Matrix (Fin r) m 𝔹}
    (h : IsCrystalline (fun g => (R (Periods.restrict e g)).map B.toCl) (tt ℓ • Z) (Φ.map B.toCl)) (mem : ∀ a i, Z a i ∈ entire ℓ)
    (field : ∀ a i, IsOver B ((tt ℓ • Z) a i)) : ∃ D, Periods.IsSystem R e Φ D := by
  obtain ⟨l, one⟩ := Module.Projective.exists_dual_eq_one ℚ_[ℓ] (one_ne_zero (α := 𝕜))
  have dvd (Y : Matrix m (Fin r) 𝕜) : Periods.twoPiI ℓ ∣ readMax l (up Y * tt ℓ • Z).trace := by
    rw [Matrix.mul_smul, trace_smul]; exact ⟨_, (readMax_mul l (sum_mem fun i _ => up_mul_mem mem Y i i) _).2⟩
  replace mem a i : (tt ℓ • Z) a i ∈ entire ℓ := tt_mul_mem (mem a i)
  generalize tt ℓ • Z = W at h mem field dvd
  have inside (Y : Matrix m (Fin r) 𝕜) : (up Y * W).trace ∈ entire ℓ := sum_mem fun i _ => up_mul_mem mem Y i i
  obtain ⟨D, hD⟩ : ∃ D : Matrix m (Fin r) B.Adic →ₗ[ℤ_[ℓ]] Bmax ℓ, ∀ Y, D Y = readMax l (up (Y.map B.toCl) * W).trace := by
    refine ⟨⟨⟨fun Y => readMax l (up (Y.map B.toCl) * W).trace, fun X Y => ?_⟩, fun c Y => ?_⟩, fun _ => rfl⟩
    · simp only [Matrix.map_add _ (map_add B.toCl), map_add, Matrix.add_mul, trace_add]
    · have : (c • Y).map B.toCl = algebraMap ℚ_[ℓ] 𝕜 (algebraMap ℤ_[ℓ] ℚ_[ℓ] c) • Y.map B.toCl := by
        ext; simp only [map_apply, Matrix.smul_apply, Periods.toCl_smul, algebraMap_smul]
      dsimp only
      rw [this, map_smul, Matrix.smul_mul, trace_smul, algebraMap_smul, map_smul, algebraMap_smul]; rfl
  refine ⟨D, fun g Y => ?_, fun Y => ?_, fun Y => hD Y ▸ dvd _, fun Y zero => ?_⟩
  · rw [hD, hD, ← (readMax_act l (inside _) g).2, AddMonoidHom.map_trace (act g), map_mul_alg, map_up, Matrix.map_mul, up_mul,
      Matrix.mul_assoc, h.fixes g]
  · rw [hD, hD, ← (readMax_frob l (inside _)).2, AddMonoidHom.map_trace (frob ℓ), map_mul_alg, map_up, h.frobenius, Matrix.map_mul, up_mul,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  refine Matrix.map_injective B.toCl_injective ((h.independent (Y.map B.toCl) (Matrix.ext fun a b => ?_)).trans (by simp))
  have eq : ∑ i, B.toCl (Y i b) • W a i = (W * up (Y.map B.toCl)) a b :=
    Finset.sum_congr rfl fun i _ => (Algebra.smul_def ..).trans (mul_comm ..)
  refine eq.symm.trans ((IsOver.sum (field a) _).eq_zero (sum_mem fun i _ => Submodule.smul_mem _ _ (mem a i)) one fun x => ?_)
  have : up ((single b a x).map B.toCl) = single b a (algebraMap 𝕜 𝔹 (B.toCl x)) := by
    rw [Matrix.map_single]; exact Matrix.map_single _ _ _ (algebraMap 𝕜 𝔹)
  rw [← zero (single b a x), hD, Matrix.map_mul, up_mul, trace_mul_cycle, trace_mul_comm, this, trace_single_mul, algebraMap_smul, eq]

variable [IsAlgClosed Ω] {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {Z : Matrix (Fin r) (Fin d) (PeriodRing ℓ)}
  {Φ : Matrix (Fin d) (Fin d) (PadicAlgCl ℓ)} {α : PadicAlgCl ℓ} {bad : Finset ℕ}

theorem twist (h : IsCrystalline (ρ.comp (Periods.restrict e)) Z Φ) (N : ℕ) :
    IsCrystalline ((twist ρ N).comp (Periods.restrict e)) (tt ℓ ^ N • Z) ((ℓ : 𝕜) ^ N • Φ) where
  fixes g := by
    have one : inverseCyclotomic Ω ℓ (Periods.restrict e g) * cyc g = 1 := by
      rw [← Periods.algebraMap_tate, Periods.tate_restrict, map_inv₀]; exact inv_mul_cancel₀ (cyc_ne_zero g)
    rw [Fixes, MonoidHom.comp_apply, twist_apply, map_smul, map_smul_alg, map_pow, act_tt, smul_pow, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_assoc, smul_smul, ← mul_pow, one, one_pow, one_smul]
    exact congrArg _ (h.fixes g)
  flat := Matrix.ext fun a i => (der_tt_mul _ N).trans (mul_eq_zero_of_right _ (congrFun₂ h.flat a i))
  frobenius := by
    have : frob ℓ (tt ℓ) = (ℓ : 𝕜) • tt ℓ := by simpa [weil] using weil_tt (ℓ := ℓ) 1 1
    rw [map_smul_alg, h.frobenius, map_pow, this, smul_pow, map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_assoc]
  independent X zero := h.independent X (by rwa [Matrix.smul_mul, (isUnit_tt.pow N).smul_eq_zero] at zero)

theorem eventually_isIntegral [NeZero d] (h : IsCrystalline (ρ.comp (Periods.restrict e)) Z Φ) (nil : IsNilpotent (Φ - α • 1))
    (adm : IsAdmissible ρ) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace) : ∀ᶠ N : ℕ in atTop, IsIntegral ℤ ((ℓ : 𝕜) ^ N * α) := by
  obtain ⟨X, ne, eigen⟩ : ∃ X : Matrix (Fin d) (Fin d) 𝕜, X ≠ 0 ∧ (Φ - α • 1) * X = 0 :=
    ⟨_, pow_pred_nilpotencyClass nil, (mul_pow_sub_one (pos_nilpotencyClass_iff.2 nil).ne' _).trans (pow_nilpotencyClass nil)⟩
  rw [sub_mul, sub_eq_zero, smul_one_mul] at eigen
  obtain ⟨⟨k, int⟩, -⟩ := adm.isBounded (e := e) (g := 1) (α := α) ar (mt (h.independent X) ne)
    (.of_forall fun g => by rw [Fixes, map_mul_alg, map_up, ← Matrix.mul_assoc, h.fixes g]) (by rw [map_mul_up, h.flat, Matrix.zero_mul]) one_pos
    ((Average.move_frob (ρ.comp (Periods.restrict e)) _).trans <| by
      rw [map_mul_alg, map_up, h.frobenius, Matrix.mul_assoc, ← up_mul, eigen, map_smul, Matrix.mul_smul])
  filter_upwards [eventually_ge_atTop k] with N le
  rw [← pow_sub_mul_pow _ le, mul_assoc]
  exact (IsIntegral.pow (natCast_mem (integralClosure ℤ 𝕜) ℓ) _).mul int

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {X : Window.Models}
  {σ : PadicAlgCl ℓ →+* ℂ} {U : K → Matrix (Fin r) (Fin r) ℂ} {ω : ℂ} (adm : IsAdmissible ρ)
  (span : Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace)
  (windows : Window.HasWindows G T.places X) (conductor : T.LogConductor) (hU : T.Realises σ ⊤ w (fun g => (ρ g).trace) U)
  (val : σ α = (√ℓ : ℝ) ^ w * ω) (one_le : 1 ≤ ‖ω‖) (nil : IsNilpotent (Φ - α • 1))
include adm span ar windows conductor hU val one_le nil

theorem ae_le_of_integral [NeZero r] (h : IsCrystalline (ρ.comp (Periods.restrict e)) (tt ℓ • Z) Φ) (mem : ∀ a i, Z a i ∈ entire ℓ)
    (small : ∀ i j, ‖Φ i j‖ ≤ 1) (integral : IsIntegral ℤ α) :
    ∀ᵐ v, T.prime v = ℓ → d ≤ Module.finrank ℂ (localEigenspace (T.kernel v) ℓ U ω) := by
  obtain ⟨P, forms⟩ := exists_isIntegralForm ρ (Monodromy.continuous_of_trace span ar.continuous) span ar
  obtain ⟨B, ⟨⟨m, step⟩, τ, emb⟩, ⟨R, form, eq⟩, ⟨a, rfl⟩, lifts, field⟩ := ((Periods.frequently_hasStep σ).and_eventually <| forms.and <|
    (eventually_mem_range integral.tower_top).and <| (eventually_all.2 fun i => eventually_all.2 fun j => eventually_integer (small i j)).and <|
      eventually_all.2 fun a => eventually_all.2 fun i => eventually_isOver (tt_mul_mem (up_mul_mem mem P.val a i))).exists
  obtain ⟨a, rfl⟩ : ∃ b : 𝓞 B.E, (b : B.E) = a := ⟨⟨a, (isIntegral_algHom_iff B.j.toIntAlgHom B.j.injective).1 integral⟩, rfl⟩
  obtain ⟨Φ, rfl⟩ : ∃ Ψ : Matrix _ _ B.Adic, Ψ.map B.toCl = Φ := ⟨.of fun i j => (lifts i j).choose, Matrix.ext fun i j => (lifts i j).choose_spec⟩
  obtain ⟨D, system⟩ := exists_isSystem (e := e) (R := R) (Φ := Φ) (Z := up P.val * Z)
    (by simpa only [eq, Matrix.mul_smul, MonoidHom.comp_apply] using h.conj P) (up_mul_mem mem _) field
  have dR i j : (fun g => B.toCl (R g i j)) ∈ Periods.deRhamAlgClosure ℓ Ω := by
    convert mem_deRhamAlgClosure (adm.form (entryLinearMap 𝕜 𝕜 i j ∘ₗ .mulRight _ P⁻¹.val ∘ₗ .mulLeft _ P.val)) with g
    exact congrFun₂ (eq g) i j
  obtain ⟨s, zero⟩ : IsNilpotent (Φ - algebraMap _ B.Adic a • 1) := by
    rw [← IsNilpotent.map_iff (f := B.toCl.mapMatrix) (Matrix.map_injective B.toCl_injective), map_sub]
    simpa only [smul_one_eq_diagonal, RingHom.mapMatrix_apply, diagonal_map (map_zero _), B.toCl_algebraMap] using nil
  refine form.ae_le_finrank (n := s) (by simpa only [AddMonoidHom.map_trace B.toCl, eq, trace_units_conj] using hU) conductor emb hℓ.out val
    one_le (system.hasPeriod form step dR T windows) (fun k => LinearMap.ext fun c => ?_) fun k => ?_
  · obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    generalize algebraMap _ B.Adic a = x at zero
    refine Eq.trans (b := Submodule.Quotient.mk ((Φ - x • 1) ^ s * Y)) ?_ (by simp [zero])
    clear zero
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ']; simp [Matrix.mul_assoc, Matrix.sub_mul]
  · rw [B.log_card_level, mul_right_comm]; simp [Module.finrank_matrix]

theorem ae_le (h : IsCrystalline (ρ.comp (Periods.restrict e)) Z Φ) :
    ∀ᵐ v, T.prime v = ℓ → d ≤ Module.finrank ℂ (localEigenspace (T.kernel v) ℓ U ω) := by
  obtain rfl | _ := eq_zero_or_neZero d
  · simp
  have : NeZero r := ⟨by rintro rfl; exact one_ne_zero (h.independent (l := Fin d) 1 (Subsingleton.elim ..))⟩
  have small i j : ∀ᶠ N : ℕ in atTop, ‖(ℓ : 𝕜) ^ N * Φ i j‖ ≤ 1 :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Adic.norm_prime_lt ℓ)).mul_const (Φ i j)).norm.eventually_le_const (by simp)
  obtain ⟨N, mem, small, integral⟩ := ((eventually_all.2 fun a => eventually_all.2 fun i =>
    eventually_mem_entire (z := Z a i) (congrFun₂ h.flat a i)).and <| (tendsto_add_atTop_nat 1).eventually <|
      (eventually_all.2 fun i => eventually_all.2 (small i)).and (h.eventually_isIntegral nil adm ar)).exists
  let T' : Tower K Ω G := { T with
    bad := insert ℓ T.bad
    jointCover L :=
      have ⟨K', a, b, law, f, V, Q, c, sub, ker⟩ := T.jointCover L
      ⟨K', a, b, law, f, V, Q, c, sub.trans (Finset.union_subset_union_left (Finset.subset_insert ..)), ker⟩ }
  have tr g : (AtEll.twist ρ (N + 1) g).trace = inverseCyclotomic Ω ℓ g ^ (N + 1) * (ρ g).trace := trace_smul ..
  refine ae_le_of_integral (T := T') (e := e) (σ := σ) (bad := bad) (w := w + 2 * (N + 1)) (Z := tt ℓ ^ N • Z) (Φ := (ℓ : 𝕜) ^ (N + 1) • Φ)
    (adm.twist (N + 1)) ?_ (by simpa only [tr] using Periods.isArithmetic_twist ar (N + 1)) windows conductor
    ⟨hU.map_mul, hU.unitary, hU.zero, by simp, hU.lipschitz, fun v hp good κ i => ?_⟩ ?_ one_le
    (by rw [mul_smul, ← smul_sub]; exact nil.smul _) (by rw [smul_smul, ← pow_succ']; exact h.twist _) mem small integral
  · refine top_unique (span.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)))
    exact (Submodule.smul_mem_iff _ (((Group.isUnit g).map (inverseCyclotomic Ω ℓ)).pow (N + 1)).ne_zero).1 (Submodule.subset_span ⟨g, rfl⟩)
  · obtain ⟨ne, good⟩ := not_or.1 (Finset.mem_insert.not.1 good)
    have value : inverseCyclotomic Ω ℓ (T.gal (κ⁻¹ * T.sheet v ^ i * κ)) = T.prime v ^ i := by
      rw [← (isTate_inverseCyclotomic (Ω := Ω) (ℓ := ℓ)).apply ⟨hp, Finset.notMem_singleton.2 ne, T.isFrobenius v hp⟩, ← map_pow, ← map_pow,
        map_mul, map_mul, mul_comm, ← map_mul, ← map_mul, mul_inv_cancel_left]
    refine (hU.trace_eq v hp good κ i).trans ?_
    change _ = σ (AtEll.twist ρ (N + 1) (T.gal (κ⁻¹ * T.sheet v ^ i * κ))).trace / (√(T.prime v) : ℝ) ^ _
    rw [tr, value, map_mul σ, ← pow_mul, map_pow σ, map_natCast, show i * (w + 2 * (N + 1)) = 2 * (i * (N + 1)) + i * w by ring, pow_add,
      sqrt_pow_two_mul, mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))]
  · rw [map_mul, map_pow, map_natCast, val, pow_add _ w, sqrt_pow_two_mul]; ring

end IsCrystalline

theorem PeriodBasis.isTransported {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
    {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) 𝕜} {bad : Finset ℕ} (E : Embedding ℓ 𝔓) (B : PeriodBasis (ρ.comp (Periods.restrict E.e)))
    (σ : 𝕜 →+* ℂ) (h : IsAdmissible ρ) (span : Submodule.span 𝕜 (Set.range ρ) = ⊤) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace) :
    (B.weilDeligne E).IsTransported σ w fun g => (ρ g).trace := by
  intro K _ _ Λ G _ T X r' U windows conductor hU α ω μ val one mult
  obtain rfl : r = r' := by simpa using hU.rank_eq
  obtain ⟨d, le, Z, Φ, crystal, nil⟩ := B.exists_isCrystalline E mult
  rw [E.eq] at val ⊢
  exact (crystal.ae_le h span ar windows conductor hU val one.ge nil).mono fun _ k e => le_trans le (k e)

end FontaineMazurTheory.Local.Parameters.AtEll
