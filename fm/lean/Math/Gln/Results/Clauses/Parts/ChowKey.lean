import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open EtaleCohomologyTheory (EtaleHypercohomology done puL IntegralAdicCohomology AllFin)
open PadicInt (toZModPow)

namespace MainClauses.ArithmeticGeometry.Chow.Key

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} {i j k : ℕ}

theorem pow_ne (m : ℕ) : (ℓ : ℤ_[ℓ]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

theorem common {I : Type} [Finite I] (P : I → ℤ_[ℓ] → Prop) (up : ∀ i c c', P i c → P i (c' * c)) (h : ∀ i, ∃ c ≠ 0, P i c) : ∃ c ≠ 0, ∀ i, P i c := by
  classical
  have := Fintype.ofFinite I
  choose c c0 hc using h
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.2 fun i _ => c0 i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact up _ _ _ (hc i)

variable (C : St_cup ℓ)

def levelReductionSemilinear (n : ℕ) (a : ℤ) (h : (i : ℤ) = a) : IntegralAdicCohomology ℓ X i →ₛₗ[toZModPow (p := ℓ) (n + 1)] EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) a where
  toFun x := EtaleCohomologyTheory.castCohomologyDegree h (level x n)
  map_add' x y := by subst h; exact C.level_add x y n
  map_smul' c x := by subst h; exact C.level_smul c x n

def rt : IntegralAdicCohomology ℓ X i →+ H ℓ X i := AddMonoidHom.mk' rat C.rat_add

theorem map_padicInt_smul₂ (c : ℤ_[ℓ]) (x : IntegralAdicCohomology ℓ X i) : rt C (c • x) = (c : ℚ_[ℓ]) • rt C x := C.rat_smul c x

theorem rt_pullInt_eq_pull (f : X ⟶ Y) (x : IntegralAdicCohomology ℓ Y i) : rt C (pullInt f i x) = pull f i (rt C x) := (C.rat_pull f x).symm

theorem rt_cupInt_eq_cup (h : i + j = k) (x : IntegralAdicCohomology ℓ X i) (y : IntegralAdicCohomology ℓ X j) : rt C (cupInt k h x y) = adicCupProduct k h (rt C x) (rt C y) := (C.rat_cup h x y).symm

theorem lv_pullInt_eq (f : X ⟶ Y) (n a h) (x : IntegralAdicCohomology ℓ Y i) : levelReductionSemilinear C n a h (pullInt f i x) = puL _ f a (levelReductionSemilinear C n a h x) := by
  subst h; exact C.level_pull f x n

theorem lv_cupInt_eq_comp (e : i + j = k) (n a b c ha hb hc) (x : IntegralAdicCohomology ℓ X i) (y : IntegralAdicCohomology ℓ X j) :
    levelReductionSemilinear C n c hc (cupInt k e x y) = (levelReductionSemilinear C n b hb y).comp (levelReductionSemilinear C n a ha x) (𝟙 X) c (Category.id_comp _) (by omega) := by
  subst ha hb hc; exact C.level_cup e x y n

theorem levelReduction_eq_zero_iff (n a h) (x : IntegralAdicCohomology ℓ X i) : levelReductionSemilinear C n a h x = 0 ↔ x.1 (n + 1) = 0 := by
  subst h; exact (EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).map_eq_zero_iff

theorem exists_ne_zero_forall_lv_lift (F : AllFin ℓ X) (a) (h : (i : ℤ) = a) : ∃ N : ℤ_[ℓ], N ≠ 0 ∧ ∀ n y, ∃ x : IntegralAdicCohomology ℓ X i, levelReductionSemilinear C n a h x = (toZModPow (p := ℓ) (n + 1) N : ZMod (ℓ ^ (n + 1))) • y := by
  subst h
  obtain ⟨N, hN⟩ := F.lift i
  refine ⟨_, pow_ne N, fun n y => ?_⟩
  obtain ⟨x, hx⟩ := hN (n + 1) ((EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i).symm y)
  refine ⟨x, ?_⟩
  change EtaleCohomologyTheory.levelCohomologyEquiv X (n + 1) i (x.1 (n + 1)) = _
  rw [hx, EtaleCohomologyTheory.levelCohomologyEquiv_smul, AddEquiv.apply_symm_apply]

theorem exists_rt_eq_smul (v : H ℓ X i) : ∃ c : ℤ_[ℓ], c ≠ 0 ∧ ∃ x, rt C x = (c : ℚ_[ℓ]) • v := by
  obtain ⟨m, x, h⟩ := C.rat_surj v
  exact ⟨_, pow_ne m, x, by rw [PadicInt.coe_pow, PadicInt.coe_natCast]; exact h.symm⟩

theorem family (D : ℕ) (r g : ℕ → ℕ) (v : ∀ i, Fin (r i) → H ℓ X (g i)) :
    ∃ u : ℤ_[ℓ], u ≠ 0 ∧ ∃ x : ∀ i, Fin (r i) → IntegralAdicCohomology ℓ X (g i), ∀ i ≤ D, ∀ p, rt C (x i p) = (u : ℚ_[ℓ]) • v i p := by
  obtain ⟨u, u0, h⟩ := common (ℓ := ℓ) (I := Σ i : Fin (D + 1), Fin (r i)) (fun q c => ∃ x : IntegralAdicCohomology ℓ X (g q.1), rt C x = (c : ℚ_[ℓ]) • v q.1 q.2)
    (fun q c c' ⟨x, h⟩ => ⟨c' • x, by rw [map_padicInt_smul₂, h, PadicInt.coe_mul, mul_smul]⟩) fun q => exists_rt_eq_smul C _
  have this (i p) : ∃ x : IntegralAdicCohomology ℓ X (g i), i ≤ D → rt C x = (u : ℚ_[ℓ]) • v i p := by
    by_cases e : i ≤ D
    · exact (h ⟨⟨i, Nat.lt_succ_of_le e⟩, p⟩).imp fun x hx _ => hx
    · exact ⟨0, fun e' => (e e').elim⟩
  choose x hx using this
  exact ⟨u, u0, x, fun i e p => hx i p e⟩

theorem integral (F : AllFin ℓ X) (t : H ℓ X i →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : ∃ c : ℤ_[ℓ], c ≠ 0 ∧ ∃ T : IntegralAdicCohomology ℓ X i →ₗ[ℤ_[ℓ]] ℤ_[ℓ], ∀ x, (T x : ℚ_[ℓ]) = c * t (rt C x) := by
  have := F.fg i
  obtain ⟨B, hB⟩ := EtaleCohomologyTheory.exists_norm_le_of_finite_padicInt_linear (A := IntegralAdicCohomology ℓ X i)
    { toFun x := t (rt C x), map_add' x y := by rw [map_add, map_add], map_smul' c x := by rw [map_padicInt_smul₂, map_smul]; rfl }
  have hB' (y) : ‖t (rt C y)‖ ≤ |B| + 1 := (hB y).trans ((le_abs_self B).trans (by linarith))
  have pos : 0 < |B| + 1 := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 pos) (Padic.norm_p_lt_one (p := ℓ))
  have le (y) : ‖(((ℓ : ℤ_[ℓ]) ^ m : ℤ_[ℓ]) : ℚ_[ℓ]) * t (rt C y)‖ ≤ 1 := by
    rw [PadicInt.coe_pow, PadicInt.coe_natCast, norm_mul, norm_pow]
    exact (mul_le_mul hm.le (hB' y) (norm_nonneg _) (inv_pos.2 pos).le).trans (inv_mul_cancel₀ pos.ne').le
  refine ⟨_, pow_ne m, { toFun y := ⟨_, le y⟩, map_add' x y := Subtype.ext ?_, map_smul' c x := Subtype.ext ?_ }, fun _ => rfl⟩
  · change _ * t _ = _ * t _ + _ * t _
    rw [map_add, map_add, mul_add]
  · change _ * t _ = (c : ℚ_[ℓ]) * (_ * t _)
    rw [map_padicInt_smul₂, map_smul, smul_eq_mul, mul_left_comm]

theorem descend (F : AllFin ℓ X) (t : H ℓ X i →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a) (h : (i : ℤ) = a) : ∃ σ : ℤ_[ℓ], σ ≠ 0 ∧ ∀ n,
    ∃ t' : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) a →ₗ[ZMod (ℓ ^ (n + 1))] ZMod (ℓ ^ (n + 1)), ∀ x (w : ℤ_[ℓ]), t (rt C x) = w → t' (levelReductionSemilinear C n a h x) = toZModPow (p := ℓ) (n + 1) (σ * w) := by
  obtain ⟨c, c0, T, hT⟩ := integral C F t
  obtain ⟨N, N0, hN⟩ := exists_ne_zero_forall_lv_lift C F a h
  refine ⟨N * c, mul_ne_zero N0 c0, fun n => ?_⟩
  choose g hg using hN n
  have wd (x x') (e : levelReductionSemilinear C n a h x = levelReductionSemilinear C n a h x') : toZModPow (p := ℓ) (n + 1) (T x) = toZModPow (p := ℓ) (n + 1) (T x') := by
    obtain ⟨y, hy⟩ := F.ker i (n + 1) (x - x') ((levelReduction_eq_zero_iff C n a h _).1 (by rw [map_sub, e, sub_self]))
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hy, map_smul, smul_eq_mul, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  refine ⟨{ toFun y := toZModPow (p := ℓ) (n + 1) (T (g y)), map_add' y y' := ?_, map_smul' r y := ?_ }, fun x w e => ?_⟩
  · rw [← map_add, ← map_add]
    exact wd _ _ (by rw [map_add, hg, hg, hg, smul_add])
  · obtain ⟨r, rfl⟩ := ZMod.ringHom_surjective (toZModPow (p := ℓ) (n + 1)) r
    rw [RingHom.id_apply, smul_eq_mul, ← map_mul, ← smul_eq_mul, ← map_smul]
    exact wd _ _ (by rw [map_smulₛₗ, hg, hg, smul_comm])
  · have : T x = c * w := Subtype.ext (by rw [hT, e, PadicInt.coe_mul])
    rw [mul_assoc, ← this, ← smul_eq_mul, ← map_smul]
    exact wd _ _ (by rw [map_smulₛₗ, hg])

theorem generate (F : AllFin ℓ X) {r : ℕ} (e : Module.Basis (Fin r) ℚ_[ℓ] (H ℓ X i)) (x : Fin r → IntegralAdicCohomology ℓ X i) (u : ℚ_[ℓ]) (u0 : u ≠ 0) (hx : ∀ p, rt C (x p) = u • e p) :
    ∃ g : ℤ_[ℓ], g ≠ 0 ∧ ∀ n (y : EtaleHypercohomology (done (ZMod (ℓ ^ (n + 1))) X) i), (toZModPow (p := ℓ) (n + 1) g : ZMod (ℓ ^ (n + 1))) • y ∈ Submodule.span (ZMod (ℓ ^ (n + 1))) (Set.range fun p => levelReductionSemilinear C n i rfl (x p)) := by
  have := F.fg i
  have he (p) : e.isUnitSMul (fun _ => u0.isUnit) p = rt C (x p) := by rw [Module.Basis.isUnitSMul_apply, hx]
  obtain ⟨m, hm⟩ := EtaleCohomologyTheory.exists_pow_smul_mem_span₂ x (e.isUnitSMul (fun _ => u0.isUnit) :) he
  obtain ⟨N, N0, hN⟩ := exists_ne_zero_forall_lv_lift (i := i) C F i rfl
  refine ⟨_, mul_ne_zero (pow_ne m) N0, fun n y => ?_⟩
  obtain ⟨z, hz⟩ := hN n y
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hm z)
  rw [map_mul, mul_smul, ← hz, ← map_smulₛₗ, ← hc, map_sum]
  exact Submodule.sum_mem _ fun p _ => by rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

theorem limit (a h) (u v : IntegralAdicCohomology ℓ X i) (u' v' : IntegralAdicCohomology ℓ Y i)
    (H : ∀ n, ∃ c : ZMod (ℓ ^ (n + 1)), levelReductionSemilinear C n a h u = c • levelReductionSemilinear C n a h v ∧ levelReductionSemilinear C n a h u' = c • levelReductionSemilinear C n a h v') : ∃ c : ℤ_[ℓ], u = c • v ∧ u' = c • v' := by
  subst h
  let K (n : ℕ) : Set ℤ_[ℓ] := toZModPow (p := ℓ) (n + 1) ⁻¹' {c | levelReductionSemilinear C n i rfl u = c • levelReductionSemilinear C n i rfl v ∧ levelReductionSemilinear C n i rfl u' = c • levelReductionSemilinear C n i rfl v'}
  have closed (n) : IsClosed (K n) := (isClosed_discrete _).preimage (EtaleCohomologyTheory.cont_toZModPow _)
  have down {Z : Scheme.{0}} (n) (c : ℤ_[ℓ]) (x y : IntegralAdicCohomology ℓ Z i) (e : levelReductionSemilinear C (n + 1) i rfl x = (toZModPow (p := ℓ) (n + 1 + 1) c : ZMod _) • levelReductionSemilinear C (n + 1) i rfl y) :
      levelReductionSemilinear C n i rfl x = (toZModPow (p := ℓ) (n + 1) c : ZMod _) • levelReductionSemilinear C n i rfl y := by
    rw [← map_smulₛₗ, ← sub_eq_zero, ← map_sub, levelReduction_eq_zero_iff] at e ⊢
    rw [← EtaleCohomologyTheory.red_tl_apply _ (Nat.le_succ (n + 1)), e, map_zero]
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K (fun n c e => ⟨down n c _ _ e.1, down n c _ _ e.2⟩)
    (fun n => Set.Nonempty.preimage (H n) (ZMod.ringHom_surjective _)) (closed 0).isCompact closed
  have hc := Set.mem_iInter.1 hc
  exact ⟨c, C.ext _ _ fun n => (hc n).1.trans (map_smulₛₗ (levelReductionSemilinear C n i rfl) c v).symm, C.ext _ _ fun n => (hc n).2.trans (map_smulₛₗ (levelReductionSemilinear C n i rfl) c v').symm⟩

end MainClauses.ArithmeticGeometry.Chow.Key
