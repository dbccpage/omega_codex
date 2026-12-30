import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.RaisingLowering

noncomputable section

open NumberField Finset
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Hecke

variable {K : Type} [Field K] [NumberField K] {n k l N m : ℕ} {v : Place K} {D : ℝ} {a a' : Place K → Fin k → ℂ} {F : G K n → ℂ}

protected theorem DegreeLE.graded (hF : DegreeLE D F) (a : Place K → Fin k → ℂ) (e : Place K →₀ ℕ) :
    DegreeLE D (act (graded n a e) F) := hF.act_shell (exists_hasMass_graded n a e).choose_spec

theorem raise_comm {b : Place K → Fin l → ℂ} (ha : Omits N a) (hb : Omits N b) (hD : DegreeLE D F) (hF : IsSpherical N F) :
    raise a (raise b F) = raise b (raise a F) := by
  ext g
  have le : D ≤ degree g + (D - degree g) := by simp
  simp only [raise_eq_sum (hD.raise _) _ le, act_raise (graded_mem ha _) hb hD hF, act_raise (graded_mem hb _) ha hD hF,
    raise_eq_sum (hD.graded _ _) _ le, act_comm (graded_mem ha _) (graded_mem hb _) hF]
  exact sum_comm

theorem raiseBy_raiseBy {b b' : Place K → ℂ} (disj : ∀ v, b v = 0 ∨ b' v = 0) (hD : DegreeLE D F) :
    raiseBy b (raiseBy b' F) = raiseBy (b + b') F := by
  ext g
  refine (hasSum_antidiagonal (below K (D - degree g)) (fun e he e' => ?_)
    (fun e => (hasSum_act (sublattices n e) (hasSum_raiseBy hD b') g).mul_left (power b e))
    (hasSum_raiseBy (raiseBy_eq b' F ▸ hD.raise _) b g)).unique ((hasSum_raiseBy hD _ g).congr_fun fun e => ?_)
  · simp only [act_const_mul, (hD.act_shell (hasMass_sublattices e')).act_eq_zero (hasMass_sublattices e) he, mul_zero]
  have split : power (b + b') e = ∑ p ∈ antidiagonal e, power b p.1 * power b' p.2 := by
    unfold power
    rw [sum_prod_mul_prod (by simp) (by simp)]
    refine Finsupp.prod_congr fun v _ => ?_
    rcases e v with _ | m
    · simp
    rcases disj v with h | h
    · simp [h, Nat.sum_antidiagonal_succ]
    · simp [h, Nat.sum_antidiagonal_succ']
  rw [split, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [act_const_mul, ← mul_assoc, mul_eq_mul_left_iff, or_iff_not_imp_right, mul_eq_zero, not_or]
  intro ne
  rw [← mem_antidiagonal.1 hp, sublattices_add fun v => (disj v).imp (fun h => not_imp_comm.1 (power_eq_zero h) ne.1)
    fun h => not_imp_comm.1 (power_eq_zero h) ne.2, map_mul, Module.End.mul_apply]

theorem raise_raise (disj : ∀ v, a v = 0 ∨ a' v = 0) (ha : Omits N a) (ha' : Omits N a') (hD : DegreeLE D F)
    (hF : IsSpherical N F) : raise a (raise a' F) = raise (a + a') F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [raise_succ a, raise_succ a', raiseBy_eq (a' · 0), raise_comm (ha.comp _) (ha'.comp _) (hD.raise _) (hF.raise (ha'.comp _) hD),
      ← raiseBy_eq, ih (fun v => (disj v).imp (congrArg (· ∘ Fin.succ)) (congrArg (· ∘ Fin.succ)))
        (ha.comp _) (ha'.comp _), raiseBy_raiseBy (fun v => (disj v).imp (congrFun · 0) (congrFun · 0)) (hD.raise _), raise_succ]
    rfl

theorem lower_lower (disj : ∀ v, a v = 0 ∨ a' v = 0) (ha : Omits N a) (ha' : Omits N a') (hD : DegreeGE D F)
    (hF : IsSpherical N F) : lower a (lower a' F) = lower (a + a') F := by
  simp only [lower_eq, dual_dual, raise_raise disj ha ha' hD.dual hF.dual]

def linearFactor (v : Place K) (n : ℕ) (b : ℂ) : Alg (Local v n) := ∑ i ∈ range (n + 1), (-b) ^ i • elementary v n i

def eulerFactor (v : Place K) (n : ℕ) : ∀ {k : ℕ}, (Fin k → ℂ) → Alg (Local v n)
  | 0, _ => 1
  | _ + 1, z => eulerFactor v n (fun i => z i.succ) * linearFactor v n (z 0)

theorem linearFactor_mem (b : ℂ) : linearFactor v n b ∈ keeping (RamanujanSelberg.KO v n) :=
  Subalgebra.sum_mem _ fun _ _ => Subalgebra.smul_mem _ elementary_mem _

theorem eulerFactor_mem (z : Fin k → ℂ) : eulerFactor v n z ∈ keeping (RamanujanSelberg.KO v n) := by
  induction k with
  | zero => exact Subalgebra.one_mem _
  | succ k ih => exact Subalgebra.mul_mem _ (ih _) (linearFactor_mem _)

theorem act_linearFactor (hv : ¬Divides v N) (hD : DegreeLE D F) (hF : IsSpherical N F) (b : ℂ) :
    act (push (single v) (linearFactor v n b)) (raiseBy (Pi.single v b) F) = F := by
  have inner (g) : HasSum (fun m => b ^ m * act (push (single v) (complete v n m)) F g) (raiseBy (Pi.single v b) F g) := by
    refine (((Finsupp.single_injective v).hasSum_iff fun e he => ?_).2 (hasSum_raiseBy hD _ g)).congr_fun fun m => ?_
    · obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 fun h : Finsupp.single v (e v) = e => he ⟨_, h⟩
      have ne : w ≠ v := by rintro rfl; simp at hw
      rw [power_eq_zero (v := w) (by simp [ne]) (by simpa [ne] using hw.symm), zero_mul]
    · simp [power, sublattices_single]
  have out (i) (hi : i ∉ range (n + 1)) : elementary v n i = 0 := if_neg (by simpa using hi)
  ext g
  have h := hasSum_antidiagonal (range (n + 1)) (fun i hi j => by simp [out i hi])
    (fun i => (hasSum_act (push (single v) (elementary v n i)) inner g).mul_left ((-b) ^ i))
    (hasSum_sum_of_ne_finset_zero (s := range (n + 1)) fun i hi => by simp [out i hi])
  refine Eq.trans (by simp [linearFactor]) (h.unique ((hasSum_ite_eq 0 (F g)).congr_fun fun m => ?_))
  have t := congrArg (fun f => b ^ m * f 1) (tamagawa (hF.fixed hv g) m)
  simp only [← act_push] at t
  refine Eq.trans ?_ (t.trans (by split_ifs with h <;> simp [h]))
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, mul_sum, act_const_mul]
  refine sum_congr rfl fun p hp => ?_
  simp only [← mem_antidiagonal.1 hp, map_smul, map_mul, LinearMap.smul_apply, Pi.smul_apply, Module.End.mul_apply, smul_eq_mul]
  ring

theorem omits_single (hv : ¬Divides v N) (z : Fin k → ℂ) : Omits N (Pi.single v z) := fun _ hw =>
  Pi.single_eq_of_ne (by rintro rfl; exact hv hw) _

theorem act_eulerFactor (hv : ¬Divides v N) (ha : Omits N a) (hD : DegreeLE D F) (hF : IsSpherical N F) :
    act (push (single v) (eulerFactor v n (a v))) (raise a F) = raise (Function.update a v 0) F := by
  have key {F} (hD : DegreeLE D F) (hF : IsSpherical N F) {k} (z : Fin k → ℂ) :
      act (push (single v) (eulerFactor v n z)) (raise (Pi.single v z) F) = F := by
    induction k with
    | zero => simp [eulerFactor]
    | succ k ih =>
      have h1 : (fun w => (Pi.single v z : Place K → _) w 0) = Pi.single v (z 0) := by ext w; by_cases h : w = v <;> simp [h]
      have h2 : (fun w (i : Fin k) => (Pi.single v z : Place K → _) w i.succ) = Pi.single v fun i => z i.succ := by
        ext w i; by_cases h : w = v <;> simp [h]
      rw [raise_succ, h1, h2, eulerFactor, map_mul, map_mul, Module.End.mul_apply,
        act_linearFactor hv (hD.raise _) (hF.raise (omits_single hv _) hD), ih]
  have split : Pi.single v (a v) + Function.update a v 0 = a := by ext w i; by_cases h : w = v <;> simp [h]
  rw [← key (hD.raise _) (hF.raise (ha.update v) hD) (a v),
    raise_raise (fun w => by by_cases h : w = v <;> simp [h]) (omits_single hv _) (ha.update v) hD hF, split]

theorem hasMass_eulerFactor {z : Fin k → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    HasMass {y | ∃ m ≤ n * k, y ∈ layer v n m} (RamanujanSelberg.q v ^ ((n + n * (2 * n)) * k)) (eulerFactor v n z) := by
  have q1 := (one_lt_q v).le
  induction k with
  | zero => exact .one ⟨0, le_rfl, one_mem_layer⟩
  | succ k ih =>
    have lin : HasMass {y | ∃ m ≤ n, y ∈ layer v n m} (RamanujanSelberg.q v ^ (n + n * (2 * n))) (linearFactor v n (z 0)) := by
      refine (HasMass.sum (M := (RamanujanSelberg.q v ^ n) ^ (2 * n)) fun i hi => ?_).mono le_rfl ?_
      · have le := mem_range_succ_iff.1 hi
        exact (hasMass_elementary.smul_le (by grw [norm_pow, norm_neg, hz, one_pow])).mono (fun y h => ⟨i, le, h⟩) (by gcongr)
      · grw [card_range, Nat.cast_succ, succ_le_q_pow (v := v), ← pow_mul, pow_add]
    rw [mul_add_one, mul_add_one, pow_add]
    exact (ih fun _ => hz _).mul lin fun _ ⟨_, a, b⟩ _ ⟨_, c, d⟩ => ⟨_, add_le_add a c, mul_mem_layer b d⟩

theorem norm_inv_le_of_mem_layer {y : Local v n} (h : y ∈ layer v n m) (i j : Fin n) : ‖(y⁻¹).val i j‖ ≤ RamanujanSelberg.q v ^ m := by
  obtain ⟨A, hA⟩ : ∃ A, (v.adicCompletionIntegers K).subtype.mapMatrix A = y.val :=
    ⟨.of fun i j => ⟨_, (RamanujanSelberg.HeckeCosetSatake.nle _).1 (h.1 i j)⟩, rfl⟩
  have le : ‖y.val.adjugate i j‖ ≤ 1 := by rw [← hA, ← RingHom.map_adjugate]; exact (RamanujanSelberg.HeckeCosetSatake.nle _).2 (A.adjugate i j).2
  grw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, norm_smul, le, Ring.inverse_eq_inv, norm_inv, norm_det, h.2]
  simp

theorem norm_natCast_le (hv : Divides v N) : ‖(N : v.adicCompletion K)‖ ≤ (RamanujanSelberg.q v)⁻¹ := by
  by_cases z : (N : v.adicCompletion K) = 0
  · simp [z, (q_pos v).le]
  have lt := ((RamanujanSelberg.HeckeCosetSatake.nle _).2 (natCast_mem _ N)).lt_of_ne (norm_natCast_eq_one_iff.not_left.2 hv)
  rw [norm_eq_zpow v z] at lt ⊢
  rw [zpow_lt_one_iff_right₀ (one_lt_q v)] at lt
  rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ (one_lt_q v).le (by omega)

theorem mem_ball_of_layers {r : G K n} {c : ℕ} (hN : 0 < N) (inf : infinite r = 1)
    (h : ∀ v, ∃ m ≤ c, component v r ∈ layer v n m ∧ (¬Divides v N → m = 0)) : r ∈ ball K n (N ^ c) ∧ dual r ∈ ball K n (N ^ c) := by
  have arch {g : G K n} (h : infinite g = 1) : archNorm g.val ≤ (N ^ c : ℕ) := by
    grw [archNorm_le_displacement, displacement_eq_zero.2 h, add_zero]; exact_mod_cast pow_pos hN c
  have h1 : IsIntegral (N ^ c • r.val) := IsIntegral.nsmul (fun v => (h v).choose_spec.2.1.1) _
  have h2 : IsIntegral (N ^ c • (r⁻¹).val) := fun v i j => by
    obtain ⟨m, le, mem, zero⟩ := h v
    have q1 := (one_lt_q v).le
    have : ‖at_ v ((r⁻¹).val i j)‖ ≤ _ := norm_inv_le_of_mem_layer mem i j
    grw [Matrix.smul_apply, map_nsmul, nsmul_eq_mul, norm_mul, this, Nat.cast_pow, norm_pow]
    by_cases hv : Divides v N
    · grw [norm_natCast_le hv, le, inv_pow, inv_mul_le_one]
    · simp [zero hv, norm_natCast_eq_one_iff.2 hv]
  refine ⟨⟨⟨h1, arch inf⟩, h2, arch (by simpa)⟩, ⟨?_, arch (by simp [inf])⟩, ?_, arch (by simp [inf])⟩
  · rw [val_dual, ← Matrix.transpose_smul]; exact h2.transpose
  · rw [← map_inv, val_dual, inv_inv, ← Matrix.transpose_smul]; exact h1.transpose

variable (K n k) in
theorem exists_remove : ∃ C : ℕ, ∀ (N₀ N : ℕ) (a : Place K → Fin k → ℂ), 0 < N → N₀ ∣ N → (∀ v i, ‖a v i‖ ≤ 1) →
    ∃ t ∈ algebra K n N₀, HasMass (ball K n (N ^ C) ∩ away K n N₀) (N ^ C) t ∧ ∀ (D : ℝ) (F : G K n → ℂ), DegreeGE D F →
      IsSpherical N₀ F → lower (off N a) F = act t (lower (off N₀ a) F) := by
  refine ⟨n * k + Module.finrank ℚ K * ((n + n * (2 * n)) * k), fun N₀ N a hN d ha => ?_⟩
  have key (S : Finset (Place K)) (hS : ∀ v ∈ S, ¬Divides v N₀) : ∃ t ∈ algebra K n N₀,
      HasMass {r | r ∈ away K n N₀ ∧ ∀ v, ∃ m ≤ n * k, component v r ∈ layer v n m ∧ (v ∉ S → m = 0)}
        ((∏ v ∈ S, RamanujanSelberg.q v) ^ ((n + n * (2 * n)) * k)) t ∧ ∀ D F, DegreeLE D F → IsSpherical N₀ F →
      act t (raise (off N₀ a) F) = raise (S.piecewise 0 (off N₀ a)) F := by
    induction S using Finset.induction with
    | empty => exact ⟨1, one_mem _, by rw [prod_empty, one_pow]; exact .one ⟨one_mem _, fun v => ⟨0, by simp [one_mem_layer]⟩⟩, by simp⟩
    | insert v S hv ih =>
      rw [forall_mem_insert] at hS
      obtain ⟨t, ht, mass, eq⟩ := ih hS.2
      refine ⟨_, mul_mem (push_mem_algebra hS.1 (eulerFactor_mem (off N₀ a v))) ht, ?_, fun D F hD hF => ?_⟩
      · rw [prod_insert hv, mul_pow]
        refine ((hasMass_eulerFactor (norm_off_le ha N₀ v)).push (single v) fun _ => Set.mem_image_of_mem _).mul mass ?_
        rintro _ ⟨y, ⟨m, le, hy⟩, rfl⟩ r hr
        refine ⟨mul_mem (single_mem_away hS.1 y) hr.1, fun w => ?_⟩
        rcases eq_or_ne w v with rfl | ne
        · obtain ⟨m', -, mem, z⟩ := hr.2 w
          exact ⟨m, le, by simpa [z hv] using mul_mem_layer hy mem⟩
        · simpa [component_single_ne, ne] using hr.2 w
      · simpa [eq D F hD hF, hv, piecewise_insert] using act_eulerFactor (a := S.piecewise 0 (off N₀ a)) hS.1
          (fun w hw => by simp [piecewise, off, hw]) hD hF
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place K), ∀ v, v ∈ S ↔ Divides v N ∧ ¬Divides v N₀ :=
    ((finite_divides hN).sep _).exists_finset
  obtain ⟨t, ht, mass, eq⟩ := key S fun v hv => ((hS v).1 hv).2
  refine ⟨_, dual_mem_algebra ht, (mass.push dual fun r hr => ?_).mono le_rfl ?_, fun D F hD hF => funext fun g => ?_⟩
  · refine ⟨(mem_ball_of_layers hN hr.1.1 fun v => ?_).2, dual_mem_away hr.1⟩
    obtain ⟨m, le, mem, z⟩ := hr.2 v
    exact ⟨m, le.trans le_self_add, mem, fun h => z (by simp [hS, h])⟩
  · refine (pow_le_pow_left₀ (prod_nonneg fun v _ => (q_pos v).le) (prod_q_le hN fun v hv => ((hS v).1 hv).1) _).trans ?_
    rw [← pow_mul]; exact pow_le_pow_right₀ (mod_cast hN) le_add_self
  · have : S.piecewise 0 (off N₀ a) = off N a := funext fun v => by
      by_cases h : Divides v N₀
      · simp [off, hS, h, divides_of_dvd h d]
      · simp [piecewise, off, hS, h]
    simp only [lower_eq, act_dual, dual_dual, eq _ _ hD.dual hF.dual, this]

end FontaineMazurTheory.Automorphy.Hecke
