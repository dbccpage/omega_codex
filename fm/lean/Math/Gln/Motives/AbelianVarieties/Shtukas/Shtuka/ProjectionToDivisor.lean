import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Chart.BetaFlags
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Entropy
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Adic

namespace ShtukaCorollaries
variable {I : Index} {S : I → System} {φ : Fibre I S} {R R' M M' : Type} [CommRing R] [Adic R] [CommRing R'] [Adic R']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] (d : L R' ∣ L R)

def project (f : M →+ M') (n : ℕ) : Res R M n →+ Res R' M' n :=
  QuotientAddGroup.map (mults R M n).toAddSubgroup (mults R' M' n).toAddSubgroup f <| by
    rintro _ ⟨y, rfl⟩
    obtain ⟨k, e⟩ := d
    refine ⟨k ^ n • f y, ?_⟩
    change (L R' : R') ^ n • k ^ n • f y = f ((L R : R) ^ n • y)
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul, e, mul_pow, mul_smul]

variable (R R') in
def fewer (t : ℕ) : ℕ := Nat.log (L R) (L R' ^ t)

theorem pow_fewer_le (t : ℕ) : L R ^ fewer R R' t ≤ L R' ^ t := Nat.pow_log_le_self _ (Adic.pow_pos R' t).ne'

theorem le_pow_fewer (t : ℕ) : L R' ^ t ≤ L R * L R ^ fewer R R' t :=
  (Nat.lt_pow_succ_log_self (one_lt (R := R)) _).le.trans_eq (pow_succ' ..)

include d in
theorem fewer_le (t : ℕ) : fewer R R' t ≤ t := (Nat.pow_le_pow_iff_right (one_lt (R := R))).1 <|
  (pow_fewer_le t).trans (Nat.pow_le_pow_left (Nat.le_of_dvd (L_pos R) d) t)

theorem hasSize_fewer (t : I → ℕ) : I.HasSize (fun i => (L R' : ℝ) ^ t i / (L R : ℝ) ^ fewer R R' (t i)) 0 := by
  have p := pos_real R
  refine Index.Negligible.hasSize ((Index.SizeLE.const (L R)).of_le (.of_forall fun i => ?_)) (.of_forall fun i => ?_)
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    exact_mod_cast le_pow_fewer (t i)
  · rw [one_le_div (by positivity)]
    exact_mod_cast pow_fewer_le (t i)

theorem sizeLE_fewer {t t' : I → ℕ} {a : ℝ} (h : I.SizeLE (fun i => (L R' : ℝ) ^ t i / (L R' : ℝ) ^ t' i) a) :
    I.SizeLE (fun i => (L R : ℝ) ^ fewer R R' (t i) / (L R : ℝ) ^ fewer R R' (t' i)) a :=
  ((h.mul_negligible (hasSize_fewer (R := R) (R' := R') t').sizeLE).mul_negligible
    (hasSize_fewer (R := R) (R' := R') t).inv₀.sizeLE).cast
    (fun i => by have := pos_real R; have := pos_real R'; field_simp) le_rfl

theorem val_sub_project (π : R →+* R') {n : ℕ} (x : Res R R n) (y : Res R' R' n) :
    (Res.val (y - project d π.toAddMonoidHom n x) : ℤ) = ((Res.val y : ℤ) - Res.val x) % (L R' ^ n : ℕ) := by
  have e : project d π.toAddMonoidHom n x = Res.mk R' n (Res.val x : R') := by
    conv_lhs => rw [← Res.mk_val x]
    exact congrArg (Res.mk R' n) (map_natCast π _)
  rw [← ZMod.val_intCast, Res.val_eq, map_sub, e, Res.zmod_mk, ← Res.natCast_val y]
  simp

theorem high_mem {B Q A z c : ℤ} (hB : 0 < B) (hQ : 0 < Q) (hA : A ≤ 2 * B) (h : |z - c| ≤ A) :
    ∃ k ∈ Finset.Icc (-2 : ℤ) 2, (c / B + k) % Q = z % (B * Q) / B := by
  rw [abs_le] at h
  have a : (c + -2 * B) / B ≤ z / B := Int.ediv_le_ediv hB (by omega)
  have b : z / B ≤ (c + 2 * B) / B := Int.ediv_le_ediv hB (by omega)
  rw [Int.add_mul_ediv_right _ _ hB.ne'] at a b
  refine ⟨z / B - c / B, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  have e : z % (B * Q) / B = z / B + Q * -(z / (B * Q)) := by
    rw [← Int.add_mul_ediv_right _ _ hB.ne', Int.emod_def]; congr 1; ring
  rw [add_sub_cancel, ← Int.add_mul_emod_self_left _ Q (-(z / (B * Q))), ← e]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg (Int.emod_nonneg _ (by positivity)) hB.le)
    (Int.ediv_lt_of_lt_mul hB (mul_comm B Q ▸ Int.emod_lt_of_pos _ (by positivity)))

theorem dist_β_project (S : System) (ex : S.Exact) (π : R →+* R') {n t : ℕ} (le : t ≤ n) :
    dist (S.move (shear (project d π.toAddMonoidHom n)) (S.oplus (S.β R n (fewer R R' t)) (S.β R' n t)))
      (S.oplus (S.β R n (fewer R R' t)) (S.β R' n t)) ≤ 10000 * √(2 * Real.log (5 : ℕ)) := by
  let g (x : Res R R n × Res R' R' n) := (Res.val x.1 / L R ^ fewer R R' t, Res.val x.2 / L R' ^ t)
  set γ := shear (project d π.toAddMonoidHom n)
  have r := Chart.isReading_high_part R n (fewer R R' t)
  have r' := Chart.isReading_high_part R' n t
  have e : (Chart.high R n (fewer R R' t)).prod (Chart.high R' n t) = Setoid.ker g := Setoid.ext fun _ _ => Prod.mk_inj.symm
  have rg : IsEquipartitionReading₂ (Setoid.ker g) := e ▸ r.prod r'
  rw [System.beta_eq_read_add_whole, System.beta_eq_read_add_whole, ← S.oplus_add_oplus₃ _ _ _ _ ex, S.oplus_whole, S.oplus_read r r', e, System.move_add₃,
    System.move_whole, S.move_read _ rg]
  refine (dist_coneAdd_le₂ ..).trans ?_
  rw [dist_self, add_zero]
  refine S.dist_read_le_sqrt_log_of_entropy_eq₂ (f := g ∘ γ.symm) (rg.comap γ.symm) rg (ent_comap (Setoid.ker g) γ.symm) fun x => ?_
  let F (k : ℤ) := ((g x).1, ((((Res.val x.2 : ℤ) - Res.val x.1) / (L R' ^ t : ℕ) + k) % (L R' ^ (n - t) : ℕ)).toNat)
  refine (Set.ncard_le_ncard (t := ↑((Finset.Icc (-2 : ℤ) 2).image F)) ?_ (Finset.finite_toSet _)).trans
    ((Set.ncard_coe_finset _).trans_le Finset.card_image_le)
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨a, b⟩ := Prod.mk_inj.1 hy
  have near {u v B : ℕ} (p : 0 < B) (h : u / B = v / B) : u < v + B ∧ v < u + B := by
    have := Nat.div_add_mod u B
    have := Nat.div_add_mod v B
    have := Nat.mod_lt u p
    have := Nat.mod_lt v p
    rw [h] at *
    omega
  obtain ⟨k, hk, h⟩ := high_mem (B := (L R' ^ t : ℕ)) (Q := (L R' ^ (n - t) : ℕ)) (z := (Res.val y.2 : ℤ) - Res.val y.1)
    (c := (Res.val x.2 : ℤ) - Res.val x.1) (mod_cast Adic.pow_pos R' _) (mod_cast Adic.pow_pos R' _) le_rfl (by
      have := near (Adic.pow_pos R _) a
      have := near (Adic.pow_pos R' _) b
      have := pow_fewer_le (R := R) (R' := R') t
      rw [abs_le]; omega)
  refine Finset.mem_image.2 ⟨k, hk, Prod.ext a.symm ?_⟩
  rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' le, ← val_sub_project d π] at h
  exact congrArg Int.toNat h

theorem mor_β_project (π : R →+* R') {n t : I → ℕ} (le : t ≤ n) :
    φ.Mor (fun i => (S i).β R (n i) (fewer R R' (t i))) (fun i => (S i).β R' (n i) (t i))
      fun i => project d π.toAddMonoidHom (n i) :=
  .of_dist fun _ hε => ((I.tendsto_sqrt.const_mul_atTop hε).eventually_ge_atTop _).mono fun i h =>
    (dist_β_project d (S i) (φ.base i) π (le i)).trans h

variable [StateTheory] [ElementFunctorNoiseTheory] {X : I → Type} [∀ i, AddCommGroup (X i)] {y z : ∀ i, (S i).Flag (X i)}

theorem mor_of_project (π : R →+* R') {n t : I → ℕ} (hn : I.Modulus n) (le : t ≤ n) (hy : φ.State y)
    {f : ∀ i, Res R' R' (n i) →+ X i}
    (m : φ.Mor (fun i => (S i).β R (n i) (fewer R R' (t i))) y fun i => (f i).comp (project d π.toAddMonoidHom (n i))) :
    φ.Mor (fun i => (S i).β R' (n i) (t i)) y f := by
  have le' : (fun i => fewer R R' (t i)) ≤ n := fun i => (fewer_le d _).trans (le i)
  have b := ((Fibre.isLattice_β (φ := φ) R).box n _ hn le').toState
  have b' := (Fibre.isLattice_β (φ := φ) R').box n t hn le
  obtain ⟨τ, -, hτ⟩ := (hn.mono le).exists_hasSize (one_lt_real R').le
  have hτ' : I.HasSize (fun i => (L R : ℝ) ^ fewer R R' (t i)) τ := (hτ.div₀ (hasSize_fewer (R := R) (R' := R') t)).cast
    (fun i => div_div_cancel₀ (_root_.pow_pos (pos_real R') _).ne') rfl
  have k := (b.mor_iff b'.toState).1 (mor_β_project d π le)
  have e := (b.def_N.map fun i => project d π.toAddMonoidHom (n i)).eq_of_dim_le b'.def_N
    (AddSubgroup.map_le_iff_le_comap.2 k) (by
      refine le_of_le_of_eq ?_ (φ.noises.dim_N _ b).symm
      refine le_trans ?_ (b.count (R := R) (ι := Unit) (t := fun _ i => fewer R R' (t i)) (x := fun _ _ => .id _) hn
        (fun _ => le') (fun _ => b.self) (.of_forall fun i c hc h => funext fun _ => ?_))
      · rw [b'.dim_N, b'.rk_id, Fintype.sum_unique, Index.lim_eq (a := τ), Index.lim_eq (a := τ)]
        · simpa using hτ'.tendsto
        · simpa [Res.index_ker_down R' R' (le _)] using hτ.tendsto
      · rw [Fintype.sum_unique] at h
        have h' : c () • π 1 ∈ mults R' R' (n i) := (Submodule.Quotient.mk_eq_zero _).1 h
        rw [map_one, zsmul_one, mem_mults_self, dvd_intCast] at h'
        exact Int.eq_zero_of_abs_lt_dvd h' ((hc _).trans_le
          (mod_cast (pow_fewer_le _).trans (Nat.pow_le_pow_right (L_pos R') (le i)))))
  rw [b'.mor_iff hy, ← e]
  rintro _ ⟨x, hx, rfl⟩
  rw [Fibre.hom_hom]
  exact (b.mor_iff hy).1 m x hx

theorem same_of_box {D : ∀ i, AddSubgroup (X i)} (b : φ.Box y D) (b' : φ.Box z D) (m : φ.Mor y z fun _ => .id _) :
    φ.Same y z := by
  have e := b.def_N.eq_of_dim_le b'.def_N (fun x hx => by simpa using (b.mor_iff b'.toState).1 m x hx)
    (by rw [b.dim_N, b'.dim_N, b.rk_id, b'.rk_id])
  exact m.same ((b'.mor_iff b.toState).2 (by simp [e])) b.toState b'.toState

end ShtukaCorollaries
end ShtukaTheory.Shtuka
