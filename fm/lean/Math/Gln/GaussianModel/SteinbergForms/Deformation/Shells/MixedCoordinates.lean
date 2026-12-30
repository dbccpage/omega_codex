import Gln.GaussianModel.SteinbergForms.Deformation.Shells.QuasiLogarithmMatrix
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.MixedVariety
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.ShimuraTaniyama

noncomputable section

namespace SteinbergForms.Deform

open Abelian SteinbergRankThree.Half Filter MvPowerSeries NumberField
open scoped NNReal Classical

variable [Datum] {c : Col}

def blockOf (c : Col) (b : Ix) : Option (Fin 2) := if b.1 = c then some 1 else if b.1.1 = c.1 then some 0 else none

namespace Shell

variable (c) in
def nonEtalePrimeEmbedding (p : Option (InfinitePlace F)) (k : Fin n) : M →+* Qbar :=
  Sum.elim (type ∅) (fun c => (type ∅ c).comp (IsCMField.complexConj M : M →+* M)) (p.elim (.inr (c.1, c.2 + 1 + k)) fun w => .inl (w, c.2 + 1 + k))

@[simp] theorem nonEtalePrimeEmbedding_inj {p q j k} : nonEtalePrimeEmbedding c p j = nonEtalePrimeEmbedding c q k ↔ p = q ∧ j = k := by
  rw [nonEtalePrimeEmbedding, nonEtalePrimeEmbedding, (type_bijective ∅).1.eq_iff]; cases p <;> cases q <;> simp

theorem nonEtalePrimeEmbedding_add (p k t x) : nonEtalePrimeEmbedding c p (k + t) x = nonEtalePrimeEmbedding c p k ((frob ^ t.1) x) := by
  have h (w j x) : type ∅ (w, j + t) x = type ∅ (w, j) ((frob ^ t.1) x) := by
    simp only [type_empty, Fin.val_add, ← pow_eq_pow_mod _ frob_pow_n, pow_add, AlgEquiv.mul_apply]
  obtain _ | w := p <;> simp only [nonEtalePrimeEmbedding, Option.elim, Sum.elim_inl, Sum.elim_inr, RingHom.comp_apply, ← add_assoc]
  · exact toC.injective ((toComplex_complexConj ..).trans (.trans (by rw [h]) (toComplex_complexConj ..).symm))
  · exact h ..

theorem val_one : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (show 1 < n by have := three_le_n; omega)

theorem idx_one : idx 1 = 1 := by simpa only [val_one, Nat.cast_one] using idx_coe 1

theorem sub_eq_last {j k : Fin n} : j - (k + 1) = .last m ↔ j = k := by rw [sub_eq_iff_eq_add, add_left_comm, Fin.last_add_one, add_zero]

variable (S : Setup c)

theorem exists_coef (s : Finset Qbar) : ∃ 𝕜 : Coef, ∀ x ∈ Subfield.closure (s : Set Qbar), S.e x ∈ 𝕜 :=
  (Coef.exists_subset (s.finite_toSet.image S.e)).imp fun 𝕜 h _ m => (Subfield.closure_le (t := 𝕜.field.toSubfield.comap S.e)).2 (fun y k => h ⟨y, k, rfl⟩) m

@[reducible] def formal : Formal Ix where
  Pr := Option (InfinitePlace F)
  kind p := p.elim (some 1) fun w => if w = c.1 then some 0 else none
  lam := ![some c.1, none]
  kind_eq {p i} := by cases p <;> obtain rfl | rfl := zero_or_one i <;> simp
  pr b := if b.1 = c then none else some b.1.1
  emb b := b.1.2 - (c.2 + 1)
  col b := b.2
  eq_of {a b} x y z := Prod.ext (Prod.ext (by split_ifs at x <;> simp_all) (sub_left_injective y)) z
  inType b := by
    by_cases x : b.1 = c
    · simp only [x, ite_true, Option.elim, inType_some, sub_eq_last]
    by_cases y : b.1.1 = c.1 <;> simp only [x, y, ite_true, ite_false, Option.elim, inType_some, sub_eq_last]
    exacts [iff_of_false (fun z => x (Prod.ext y z)) (by simp), by simp [InType, stair]]
  exists_eq {p j} r t := by
    have e := sub_eq_last (j := j + (c.2 + 1)) (k := c.2)
    rw [add_sub_cancel_right] at e
    refine ⟨((p.getD c.1, j + (c.2 + 1)), r), ?_, add_sub_cancel_right .., rfl⟩
    obtain _ | w := p
    · simp [inType_some, e] at t; simp [t]
    by_cases y : w = c.1
    · simp [y, inType_some, e] at t; simp [Prod.ext_iff, t]
    · simp [Prod.ext_iff, y]
  θ b i := S.e (S.θ (type {c} b.1) i)
  θ_near b i := by simpa using (S.θ_near (type {c} b.1) i).trans_lt (inv_lt_one_of_one_lt₀ one_lt_ell)
  θ_mem := (S.quasi .basic).field.elim fun s h => (exists_coef S s).imp fun _ k _ _ => k _ (h _ _)

theorem block_eq : (formal S).block = blockOf c := by ext1 b; by_cases h : b.1 = c <;> simp [Formal.block, blockOf, h]

theorem type_eq (b : Ix) : (power {c}).type b = nonEtalePrimeEmbedding c ((formal S).pr b) ((formal S).emb b) := by
  change type {c} b.1 = _
  by_cases h : b.1 = c
  · ext; simp [nonEtalePrimeEmbedding, h, type_of_mem]
  · simp [nonEtalePrimeEmbedding, h, type_of_notMem (s := {c}) h]

theorem separates {σ τ : M →+* Qbar} (h : ∀ x, IsIntegral ℤ x → ‖S.e (σ x) - S.e (τ x)‖₊ < 1) : σ = τ :=
  QPlace.separates_of_frobenius (P := S.P) frob.toRingEquiv frob_spec _ _ (by simpa)

theorem turn_nonEtalePrimeEmbedding (p) (k : ℤ) (j : ℕ) : turn S.fr j (nonEtalePrimeEmbedding c p (idx k)) = nonEtalePrimeEmbedding c p (idx (k + j)) := by
  induction j with
  | zero => simp
  | succ j h =>
    rw [turn_succ', h, Nat.cast_succ, ← add_assoc, idx_add _ 1, idx_one]
    refine separates S fun x i => ?_
    have a := S.frobenius (nonEtalePrimeEmbedding c p (idx (k + j)) x) (integral_le (S.e.comp _) i)
    rw [nonEtalePrimeEmbedding_add, val_one]
    simpa using sub_lt (x := S.e _) a (frob_near (S.e.comp (nonEtalePrimeEmbedding c p (idx (k + j)))) i 1)

theorem steps_nonEtalePrimeEmbedding (p) (k : ℤ) (j : ℕ) :
    (power {c}).steps S.fr (nonEtalePrimeEmbedding c p (idx k)) j = stair ((formal S).kind p) (k + j) - stair ((formal S).kind p) k := by
  induction j with
  | zero => simp
  | succ j h =>
    have : nonEtalePrimeEmbedding c p (idx (k + j)) ∈ Set.range (power {c}).type ↔ InType ((formal S).kind p) (k + j) := by
      rw [← inType_idx]
      refine ⟨fun ⟨b, e⟩ => ?_, fun t => ((formal S).exists_eq 0 t).imp fun b e => by rw [type_eq S, e.1, e.2.1]⟩
      rw [type_eq S, nonEtalePrimeEmbedding_inj] at e; rw [← e.1, ← e.2]; exact (formal S).inType b
    have s := (isStair ((formal S).kind p)).step (k + j)
    rw [Nat.cast_succ, ← add_assoc, add_comm j, Torus.Power.steps_add, Torus.Power.steps_one, turn_nonEtalePrimeEmbedding, Nat.cast_add, h]
    split_ifs with t <;> rw [this, InType] at t <;> omega

def quasi (τ : M →+* Qbar) (l : Fin n) : MvPowerSeries Ix Cl := ((power {c}).quasi S.fr ℓ S.θ τ l).map S.e

theorem quasi_eq (τ l) : quasi S τ l = ∑ b, typical ℓ (fun i => if b.2 = l ∧ nonEtalePrimeEmbedding c ((formal S).pr b) (idx ((formal S).emb b + i)) = τ then
    (formal S).θ b i * ℓ ^ (stair ((formal S).block b) ((formal S).emb b) - stair ((formal S).block b) ((formal S).emb b + i)) else 0) b := by
  rw [quasi, Torus.Power.quasi, Torus.Power.series, map_sum]; congr! 1 with b
  have (a : ℕ → Qbar) : (typical ℓ a b).map S.e = typical ℓ (S.e ∘ a) b :=
    funext fun d => (Function.apply_extend S.e _ _ d).trans (congrArg (Function.extend _ _ · d) (funext fun _ => map_zero S.e))
  rw [this]; congr! 2 with i
  have e := type_eq S b
  rw [← idx_coe ((formal S).emb b)] at e
  rw [← turn_nonEtalePrimeEmbedding S, ← neg_sub, ← steps_nonEtalePrimeEmbedding, ← e, Function.comp, power_col]
  split_ifs <;> simp [div_eq_mul_inv]

theorem quasi_nonEtalePrimeEmbedding (p j l) : quasi S (nonEtalePrimeEmbedding c p j) l = (formal S).L p j l := by
  rw [quasi_eq, Formal.L]; congr! 3; exact if_congr (by rw [nonEtalePrimeEmbedding_inj, and_comm, and_assoc]) rfl rfl

theorem quasi_other {τ} (h : ∀ p j, nonEtalePrimeEmbedding c p j ≠ τ) (l) : quasi S τ l = 0 := by
  simp only [quasi_eq, h, and_false, ite_false]
  exact Finset.sum_eq_zero fun b _ => ext (typical_induction (P := fun _ c => c = 0) (fun _ => rfl) fun _ => rfl)

theorem log_eq (a : Col) (r) : ∃ t : Cl, t ≠ 0 ∧ S.X.log.map S.e (a, r) = t • (formal S).lg (a, a.2 - r) := by
  have z (k : Fin n) : (power {c}).coord (Cyclic.gen ^ k.1) (a, r) = 0 ↔ k ≠ a.2 - r := by
    simp only [power, AddMonoidHom.coe_toRatLinearMap, AddMonoidHom.mk'_apply]
    rw [_root_.map_eq_zero, _root_.map_eq_zero, cyclicAlgebraMatrix_gen_pow_eq_zero_iff, Ne, Ne, eq_sub_iff_add_eq', eq_comm]
  rw [Germ.map_apply, (S.quasi .basic).log, Finset.sum_eq_single_of_mem (a.2 - r) (Finset.mem_univ _) fun k _ n => by rw [(z k).2 n, zero_smul], smul_smul,
    smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul, Formal.lg, ← quasi_nonEtalePrimeEmbedding, ← type_eq]
  exact ⟨_, (map_ne_zero _).2 (mul_ne_zero ((S.quasi .basic).ne_zero _) (by rw [Ne, z, not_not])), rfl⟩

theorem log_independent : LinearIndependent Cl (S.X.log.map S.e) :=
  .of_comp (.pi fun k => coeff (.single k 1)) (Matrix.linearIndependent_rows_of_isUnit ((show IsUnit (jacobian S.X.log) by convert S.X.isUnit_jacobian).map S.e.mapMatrix))

theorem n_dvd : n ∣ S.exp := by
  have := congrArg (fun j : Fin n => (j : ℤ)) (nonEtalePrimeEmbedding_inj.1 ((turn_nonEtalePrimeEmbedding S none 0 _).symm.trans (S.turn_eq _))).2
  simp only [coe_idx, zero_add, Int.zero_emod] at this; exact Int.natCast_dvd_natCast.1 (Int.dvd_of_emod_eq_zero this)

def base (p : Option (InfinitePlace F)) : M →+* Cl := S.e.comp (nonEtalePrimeEmbedding c p 0)

theorem e_nonEtalePrimeEmbedding (p k x) : S.e (nonEtalePrimeEmbedding c p k x) = chr (base S p) k x := by rw [← zero_add k, nonEtalePrimeEmbedding_add, zero_add]; rfl

theorem base_eq {p i} : (∀ a, base S p (algebraMap F M a) = algebraMap _ _ (embL i a)) ↔ p = (formal S).lam i := by
  have h (a) : base S ((formal S).lam i) (algebraMap F M a) = algebraMap _ _ (embL i a) := by
    have k : IsCMField.complexConj M (algebraMap F M a) = algebraMap F M (IsCMField.complexConj F a) := (complexEmbeddingOver c.1).injective <|
      (IsCMField.complexEmbedding_complexConj M _ _).trans (IsCMField.complexEmbedding_complexConj F ((complexEmbeddingOver c.1).comp (algebraMap F M)) a).symm
    obtain rfl | rfl := zero_or_one i <;> simp [base, nonEtalePrimeEmbedding, type_empty, k, S.e_embQ, embL_conj]
  refine ⟨fun e => ?_, fun e => e ▸ h⟩
  generalize (formal S).lam i = q at h
  obtain ⟨g, k⟩ : ∃ g : M ≃ₐ[F] M, ∀ x, nonEtalePrimeEmbedding c q 0 (g x) = nonEtalePrimeEmbedding c p 0 x := by
    let _ := (nonEtalePrimeEmbedding c q 0).toAlgebra
    let _ := ((nonEtalePrimeEmbedding c q 0).comp (algebraMap F M)).toAlgebra
    have : IsScalarTower F M Qbar := .of_algebraMap_eq' rfl
    let f : M →ₐ[F] Qbar := ⟨nonEtalePrimeEmbedding c p 0, fun a => S.e.injective ((e a).trans (h a).symm)⟩
    exact ⟨f.restrictNormal' M, f.restrictNormal_commutes M⟩
  obtain ⟨t, rfl⟩ := frob_bijective.2 g
  exact (nonEtalePrimeEmbedding_inj.1 (RingHom.ext fun x => (nonEtalePrimeEmbedding_add ..).trans (k x))).1.symm

@[reducible] def frobenius : Frobenius Ix where
  toFormal := formal S
  exp := S.exp / n
  exp_pos := Nat.div_pos (Nat.le_of_dvd S.isFrobenius.pos (n_dvd S)) m.succ_pos
  φ := S.φ.map S.toCl
  isInt := by
    obtain ⟨f, a⟩ := S.X.exists_extends S.X (rightHom _ _) (Lat.mul_mem_order S.isFrobenius.integral)
    rw [S.lifts.unique a.log]
    exact (eventually_all.2 fun i => eventually_over (f := (f.germ i).map S.toCl) <| (a.overNumberField i).elim fun s h =>
      (exists_coef S s).imp fun _ k d => k _ (h d)).exists.imp fun _ h i d => ⟨h i d, S.P.v_le _⟩
  near b d := by
    have : (S.φ.map S.toCl b - X b ^ ℓ ^ S.exp) = (S.φ b - X b ^ ℓ ^ S.exp).map S.toCl := by simp
    rw [Nat.mul_div_cancel' (n_dvd S), this, one_pow, mul_one]; exact (S.φ_near b d).trans (by simp [lev_one])
  π p := base S p (algebraMap F M S.π)
  nnnorm_π p := by
    obtain ⟨a, e⟩ := n_dvd S
    have h := steps_nonEtalePrimeEmbedding S p 0 S.exp
    rw [← chr_algebraMap _ (idx 0), ← e_nonEtalePrimeEmbedding]
    refine (Torus.Power.shimura_taniyama (s := QPlace.separates_of_frobenius (P := S.P) frob.toRingEquiv frob_spec) (f := S.frobenius)
      (fr := Lat.basic.frame _) (h := S.isFrobenius) (t := S.turn_eq) ..).trans ?_
    conv_rhs at h => rw [e, Nat.cast_mul, (isStair _).add_mul, add_sub_cancel_left, ← Nat.cast_mul]
    rw [Int.ofNat_inj.1 h, e, Nat.mul_div_cancel_left _ m.succ_pos, ← Nat.cast_mul, ← nnnorm_ell_pow]; simp
  pull_formalLog b := by
    obtain ⟨t, z, e⟩ := log_eq S b.1 (b.1.2 - b.2)
    have := congr(($(S.lifts) (b.1, b.1.2 - b.2)).map S.e)
    rw [sub_sub_cancel, Germ.map_apply] at e
    simp only [Germ.ofMatrix_comp_apply, Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [Germ.comp_apply, Germ.map_pull, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul, e, map_smul, smul_comm] at this
    rw [← chr_algebraMap _ ((formal S).emb b), ← e_nonEtalePrimeEmbedding, ← type_eq]; exact smul_right_injective _ z this

theorem q_eq : (frobenius S).q = S.q := congrArg (ℓ ^ ·) (Nat.mul_div_cancel' (n_dvd S))

end Shell

end SteinbergForms.Deform
