import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.SchubertCellsLattice
import Gln.GaussianModel.Ramanujan.BaseChange.HeckeOperators
import Mathlib.RingTheory.Polynomial.IsIntegral

noncomputable section
namespace RamanujanBound.Change.Whittaker
open RamanujanBound.Lat Finset IsLocalRing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  {n j : ℕ} {S : Finset (Fin n)} {μ ν : Fin n → ℤ} {A B : Lat O K n} {ψ : AddChar K ℂ} {w : Lat O K n → ℂ}

variable (O) in
def Dual (ψ : AddChar K ℂ) : Prop := ∀ a, (∀ t ∈ ball O K a, ψ t = 1) ↔ 0 ≤ a

def IsWhittakerEquivariant₂ (ψ : AddChar K ℂ) (w : Lat O K n → ℂ) : Prop := ∀ (y : Above n → K) (A : Lat O K n), w (upper y • A) = ψ (simple y) * w A

theorem IsWhittakerEquivariant₂.diag_ne (e : IsWhittakerEquivariant₂ ψ w) (ne : w A ≠ 0) : w (Lat.diag O K (gr A)) ≠ 0 := by
  obtain ⟨μ, y, rfl⟩ := exists_iwasawa A
  rw [e] at ne; simpa using right_ne_zero_of_mul ne

theorem antitone_of_next (h : ∀ i j : Fin n, i.1 + 1 = j → μ j ≤ μ i) : Antitone μ := by
  cases n
  exacts [fun i => i.elim0, Fin.antitone_iff_succ_le.2 fun i => h _ _ rfl]

theorem IsWhittakerEquivariant₂.antitone (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (ne : w A ≠ 0) : Antitone (gr A) := antitone_of_next fun i j l => sub_nonneg.1 <| (d _).1 fun t m => by
  have := e (entries (Statement.unipotent j fun a b => if a = i ∧ b = j then t else 0).1) (Lat.diag O K (gr A))
  rwa [simple_unipotent l, ite_eq_left ⟨rfl, rfl⟩, upper_fix.2 fun p => ?_, right_eq_mul₀ (e.diag_ne ne)] at this
  rw [entries, Cusp.unipotent_apply, ite_eq_right p.2.ne]
  split_ifs <;> simp [*]

variable (O) in
def root : ℂ := (√(residues O : ℝ) : ℝ)

theorem root_sq : root O ^ 2 = residues O := by rw [root]; norm_cast; simp

variable (O) in
def half (μ : Fin n → ℤ) : ℂ := root O ^ height μ

variable [Finite (ResidueField O)]

@[simp] theorem root_ne : root O ≠ 0 := by simpa [root] using (one_lt_residues O).ne_bot

@[simp] theorem half_ne : half O μ ≠ 0 := zpow_ne_zero _ root_ne

theorem half_ind : half O (μ + ind S) = half O μ * ((root O ^ (#S * (n - #S)))⁻¹ * residues O ^ #(inversions S)) := by
  simp only [half, ← root_sq, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ root_ne, height_add, Nat.cast_ofNat, card_inversions, neg_add_cancel_left]

theorem step_eq : step O j w A = (root O ^ (j * (n - j)))⁻¹ * ∑ B ∈ down j A, w B := step_apply ..

theorem IsWhittakerEquivariant₂.act (e : IsWhittakerEquivariant₂ ψ w) (h) : IsWhittakerEquivariant₂ ψ (act O h w) := fun y A => by
  rw [← act_smul, funext (e y)]; exact congrFun ((Change.act O h).map_smul (ψ (simple y)) w) A

theorem IsWhittakerEquivariant₂.pieri (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (a : Antitone μ) :
    half O μ * step O j w (Lat.diag O K μ) = ∑ S ∈ powersetCard j univ, half O (μ + ind S) * w (Lat.diag O K (μ + ind S)) := by
  rw [step_eq, sum_cells, mul_sum, mul_sum]
  refine sum_congr rfl fun S m => ?_
  rw [sum_congr rfl (g := fun _ => w (Lat.diag O K (μ + ind S))) fun B m => ?_]
  · simp [half_ind, card_cell, mem_powersetCard_univ.1 m, mul_assoc]
  obtain ⟨y, p, rfl⟩ := exists_cell m
  rw [e, (d 0).2 le_rfl (simple y) (sum_mem fun q _ => ball_le.2 (sub_nonneg.2 (a q.2.le)) (upper_fix.1 p q)), one_mul]

theorem IsWhittakerEquivariant₂.eq_zero (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (z : ∀ h m, Change.act O h w ((std O K n).scale m) = 0) : w = 0 := by
  have key (m : ℤ) (ν : Fin n → ℕ) : ∀ h, Change.act O h w (Lat.diag O K fun i => m + ν i) = 0 := by
    induction ν using (wellFounded_lt (α := Lex (Fin n → ℕ))).onFun (f := toLex).induction with | _ ν ih
    intro h
    obtain rfl | pos := eq_or_ne ν 0
    · simpa only [← Lat.diag_zero, scale_diag] using! z h m
    by_contra ne
    have a : Antitone ν := fun i j l => by simpa using (e.act h).antitone d ne l
    let T : Finset (Fin n) := {i | ν i ≠ 0}
    let f (S : Finset (Fin n)) (i) := ν i - 1 + if i ∈ S then 1 else 0
    have hf (S : Finset (Fin n)) : (fun i => m + (ν i - 1 : ℕ)) + ind S = fun i => m + f S i := by ext; simp [f, ind, add_assoc]
    have hT : f T = ν := by ext; simp only [f, T]; grind
    have := (e.act h).pieri (j := #T) d (μ := fun i => m + (ν i - 1 : ℕ)) fun i j l => by have := a l; dsimp only; omega
    rw [← act_gen, ← Module.End.mul_apply, ← map_mul, ih (ν · - 1) (Pi.toLex_strictMono (Pi.lt_def.2 ⟨fun _ => Nat.sub_le ..,
      (Function.ne_iff.1 pos).imp fun _ => Nat.sub_one_lt⟩)), sum_eq_single_of_mem T (by simp) fun S c p => ?_, hf, hT] at this
    · simp [ne] at this
    rw [hf, ih _ (lt_of_le_of_ne (not_lt.1 ?_) fun q => p ?_), mul_zero]
    · rintro ⟨i, q : ∀ j < i, ν j = f S j, r : ν i < f S i⟩
      refine p (eq_of_subset_of_card_le (fun j m => ?_) (mem_powersetCard_univ.1 c).le).symm
      have := @a i j
      have := q j
      simp only [f, T] at r m this; grind
    · ext i; have : f S i = ν i := congrFun q i; simp only [f, T] at this ⊢; grind
  refine funext fun A => by_contra fun ne => e.diag_ne ne ?_
  obtain ⟨m, l⟩ := Finite.exists_ge (gr A)
  simpa [l] using key m (fun i => (gr A i - m).toNat) 1

abbrev Laurent (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)

def shift : Laurent n →ₐ[ℂ] Module.End ℂ ((Fin n → ℤ) → ℂ) := AddMonoidAlgebra.lift _ _ _
  ⟨⟨fun ν => .funLeft ℂ ℂ (· + ν.toAdd), by ext; simp⟩, fun _ _ => by ext; simp [add_assoc]⟩

@[simp] theorem shift_single (f) : shift (.single ν 1) f μ = f (μ + ν) := by simp [shift]

def satake : Hecke n →ₐ[ℂ] Laurent n := MvPolynomial.aeval fun j => ∑ S ∈ powersetCard (j.1 + 1) univ, .single (ind S) 1

theorem satake_gen : satake (gen n j) = ∑ S ∈ powersetCard j univ, .single (ind S) 1 := by
  rcases j with _ | j
  · simp [gen]; rfl
  rw [gen]; split_ifs with l
  · simp [satake]
  · rw [powersetCard_eq_empty.2 (by simp; omega)]; simp

def alt (w : Lat O K n → ℂ) (μ : Fin n → ℤ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), σ.sign • (half O (fun i => μ (σ i) + i) * w (Lat.diag O K fun i => μ (σ i) + i))

omit [Finite (ResidueField O)] in
theorem alt_perm (σ : Equiv.Perm (Fin n)) : alt w μ = σ.sign • alt w (μ ∘ σ) := by
  rw [alt, ← Equiv.sum_comp (.mulLeft σ)]; simp [alt, smul_sum, mul_smul]

omit [Finite (ResidueField O)] in
theorem IsWhittakerEquivariant₂.alt_eq (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (a : Antitone μ) : alt w μ = half O (fun i => μ i + i) * w (Lat.diag O K fun i => μ i + i) := by
  rw [alt, Fintype.sum_eq_single 1 fun σ => not_imp_comm.1 fun ne => ?_]
  · simp
  have b := e.antitone d (right_ne_zero_of_mul (right_ne_zero_of_smul ne))
  refine σ.monotone_iff.1 (StrictMono.monotone fun i j l => a.reflect_lt ?_)
  have := b l.le
  simp only [gr_diag] at this; omega

theorem IsWhittakerEquivariant₂.alt_step (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) : alt (step O j w) μ = ∑ S ∈ powersetCard j univ, alt w (μ + ind S) := by
  let D (μ) := alt (step O j w) μ - ∑ S ∈ powersetCard j univ, alt w (μ + ind S)
  have perm (σ : Equiv.Perm (Fin n)) : D μ = σ.sign • D (μ ∘ σ) := by
    simp only [D, smul_sub, ← alt_perm, smul_sum]
    refine congrArg _ (sum_equiv σ.symm.finsetCongr (by simp) fun S _ => (alt_perm σ).trans ?_)
    exact congrArg (_ • alt w ·) (by ext; simp [ind])
  refine sub_eq_zero.1 (show D μ = 0 from ?_)
  by_cases inj : μ.Injective
  · obtain ⟨σ, a⟩ : ∃ σ : Equiv.Perm (Fin n), Antitone (μ ∘ σ) := ⟨_, Tuple.monotone_sort (OrderDual.toDual ∘ μ)⟩
    have b := a.strictAnti_of_injective (inj.comp σ.injective)
    rw [perm σ, smul_eq_zero_iff_eq, sub_eq_zero]
    generalize μ ∘ σ = ν at a b
    rw [← act_gen, (e.act _).alt_eq d a, act_gen, e.pieri d (antitone_of_next fun i j l => by have := @b i j; omega)]
    refine sum_congr rfl fun S _ => ?_
    rw [e.alt_eq d (antitone_of_next fun i j l => by have := @b i j; simp only [Pi.add_apply, ind]; omega)]
    simp only [Pi.add_def, add_right_comm]
  · obtain ⟨i, k, p, ne⟩ := Function.not_injective_iff.1 inj
    have := perm (.swap i k)
    rwa [show μ ∘ Equiv.swap i k = μ from funext (Equiv.apply_swap_eq_self p), Equiv.Perm.sign_swap ne, Units.neg_smul, one_smul, self_eq_neg] at this

theorem IsWhittakerEquivariant₂.alt_act (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (h) : alt (Change.act O h w) = shift (satake h) (alt w) := by
  induction h using MvPolynomial.induction_on with
  | C r => ext; simp [alt, mul_sum, mul_left_comm r, mul_smul_comm, -AddMonoidAlgebra.coe_algebraMap]
  | add _ _ p q => ext; simp [← p, ← q, alt, mul_add, sum_add_distrib]
  | mul_X h j ih => ext; rw [mul_comm, ← gen_succ]; simp [(e.act h).alt_step d, satake_gen, ih]

theorem IsWhittakerEquivariant₂.eq_zero_of_deep (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (fin : FiniteDimensional ℂ (Submodule.span ℂ (.range fun h => Change.act O h w))) {N : ℕ}
    (z : ∀ μ : Fin n → ℤ, (∀ i j, i < j → μ j + N ≤ μ i) → w (Lat.diag O K μ) = 0) : w = 0 := by
  obtain ⟨Q, _, _, π, zero⟩ : ∃ (Q : Type) (_ : CommRing Q) (_ : Algebra ℂ Q) (π : Laurent n →ₐ[ℂ] Q), ∀ p, π p = 0 ↔ shift p (alt w) = 0 :=
    let I : Ideal (Laurent n) := ⟨⟨⟨{p | shift p (alt w) = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual⟩
    ⟨Laurent n ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ ℂ I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have int (h) : IsIntegral ℂ (π (satake h)) := by
    let l := (LinearMap.applyₗ w ∘ₗ ((Change.act O).comp (Polynomial.aeval h)).toLinearMap).codRestrict
      (Submodule.span ℂ (.range fun h => Change.act O h w)) fun p => Submodule.subset_span ⟨_, rfl⟩
    obtain ⟨p, z, ne⟩ : ∃ p, l p = 0 ∧ p ≠ 0 := by
      by_contra! h; exact Polynomial.not_finite (.of_injective l ((injective_iff_map_eq_zero l).2 h))
    refine IsAlgebraic.isIntegral ⟨p, ne, ?_⟩
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, zero, ← e.alt_act d, show Change.act O (p.aeval h) w = 0 from Subtype.ext_iff.1 z]
    ext; simp [alt]
  have root (i : Fin n) : IsIntegral ℂ (π (.single (Pi.single i 1) 1)) := by
    obtain _ | _ := subsingleton_or_nontrivial Q
    · exact ⟨1, by simp, Subsingleton.elim ..⟩
    let x (i : Fin n) := π (.single (Pi.single i 1) 1)
    have m (i) (_ : i ∈ univ) := Polynomial.monic_X_add_C (x i)
    have deg : (∏ i, (Polynomial.X + .C (x i))).natDegree = n := by simp [Polynomial.natDegree_prod_of_monic _ _ m]
    refine .of_neg (.of_aeval_monic_of_isIntegral_coeff (Polynomial.monic_prod_of_monic _ _ m) (deg.trans_ne i.pos.ne') ?_ fun k => ?_)
    · rw [Polynomial.eval_prod, prod_eq_zero (mem_univ i) (by simp [x])]; exact isIntegral_zero
    obtain l | l := lt_or_ge n k
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt l)]; exact isIntegral_zero
    rw [prod_X_add_C_coeff _ _ (by simpa)]
    convert int (gen n (#(univ : Finset (Fin n)) - k)) using 1
    simp only [satake_gen, map_sum, x, ← map_prod, AddMonoidAlgebra.prod_single, prod_const_one]
    congr! with S; ext; simp [ind]
  let ρ (i : Fin n) : ℤ := (n - i : ℕ)
  obtain ⟨p, ne, rel⟩ : IsAlgebraic ℂ (π (.single ρ 1)) := by
    convert (IsIntegral.prod (s := univ) _ fun i _ => (root i).pow (n - i)).isAlgebraic
    simp only [← map_pow, ← map_prod, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, one_pow, prod_const_one]
    congr; ext; simp [ρ, Pi.single_apply]
  replace rel (μ) : ∑ k ∈ range (p.natDegree + 1), p.coeff k * alt w (μ + k • ρ) = 0 := by
    rw [Polynomial.aeval_algHom_apply, zero] at rel
    simpa only [Polynomial.aeval_eq_sum_range, AddMonoidAlgebra.single_pow, one_pow, map_sum, map_smul, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply, shift_single] using! congrFun rel μ
  refine funext fun A => by_contra fun h => e.diag_ne h ?_
  have a := e.antitone d h
  have all (k : ℕ) : alt w ((fun i => gr A i - i) + k • ρ) = 0 := by
    induction k using Nat.strong_decreasing_induction with
    | base =>
      have (k : ℕ) (l : N < k) (i j) (p : i < j) : gr A j + k * ρ j + N ≤ gr A i + k * ρ i := by
        have : ρ j < ρ i := by simp only [ρ]; omega
        nlinarith [a p.le]
      refine ⟨N, fun k l => ?_⟩
      rw [e.alt_eq d (antitone_of_next fun i j p => ?_), z _ fun i j p => ?_, mul_zero] <;> have := this k l i j <;> simp <;> omega
    | step k ih =>
      have := rel ((fun i => gr A i - i) + k • ρ - p.natTrailingDegree • ρ)
      rw [sum_eq_single_of_mem p.natTrailingDegree (mem_range_succ_iff.2 p.natTrailingDegree_le_natDegree) fun i _ ne => ?_, sub_add_cancel] at this
      · exact eq_zero_of_ne_zero_of_mul_left_eq_zero (Polynomial.coeff_natTrailingDegree_ne_zero.2 ne) this
      obtain l | l := ne.lt_or_gt
      · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree l, zero_mul]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt l
      exact mul_eq_zero_of_right _ (.trans (congrArg _ (by module)) (ih (k + i + 1) (by omega)))
  simpa [e.alt_eq d (μ := fun i => gr A i - i) fun i j l => by have := a l; dsimp only; omega] using all 0

end RamanujanBound.Change.Whittaker
