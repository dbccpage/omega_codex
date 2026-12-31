import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Pieri

noncomputable section
namespace GaussianTensorProducts.Cusp.Delete
open RamanujanBound RamanujanBound.Change RamanujanBound.Change.Whittaker RamanujanBound.Lat Finset

variable {n : ℕ} {ι : Type} {g : (Fin n → ℤ) → ℂ} {ν : Fin n → ℤ} {α : Fin n → ℂ}

theorem prod_sub_eq {R : Type} [CommRing R] (y : Fin n → R) (x : R) :
    ∏ k, (y k - x) = ∑ j ∈ range (n + 1), (-x) ^ (n - j) * ∑ S ∈ powersetCard j univ, ∏ k ∈ S, y k := by
  simp only [sub_eq_add_neg, prod_add, sum_powerset, card_univ, Fintype.card_fin, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun S m => ?_
  simp [card_sdiff, mem_powersetCard_univ.1 m, mul_comm]

def var (i : Fin n) : Laurent n := .single (Pi.single i 1) 1

theorem satake_gen_eq (j) : satake (gen n j) = ∑ S ∈ powersetCard j univ, ∏ k ∈ S, var k := by
  simp only [satake_gen, var, AddMonoidAlgebra.prod_single, prod_const_one]
  congr! with S; ext; simp [ind]

variable (n) in
def factor (a : ℂ) : Hecke n := ∑ j ∈ range (n + 1), (-a) ^ (n - j) • gen n j

theorem satake_factor (a) : satake (factor n a) = ∏ k, (var k - algebraMap ℂ _ a) := by
  simp only [factor, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, prod_sub_eq, satake_gen_eq, map_pow, map_neg]

theorem value_factor (β : Fin n → ℂ) (a) : value β (factor n a) = ∏ k, (β k - a) := by simp [factor, prod_sub_eq, esym]

theorem shift_var (i : Fin n) (a : ℂ) : shift (var i - algebraMap ℂ _ a) g ν = g (ν + Pi.single i 1) - a * g ν := by
  rw [map_sub, AlgHom.commutes]; simp [var]

theorem shift_eq_zero (s : Finset ι) (α : ι → ℂ) (i) (h : ∀ μ : Fin n → ℤ, (∀ k ≠ i, μ k = ν k) → ν i ≤ μ i → μ i ≤ ν i + #s → g μ = 0) :
    shift (∏ a ∈ s, (var i - algebraMap ℂ _ (α a))) g ν = 0 := by
  induction s using cons_induction generalizing ν with
  | empty => simpa using h ν (by simp) le_rfl
  | cons a s _ ih =>
    rw [card_cons] at h
    rw [prod_cons, map_mul, Module.End.mul_apply, shift_var, ih fun μ e l r => h μ (by simp +contextual [e]) (by simp at l; omega) (by simp at r; omega),
      ih fun μ e l r => h μ e l (by omega), mul_zero, sub_zero]

theorem shift_prod_eq_zero (i) (h : ∀ μ : Fin n → ℤ, μ i = ν i → shift (∏ a, (var i - algebraMap ℂ _ (α a))) g μ = 0) :
    shift (satake (∏ a, factor n (α a))) g ν = 0 := by
  let K (q : Laurent n) := ∀ g : (Fin n → ℤ) → ℂ, (∀ μ, μ i = ν i → g μ = 0) → ∀ μ, μ i = ν i → shift q g μ = 0
  have key {s : Finset (Fin n)} {q : Fin n → Laurent n} : (∀ k ∈ s, K (q k)) → K (∏ k ∈ s, q k) :=
    prod_induction q K (fun a b x y g z => by rw [map_mul]; exact x _ (y g z)) fun g z => by rwa [map_one]
  simp only [map_prod satake, satake_factor]
  rw [prod_comm, ← prod_erase_mul _ _ (mem_univ i), map_mul]
  exact key (fun k m => key fun a _ g z μ e => by rw [shift_var, z μ e, z _ (by simpa [(ne_of_mem_erase m).symm]), mul_zero, sub_zero]) _ h ν rfl

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {ψ : AddChar K ℂ}
  {w : Lat O K n → ℂ} {A : Lat O K n}

def trunc (w : Lat O K n → ℂ) (A : Lat O K n) : ℂ := if ∀ i, 0 ≤ gr A i then w A else 0

theorem equivariant_trunc (e : IsWhittakerEquivariant₂ ψ w) : IsWhittakerEquivariant₂ ψ (trunc w) := fun y A => by simp [trunc, e y A]

theorem alt_trunc (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) : alt (trunc w) ν = if ∀ i, -n < ν i then alt w ν else 0 := by
  rw [alt, alt, ← sum_const_zero (s := (univ : Finset (Equiv.Perm (Fin n)))), ← sum_ite_irrel]
  refine sum_congr rfl fun σ _ => ?_
  by_cases z : w (Lat.diag O K fun i => ν (σ i) + i) = 0
  · simp [trunc, z]
  have a := e.antitone d z
  have : (∀ i, 0 ≤ ν (σ i) + i) ↔ ∀ i, -n < ν i := by
    refine ⟨fun h => σ.forall_congr_right.1 fun i => by have := h i; omega, fun h i => ?_⟩
    have l : n - 1 < n := Nat.sub_one_lt i.pos.ne'
    have x := @a i ⟨_, l⟩ (Nat.le_sub_one_of_lt i.2)
    have := h (σ ⟨_, l⟩)
    simp only [gr_diag] at x; omega
  simp [trunc, this]

variable [Finite (IsLocalRing.ResidueField O)]

theorem recurrence (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (eig : ∀ h, act O h w = value α h • w) (i) : shift (∏ a, (var i - algebraMap ℂ _ (α a))) (alt w) = 0 := by
  have key (h) : shift (satake h) (alt w) = shift (algebraMap ℂ _ (value α h)) (alt w) := by
    rw [← satake.commutes, ← e.alt_act d, ← e.alt_act d, eig, eig, AlgHom.commutes]; rfl
  have : shift (∏ a, (algebraMap ℂ _ (α a) - var i)) (alt w) = shift (∏ k, (var k - var i)) (alt w) := by
    simp only [prod_sub_eq, map_sum shift _ (range _), map_mul, LinearMap.sum_apply, Module.End.mul_apply, ← satake_gen_eq, key, value_gen, esym,
      map_sum (algebraMap ℂ _), map_prod (algebraMap ℂ _)]
  rw [prod_congr rfl fun a _ => (neg_sub _ _).symm, prod_neg, map_mul, Module.End.mul_apply, this, prod_eq_zero (mem_univ i) (sub_self _)]
  simp

theorem gr_eq_of_ne (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (eig : ∀ h, act O h w = value α h • w) (ne : act O (∏ a, factor n (α a)) (trunc w) A ≠ 0) (i) :
    gr A i = -n := by
  have E := (equivariant_trunc e).act (∏ a, factor n (α a))
  have a := E.antitone d ne
  have z : shift (satake (∏ a, factor n (α a))) (alt (trunc w)) (fun i => gr A i - i) ≠ 0 := by
    rw [← (equivariant_trunc e).alt_act d, E.alt_eq d fun i j l => by have := a l; omega]
    simpa only [sub_add_cancel] using mul_ne_zero (half_ne (O := O) (μ := gr A)) (E.diag_ne ne)
  have upper (i : Fin n) : gr A i - i ≤ -n := by
    refine not_lt.1 fun l => z (shift_prod_eq_zero i fun ν p => ?_)
    have := shift_eq_zero (g := alt (trunc w) - (if ∀ k, -n < ν k then 1 else 0 : ℂ) • alt w) (ν := ν) univ α i fun μ x y _ => by
      have : (∀ k, -n < μ k) ↔ ∀ k, -n < ν k := forall_congr' fun k => by have := x k; grind
      simp [alt_trunc e d, this, -ite_smul]
    rwa [map_sub, map_smul, recurrence e d eig, smul_zero, sub_zero] at this
  have lower (i : Fin n) : -n < gr A i - i + n := not_le.1 fun l => z <| shift_prod_eq_zero i fun ν p => shift_eq_zero _ _ _ fun μ _ _ r =>
    (alt_trunc e d).trans (ite_eq_right fun h => by have := h i; simp at r; omega)
  have l : n - 1 < n := Nat.sub_one_lt i.pos.ne'
  have p := @a ⟨0, i.pos⟩ i (Nat.zero_le _)
  have q := @a i ⟨_, l⟩ (Nat.le_sub_one_of_lt i.2)
  have r := upper ⟨0, i.pos⟩
  have s := lower ⟨_, l⟩
  dsimp only at r s; omega

theorem act_top (z : ∀ A, 0 < A.level → w A = 0) (s : Finset ι) (α : ι → ℂ) (l : n * #s ≤ A.level) :
    act O (∏ a ∈ s, factor n (α a)) w A = w (A.scale #s) := by
  induction s using cons_induction generalizing A with
  | empty => simp
  | cons a s _ ih =>
    rw [card_cons, Nat.cast_succ] at l ⊢
    rw [prod_cons, map_mul, Module.End.mul_apply]
    generalize act O (∏ a ∈ s, factor n (α a)) w = F at ih
    simp only [factor, map_sum, map_smul, act_gen, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, step_apply]
    rw [sum_range_succ, sum_eq_zero fun j m => ?_, down_top, sum_singleton, ih (by simp; linarith)]
    · simp [add_comm]
    rw [sum_eq_zero fun B b => ?_, mul_zero, smul_zero]
    have := (mem_up.1 (mem_down.1 b)).2.2
    have : (j : ℤ) < n := mod_cast mem_range.1 m
    rw [ih (by linarith), z _ (by simp; linarith)]

theorem act_trunc (e : IsWhittakerEquivariant₂ ψ w) (d : Dual O ψ) (eig : ∀ h, act O h w = value α h • w) (A : Lat O K n) :
    act O (∏ a, factor n (α a)) (trunc w) (A.scale (-n)) = if gr A = 0 then w A else 0 := by
  split_ifs with h
  · have : A.level = 0 := by simpa [h] using sum_gr A
    rw [act_top (w := trunc w) (fun B l => ite_eq_right fun h => ?_) _ _ (by simp [this])]
    · simp [trunc, h]
    linarith [sum_gr B, sum_nonneg fun i (_ : i ∈ univ) => h i]
  · exact by_contra fun ne => h (funext fun i => by simpa using gr_eq_of_ne e d eig ne i)

end GaussianTensorProducts.Cusp.Delete
