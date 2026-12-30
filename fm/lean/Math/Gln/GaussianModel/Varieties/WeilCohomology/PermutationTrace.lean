import Gln.GaussianModel.Varieties.WeilCohomology.Kunneth
import Gln.GaussianModel.Varieties.YoungSymmetricGroup.SuperDimension

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Function Finset Equiv Module

variable {C : Type*} [Category C] {E V W X : C} {α β : Type} {x : α → (W ⟶ X)}

def IsPower (x : α → (W ⟶ X)) : Prop := ∀ V, Bijective fun (f : V ⟶ W) i => f ≫ x i

theorem IsPower.comp (h : IsPower x) (e : β ≃ α) : IsPower (x ∘ e) := fun V => e.bijective.comp_right.comp (h V)

variable [CartesianMonoidalCategory C]

theorem IsPower.sum {y : β → (V ⟶ X)} (a : IsPower x) (b : IsPower y) : IsPower (Sum.elim (fst W V ≫ x ·) (snd W V ≫ y ·)) := fun U => by
  refine ⟨fun f g e => hom_ext _ _ ((a U).1 (funext fun i => by simpa using congr($e (.inl i)))) ((b U).1 (funext fun i => by simpa using congr($e (.inr i)))), fun u => ?_⟩
  obtain ⟨f, p⟩ := (a U).2 (u ∘ .inl)
  obtain ⟨g, q⟩ := (b U).2 (u ∘ .inr)
  exact ⟨lift f g, by simp_all [funext_iff]⟩

structure Theory.Normal {k : Type} [Field k] (T : Theory k C) (dim : C → ℕ) : Prop where
  dim_unit : dim (𝟙_ C) = 0
  dim_tensor (X Y : C) : dim (X ⊗ Y) = dim X + dim Y
  chi_unit : T.chi (1 : T.A (𝟙_ C)) = 1
  chi_iso {X Y : C} (e : X ≅ Y) (y : T.A Y) : dim X = dim Y → T.chi (T.pull e.hom y) = T.chi y

namespace Super
open H
variable {T : Super E} (φ ψ : T.A (X ⊗ X)) {dim : C → ℕ}

theorem H.int_mul_right (φ : T.H (X ⊗ W)) (a) : (φ * H.pull (fst ..) a).int = φ.int * a := by
  have : φ.par.int = φ.int.par := by ext <;> simp [odd_int]
  rw [← H.pull_id φ, pull_swap, map_add, H.int_mul, H.int_mul, mul_swap a]; simp [this]

def comp : T.A (X ⊗ X) := T.int (T.pull (lift (fst _ X ≫ fst ..) (snd ..)) φ * T.pull (lift (snd ..) (fst .. ≫ snd ..)) ψ)

theorem app_comp : app (of (comp φ ψ)) = app (of φ) * app (of ψ) := by
  simp only [comp, of_int, map_mul, of_pull]
  induction of φ using box_induction with
  | add => simp_all [add_mul]
  | box a b => induction of ψ using box_induction with
    | add => simp_all [mul_add]
    | box c d =>
      simp only [map_mul, H.pull_pull, lift_fst, lift_snd, mul_assoc]
      simp only [← H.pull_pull, H.int_mul]
      rw [← mul_assoc, int_mul_right, ← map_mul, H.int_snd]
      exact LinearMap.ext fun e => by simp [smul_comm (chi (b * c))]

theorem exists_rotate (N : T.Normal dim) (n : ℕ) : ∃ (W : C) (x : Fin (n + 1) → (W ⟶ X)), IsPower x ∧ dim W = (n + 1) * dim X ∧ ∀ ψ,
    T.chi ((∏ i : Fin n, T.pull (lift (x i.castSucc) (x i.succ)) φ) * T.pull (lift (x (.last _)) (x 0)) ψ) = str (app (of φ) ^ n * app (of ψ)) := by
  have one : IsPower fun _ : Fin 1 => 𝟙 X := fun V => by simpa using! (funUnique (Fin 1) (V ⟶ X)).symm.bijective
  induction n with
  | zero => exact ⟨X, _, one, by simp, fun ψ => by simp [str_app, ← chi_of]⟩
  | succ n h =>
    obtain ⟨W, x, p, d, h⟩ := h
    refine ⟨W ⊗ X, Fin.snoc (fst .. ≫ x ·) (snd ..), ?_, by rw [N.dim_tensor, d]; ring, fun ψ => ?_⟩
    · convert (p.sum one).comp finSumFinEquiv.symm
      funext i; cases i using Fin.lastCases <;> simp
    · rw [pow_succ, mul_assoc, ← app_comp, ← h, comp, T.pull_int, ← T.int_mul, T.chi_int, Fin.prod_univ_castSucc]
      simp [-Fin.castSucc_succ, Fin.succ_castSucc, mul_assoc]

variable [Fintype α] [DecidableEq α]

theorem chi_prod (N : T.Normal dim) (p : IsPower x) (d : dim W = Fintype.card α * dim X) (σ : Perm α) :
    T.chi (∏ i, T.pull (lift (x i) (x (σ i))) φ) = Young.cyc (fun n => str (app (of φ) ^ n)) σ := by
  obtain ⟨V, y, q, e, h⟩ : ∃ (W : C) (x : α → (W ⟶ X)), IsPower x ∧ dim W = Fintype.card α * dim X ∧
      T.chi (∏ i, T.pull (lift (x i) (x (σ i))) φ) = Young.cyc (fun n => str (app (of φ) ^ n)) σ := by
    refine Young.rotate_induction (P := fun α _ _ σ => ∃ (W : C) (x : α → (W ⟶ X)), IsPower x ∧ dim W = Fintype.card α * dim X ∧
      T.chi (∏ i, T.pull (lift (x i) (x (σ i))) φ) = Young.cyc (fun n => str (app (of φ) ^ n)) σ) ?_ ?_ ?_ (fun n => ?_) σ
    · exact fun α β _ _ _ _ e σ ⟨W, x, p, d, h⟩ => ⟨W, _, p.comp e.symm, Fintype.card_congr e ▸ d, by simpa [← e.prod_comp]⟩
    · refine fun α β _ _ _ _ σ τ ⟨W, x, p, d, h⟩ ⟨V, y, q, e, k⟩ => ⟨_, _, p.sum q, by simp [N.dim_tensor, d, e, add_mul], ?_⟩
      have (a : T.A W) (b : T.A V) : T.chi (T.pull (fst ..) a * T.pull (snd ..) b) = T.chi a * T.chi b := by rw [← T.chi_int]; simp [mul_comm (T.chi a)]
      simp [← h, ← k, ← this]
    · exact ⟨𝟙_ C, Fin.elim0, fun V => ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩, by simp [N.dim_unit], by simp [N.chi_unit]⟩
    · obtain ⟨W, x, p, d, h⟩ := exists_rotate φ N n
      exact ⟨W, x, p, by simpa, by simpa [Fin.prod_univ_castSucc, pow_succ] using h φ⟩
  obtain ⟨f, a⟩ := (q W).2 x
  obtain ⟨g, b⟩ := (p V).2 y
  rw [funext_iff] at a b
  rw [← h, ← N.chi_iso ⟨f, g, (p W).1 (by simp_all), (q V).1 (by simp_all)⟩ _ (d.trans e.symm)]
  simp [a]

def immanant (c : Perm α → ℝ) (x y : α → (W ⟶ X)) : T.A W := ∑ σ, (c σ : ℂ) • ∏ i, T.pull (lift (x i) (y (σ i))) φ

variable {c : Perm α → ℝ} {ι : Type*} {w : ι → ℕ} {e : ι → T.H X}

variable {φ} in
theorem immanant_comp (h : ∀ W (x y : α → (W ⟶ X)), immanant φ c x y = 0) (x y : α → (W ⟶ X)) : immanant (comp φ ψ) c x y = 0 := by
  have e {W} (φ : T.A (X ⊗ X)) (x y : α → (W ⟶ X)) : immanant φ c x y = ∑ σ, (c σ : ℂ) • ∏ i, T.pull (lift (x (σ.symm i)) (y i)) φ :=
    sum_congr rfl fun σ _ => by simp [← σ.symm.prod_comp fun i => T.pull (lift (x i) (y (σ i))) φ]
  suffices ∀ s : Finset α, ∑ σ, (c σ : ℂ) • ∏ i, T.pull (lift (x (σ.symm i)) (y i)) (if i ∈ s then comp φ ψ else φ) = 0 by simpa [e] using this univ
  intro s
  induction s using Finset.induction generalizing W with
  | empty => simp [-Complex.coe_smul, ← e, h]
  | insert j s n ih =>
    have := congr(T.int ($(ih (fst W X ≫ x ·) (update (fst .. ≫ y ·) j (snd ..))) * T.pull (lift (snd ..) (fst .. ≫ y j)) ψ))
    simp only [sum_mul, map_sum, smul_mul_assoc, map_smul, zero_mul, map_zero] at this
    refine .trans (sum_congr rfl fun σ _ => congrArg _ ?_) this
    rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ _ (mem_univ j), ite_eq_left (mem_insert_self ..), mul_assoc]
    nth_rw 2 [comp]
    rw [T.pull_int, ← T.int_mul, map_prod]
    exact congr(T.int ($(prod_congr rfl fun i m => by simp [ne_of_mem_erase m]) * $(by simp [n])))

theorem rankOne (h : ∀ a, (e a).par = (-1 : ℂ) ^ w a • e a) (f : ι → T.H X) (x y : β → (W ⟶ X)) :
    Young.RankOne w fun a i j => (H.pull (x i) (e a) * H.pull (y j) (f a)).even := fun a i j k l => of_injective <| by
  obtain ⟨g, p, q⟩ : ∃ g : T.H X, g.par = (-1 : ℂ) ^ w a • g ∧ ∀ i j, of (H.pull (x i) (e a) * H.pull (y j) (f a)).even = H.pull (x i) (e a) * H.pull (y j) g := by
    refine ⟨(2⁻¹ : ℂ) • (f a + (-1 : ℂ) ^ w a • (f a).par), ?_, by simp [of_even, h, mul_add]⟩
    obtain s | s := neg_one_pow_eq_or ℂ (w a) <;> simp [s] <;> module
  have := mul_comm_of_par (a := H.pull (y l) g) (b := H.pull (x k) (e a)) (i := w a) (j := w a) (by simp [p]) (by simp [h])
  have comm := (q k l ▸ of_comm (H.pull (y j) g) _).eq
  simp only [← Complex.coe_smul, map_smul, map_mul, q]
  rw [mul_assoc, ← comm, this]
  simp [mul_assoc, neg_one_pow_congr (R := ℂ) (m := w a * w a) (n := w a) (by simp [parity_simps])]

theorem exists_immanant {a b : ℕ} (h : finrank ℂ (app (of φ)).range < a + b) : ∃ m > 0, ∃ c : Perm (Fin m) → ℝ,
    (∀ W (x y : _ → (W ⟶ X)), immanant φ c x y = 0) ∧ ∑ σ, c σ * Young.cyc (fun n => (a - (-1) ^ n * b : ℝ)) σ ≠ 0 := by
  let f := app (of φ)
  obtain ⟨s, sub, sp, li⟩ := exists_linearIndependent ℂ {v ∈ f.range | ∃ w : ℕ, v.par = (-1 : ℂ) ^ w • v}
  have := li.setFinite.fintype
  replace sp : .span ℂ (.range ((↑) : s → T.H X)) = f.range := by
    rw [Subtype.range_coe, sp]
    refine le_antisymm (Submodule.span_le.2 fun _ m => m.1) ?_
    rintro _ ⟨v, rfl⟩
    rw [show v = of v.even + (v - of v.even) by simp, map_add]
    exact add_mem (Submodule.subset_span ⟨⟨_, rfl⟩, 0, by simp [f, par_app]⟩)
      (Submodule.subset_span ⟨⟨_, rfl⟩, 1, by simp [f, par_app, of_even v]; module⟩)
  choose w hw using fun v : s => (sub v.2).2
  let B := (Basis.span li).map (.ofEq _ _ sp)
  obtain ⟨m, p, c, k, n⟩ := Young.exists_kills w ((finrank_eq_card_basis B).symm.trans_lt h)
  choose g hg using fun v => form_bijective.2 (B.coord v ∘ₗ f.rangeRestrict)
  have e : of φ = ∑ v : s, H.pull (fst ..) v * H.pull (snd ..) (g v) := app_bijective.1 <| LinearMap.ext fun u => by
    simpa [-form_apply, ← form_apply, hg, B, Basis.span_apply] using congr($(B.sum_repr (f.rangeRestrict u)).1).symm
  refine ⟨m, p, c, fun W x y => .trans ?_ ((rankOne hw g x y).immanant k), n⟩
  have k (i j : Fin m) := congr((H.pull (lift (x i) (y j)) $e).even)
  simp only [map_sum, map_mul, H.pull_pull, lift_fst, lift_snd] at k
  simp [immanant, ← k]

theorem exists_powers {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] {s f : End ℂ M} (sq : ∀ v, s (s v) = v) (p : ∀ v, s (f v) = f (s v)) :
    ∃ (g : End ℂ M) (a b : ℕ), (∀ v, s (g v) = g (s v)) ∧ finrank ℂ f.range = a + b ∧ ∀ n, (s * (f * g) ^ (n + 1)).trace ℂ _ = a - (-1) ^ (n + 1) * b := by
  obtain ⟨g, q, inv⟩ : ∃ g : End ℂ M, (∀ v, s (g v) = g (s v)) ∧ ∀ v, f (g (f v)) = f v := by
    obtain ⟨r, h⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
    obtain ⟨g, rfl⟩ := r.exists_extend
    have h (v) : f (g (f v)) = f v := congr(($h ⟨_, v, rfl⟩).1)
    exact ⟨(2⁻¹ : ℂ) • (g + s * g * s), by simp [sq, add_comm], fun v => by simp [p v, ← p (g _), h, p (s v), sq]; module⟩
  obtain ⟨P, h⟩ : ∃ P : ℂ → End ℂ M, ∀ c v, P c v = (2⁻¹ : ℂ) • f (g (v + c • s v)) := ⟨fun c => (2⁻¹ : ℂ) • (f * g * (1 + c • s)), fun _ _ => rfl⟩
  have tr (P : End ℂ M) (h : ∀ v, P (P v) = P v) := (LinearMap.IsIdempotentElem.isProj_range P (LinearMap.ext h)).trace
  have a := tr (P 1) fun v => by simp [h, p, q, inv, sq]; module
  have b := tr (P (-1)) fun v => by simp [h, p, q, inv, sq]; module
  have e (n : ℕ) : s * (f * (g * s)) ^ (n + 1) = P 1 - (-1 : ℂ) ^ (n + 1) • P (-1) := by
    induction n with
    | zero => ext; simp [h, p, q, sq]; module
    | succ n e => rw [pow_succ, ← mul_assoc, e]; ext; simp [h, p, q, inv, sq]; module
  refine ⟨g * s, finrank ℂ (P 1).range, finrank ℂ (P (-1)).range, fun _ => q _, Nat.cast_injective (R := ℂ) ?_, by simp [e, a, b]⟩
  rw [Nat.cast_add, ← a, ← b, ← map_add, ← show (f * g).range = f.range from le_antisymm (LinearMap.range_comp_le_range ..) fun _ ⟨v, e⟩ => ⟨_, (inv v).trans e⟩,
    ← tr (f * g) fun v => inv _]
  congr 1; ext; simp [h]; module

theorem exists_traces (N : T.Normal dim) : ∃ a b : ℕ, finrank ℂ (app (of φ)).range = a + b ∧ ∀ m > 0, ∀ c : Perm (Fin m) → ℝ,
    (∀ W (x y : _ → (W ⟶ X)), immanant φ c x y = 0) → ∑ σ, c σ * Young.cyc (fun n => (a - (-1) ^ n * b : ℝ)) σ = 0 := by
  obtain ⟨g, a, b, q, r, e⟩ := exists_powers (s := par.toLinearMap) (f := app (of φ)) par_par (by simp [par_app])
  refine ⟨a, b, r, fun m l c h => Complex.ofReal_injective ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 l
  obtain ⟨W, x, pow, d, -⟩ := exists_rotate φ N m
  have := congr(T.chi $(immanant_comp (kernel g).even h x x))
  simp only [immanant, map_sum, map_smul, chi_prod _ N pow (by simpa using d), app_comp, of_kernel q, app_kernel, map_zero] at this
  refine .trans ?_ this
  push_cast
  exact sum_congr rfl fun σ _ => congrArg _ ((Young.map_cyc Complex.ofRealHom).trans (Young.cyc_congr fun n => by simp [str, e]))

end Super
end GaussianVarieties.Weil
