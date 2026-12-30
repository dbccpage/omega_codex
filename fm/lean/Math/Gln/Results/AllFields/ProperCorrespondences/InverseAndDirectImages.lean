import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.Motives.ChowCohomology.CupProduct
import Gln.Results.Clauses.Motives.ChowCohomology.PoincareDuality
import Gln.Results.Clauses.Motives.HomologicalMotives.ChowGysinMap
import Gln.Results.Clauses.Motives.Chow.DegreeZeroCorrespondences

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper pull Total pullTotal st_cup)
open Chow.Category (pullTotal_lof pullTotal_id pullTotal_comp)
open Proper (IsSmoothProper)

attribute [local irreducible] EtaleCohomologyTheory.W Chow.adicCupProduct Chow.trace Chow.prod Chow.one Chow.pullTotal

namespace Calculus

theorem sign {K : Type} [Ring K] {i j d : ℕ} (e : j + i = 2 * d) : (-1 : K) ^ (j * i) = (-1) ^ j := by
  rcases Nat.even_or_odd j with ev | od
  · rw [ev.neg_one_pow, (ev.mul_right i).neg_one_pow]
  · have : Odd i := by
      rw [Nat.odd_iff] at od ⊢
      omega
    rw [od.neg_one_pow, (od.mul this).neg_one_pow]

@[elab_as_elim]
theorem ind {F : Type} [Field F] {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] {P : (⨁ i, V i) → Prop} (x : ⨁ i, V i)
    (single : ∀ i y, P (lof F ℕ V i y)) (add : ∀ a b, P a → P b → P (a + b)) : P x := by
  refine DirectSum.induction_on x ?_ single add
  have := single 0 0
  rwa [map_zero] at this

variable {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) {d e : ℕ} {X Y Z : Scheme.{0}}

theorem trace_eq (d : ℕ) (z : Z ⟶ Spec (.of Qb)) (x) : trace ℓ d z x = integral h d z x • Chow.prod d fun _ => h.h d := by
  obtain ⟨ω, -, hω⟩ := Chow.Push.exists_coord (h.top d).1 (h.top d).2
  exact Classical.epsilon_spec (p := fun t : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ] => ∀ x, trace ℓ d z x = t x • Chow.prod d fun _ => h.h d)
    ⟨ω ∘ₗ trace ℓ d z, fun x => hω _⟩ x

theorem trace_iff {y : Y ⟶ Spec (.of Qb)} {z : Z ⟶ Spec (.of Qb)} (x w) : trace ℓ d y x = trace ℓ d z w ↔ integral h d y x = integral h d z w := by
  rw [trace_eq h, trace_eq h]
  exact (smul_left_injective _ (h.top d).1).eq_iff

theorem chow (geo : St_Geo) (tr : St_Trace) {z : Z ⟶ Spec (.of Qb)} (hz : Chow.IsPure d z) :
    trace ℓ d z = Chow.trace ℓ d z ∧ integral h d z = Chow.integral h d z := by
  have t : trace ℓ d z = Chow.trace ℓ d z := by
    have := tr ℓ d Z z ((geo.pure z d).1 hz) Z (𝟙 Z) (by rwa [Category.id_comp]) (geo.id Z)
    rw [Category.id_comp] at this
    exact this.trans (LinearMap.ext fun x => by rw [LinearMap.comp_apply, Chow.Category.pull_id])
  refine ⟨t, ?_⟩
  unfold integral Chow.integral
  rw [t]

theorem integral_pull (geo : St_Geo) (tr : St_Trace) {z : Z ⟶ Spec (.of Qb)} {π : Y ⟶ Z} (hz : IsPure e z) (hy : IsPure e (π ≫ z)) (hπ : IsModification π) (x) :
    integral h e (π ≫ z) (pull π _ x) = integral h e z x := by
  obtain ⟨T, ρ, hT, hρ⟩ := geo.cover Qb (π ≫ z) e hy
  have p := Chow.Duality.isPure hT
  have a := tr ℓ e Y _ hy T ρ p hρ
  have b := tr ℓ e Z _ hz T (ρ ≫ π) (by rwa [Category.assoc]) (geo.comp ρ π hρ hπ)
  rw [← trace_iff, a, b, LinearMap.comp_apply, LinearMap.comp_apply, Chow.Category.pull_comp, Category.assoc]

theorem isGysin_iff (y : Y ⟶ Spec (.of Qb)) (b : Z ⟶ Y) {i : ℕ} (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i) : IsGysin d y b G ↔ IsPush h d d y b G :=
  ⟨fun g j h₁ _ x w => (trace_iff h _ _).1 (g j h₁ x w), fun g j h₁ x w => (trace_iff h _ _).2 (g j h₁ h₁ x w)⟩

theorem form_pos (f : X ⟶ Spec (.of Qb)) {i j : ℕ} (s : i + j = 2 * d) (x : H ℓ X i) (w : H ℓ X j) :
    form h d f (lof ℚ_[ℓ] ℕ (H ℓ X) i x) (lof ℚ_[ℓ] ℕ (H ℓ X) j w) = integral h d f (adicCupProduct _ s x w) := by
  rw [form, toModule_lof, LinearMap.flip_apply, toModule_lof, dif_pos s, LinearMap.flip_apply, LinearMap.compr₂_apply]

theorem form_neg (f : X ⟶ Spec (.of Qb)) {i j : ℕ} (s : ¬i + j = 2 * d) (x : H ℓ X i) (w : H ℓ X j) :
    form h d f (lof ℚ_[ℓ] ℕ (H ℓ X) i x) (lof ℚ_[ℓ] ℕ (H ℓ X) j w) = 0 := by
  rw [form, toModule_lof, LinearMap.flip_apply, toModule_lof, dif_neg s, LinearMap.zero_apply, LinearMap.zero_apply]

theorem pushTotal_lof (y : Y ⟶ Spec (.of Qb)) (b : Z ⟶ Y) {i i' : ℕ} (s : i + 2 * d = i' + 2 * e) (x : H ℓ Z i) :
    pushTotal h e d y b (lof ℚ_[ℓ] ℕ (H ℓ Z) i x) = lof ℚ_[ℓ] ℕ (H ℓ Y) i' (push h e d y b i i' x) := by
  obtain rfl : i' = i + 2 * d - 2 * e := by omega
  rw [pushTotal, toModule_lof, if_pos (by omega), LinearMap.comp_apply]

theorem pushTotal_neg (y : Y ⟶ Spec (.of Qb)) (b : Z ⟶ Y) {i : ℕ} (s : ¬2 * e ≤ i + 2 * d) (x : H ℓ Z i) :
    pushTotal h e d y b (lof ℚ_[ℓ] ℕ (H ℓ Z) i x) = 0 := by
  rw [pushTotal, toModule_lof, if_neg s, LinearMap.zero_apply]

theorem mul_lof {i j k : ℕ} (s : i + j = k) (w : H ℓ X i) (x : H ℓ X j) : mul w (lof ℚ_[ℓ] ℕ (H ℓ X) j x) = lof ℚ_[ℓ] ℕ (H ℓ X) k (adicCupProduct k s w x) := by
  subst s
  rw [mul, toModule_lof, LinearMap.comp_apply]

theorem theta_lof {i : ℕ} (x : H ℓ X i) : theta ℓ X (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = (2 : ℚ_[ℓ]) ^ i • lof ℚ_[ℓ] ℕ (H ℓ X) i x := by
  rw [theta, toModule_lof, LinearMap.smul_apply]

theorem roof_eq_pushTotal_comp_pullTotal {y : Y ⟶ Spec (.of Qb)} (a : Z ⟶ X) (b : Z ⟶ Y) (h₁ : integral h d y = Chow.integral h d y) (h₂ : integral h e (b ≫ y) = Chow.integral h e (b ≫ y)) :
    Chow.totalPushPull h e d y a b = pushTotal h e d y b ∘ₗ pullTotal ℓ a := by
  have p (i i' : ℕ) : Chow.push h e d y b i i' = push h e d y b i i' :=
    congrArg Classical.epsilon (funext fun G => by rw [Chow.IsPush, IsPush, h₁, h₂])
  refine Chow.Category.total_ext fun i x => ?_
  rw [LinearMap.comp_apply, pullTotal_lof, Chow.totalPushPull, pushTotal, toModule_lof, toModule_lof]
  by_cases s : 2 * e ≤ i + 2 * d
  · rw [if_pos s, if_pos s, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, p]
  · rw [if_neg s, if_neg s, LinearMap.zero_apply, LinearMap.zero_apply]

attribute [local irreducible] form pushTotal mul theta integral trace

theorem form_comm (f : X ⟶ Spec (.of Qb)) {j : ℕ} (w : H ℓ X j) (x : Total ℓ X) :
    form h d f (lof ℚ_[ℓ] ℕ (H ℓ X) j w) x = (-1) ^ j * form h d f x (lof ℚ_[ℓ] ℕ (H ℓ X) j w) := by
  refine ind (F := ℚ_[ℓ]) x (fun i x => ?_) fun a b ha hb => by rw [map_add, map_add, LinearMap.add_apply, ha, hb, mul_add]
  by_cases s : j + i = 2 * d
  · have s' : i + j = 2 * d := by omega
    rw [form_pos h f s, form_pos h f s', (st_cup ℓ).comm s s', map_smul, sign s, smul_eq_mul]
  · rw [form_neg h f s, form_neg h f (by omega), mul_zero]

theorem form_component (f : X ⟶ Spec (.of Qb)) {i j : ℕ} (s : i + j = 2 * d) (x : Total ℓ X) (w : H ℓ X j) :
    form h d f x (lof ℚ_[ℓ] ℕ (H ℓ X) j w) = integral h d f (adicCupProduct _ s (DirectSum.component ℚ_[ℓ] ℕ (H ℓ X) i x) w) := by
  refine ind (F := ℚ_[ℓ]) x (fun i' x => ?_) fun a b ha hb => by
    rw [map_add, LinearMap.add_apply, ha, hb, map_add, map_add, LinearMap.add_apply, map_add]
  by_cases t : i' = i
  · subst t
    rw [form_pos h f s, DirectSum.component.lof_self]
  · rw [form_neg h f (by omega), DirectSum.component.of, dif_neg t, map_zero, LinearMap.zero_apply, map_zero]

theorem form_mul (f : X ⟶ Spec (.of Qb)) {i k : ℕ} (v : H ℓ X k) (w : H ℓ X i) (x : Total ℓ X) :
    form h d f (lof ℚ_[ℓ] ℕ (H ℓ X) k v) (mul w x) = form h d f (lof ℚ_[ℓ] ℕ (H ℓ X) (k + i) (adicCupProduct _ rfl v w)) x := by
  refine ind (F := ℚ_[ℓ]) x (fun j x => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb]
  rw [mul_lof rfl]
  by_cases s : k + i + j = 2 * d
  · have s' : k + (i + j) = 2 * d := by omega
    rw [form_pos h f s, form_pos h f s', (st_cup ℓ).assoc rfl rfl s s']
  · rw [form_neg h f s, form_neg h f (by omega)]

theorem form_pull {z : Z ⟶ Spec (.of Qb)} {π : Y ⟶ Z} (t : ∀ x, integral h e (π ≫ z) (pull π _ x) = integral h e z x) (x w : Total ℓ Z) :
    form h e (π ≫ z) (pullTotal ℓ π x) (pullTotal ℓ π w) = form h e z x w := by
  refine ind (F := ℚ_[ℓ]) x (fun i x => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  refine ind (F := ℚ_[ℓ]) w (fun j w => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb]
  rw [pullTotal_lof, pullTotal_lof]
  by_cases s : i + j = 2 * e
  · rw [form_pos h _ s, form_pos h _ s, ← (st_cup ℓ).pull_cup, t]
  · rw [form_neg h _ s, form_neg h _ s]

theorem theta_push (y : Y ⟶ Spec (.of Qb)) (b : Z ⟶ Y) :
    (4 : ℚ_[ℓ]) ^ e • theta ℓ Y ∘ₗ pushTotal h e d y b = (4 : ℚ_[ℓ]) ^ d • pushTotal h e d y b ∘ₗ theta ℓ Z := by
  refine Chow.Category.total_ext fun i x => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, theta_lof, map_smul]
  by_cases s : 2 * e ≤ i + 2 * d
  · obtain ⟨i', t⟩ := Nat.exists_eq_add_of_le' s
    have four : (4 : ℚ_[ℓ]) = 2 ^ 2 := by norm_num
    rw [pushTotal_lof h y b t, theta_lof, smul_smul, smul_smul, four, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm (2 * e), add_comm (2 * d), t]
  · rw [pushTotal_neg h y b s, map_zero, smul_zero, smul_zero, smul_zero]

variable (per : St_Perfect) {y : Y ⟶ Spec (.of Qb)} (hy : IsSmoothProper d y)

include per hy

theorem nondeg {i j : ℕ} (s : i + j = 2 * d) (x : H ℓ Y i) (hx : ∀ w, integral h d y (adicCupProduct _ s x w) = 0) : x = 0 :=
  (per ℓ d Y y hy).2.2.2 i j s x fun w => by rw [trace_eq h, hx, zero_smul]

theorem existsUnique (b : Z ⟶ Y) {i i' : ℕ} (hi : i + 2 * d = i' + 2 * e) : ∃! G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i', IsPush h e d y b G := by
  obtain ⟨-, fin, top, -⟩ := per ℓ d Y y hy
  rcases Nat.lt_or_ge (2 * d) i' with lt | le
  · exact ⟨0, fun j hj => by omega, fun G _ => LinearMap.ext fun x => (top i' lt).elim _ _⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le le
  have key : ∀ (a c : ℕ) (hc : a + c = 2 * d), Function.Injective ((adicCupProduct (X := Y) _ hc).compr₂ (integral h d y)) := fun a c hc =>
    (injective_iff_map_eq_zero _).2 fun x hx => nondeg h per hy hc x fun w => LinearMap.congr_fun hx w
  have h₂ : i + j = 2 * e := by omega
  obtain ⟨G, hG⟩ := Chow.Push.exists_lift (key i' j hj.symm) (key j i' (by omega)) (((adicCupProduct (X := Z) _ h₂).compr₂ (integral h e (b ≫ y))).compl₂ (pull b j))
  refine ⟨G, fun j' h₁ _ x w => ?_, fun G' hG' => LinearMap.ext fun x => key i' j hj.symm ?_⟩
  · obtain rfl : j = j' := by omega
    exact LinearMap.congr_fun (hG x) w
  · rw [hG]
    exact LinearMap.ext fun w => hG' j hj.symm h₂ x w

theorem isPush_iff (b : Z ⟶ Y) {i i' : ℕ} (hi : i + 2 * d = i' + 2 * e) (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ Y i') : IsPush h e d y b G ↔ G = push h e d y b i i' := by
  have u := existsUnique h per hy b hi
  have spec : IsPush h e d y b (push h e d y b i i') := Classical.epsilon_spec u.exists
  exact ⟨fun hG => u.unique hG spec, fun hG => hG ▸ spec⟩

theorem left (x : Total ℓ Y) (hx : ∀ j w, form h d y x (lof ℚ_[ℓ] ℕ (H ℓ Y) j w) = 0) : x = 0 := by
  refine DirectSum.ext_component ℚ_[ℓ] fun i => ?_
  rcases Nat.lt_or_ge (2 * d) i with lt | le
  · exact ((per ℓ d Y y hy).2.2.1 i lt).elim _ _
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le le
  rw [map_zero]
  exact nondeg h per hy hj.symm _ fun w => by rw [← form_component, hx]

theorem right (x : Total ℓ Y) (hx : ∀ j w, form h d y (lof ℚ_[ℓ] ℕ (H ℓ Y) j w) x = 0) : x = 0 := by
  refine left h per hy x fun j w => ?_
  have := hx j w
  rw [form_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

theorem dual_ext {u v : Total ℓ X →ₗ[ℚ_[ℓ]] Total ℓ Y}
    (t : ∀ x j w, form h d y (lof ℚ_[ℓ] ℕ (H ℓ Y) j w) (u x) = form h d y (lof ℚ_[ℓ] ℕ (H ℓ Y) j w) (v x)) : u = v :=
  LinearMap.ext fun x => sub_eq_zero.1 (right h per hy _ fun j w => by rw [map_sub, t, sub_self])

theorem adjoint (b : Z ⟶ Y) (x : Total ℓ Z) (w : Total ℓ Y) : form h d y (pushTotal h e d y b x) w = form h e (b ≫ y) x (pullTotal ℓ b w) := by
  refine ind (F := ℚ_[ℓ]) x (fun i x => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  refine ind (F := ℚ_[ℓ]) w (fun j w => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb]
  rw [pullTotal_lof]
  by_cases s : 2 * e ≤ i + 2 * d
  · obtain ⟨i', t⟩ := Nat.exists_eq_add_of_le' s
    rw [pushTotal_lof h y b t]
    by_cases h₁ : i' + j = 2 * d
    · have h₂ : i + j = 2 * e := by omega
      rw [form_pos h _ h₁, form_pos h _ h₂]
      exact (isPush_iff h per hy b t _).2 rfl j h₁ h₂ x w
    · rw [form_neg h _ h₁, form_neg h _ (by omega)]
  · rw [pushTotal_neg h y b s, map_zero, LinearMap.zero_apply]
    by_cases h₂ : i + j = 2 * e
    · rw [((per ℓ d Y y hy).2.2.1 j (by omega)).elim w 0, map_zero, map_zero, map_zero]
    · rw [form_neg h _ h₂]

theorem adjoint' (b : Z ⟶ Y) (x : Total ℓ Z) (w : Total ℓ Y) : form h d y w (pushTotal h e d y b x) = form h e (b ≫ y) (pullTotal ℓ b w) x := by
  refine ind (F := ℚ_[ℓ]) w (fun j w => ?_) fun a b ha hb => by rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
  rw [form_comm, adjoint h per hy, pullTotal_lof, ← form_comm]

end Calculus

attribute [local irreducible] form pushTotal mul theta integral trace

open Calculus in
theorem calculus (geo : St_Geo) (tr : St_Trace) (per : St_Perfect) : St_Calc := fun ℓ _ h =>
  { integral := fun d _ z => trace_eq h d z
    chow := fun _ _ _ => chow h geo tr
    isPush := fun {d _ _ y} b hy => by
      refine ⟨fun i => ?_, fun _ _ _ => isPush_iff h per hy b⟩
      have p : push h d d y b i i = gysin ℓ d y b i := congrArg Classical.epsilon (funext fun G => propext (isGysin_iff h y b G).symm)
      exact ⟨p, fun G => by rw [isGysin_iff h, isPush_iff h per hy b rfl, p]⟩
    roof := fun a b hy hz => roof_eq_pushTotal_comp_pullTotal h a b (chow h geo tr (Chow.Duality.isPure hy)).2 (chow h geo tr hz).2
    perfect := fun {d X f} hf => by
      obtain ⟨-, fin, top, -⟩ := per ℓ d X f hf
      exact ⟨Chow.Category.finite_sum (H ℓ X) top, fun x hx => left h per hf x fun _ _ => hx _, fun x hx => right h per hf x fun _ _ => hx _⟩
    adjoint := fun _ _ _ _ b hy x w => ⟨adjoint h per hy b x w, adjoint' h per hy b x w⟩
    pull_id := fun _ => pullTotal_id
    pull_comp := pullTotal_comp
    push_comp := fun _ _ _ _ _ a b hx hy => dual_ext h per hx fun u j w => by
      rw [LinearMap.comp_apply, adjoint' h per hx, adjoint' h per hx, adjoint' h per hy, pullTotal_comp, LinearMap.comp_apply, Category.assoc]
    modification := fun π b hx hz hy hπ => dual_ext h per hx fun u j w => by
      rw [LinearMap.comp_apply, adjoint' h per hx, adjoint' h per hx, pullTotal_comp, LinearMap.comp_apply, Category.assoc, form_pull h (integral_pull h geo tr hz hy hπ)]
    push_id := fun hx => dual_ext h per hx fun u j w => by
      rw [adjoint' h per hx, pullTotal_id, LinearMap.id_apply, LinearMap.id_apply, Category.id_comp]
    mul_pull := fun b _ w => Chow.Category.total_ext fun j x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_lof rfl, pullTotal_lof, pullTotal_lof, mul_lof rfl, (st_cup ℓ).pull_cup]
    mul_push := fun _ _ _ _ b _ w hy => dual_ext h per hy fun u j v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, adjoint' h per hy, pullTotal_lof, form_mul, form_mul, adjoint' h per hy, pullTotal_lof, (st_cup ℓ).pull_cup]
    mul_one := fun {_ i} w => by
      rw [mul_lof (Nat.add_zero i), (st_cup ℓ).comm _ (Nat.zero_add i), (st_cup ℓ).one_cup, mul_zero, pow_zero, one_smul]
    theta_pull := fun b => Chow.Category.total_ext fun j x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, pullTotal_lof, theta_lof, theta_lof, map_smul, pullTotal_lof]
    theta_push := fun _ _ _ _ y b => theta_push h y b }

end MainClauses.ArithmeticGeometry.ProperChow
