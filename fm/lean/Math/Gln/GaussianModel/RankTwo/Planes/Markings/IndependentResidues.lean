import Gln.GaussianModel.RankTwo.Planes.Markings.BinaryDigitChart
import Gln.GaussianModel.RankTwo.Planes.Markings.FlagGrading

noncomputable section
namespace RankTwoForms.Planes.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Readings.Values Finset Real Function
open Maass.Legs.Patterns (tail)
variable {L : Lin} [World L] (R : SitedCharts L 2 ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] {T : ℕ} {s : ℝ} {q : (ℕ → Fin 2) → ZMod (2 ^ T)}

def mark (t : ℝ) (q : (ℕ → Fin 2) → ZMod (2 ^ T)) (g : (ℕ → Fin 2) → κ → ZMod (2 ^ T)) : L.Sub Unit := R.flag (fun x => (q x, g x)) (t * √T)

theorem splits (τ : Aut L) (c d : κ → ℝ) (t b) : Splits ((τ • std R c) t) ((τ • std R (-c)).above (-t)) ((τ • std R d) b) := by
  have o : τ • std R c + τ • std R (-c) = 0 := by rw [← aut_add, Additive.add_neg (std_add R), aut_zero]
  exact ⟨(isCompl_above o t).disjoint, (split_of_pair o (by simp [pair_std]) t b).le⟩

theorem Shows.shear {γ} {k : _ → κ → ZMod (2 ^ T)} (h : Shows γ k) (s : Samples k) (e : κ) (b : κ → ZMod (2 ^ T)) (t u v) :
    (R.gate γ⁻¹ • std R fun i : κ × Fin T => T - i.2) t ⊓ (R.flag (fun x => k x e + 2 * b ⬝ᵥ k x) u ⊔ R.flag k v) ≤
      (R.gate γ⁻¹ • std R (fun i : κ × Fin T => T - i.2) + R.gate γ⁻¹ • std R fun i : κ × Fin T => if i.1 = e then 1 else 0) (t + u) ⊔ R.flag k v := by
  let A (z : κ → ZMod (2 ^ T)) := update z e (z e + 2 * b ⬝ᵥ z)
  have sub z w r : A z r - A w r = A (z - w) r := by by_cases h : r = e <;> simp [A, h]; ring
  have key (m : κ → ℕ) (l : ∀ r, m e ≤ m r + 1) z : (∀ r, 2 ^ m r ∣ A z r) ↔ ∀ r, 2 ^ m r ∣ z r := by
    rw [forall_update_iff z fun r a => 2 ^ m r ∣ a, ← and_forall_ne (p := fun r => 2 ^ m r ∣ z r) e]
    refine and_congr_left fun h => ?_
    rw [dotProduct, ← add_sum_erase _ _ (mem_univ e), mul_add, ← add_assoc, mul_sum, dvd_add_left (dvd_sum fun r n => (pow_dvd_pow 2 (l r)).trans
      (pow_succ' (2 : ZMod (2 ^ T)) _ ▸ mul_dvd_mul_left 2 ((h r (ne_of_mem_erase n)).mul_left _))), ← mul_assoc, ← one_add_mul]
    exact (IsNilpotent.isUnit_one_add ⟨T, by rw [mul_pow, two_pow_eq le_rfl, zero_mul]⟩).dvd_mul_left
  have inj : Injective A := fun z w h => by
    simpa [two_pow_eq le_rfl, sub_eq_zero, funext_iff] using (key (fun _ => T) (by simp) (z - w)).1 (by simp [← sub, h])
  obtain ⟨γ', h'⟩ := exists_shows (k := fun x => A (k x)) (s.comp (.equiv (.ofBijective A inj.bijective_of_finite)))
  have ramp (d : κ → ℕ) (l : d e ≤ 1) := h'.gate_inv_smul_std_eq R h d fun n x y => by simp only [sub]; exact key _ (by lia) _
  have a := ramp 0 zero_le_one; have c := ramp (fun r => if r = e then 1 else 0) (by simp)
  simp only [Pi.zero_apply, Nat.cast_zero, add_zero, Nat.cast_ite, Nat.cast_one] at a c
  rw [← aut_add, ← std_add, ← a, h'.flag_eq R (f := fun x => k x e + _) (· = e) (by simp [A]),
    h'.flag_eq R (f := k) (fun _ => True) (by simp [← funext_iff, inj.eq_iff])]
  refine ((splits ..).inf_sup (splits ..)).trans (sup_le_sup_right ((inf_le_add _ _ le_rfl).trans_eq ?_) _)
  rw [← aut_add, ← std_add]; exact congrArg (· (t + u)) c

theorem step_one (p : 0 < T) {β t : ℝ} (l : t < (Fintype.card κ + 1) * β) {g : _ → κ → ZMod (2 ^ T)} (S : Samples fun x : ℕ → Fin 2 => (q x, g x))
    {α ι : Type} [Finite ι] (c : α → κ → ℤ) (X : Finset α) (F : α → L.Map ι Unit) (o : ∀ a, On ∅ (F a).graph) :
    rk (sol F X fun a => mark R β (fun x => q x + ∑ i, c a i • g x i) (fun _ => ![]) ⊔ mark R t q g) ≤ rk (mark R t q g) * Nat.card ι +
      ∑ e : κ → ZMod 2, rk (sol F {a ∈ X | ∀ i, (c a i : ZMod 2) = e i} fun _ => (⊥ : L.Sub Unit)) := by
  let k : ZMod (2 ^ T) × (κ → ZMod (2 ^ T)) ≃ (Option κ → ZMod (2 ^ T)) := ⟨fun z r => z.1 + r.elim 0 z.2,
    fun z => (z none, (z <| some ·) - fun _ => z none), fun z => by simp [Prod.ext_iff, funext_iff], fun z => by simp [funext_iff, Option.forall]⟩
  replace S := S.comp (.equiv k)
  obtain ⟨γ, h⟩ := exists_shows S
  have shear := h.shear R S
  have all := h.flag_eq R (f := fun x => (q x, g x)) (fun _ => True) (by simp [← funext_iff])
  rw [h.flag_eq R (fun _ => True) fun x y => funext_iff.trans (by simp only [true_imp_iff])] at shear
  simp only [mark, all]
  generalize R.gate γ⁻¹ = τ at shear
  let ρ := τ • std R fun i : Option κ × Fin T => T - i.2
  let u := t / (Fintype.card κ + 1)
  have gap : 0 < β - u := sub_pos.2 ((div_lt_iff₀' (by positivity)).2 l)
  let Y e := (τ • std R fun i : Option κ × Fin T => if i.1 = e then 1 else 0) (u * √T)
  set E := (τ • std R fun _ : Option κ × Fin T => if True then 1 else 0) (t * √T)
  let r (e : Option κ) (i : κ) : ℤ := if e = some i then 1 else 0
  have slab e t : ∀ a ∈ ({a ∈ X | ∀ i, (c a i : ZMod 2) = r e i} : Finset _), ρ t ⊓
      (mark R β (fun x => q x + ∑ i, c a i • g x i) (fun _ => ![]) ⊔ E) ≤ ρ (t + (β - u) * √T) ⊔ (E ⊔ Y e) := fun a m => by
    choose b hb using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 ((mem_filter.1 m).2 i).symm
    rw [sup_comm E, ← sup_assoc]
    refine le_of_eq_of_le ?_ ((shear e (·.elim (-∑ i, b i) (b ·)) t (β * √T) _).trans (sup_le_sup_right (add_le_sup _ _ (by linarith)) E))
    rw [mark]; congr 3
    have k x : q x + ∑ i, c a i • g x i = k (q x, g x) e + 2 * (·.elim (-∑ i, b i : ZMod (2 ^ T)) (b ·)) ⬝ᵥ k (q x, g x) := by
      cases e <;> simp [fun i => eq_add_of_sub_eq (hb i), r, k, dotProduct, add_mul, mul_add, sum_add_distrib, mul_assoc, ← mul_sum, ← sum_mul] <;> ring
    exact R.flag_congr fun x y => by simp only [k, Prod.mk.injEq, and_true]
  have sum {s : Finset _} (n : s.Nonempty) : s.inf Y ≤ (τ • std R fun i : Option κ × Fin T => if i.1 ∈ s then 1 else 0) (#s * u * √T) := by
    induction n using Nonempty.cons_induction with
    | singleton e => simp [Y]
    | cons e s n _ h =>
      grw [inf_cons, h]
      refine (inf_le_add _ _ (c := #(cons e s n) * u * √T) (by rw [card_cons]; push_cast; linarith)).trans_eq ?_
      rw [← aut_add, ← std_add]; congr 3; ext i; by_cases h : i.1 = e <;> simp [h, n]
  refine (rk_le_graded F o (V := E) (by positivity) (fun _ => inf_mono (filter_subset ..)) slab fun t => ?_).trans (add_le_add le_rfl ?_)
  · have k e : Splits (ρ t) _ (E ⊔ Y e) := (splits ..).sup (splits ..)
    refine (Splits.distrib k).trans (sup_le_sup_left ((Splits.distrib fun _ => splits ..).trans (sup_le le_rfl ((sum univ_nonempty).trans_eq ?_))) _)
    simp only [mem_univ, card_univ, Fintype.card_option, Nat.cast_succ, u, E, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero (R := ℝ) _)]
  · refine sum_le_sum_of_injOn (fun e i => (r e i : ZMod 2)) (fun e _ f _ h => Option.ext fun i => ?_) (subset_univ _) (fun _ _ => le_rfl) (by simp)
    have := congrFun h i; simp only [r] at this; split_ifs at this <;> first | tauto | simp at this

variable (T) in
def event (c : κ → ℝ) (t : ℝ) : L.Sub Unit := std R (fun i : κ × Fin T => c i.1) (t * √T)

theorem event_add {u : ℝ} (p : 0 < u) (c d : κ → ℝ) (b t) : event R T c b ⊓ event R T d t ≤ event R T (u • c + d) (u * b + t) ∧
    event R T (u • c + d) (u * b + t) ≤ event R T c b ⊔ event R T d t := by
  have e : event R T (u • c + d) (u * b + t) = (u • std R (fun i : κ × Fin T => c i.1) + std R fun i : κ × Fin T => d i.1) (u * b * √T + t * √T) := by
    rw [← std_smul R _ p.le, ← std_add, ← add_mul]; rfl
  have f : event R T c b = (u • std R fun i : κ × Fin T => c i.1) (u * b * √T) := by rw [Flag.smul_apply _ p, event]; congr 1; field_simp
  rw [e, f]; exact ⟨inf_le_add _ _ le_rfl, add_le_sup _ _ le_rfl⟩

theorem exc_smul_event_le_rk {u : ℝ} (p : 0 < u) (τ : Aut L) (c d : κ → ℝ) (b t) :
    exc (τ • event R T d t) (τ • event R T c b) ≤ rk (event R T (d - u • c) (t - u * b)) := by
  have l := (event_add R (T := T) p c (d - u • c) b (t - u * b)).2
  rw [add_sub_cancel, add_sub_cancel, ← Aut.smul_le_smul τ, Aut.smul_sup] at l
  refine (excess_mono₃ l le_rfl).trans ?_
  grw [excess_sup_le₂, excess_self₃, zero_add, excess_le_rk₂, Aut.rk_smul]

theorem exists_events {g : _ → κ → ZMod (2 ^ T)} (S : Samples fun x : ℕ → Fin 2 => (q x, g x)) : ∃ τ : Aut L, ∀ {ι : Type} [Fintype ι] (e : ι → κ) t,
    (mark R t q fun x i => g x (e i)) = τ • event R T (fun r : Option κ => if ∀ a ∈ r, ∃ i, e i = a then 1 else 0) t := by
  obtain ⟨γ, h⟩ := exists_shows (S.comp (.equiv (Equiv.piOptionEquivProd (β := fun _ => ZMod (2 ^ T))).symm))
  refine ⟨R.gate γ⁻¹, fun e t => ?_⟩
  rw [mark, h.flag_eq R (∀ a ∈ ·, ∃ i, e i = a) (by simp [Option.forall, funext_iff]), Aut.smul_apply, event]

variable (p : 0 < T) (ps : 0 < s) {M d : ℝ}
include p ps

theorem rk_event_le {c : κ → ℝ} {t} (a v : ℝ) (e : t = a * s) (f : ∑ r, c r ^ 2 = v) (h : 0 ≤ a ∧ 0 < v ∧ M ≤ 2 * a - v) :
    rk (event R T c t) ≤ exp (-(M * s ^ 2 / 2)) := by
  obtain ⟨pa, pv, h⟩ := h
  replace h : M ≤ a ^ 2 / v := h.trans ((le_div_iff₀ pv).2 (by linarith [sq_nonneg (a - v)]))
  grw [event, rk_std R _ (v := v * T) (by positivity) (by simp [← f, Fintype.sum_prod_type, ← mul_sum, mul_comm _ (T : ℝ)]), sqrt_mul pv.le,
    mul_div_mul_right _ _ (by positivity), e, tail_le (by positivity), div_pow, sq_sqrt pv.le]
  gcongr 1; linear_combination s ^ 2 / 2 * h

variable (card : Fintype.card κ = M - 1) (hd : M * d = 1 / 100) (small : d ∈ Set.Ioc 0 (1 / 100))
include card hd small

theorem step_two {g : _ → κ → _} (S : Samples fun x => (q x, g x)) :
    exc (mark R (M * s) q g) (mark R ((1 - d) * s) q fun _ => ![]) ≤ exp (-((M + d ^ 2) * s ^ 2 / 2)) := by
  obtain ⟨τ, e⟩ := exists_events R S
  refine le_of_eq_of_le (congrArg₂ _ (e id _) ((congrArg _ (Subsingleton.elim ..)).trans (e ![] _))) ((exc_smul_event_le_rk R small.1 ..).trans ?_)
  exact rk_event_le R p ps (M - d * (1 - d)) (M - 2 * d + d ^ 2) (by ring) (by simp [card]; ring) (by obtain ⟨_, _⟩ := small; and_intros <;> nlinarith)

theorem step_three {g : _ → κ → _} (S : Samples fun x => (q x, g x)) (j) :
    exc (mark R ((M - 1 / 50) * s) q g) (mark R (3 / 2 * s) q fun x (_ : Unit) => g x j) ≤ exp (-((M + d ^ 2) * s ^ 2 / 2)) := by
  obtain ⟨τ, e⟩ := exists_events R S
  refine le_of_eq_of_le (congrArg₂ _ (e id _) (e ..)) ((exc_smul_event_le_rk R (u := 1 / 4) (by simp) ..).trans ?_)
  exact rk_event_le R p ps (M - 1 / 50 - 3 / 8) (M - 7 / 8) (by ring) (by simp [sub_sq, sum_add_distrib, card]; ring)
    (by obtain ⟨_, _⟩ := small; and_intros <;> nlinarith)

theorem step_four {g : _ → Option κ → _} (S : Samples fun x => (q x, g x)) :
    rk ((mark R ((M - 1 / 50) * s) q fun x i => g x (some i)) ⊓ mark R (3 / 2 * s) q fun x (_ : Unit) => g x none) ≤ exp (-((M + d ^ 2) * s ^ 2 / 2)) := by
  obtain ⟨τ, e⟩ := exists_events R S
  grw [e, e, ← Aut.smul_inf, Aut.rk_smul, inf_comm, (event_add R (u := 1 / 4) (by simp) ..).1]
  exact rk_event_le R p ps (M - 1 / 50 + 3 / 8) (M + 5 / 8) (by ring) (by simp [card]; ring) (by obtain ⟨_, _⟩ := small; and_intros <;> nlinarith)

end RankTwoForms.Planes.Marks
