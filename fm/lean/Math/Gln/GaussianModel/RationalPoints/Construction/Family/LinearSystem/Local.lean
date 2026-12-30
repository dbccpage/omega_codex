import Gln.GaussianModel.RationalPoints.Construction.Family.LinearSystem.Basic
import Gln.GaussianModel.RationalPoints.Construction.Family.GeneralPoints

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter
variable {k : Type} [Field k] [Ground k] {f g : M k → k} {u : M k} {c c' : k}

theorem RegularAt.cofinite_ne_zero (h : RegularAt f u) (z : f u ≠ 0) : ∀ᶠ p in cofinite, f p ≠ 0 :=
  let ⟨_, _, _, n, b⟩ := h; (b.eventually_ne_zero (mul_ne_zero n z)).mono fun _ => right_ne_zero_of_mul

namespace Roch

theorem isForm_pencil (a) : IsForm (X := M k) (.single () 1) (pen · a) := IsForm.pen (X := M k) () a
theorem form_coord (a) : IsForm (X := M k) (.single () 2) (coord · a) := IsForm.coord (X := M k) () a
theorem pencil_zero_eq_one (n : u ≠ 0) : pen u 0 = 1 := by cases u using M.cases <;> simp_all

def Lim (f : M k → k) (u : M k) (c : k) : Prop := ∃ g, RegularAt g u ∧ g u = c ∧ f =ᶠ[cofinite] g

theorem lim (h : RegularAt f u) : Lim f u (f u) := ⟨f, h, rfl, .rfl⟩

namespace Lim
theorem const (c : k) : Lim (fun _ => c) u c := lim (.const c)
theorem congr (h : Lim f u c) (e : ∀ᶠ p in cofinite, g p = f p) : Lim g u c := let ⟨r, a, b, c⟩ := h; ⟨r, a, b, .trans e c⟩
theorem cast (h : Lim f u c) (e : c = c') : Lim f u c' := e ▸ h

theorem add : Lim f u c → Lim g u c' → Lim (fun p => f p + g p) u (c + c')
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.add a', by rw [b, b'], c.add c'⟩
theorem sub : Lim f u c → Lim g u c' → Lim (fun p => f p - g p) u (c - c')
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.sub a', by rw [b, b'], c.sub c'⟩
theorem mul : Lim f u c → Lim g u c' → Lim (fun p => f p * g p) u (c * c')
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.mul a', by rw [b, b'], c.mul c'⟩
theorem inv : Lim f u c → c ≠ 0 → Lim (fun p => (f p)⁻¹) u c⁻¹
  | ⟨_, a, b, c⟩, n => ⟨_, a.inv (b ▸ n), by rw [b], c.inv⟩
theorem pow : Lim f u c → ∀ n : ℕ, Lim (fun p => f p ^ n) u (c ^ n)
  | ⟨_, a, b, c⟩, n => ⟨_, a.pow n, by rw [b], c.fun_comp (· ^ n)⟩
theorem div (h : Lim f u c) (h' : Lim g u c') (n : c' ≠ 0) : Lim (fun p => f p / g p) u (c / c') := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv n)

theorem ne_zero : Lim f u c → c ≠ 0 → ∀ᶠ p in cofinite, f p ≠ 0
  | ⟨_, a, b, c⟩, n => by filter_upwards [a.cofinite_ne_zero (b ▸ n), c] with p n e using e ▸ n

theorem unique (h : Lim f u c) (h' : Lim f u c') : c = c' :=
  by_contra fun n => by simpa using ((h.sub h').ne_zero (sub_ne_zero.2 n)).exists

theorem comp {v} (h : Lim f u c) (φ : M k → M k) (e : φ v = u) (i : φ.Injective) (m : Morphism φ := by fun_prop) : Lim (fun p => f (φ p)) v c := by
  subst e; exact let ⟨_, a, b, c⟩ := h; ⟨_, a.comp m, b, c.comp_tendsto i.tendsto_cofinite⟩

theorem eventually (h : Lim f u c) : ∀ᶠ p in cofinite, Lim f p (f p) := by
  obtain ⟨g, ⟨d, b, a, n, a'⟩, -, e⟩ := h
  filter_upwards [a.eventually_ne_zero n, e] with p n q using ⟨g, ⟨d, b, a, n, a'⟩, q.symm, e⟩

theorem regularAt (h : Lim f u (f u)) : RegularAt f u := by
  obtain ⟨g, ⟨d, b, a, n, a'⟩, v, e⟩ := h
  have := (eventually_cofinite.1 e).fintype
  choose m d' z F _ using fun q : {q | ¬f q = g q} => Morphism.exists_forms (φ := fun p : M k => p - q.1) (by fun_prop) u (isForm_pencil 0) (isForm_pencil 0)
  have P := IsForm.prod (s := .univ) fun q _ => F q
  refine ⟨_, _, P.mul a, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun q _ => ?_) n, (P.mul a').congr fun p => ?_⟩
  · simp [z, pencil_zero_eq_one (sub_ne_zero.2 fun e : u = q.1 => q.2 (e ▸ v.symm))]
  · by_cases q : f p = g p
    · rw [q, mul_assoc]
    · rw [Finset.prod_eq_zero (Finset.mem_univ ⟨p, q⟩) (by simp)]; simp
end Lim

def unif (p : M k) : k := coord p 3 / coord p 2

def invXCoord (p : M k) : k := pen p 0 / pen p 1

theorem lim_unif : Lim unif (0 : M k) 0 := (lim (.of_forms (form_coord 3) (form_coord 2) (by simp))).cast (by simp)
theorem lim_invXCoord : Lim invXCoord (0 : M k) 0 := (lim (.of_forms (isForm_pencil 0) (isForm_pencil 1) (by simp))).cast (by simp)
theorem lim_unif_sub (u : M k) : Lim (fun p => unif (p - u)) u 0 := lim_unif.comp _ (sub_self u) sub_left_injective
@[simp] theorem unif_neg (p : M k) : unif (-p) = -unif p := by simp [unif, M.coord_neg, neg_div]

theorem eventually_mk {P : M k → Prop} (a : k) (H : ∀ x y h, x ≠ a → x ≠ 0 → y ≠ 0 → P (.mk x y h)) : ∀ᶠ p in cofinite, P p := by
  have e (a : k) : ∀ᶠ p : M k in cofinite, pen p 1 - a * pen p 0 ≠ 0 := ((isForm_pencil 1).sub ((isForm_pencil 0).const_mul a)).eventually_ne_zero (p := 0) (by simp)
  filter_upwards [e a, e 0, e 1, e (-1), eventually_cofinite_ne 0] with p
  cases p using M.cases with
  | zero => simp
  | mk x y h => simp; intro a b c d; apply H <;> clear H e <;> grind

theorem unif_ne_zero : ∀ᶠ p : M k in cofinite, unif p ≠ 0 := eventually_mk 0 fun x y _ _ a b => by simp [unif, a, b]
theorem unif_sub_ne_zero (u : M k) : ∀ᶠ p : M k in cofinite, unif (p - u) ≠ 0 := sub_left_injective.tendsto_cofinite.eventually unif_ne_zero

theorem lim_invXCoord_div_unif_sq : Lim (fun p : M k => invXCoord p / unif p ^ 2) 0 1 :=
  ((((Lim.const 1).sub (lim_invXCoord.pow 2)).inv (by simp)).cast (by simp)).congr <| eventually_mk 0 fun x y h _ a b => by
    simp [invXCoord, unif]; rw [← inv_div, inv_inj]; field_simp; grind

theorem lim_form {d} (h : IsForm d f) : Lim (fun p => f p / pen p 1 ^ d ()) 0 (f 0) :=
  (lim (.of_forms h (((isForm_pencil 1).pow (d ())).cast (by ext ⟨⟩; simp)) (by simp))).cast (by simp)

theorem lim_form_sub {d} (h : IsForm d f) : ∃ c, Lim (fun p => (f p / pen p 1 ^ d () - f 0) / unif p) 0 c := by
  induction h with
  | const c => exact ⟨0, by simpa using .const 0⟩
  | zero => exact ⟨0, by simpa using .const 0⟩
  | pen j a =>
    cases j; fin_cases a
    · exact ⟨_, (lim_invXCoord_div_unif_sq.mul lim_unif).congr (unif_ne_zero.mono fun p n => by simp [invXCoord]; field_simp)⟩
    · exact ⟨_, (Lim.const 0).congr (eventually_mk 0 fun x y _ _ a _ => by simp [a])⟩
  | y j => cases j; exact ⟨_, (Lim.const 1).congr (eventually_mk 0 fun x y _ _ a b => by simp [unif, a, b])⟩
  | add _ _ a b => exact ⟨_, (a.choose_spec.add b.choose_spec).congr (.of_forall fun p => by ring)⟩
  | @mul _ _ f g _ h a b =>
    exact ⟨_, ((a.choose_spec.mul (lim_form h)).add ((Lim.const (f 0)).mul b.choose_spec)).congr (.of_forall fun p => by rw [Finsupp.add_apply]; ring)⟩

theorem Lim.div_unif (h : Lim f u 0) : ∃ c, Lim (fun p => f p / unif (p - u)) u c := by
  obtain ⟨g, ⟨d, b, a, n, a'⟩, v, e⟩ := h.comp (· + u) (zero_add u) (add_left_injective u)
  obtain ⟨c, l⟩ := lim_form_sub a'
  have : Lim (fun p => f (p + u) / unif p) 0 _ := (l.div (lim_form a) n).congr <| by
    filter_upwards [e, (lim_form a).ne_zero n] with p e n
    obtain ⟨n, n'⟩ := div_ne_zero_iff.1 n
    rw [e, v]; field_simp; simp
  exact ⟨_, by simpa using this.comp (· - u) (sub_self u) sub_left_injective⟩

theorem lim_x : Lim (fun p : M k => pen p 1 * unif p ^ 2) 0 1 :=
  ((lim_invXCoord_div_unif_sq.inv one_ne_zero).cast inv_one).congr (eventually_mk 0 fun _ _ _ _ _ _ => by simp [invXCoord, mul_comm])

theorem lim_affine {d} (h : IsForm d f) (n : u ≠ 0) : Lim f u (f u) :=
  ((lim (.of_forms h (((isForm_pencil 0).pow (d ())).cast (by ext ⟨⟩; simp)) (by simp [pencil_zero_eq_one n]))).cast (by simp [pencil_zero_eq_one n])).congr
    ((eventually_cofinite_ne 0).mono fun p n => by simp [pencil_zero_eq_one n])

theorem two_smul_mk {x y : k} (h) : 2 • M.mk x y h = 0 ↔ y = 0 := by
  have := Ground.two_ne (k := k)
  rw [two_smul, ← neg_eq_iff_add_eq_zero]; simp; grind

open Classical in
theorem lim_x_sub (n : u ≠ 0) : ∃ c ≠ 0, Lim (fun p => (pen p 1 - pen u 1) / unif (p - u) ^ (if 2 • u = 0 then 2 else 1)) u c := by
  suffices ∃ c ≠ 0, Lim (fun p => (pen (p + u) 1 - pen u 1) / unif p ^ (if 2 • u = 0 then 2 else 1)) 0 c from
    this.imp fun c h => ⟨h.1, by simpa only [sub_add_cancel] using h.2.comp (· - u) (sub_self u) sub_left_injective⟩
  cases u using M.cases with | zero => simp at n | mk a b h => ?_
  have t := Ground.two_ne (k := k)
  have e : ∀ᶠ p : M k in cofinite, pen (p + .mk a b h) 1 - a = (invXCoord p * (3 * a ^ 2 - 1 - (a + a ^ 3) * invXCoord p) - 2 * b * unif p) / (1 - a * invXCoord p) ^ 2 :=
    eventually_mk a fun x y h' n z _ => by
      obtain ⟨e, -⟩ | ⟨l, e, e'⟩ := M.exists_slope h' h
      · exact (n e.symm).elim
      have := sub_ne_zero.2 n
      rw [M.mk_add_mk h' h l e e']; simp [invXCoord, unif]; field_simp
      linear_combination (-(y - b + l * (x - a))) * e + h + h'
  have A := lim_invXCoord_div_unif_sq.mul ((Lim.const (3 * a ^ 2 - 1)).sub ((Lim.const (a + a ^ 3)).mul lim_invXCoord))
  have B := ((Lim.const 1).sub ((Lim.const a).mul lim_invXCoord)).pow 2
  rw [two_smul_mk]; split_ifs with z
  · refine ⟨_, ?_, (A.div B (by simp)).congr ?_⟩
    · clear A B e n; grind
    filter_upwards [e] with p e; simp [e]; rw [z]; ring
  · refine ⟨_, ?_, (((A.mul lim_unif).sub (.const (2 * b))).div B (by simp)).congr ?_⟩
    · simp [t, z]
    filter_upwards [e, unif_ne_zero] with p e n; simp [e]; field_simp

end Roch
end GaussianFoundations.Points.Construction
