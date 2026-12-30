import Gln.GaussianModel.TensorProducts.LocalCalculus.SmallHeights
import Gln.GaussianModel.TensorProducts.LocalCalculus.Evaluation
import Gln.GaussianModel.TensorProducts.LocalCalculus.Translation
import Gln.GaussianModel.TensorProducts.LocalCalculus.Substitution

noncomputable section
namespace GaussianTensorProducts.Values
open Grand.Limit Finset Theory

section
variable {P : Type} [Divisors P] {U V : P → ℝ} {X : Loc P}

theorem eval_shift (h : Step X) (u : 0 ≤ U) (v : 0 ≤ V) : eval V (Loc.shift U X) = eval (fun p => U p + V p) X - eval U X := by
  replace u (p) : 0 ≤ U p := u p
  replace v (p) : 0 ≤ V p := v p
  refine h.terms (fun w η => ?_) (fun W w η => ?_) fun _ _ a b => by simp only [map_add, a, b]; ring
  all_goals
    simp only [map_mul (Loc.shift U), Loc.shift_cut, Loc.shift_label, Loc.shift_poly, eval_cut_mul, eval_term, ← sub_mul, ← map_sub]
    congr 2 with p
    rw [Pi.sub_apply, ← mul_sub, ← Complex.ofReal_sub]; congr 2; have := u p; have := v p; grind

theorem eval_scale (h : Step X) (c : ℝ) : eval (fun p => big c * V p) ((Change.scale c).loc X) = (big c : ℂ) • eval V X := by
  have key (V w η) : eval (fun p : P => big c * V p) ((Change.scale c).loc (lab w * poly η)) = (big c : ℂ) • eval V (lab w * poly η) := by
    rw [show (Change.scale c).loc (lab w * poly η) = lab w * poly η from rfl, eval_term, eval_term, ← smul_mul_assoc, ← map_smul]
    congr 2 with p
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Complex.ofReal_mul, mul_max_of_nonneg _ _ (big_pos c).le, mul_zero]
  refine h.terms (key V) (fun W w η => ?_) fun _ _ a b => by simp only [map_add, a, b, smul_add]
  rw [map_mul, (Change.scale c).loc_cut' _, eval_cut_mul, eval_cut_mul, ← key]
  simp only [mul_min_of_nonneg _ _ (big_pos c).le]; rfl

theorem eval_conj (h : Step X) : eval V (Loc.conj X) = star (eval V X) := by
  have of (w : P → ℂ) : star (complexFunctionClass w) = complexFunctionClass (star w) := by simp [complexClass_apply, cl_neg]
  have lift (η : Poly P) : star (Poly.lift complexFunctionClass η) = Poly.lift complexFunctionClass η.conj := by
    induction η using Poly.induction with
    | const c => simp [← algebraMap_star_comm]
    | _ => simp [*]
  have key (V w η) : eval V (Loc.conj (P := P) (lab w * poly η)) = star (eval V (lab w * poly η)) := by
    rw [map_mul, Loc.conj_label, show Loc.conj (poly η) = poly η.conj from rfl, eval_term, eval_term, star_mul', of, lift]
    simp [Pi.star_def]
  exact h.terms (key V) (fun W w η => by rw [map_mul, Loc.conj_cut, eval_cut_mul, eval_cut_mul, key]) fun _ _ a b => by simp only [map_add, a, b, star_add]

theorem eval_pull (h : Step X) {f : P → P} (m : IsMap f) : eval (fun p => V (f p)) (Loc.pull f X) = m.pull (eval V X) := by
  have of (w : P → ℂ) : m.pull (complexFunctionClass w) = complexFunctionClass (LinearMap.funLeft ℂ ℂ f w) := by simp [complexClass_apply]
  have lift (η : Poly P) : m.pull (Poly.lift complexFunctionClass η) = Poly.lift complexFunctionClass (Poly.lift (Poly.of ∘ₗ LinearMap.funLeft ℂ ℂ f) η) := by
    induction η using Poly.induction <;> simp [*]
  have key (V : P → ℝ) (w η) : eval (fun p => V (f p)) (Loc.pull f (lab w * poly η)) = m.pull (eval V (lab w * poly η)) := by
    rw [map_mul, Loc.pull_label₂, Loc.pull_poly, eval_term, eval_term, map_mul, of, lift]; rfl
  exact h.terms (key V) (fun W w η => by rw [map_mul, Loc.pull_cut, eval_cut_mul, eval_cut_mul, ← key]) fun _ _ a b => by simp only [map_add, a, b]

def ev (V : P → ℝ) : Loc P →ₗ[ℂ] Cls P := eval V - eval fun p => -V p

theorem ev_apply : ev V X = eval V X - eval (fun p => -V p) X := rfl
theorem ev_parts : ev V X = eval (fun p => max (V p) 0) X - eval (fun p => max (-V p) 0) X := by rw [eval_posPart, eval_posPart, ev_apply]
@[simp] theorem ev_zero : ev (fun _ => 0) X = 0 := by simp [ev_apply]
theorem ev_nonneg (z : ∀ p, 0 ≤ V p) : ev V X = eval V X := by simp [ev_parts, z]

theorem exists_telescope {A M N : Type} [AddCommMonoid M] [AddCommGroup N] (f : M → N) (v : A → M) (s : Finset A) :
    ∃ t : A → Finset A, (∀ a, t a ⊆ s) ∧ ∑ a ∈ s, (f (∑ b ∈ t a, v b + v a) - f (∑ b ∈ t a, v b)) = f (∑ a ∈ s, v a) - f 0 := by
  classical
  induction s using cons_induction with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | cons a s no ih =>
    obtain ⟨t, l, e⟩ := ih
    refine ⟨Function.update t a s, by grind, ?_⟩
    rw [sum_cons, sum_cons, sum_congr (Eq.refl s) fun b m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m no)], e]
    simp [add_comm (v a)]

end

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ : Type} {R c : ι → ℝ} {𝒯 : Theory R P} {X Y Z : ι → Loc P} {B U V V' W ϑ : ι → P → ℝ}
  {G : ι → Set P} {A : ι → Type} {s : ∀ i, Finset (A i)}

theorem scale_test (h : 𝒯.IsTest ϑ X) (b : Bounded R c) : (𝒯.IsTest (fun i p => big (c i) * ϑ i p) fun i => (Change.scale (c i)).loc (X i)) ∧
    𝒯.Null fun i => cut (ϑ i) * (X i - (Change.scale (c i)).loc (X i)) := by
  refine ⟨h.carry (carries_scale b), (h.move (carries_scale b)).neg.congr fun i => ?_⟩
  have : (Change.scale (c i)).loc (cut (ϑ i)) * cut (ϑ i) = cut (ϑ i) := by
    ext p s
    by_cases l : s < ϑ i p
    · simp [cut, l, Change.loc_apply, show ((Change.scale (c i)).height p s : ℝ) < ϑ i ((Change.scale (c i)).place p) from
        (div_le_self s.2 (one_le_big _)).trans_lt l]
    simp [cut, l]
  rw [this]; change -(_ * ((Change.scale (c i)).loc (X i) - X i)) = _; ring

theorem solid_cut (h : Normed R U) : (all R G).Solid fun i => cut (U i) :=
  have a := h.max (.const .zero)
  (Solid.cut (actual a) (good a).size (by simp)).congr fun i => by ext p s; simp [cut, s.2.not_gt]

theorem solid_shift (h : (all R G).Solid X) (u : Normed R U) : (all R G).Solid fun i => Loc.shift (U i) (X i) := by
  refine h.induction (M := fun R X => ∀ G U, Normed R U → (all R G).Solid fun i => Loc.shift (U i) (X i)) ?_ ?_ ?_ ?_ ?_ ?_ G U u <;>
    simp only [map_one, map_smul, map_mul, map_add, map_sum, Loc.shift_cut, Loc.shift_divisor]
  exacts [fun _ _ _ => .one, fun m b G U u => (m G U u).smul b, fun m _ v G U u => (m G U u).mul (.dv (actual v)),
    fun m v G U u => (solid_cut ((v.sub (u.max (.const .zero))).max (.const .zero))).mul (m G U u), fun m k G U u => (m G U u).add (k G U u),
    fun b m G U u => .sum_finset b (m _ _ (u.comp Sigma.fst))]

theorem solid_scale (h : (all R G).Solid X) (b : Bounded R c) : (all R G).Solid fun i => (Change.scale (c i)).loc (X i) := by
  refine h.induction (M := fun R X => ∀ G (c : _ → ℝ), Bounded R c → (all R G).Solid fun i => (Change.scale (c i)).loc (X i)) ?_ ?_ ?_ ?_ ?_ ?_ G c b <;>
    simp only [map_one, map_mul, map_add, map_sum, fun c U => (Change.scale (P := P) c).loc_cut' U]
  exacts [fun _ _ _ => .one, fun m b G c u => (m G c u).smul b, fun m _ v G c u => (m G c u).mul (.dv (actual v)),
    fun m v G c u => (solid_cut (v.const_mul u.big)).mul (m G c u), fun m k G c u => (m G c u).add (k G c u),
    fun b m G c u => .sum_finset b (m _ _ (u.comp Sigma.fst))]

theorem test_near (h : 𝒯.IsTest ϑ X) (x : 𝒯.Tame X) (u : 𝒯.Slim U) (e : 𝒯.Near U ϑ) : 𝒯.IsTest U X :=
  have d := Null.layer u h.slim e
  ⟨u, h.step, (Tame.cut u).mul x, by
    convert (h.hidden.add ((Null₂.left (d.mul x) (.cut u)).add (.right h.tame d))).add ((Null₂.left d.neg ((Tame.cut u).mul x)).add (.right (.cut h.slim) (d.mul x).neg)) using 2
    simp only [Loc.tensor_eq, map_mul, map_sub, map_neg]; ring⟩

theorem exists_presentation_up_to_bounded_multiple (h : (all R G).IsTest ϑ X) (u : (all R G).Slim U) (l : (all R G).Below U ϑ) :
    ∃ Y, (all R G).Solid Y ∧ (all R G).IsTest U Y ∧ Void R G (fun i => X i - Y i) ϑ ∧ ∀ k, (∀ i, Homog k (X i)) → ∀ i, Homog k (Y i) := by
  obtain ⟨Y, y, e, g⟩ := h.tame.exists_solid
  obtain ⟨Q, δ, q, d, l⟩ := l
  replace e : (all R G).Null fun i => cut (ϑ i) * (X i - Y i) := (e.mul_left (.cut h.slim)).congr fun i => by simp only [mul_sub, ← mul_assoc, cut_mul_self]
  obtain ⟨t, k⟩ := scale_test (h.congr_null e y.step) q
  refine ⟨_, solid_scale y q, test_near (t.mono (u.min t.slim) t.step (by simp)) (solid_scale y q).tame u ?_,
    ⟨fun i => (h.step i).sub (t.step i), ϑ, h.slim, .refl, (e.add k).congr fun i => by ring⟩,
    fun k x i p s => g k (fun i => ((Homog.cut _).mul (x i)).cast (zero_add k)) i _ _⟩
  refine Below.idle (V := fun _ _ => 0) ⟨Q, _, q, d.abs, fun i p m => ?_⟩ .zero
  have := l i p m
  rw [abs_of_nonneg (h.slim.nonneg i p m)] at this
  have := mul_le_mul_of_nonneg_right (le_big (Q i)) (h.slim.nonneg i p m)
  have := mul_le_mul_of_nonneg_right (le_abs_self (δ i)) (majorant_pos p).le
  have := mul_nonneg (abs_nonneg (δ i)) (majorant_pos p).le
  simp only [abs_zero, mul_zero, zero_add]; grind

theorem height_pos (v : Normed R V) (l : ∀ i, ∀ p ∈ G i, |V i p| ≤ ϑ i p) :
    (all R G).Height ϑ (fun i p => max (V i p) 0) ∧ (all R G).Height ϑ fun i p => max (-V i p) 0 :=
  ⟨⟨v.max (.const .zero), fun _ _ => le_max_right .., fun i p g => by have := l i p g; grind⟩,
    v.neg.max (.const .zero), fun _ _ => le_max_right .., fun i p g => by have := l i p g; grind⟩

theorem supp_ev (y : 𝒯.Solid Y) (v : Normed R V) (u : Under R V B) : Supp R B fun i => ev (V i) (Y i) :=
  ((y.supp v fun _ _ => le_rfl).sub (y.supp v.neg (by simp))).mono (under_le u (by simp))

variable (y : (all R G).Solid Y) (h : (all R G).IsTest ϑ Y)
include y h

theorem err_ev (v : Normed R V) (u : Under R V B) (l : ∀ i, ∀ p ∈ G i, |V i p| ≤ ϑ i p) (e : Void R G Y V) : Err R G B fun i => ev (V i) (Y i) := by
  have t := h.mono (slim_abs_of_good (good v)) h.step l
  have k := (e.mono Below.refl.abs).null t
  obtain ⟨a, b⟩ := height_pos (G := G) v fun _ _ _ => le_rfl
  exact (((y.err (B := fun i p => |V i p|) t.slim k a (by grind)).sub (y.err t.slim k b (by grind))).mono (under_le u (by simp))).congr fun _ => ev_parts.symm

theorem eval_add (v : Normed R V) (v' : Normed R V') (w : (all R G).Height ϑ W) (e : ∀ i p, 0 ≤ V i p ∧ 0 ≤ V' i p ∧ W i p = V i p + V' i p ∧ V' i p ≤ B i p) :
    Err R G B fun i => eval (W i) (Y i) - eval (V i) (Y i) - eval (V' i) (Y i) := by
  obtain rfl : W = fun i p => V i p + V' i p := funext₂ fun i p => (e i p).2.2.1
  have u := slim (G := G) (good v') fun i p => (e i p).2.1
  exact (((solid_shift y v).sub y).err u (h.shift (slim (good v) fun i p => (e i p).1) u w.le) ⟨v', fun i p => (e i p).2.1, by simp⟩ fun i p => (e i p).2.2.2).congr
    fun i => by rw [map_sub, eval_shift (y.step i) (fun p => (e i p).1) fun p => (e i p).2.1]

theorem ev_add (v : Normed R V) (v' : Normed R V') (u : Under R V B) (u' : Under R V' B) (l : ∀ i, ∀ p ∈ G i, |V i p| + |V' i p| ≤ ϑ i p) :
    Err R G B fun i => ev (fun p => V i p + V' i p) (Y i) - ev (V i) (Y i) - ev (V' i) (Y i) := by
  have key {V V'} (v : Normed R V) (v' : Normed R V') (l : ∀ i, ∀ p ∈ G i, |V i p| + |V' i p| ≤ ϑ i p) :
      Err R G (fun i p => |V i p| + |V' i p|) fun i => eval (fun p => V i p + V' i p) (Y i) - eval (V i) (Y i) - eval (V' i) (Y i) +
        eval (fun p => 2⁻¹ * (|V i p| + |V' i p| - |V i p + V' i p|)) (Y i) := by
    have z : Normed R fun _ (_ : P) => 0 := .const .zero
    have w : (all R G).Height ϑ fun i p => max (V i p) 0 + max (V' i p) 0 :=
      ⟨(v.max z).add (v'.max z), fun i p => add_nonneg (le_max_right ..) (le_max_right ..), fun i p g => by have := l i p g; grind⟩
    exact ((eval_add y h (v.max z) (v'.max z) w (by grind)).sub (eval_add y h ((v.add v').max z) (((v.abs.add v'.abs).sub (v.add v').abs).const_mul (.const 2⁻¹)) w
      (by grind (splits := 20)))).congr fun i => by simp only [eval_posPart]; ring
  have := key v.neg v'.neg (by simpa)
  simp only [← neg_add, abs_neg] at this
  exact (((key v v' l).sub this).mono (under_add (under_le u (by simp)) (under_le u' (by simp)))).congr fun i => by simp only [ev_apply]; ring

theorem ev_sum {V : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (v : Normed (fun x : Σ i, s i => R x.1) fun x => V x.1 x.2)
    (u : Under (fun x : Σ i, s i => R x.1) (fun x => V x.1 x.2) fun x => B x.1) (l : ∀ i, ∀ p ∈ G i, 2 * ∑ a ∈ s i, |V i a p| ≤ ϑ i p) :
    Err R G B fun i => ev (fun p => ∑ a ∈ s i, V i a p) (Y i) - ∑ a ∈ s i, ev (V i a) (Y i) := by
  choose t m e using fun i => exists_telescope (ev · (Y i)) (V i) (s i)
  have card : Bounded (fun x : Σ i, s i => R x.1) fun x => (#(t x.1 x.2) : ℝ) := (b.comp Sigma.fst).mono fun x => by simpa using card_le_card (m ..)
  let f (x : Σ x : Σ i, s i, t x.1 x.2) : Σ i, s i := ⟨x.1.1, x.2, m _ _ x.2.2⟩
  have := ev_add (y.comp Sigma.fst) (h.comp Sigma.fst) (.sum_finset (u := fun x => V x.1) card (v.comp f)) v (under_sum (V := fun x : Σ i, s i => V x.1) card (u.comp f)) u fun x p g => by
    have := (abs_sum_le_sum_abs (V x.1 · p) _).trans (sum_le_sum_of_subset_of_nonneg (m x.1 x.2) (by simp))
    linarith [l x.1 p g, single_le_sum (f := fun a => |V x.1 a p|) (by simp) x.2.2]
  refine (Err.sum_finset (y := fun i a => ev (∑ b ∈ t i a, V i b + V i a) (Y i) - ev (∑ b ∈ t i a, V i b) (Y i) - ev (V i a) (Y i)) b
    (this.congr fun x => by simp only [sum_fn]; rfl)).congr fun i => ?_
  rw [sum_sub_distrib, e, sum_fn, show ev 0 (Y i) = 0 from ev_zero, sub_zero]

theorem ev_symm (v : Normed R V) (v' : Normed R V') (l : ∀ i, ∀ p ∈ G i, |V i p| ≤ ϑ i p) (l' : ∀ i, ∀ p ∈ G i, |V' i p| ≤ ϑ i p) :
    Err R G (fun i p => min |V i p| |V' i p|) fun i => cl (V' i) * ev (V i) (Y i) - cl (V i) * ev (V' i) (Y i) := by
  obtain ⟨⟨a, b⟩, a', b'⟩ := And.intro (height_pos v l) (height_pos v' l')
  refine (((y.err_symm h a a' (by grind)).sub (y.err_symm h a b' (by grind))).sub ((y.err_symm h b a' (by grind)).sub (y.err_symm h b b' (by grind)))).congr fun i => ?_
  rw [ev_parts, ev_parts, cl_parts (V i), cl_parts (V' i)]; ring

end GaussianTensorProducts.Values
