import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pullback.FreeModule
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Nets.Cover
open GaussianFoundations Finset MvPolynomial

variable {κ S : Type} [DecidableEq κ] [CommRing S] {N : Nets κ S} (X : N.Cover) {L : Lin} {D a m : κ → ℕ} {k l d : X.ι → ℕ}
  {f g : MvPolynomial (X.ι × Fin 2) ℤ} {α : X.σ → ℕ} {β : {β // pencilDegree β = X.ρ}} {c : X.σ}

def weight (α : X.σ → ℕ) : κ → ℕ := ∑ c, Pi.single (X.line c) (α c)

def basic (α : X.σ → ℕ) (β : {β // pencilDegree β = X.ρ}) := (∏ c, X.z c ^ α c) * monomial β.1 1

def tensor (D) : MvPolynomial (X.ι × Fin 2) ℤ →ₗ[ℤ] (Unit → L.M) →+ (Unit → X.Mon D → L.M) := (basisMonomials _ ℤ).constr ℤ (X.term D)

abbrev gen (D α β) := X.tensor (L := L) D (X.basic α β)

variable {X} {v : Unit → L.M} {Z : (κ → ℕ) → L.Sub Unit}

@[elab_as_elim] theorem step_induction {P : (X.σ → ℕ) → Prop} (zero : P 0) (step : ∀ α c, P α → P (α + Pi.single c 1)) (α) : P α := by
  suffices ∀ γ, P γ → P (γ + α) by simpa using this 0 zero
  induction α using Pi.single_induction with
  | zero => simp
  | add α α' h k => exact fun γ p => add_assoc γ α α' ▸ k _ (h _ p)
  | single c n => induction n with
    | zero => simp
    | succ n h => intro γ p; rw [Pi.single_add, ← add_assoc]; exact step _ _ (h γ p)

@[simp] theorem weight_zero : X.weight 0 = 0 := by simp [weight]

theorem weight_step : X.weight (α + Pi.single c 1) = X.weight α + Pi.single (X.line c) 1 := by
  simp only [weight, Pi.add_apply, Pi.single_add, sum_add_distrib]
  congr 1; rw [Fintype.sum_eq_single c] <;> simp +contextual

theorem prod_step {R : Type} [CommMonoid R] (y : X.σ → R) : ∏ i, y i ^ (α + Pi.single c 1 : X.σ → ℕ) i = (∏ i, y i ^ α i) * y c := by
  simp only [Pi.add_apply, pow_add, prod_mul_distrib]; simp [Pi.single_apply]

theorem basic_step : X.basic (α + Pi.single c 1) β = X.basic α β * X.z c := by rw [basic, prod_step, mul_right_comm, basic]

@[simp] theorem basic_zero : X.basic 0 β = monomial β.1 1 := by simp [basic]

theorem ray_step : X.ρ + (m + Pi.single (X.line c) 1) ∘ X.π = X.ρ + m ∘ X.π + X.d c := (add_assoc X.ρ (m ∘ X.π) (X.d c)).symm

theorem ray_degree (e : a + X.weight α = m) : a ∘ X.π + (X.ρ + X.weight α ∘ X.π) = X.ρ + m ∘ X.π := by rw [add_left_comm, ← e]; rfl

theorem form_induction (h : IsForm k f) (P : MvPolynomial (X.ι × Fin 2) ℤ → Prop) (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (term : ∀ μ (n : ℤ), pencilDegree μ = k → P (n • monomial μ 1)) : P f := by
  rw [f.as_sum]
  exact sum_induction _ P add zero fun μ m => by simpa only [smul_monomial, smul_eq_mul, mul_one] using term μ (f.coeff μ) (h μ m)

theorem basic_form (α β) : IsForm (X.ρ + X.weight α ∘ X.π) (X.basic α β) := by
  induction α using step_induction with
  | zero => intro μ m; rw [basic_zero] at m; simp [mem_singleton.1 (support_monomial_subset m), β.2]
  | step α c h =>
    intro μ m
    obtain ⟨μ, p, ν, q, rfl⟩ := mem_add.1 (support_mul _ _ (basic_step (X := X) ▸ m))
    rw [weight_step, ray_step, pencilDegree_add, h μ p, X.z_form c ν q]; rfl

theorem form_mem_span [Fintype κ] (h : IsForm (X.ρ + m ∘ X.π) f) : f ∈ Submodule.span ℤ (Set.range X.basic.uncurry) := by
  induction m using WellFoundedLT.induction generalizing f with | _ m i =>
  obtain rfl | n := eq_or_ne m 0
  · refine form_induction h (· ∈ _) (zero_mem _) (fun _ _ => add_mem) fun μ n e => zsmul_mem (Submodule.subset_span ?_) n
    exact ⟨(0, ⟨μ, e⟩), basic_zero⟩
  obtain ⟨j, n⟩ := Function.ne_iff.1 n
  obtain ⟨m, rfl⟩ := exists_add_of_le (show Pi.single j 1 ≤ m from update_le_iff.2 ⟨Nat.pos_of_ne_zero n, by simp⟩)
  obtain ⟨t, p, rfl⟩ := X.spans (m := m) (j := j) (f := f) (by rwa [add_right_comm, add_assoc])
  refine sum_mem fun c _ => (Submodule.span_le (p := (Submodule.span ℤ _).comap (.mulLeft ℤ (X.z c)))).2 ?_
    (i m (Pi.lt_def.2 ⟨le_add_self, j, by simp⟩) (p c))
  rintro _ ⟨⟨α, β⟩, rfl⟩
  exact Submodule.subset_span ⟨(α + Pi.single c 1, β), basic_step.trans (mul_comm ..)⟩

theorem tensor_monomial (μ) : X.tensor (L := L) D (monomial μ 1) = X.term D μ := (basisMonomials _ ℤ).constr_basis ℤ _ μ

theorem gen_mem (e : a + X.weight α = m) (w : X.ρ + m ∘ X.π ≤ D ∘ X.π) (h : v ∈ Z a) : X.gen D α β v ∈ X.spread D Z (X.ρ + m ∘ X.π) := by
  refine form_induction (basic_form α β) (X.tensor D · v ∈ _) ?_ (fun f g p q => ?_) fun μ n p => ?_
  · rw [map_zero]; exact zero_mem _
  · rw [map_add]; exact add_mem p q
  · rw [map_zsmul, tensor_monomial]; exact zsmul_mem (term_mem (p ▸ ray_degree e) w h) n

theorem gen_induction [Fintype κ] {x} (h : x ∈ X.spread D Z (X.ρ + m ∘ X.π)) (P : (Unit → X.Mon D → L.M) → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (gen : ∀ a α β, a + X.weight α = m → ∀ v ∈ Z a, P (X.gen D α β v)) : P x := by
  induction h using spread_induction with
  | zero => exact zero
  | add x y _ _ p q => exact add x y p q
  | term a μ v _ e h =>
  have key (b : κ → ℕ) : ∀ α f, a + X.weight α + b = m → IsForm (X.ρ + b ∘ X.π) f → P (X.tensor D ((∏ c, X.z c ^ α c) * f) v) := by
    induction b using WellFoundedLT.induction with | _ b i =>
    intro α f e F
    obtain rfl | n := eq_or_ne b 0
    · refine form_induction F (fun f => P (X.tensor D (_ * f) v)) (by simpa) (fun f g p q => ?_) fun μ n p => ?_
      · rw [mul_add, map_add]; exact add _ _ p q
      · have := gen a α ⟨μ, p⟩ e _ (zsmul_mem h n)
        rw [map_zsmul] at this; rwa [mul_smul_comm, map_zsmul]
    obtain ⟨j, n⟩ := Function.ne_iff.1 n
    obtain ⟨b, rfl⟩ := exists_add_of_le (show Pi.single j 1 ≤ b from update_le_iff.2 ⟨Nat.pos_of_ne_zero n, by simp⟩)
    obtain ⟨t, p, rfl⟩ := X.spans (m := b) (j := j) (f := f) (by rwa [add_right_comm, add_assoc])
    rw [mul_sum, map_sum, AddMonoidHom.finsetSum_apply]
    refine sum_induction _ P add zero fun c q => ?_
    rw [← mul_assoc, ← prod_step]
    exact i b (Pi.lt_def.2 ⟨le_add_self, j, by simp⟩) _ _ (by simp only [weight_step, (mem_filter.1 q).2, ← e, add_assoc]) (p c)
  obtain ⟨b, rfl⟩ := exists_add_of_le (show a ≤ m from fun j => by
    obtain ⟨i, rfl, z⟩ := X.exists_zero j
    have : a (X.π i) + pencilDegree μ i = X.ρ i + m (X.π i) := congrFun e i
    exact le_self_add.trans (this.trans (by rw [z, zero_add])).le)
  simpa [tensor_monomial] using key b 0 (monomial μ 1) (by simp) fun ν p =>
    mem_singleton.1 (support_monomial_subset p) ▸ add_left_cancel (e.trans (add_left_comm X.ρ (a ∘ X.π) (b ∘ X.π)))

theorem exists_on_gen [Fintype κ] {G : Type} [AddCommGroup G] (D) (F : (X.σ → ℕ) → {β // pencilDegree β = X.ρ} → (Unit → L.M) →+ G) :
    ∃ Φ : (Unit → X.Mon D → L.M) →+ G, ∀ {a m α}, a + X.weight α = m → X.ρ + m ∘ X.π ≤ D ∘ X.π → ∀ β v, Φ (X.gen D α β v) = F α β v := by
  let B := Finsupp.linearCombination ℤ X.basic.uncurry
  let R := (basisMonomials (X.ι × Fin 2) ℤ).constr ℤ fun μ => Function.invFun B (monomial μ 1)
  have r (α β) : R (X.basic α β) = .single (α, β) 1 := by
    refine X.independent (Eq.trans (b := X.basic α β) ?_ (by simp [basic]))
    refine form_induction (basic_form α β) (fun f => B (R f) = f) (by simp) (by simp +contextual) fun μ n e => ?_
    rw [map_zsmul, map_zsmul, show R (monomial μ 1) = _ from (basisMonomials _ ℤ).constr_basis ℤ _ μ, Function.invFun_eq (f := B)]
    rw [← LinearMap.mem_range, Finsupp.range_linearCombination]
    exact form_mem_span fun ν p => mem_singleton.1 (support_monomial_subset p) ▸ e
  let H := Finsupp.linearCombination ℤ F.uncurry ∘ₗ R
  let Φ := ∑ μ : X.Mon D, (H (monomial μ.1 1)).comp (X.coef (D := D) μ.1)
  refine ⟨Φ, fun {a m α} e w β v => Eq.trans (b := H (X.basic α β) v) ?_ (by simp [H, r])⟩
  refine form_induction (basic_form α β) (fun f => Φ (X.tensor D f v) = H f v) (by simp) (by simp +contextual) fun μ n p => ?_
  have w := (le_window (p ▸ ray_degree e) w).2
  simp only [map_zsmul, AddMonoidHom.zsmul_apply, tensor_monomial]
  simp only [Φ, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, coef_term w]
  rw [Fintype.sum_eq_single (α := X.Mon D) ⟨μ, w⟩ fun ξ n => by rw [ite_eq_right (c := ξ.1 = μ) fun e => n (Subtype.ext e), map_zero]]
  simp

variable {E : Graded N.sec D} {v : Unit → E.L.M}

theorem times_tensor {e ν s} (p : a ∘ X.π + k = l) (q : e ∘ X.π + pencilDegree ν = d) (w : l + d ≤ D ∘ X.π) (h : v ∈ E.top a) (F : IsForm k f) :
    X.times E l (l + d) (monomial ν s) (X.tensor D f v) = X.tensor D (f * monomial ν 1) (E.act a (a + e) s v) := by
  refine form_induction F (fun f => X.times E l _ _ (X.tensor D f v) = X.tensor D (f * _) _) ?_ (fun f g p q => ?_) fun μ n u => ?_
  · simp only [zero_mul, map_zero, AddMonoidHom.zero_apply]
  · simp only [add_mul, map_add, AddMonoidHom.add_apply, p, q]
  · simp only [smul_mul_assoc, monomial_mul_monomial, mul_one, map_zsmul, AddMonoidHom.zsmul_apply, tensor_monomial, times_term (u ▸ p) q rfl w h]

theorem times_y_gen (e : a + X.weight α = m) (w : X.ρ + m ∘ X.π + X.d c ≤ D ∘ X.π) (h : v ∈ E.top a) :
    X.times E (X.ρ + m ∘ X.π) (X.ρ + m ∘ X.π + X.d c) (C (X.y c)) (X.gen D α β v) = X.gen D α β (E.act a (a + Pi.single (X.line c) 1) (X.y c) v) :=
  (times_tensor (e := Pi.single (X.line c) 1) (ν := 0) (ray_degree e) rfl w h (basic_form α β)).trans (by simp)

theorem times_w_gen (e : a + X.weight α = m) (w : X.ρ + m ∘ X.π + X.d c ≤ D ∘ X.π) (h : v ∈ E.top a) :
    X.times E (X.ρ + m ∘ X.π) (X.ρ + m ∘ X.π + X.d c) (X.w c) (X.gen D α β v) =
      X.gen D α β (E.act a (a + Pi.single (X.line c) 1) (X.y c) v) - X.gen D (α + Pi.single c 1) β v := by
  have t := gen_mem (β := β) e (le_self_add.trans w) h
  refine (Graded.act_sub (E := X.free E) rfl w (X.C_mem (X.y_mem c)) (X.form_mem (X.z_form c)) t).trans (congrArg₂ _ (times_y_gen e w h) ?_)
  have l : a ≤ D := le_of_comp (le_self_add.trans ((ray_degree e).trans_le (le_self_add.trans w)))
  have z (n : ℤ) : E.act a a (n • 1) v = n • v := by
    let f : ℤ →+ _ := .mk' (fun n => E.act a a (n • 1) v) fun i j => by
      simp only [add_smul, E.act_add (add_zero a) l (zsmul_mem N.one_mem i) (zsmul_mem N.one_mem j) h]
    exact (f.apply_int _ n).trans (by simp [f, E.act_one l h])
  simp only [gen, basic_step]
  refine (form_induction (X.z_form c) (fun g => g.map (Int.castRingHom S) ∈ X.sec (X.d c) ∧
    X.times E _ _ (g.map (Int.castRingHom S)) (X.gen D α β v) = X.tensor D (X.basic α β * g) v) (by simp) (fun f g p q => ?_) fun μ n u => ?_).2
  · simp only [map_add, mul_add, AddMonoidHom.add_apply]; exact ⟨add_mem p.1 q.1, by rw [times_add rfl w p.1 q.1 t, p.2, q.2]⟩
  · have u : (0 : κ → ℕ) ∘ X.π + pencilDegree μ = X.d c := (zero_add _).trans u
    rw [map_zsmul, map_monomial, map_one, smul_monomial, gen, times_tensor (ray_degree e) u w h (basic_form α β), add_zero, z, mul_smul_comm]
    exact ⟨X.monomial_mem u (zsmul_mem N.one_mem n), by simp only [map_zsmul, AddMonoidHom.zsmul_apply]⟩

end SteinbergRankThree.Picard.Slices.Nets.Cover
