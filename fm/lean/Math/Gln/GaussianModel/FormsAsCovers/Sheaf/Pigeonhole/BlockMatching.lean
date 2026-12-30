import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.CodeWordMatching

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Grand Grand.Transport Finset
open Grand.Variety (Consts excess IsGeneric Ray)
open scoped Polynomial Pointwise

variable {K F β : Type} [OpField K] [OpField F] [Consts K F] [Fintype β] {N V W : Set F} {n z D D' e : ℕ} {μ δ ε : ℝ}

theorem sep_mul (h : Transport.Sep N V) (k : Transport.Sep N W) : Transport.Sep N (V * W) := by
  rintro a m _ ⟨x, p, y, q, rfl⟩; exact (QuaternionForms.mul_apart (h a m x p).symm (k a m y q).symm).symm

theorem sep_prod {l : List (Set F)} (h : ∀ V ∈ l, Transport.Sep N V) : Transport.Sep N l.prod :=
  List.prod_induction _ (fun _ _ => sep_mul) (by rintro a - _ rfl; exact .symm (.of_fixed fun g => smul_one g)) h

theorem finite_prod {l : List (Set F)} (h : ∀ V ∈ l, V.Finite) : l.prod.Finite := List.prod_induction _ (fun _ _ => .mul) Set.finite_one h

theorem finite_ray (r : Ray K F e μ δ) : r.prod.Finite :=
  (finite_prod (List.forall_mem_map.2 fun k _ => r.finite k)).subset (r.prod_subset (L := r.trivial.toFinset.toList) (by simp))

variable (K F) in
structure Points where
  Ω : Type
  Ω' : Type
  [field : OpField Ω]
  [field' : OpField Ω']
  [algebra : Algebra ℚ Ω]
  j : K →ₒ Ω
  p : ℕ → F →ₒ Ω
  generic : IsGeneric j p
  i : Ω →ₒ Ω'
  ρ : F →ₒ Ω'

namespace Points
attribute [instance] field field' algebra
variable (P : Points K F)

instance : CharZero (Op (lin P.Ω)) := charZero_of_injective_ringHom ((toOp P.Ω).toRingHom.comp (algebraMap ℚ _)).injective

inductive Comb (W : Set F) : (ℕ → P.Ω) → P.Ω' → Prop
  | zero : Comb W 0 0
  | add {x y x' y'} : Comb W x y → Comb W x' y' → Comb W (x + x') (y + y')
  | term {t} (a) : t ∈ W → Comb W (P.p · t * a) (P.ρ t * P.i a)

variable (β) in
structure Sharp (W : Set F) (n : ℕ) (ε : ℝ) : Prop where
  lower {x y} : P.Comb W x y → (1 - ε / 2) * n ≤ ∑ v : Fin n, ‖x v‖ → 1 - ε ≤ ‖y‖
  upper {x : Bool → β → ℕ → P.Ω} {y : Bool → β → P.Ω'} : (∀ b i, P.Comb W (x b i) (y b i)) → (∀ v < n, QuaternionForms.Mx.rk (.of (x · · v)) ≤ 1) → QuaternionForms.Mx.rk (.of y) ≤ 1 + ε

def code (n z : ℕ) (W : Set F) (D : ℕ) : (lin P.Ω).Sub (Fin n × (Fin 1 → Fin z)) :=
  spread (onGrid (fun v : Fin n => ((toOp P.Ω).comp (P.p v)).toRingHom) z) (W ×ˢ {w | ∀ i, w i ≤ D}) (consts _ _)

theorem rankAt_eq (f : V.Finite) (B : Finset (Fin n)) :
    rankAt (fun f (k : Fin n) => toOp P.Ω (P.p k f)) V B = Variety.rankAt P.p (B.map Fin.valEmbedding) V := by
  have : (consts (lin P.Ω) (Fin n)).map (.pull (Subtype.val : B → _)) = consts _ _ := by ext; simp [consts]
  rw [rankAt, map_spread, this, ← toReal_Rk_mod, consts, mod_spread f, Variety.rankAt, Variety.values,
    ← QuaternionForms.Rk.map_eq (LinearMap.funLeft_injective_of_surjective P.Ωᵐᵒᵖ P.Ω _ (B.equivMap Fin.valEmbedding).surjective)]
  simp only [Submodule.map_span, Set.image_image, Submodule.map_bot, ofOp_toOp]; rfl

theorem even (n) : Even K fun v : Fin n => ((toOp P.Ω).comp (P.p v)).toRingHom where
  apart v w := fun ⟨T, a, b⟩ => ⟨T, ((toOp P.Ω).comp (P.p v)).lies_iff.2 a, ((toOp P.Ω).comp (P.p w)).lies_iff.2 b⟩
  even f e := (P.rankAt_eq f _).trans ((P.generic.even f (by simpa)).trans (P.rankAt_eq f _).symm)
  rich f n l := by
    have := P.generic.le (n.map (f := Fin.valEmbedding)) f l
    rwa [← P.rankAt_eq f, card_map, add_mul, inv_mul_eq_div, inv_mul_eq_div] at this

variable {P}

theorem Comb.sum {α : Type} (s : Finset α) {x : α → ℕ → P.Ω} {y : α → P.Ω'} (h : ∀ a, P.Comb W (x a) (y a)) : P.Comb W (fun v => ∑ a ∈ s, x a v) (∑ a ∈ s, y a) := by
  classical
  induction s using Finset.induction with
  | empty => exact .zero
  | insert a s n ih => simp only [sum_insert n]; exact (h a).add ih

theorem Comb.mul {S : Set Site} {x y s l} (h : P.Comb W x y) (m : s ∈ N) (o : ∀ t ∈ W, Lies S t) (k : Lies Sᶜ l) :
    P.Comb (N * W) (fun v => P.p v s * l * x v) (P.ρ s * P.i l * y) := by
  induction h with
  | zero => simpa using! .zero
  | add _ _ a b => simpa [mul_add] using! a.add b
  | @term t a w =>
    have p v := (Lies.apart ((P.p v).lies_iff.2 (o t w)) k disjoint_compl_right).commute.left_comm a
    have q := (Lies.apart (P.ρ.lies_iff.2 (o t w)) (P.i.lies_iff.2 k) disjoint_compl_right).commute.left_comm (P.i a)
    simpa [mul_assoc, p, q] using Comb.term (P := P) (l * a) (Set.mul_mem_mul m w)

theorem Comb.eval {S : Set Site} {x y l} {d : F[X]} (h : P.Comb W x y) (m : ∀ k, d.coeff k ∈ N) (o : ∀ t ∈ W, Lies S t) (k : Lies Sᶜ l) :
    P.Comb (N * W) (fun v => (d.map (P.p v).toRingHom).eval l * x v) ((d.map P.ρ.toRingHom).eval (P.i l) * y) := by
  simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, sum_mul, ← map_pow P.i]
  exact .sum _ fun a => h.mul (m a) o (pow_mem (S := lying P.Ω Sᶜ) k a)

theorem onGrid_eq (g) (v : Fin n × (Fin 1 → Fin z)) :
    onGrid (fun v : Fin n => ((toOp P.Ω).comp (P.p v)).toRingHom) z g v = toOp _ (P.p v.1 g.1 * (v.2 0).1 ^ g.2 0) := by simp [onGrid]

theorem mem_code {t k} (m : t ∈ W) (l : k ≤ D) (a : P.Ω) : (fun v : Fin n × (Fin 1 → Fin z) => P.p v.1 t * (a * (v.2 0).1 ^ k)) ∈ P.code n z W D := by
  convert! mem_spread (ρ := onGrid (s := 1) (fun v : Fin n => ((toOp P.Ω).comp (P.p v)).toRingHom) z) (S := W ×ˢ {w | ∀ i, w i ≤ D}) (f := (t, fun _ => k))
    (X := consts _ _) (x := fun _ => a) ⟨m, fun _ => l⟩ (Lin.Sub.mem_map.2 ⟨fun _ => a, trivial, by ext; simp⟩) using 2 with v
  rw [onGrid_eq, toOp_apply, mul_assoc, ((Nat.cast_commute _ a).pow_left k).eq]

theorem exists_terms (f : W.Finite) {x} (m : x ∈ P.code n z W D) : ∃ (l : ℕ) (t : Fin l → F) (k : Fin l → ℕ) (a : Fin l → P.Ω), (∀ i, t i ∈ W ∧ k i ≤ D) ∧
    x = ∑ i, fun v : Fin n × (Fin 1 → Fin z) => P.p v.1 (t i) * (a i * (v.2 0).1 ^ k i) := by
  rw [← Converse.mem_mod, code, consts, mod_spread (f.prod (t := {w : Fin 1 → ℕ | ∀ i, w i ≤ D}) (Set.finite_Iic (α := Fin 1 → ℕ) fun _ => D))] at m
  obtain ⟨l, a, g, rfl⟩ := Submodule.mem_span_set'.1 m
  choose t m e using fun i => (g i).2
  refine ⟨l, (t · |>.1), (t · |>.2 0), (a · |>.unop), fun i => ⟨(m i).1, (m i).2 0⟩, sum_congr rfl fun i _ => funext fun v => ?_⟩
  simp [← e, onGrid, mul_assoc, ((Nat.cast_commute _ (a i).unop).pow_left _).eq]

theorem spread_code (f : W.Finite) :
    spread (onGrid (fun v : Fin n => ((toOp P.Ω).comp (P.p v)).toRingHom) z) (V ×ˢ {w | ∀ i, w i ≤ D'}) (P.code n z W D) ≤ P.code n z (V * W) (D' + D) := by
  refine spread_le_iff.2 fun g m x k => ?_
  obtain ⟨l, t, k, a, h, rfl⟩ := exists_terms f k
  convert! sum_mem (t := univ) fun i _ => mem_code (P := P) (n := n) (z := z) (Set.mul_mem_mul m.1 (h i).1) (add_le_add (m.2 0) (h i).2) (a i) using 1
  ext v
  simp only [onGrid_eq, Finset.sum_apply]
  refine (mul_sum ..).trans (sum_congr rfl fun i _ => ?_)
  rw [mul_assoc, ((Nat.cast_commute _ _).pow_left _).eq, add_comm]; simp [pow_add, mul_assoc]

theorem exists_polynomial (f : W.Finite) {x} (m : x ∈ P.code n z W D) : ∃ (σ : P.Ω'[X]) (u : ℕ → ℕ → P.Ω), σ.natDegree ≤ D ∧ (∀ k, ∃ y, P.Comb W y (σ.coeff k)) ∧
    (∀ c : ℕ, P.Comb W (u c) (σ.eval (c : P.Ω'))) ∧ ∀ v, u (v.2 0) v.1 = x v := by
  obtain ⟨l, t, k, a, h, rfl⟩ := exists_terms f m
  refine ⟨∑ i, .monomial (k i) (P.ρ (t i) * P.i (a i)), fun c v => ∑ i, P.p v (t i) * (a i * c ^ k i),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans (h i).2, fun j => ?_, fun c => ?_, by simp⟩
  · exact ⟨_, by simpa [Polynomial.coeff_monomial, apply_ite P.i] using Comb.sum (P := P) univ fun i => .term (if k i = j then a i else 0) (h i).1⟩
  · simpa [Polynomial.eval_finsetSum, mul_assoc] using Comb.sum (P := P) univ fun i => .term (a i * (c : P.Ω) ^ k i) (h i).1

end Points
end FormsAsCovers.Sheaf.Pigeon
