import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.Trivialisation

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b p q U : Bop K} {θ ε δ η : ℝ} {S Z : Set Site} {X α : Type} [Fintype α] {k : ℕ}
  {π : α → Bop K}

structure IsRel (S : Set Site) (R : ℝ → Bop K → Bop K → Prop) : Prop where
  zero (t) : R t 0 0
  add {t u v u' v'} : R t u v → R t u' v' → R t (u + u') (v + v')
  right {r s t u v c} : R t u v → Deep s c → r ≤ t + s → R r (u * c) (v * c)
  left {r s t u v c} : R t u v → Deep s c → c.On Sᶜ → r ≤ t + s → R r (c * u) (c * v)

theorem IsRel.blow {R} (h : IsRel (K := K) S R) {C : Copies k U 1} (o : C.On Sᶜ) (r : R θ a b) : R θ (C.blow a) (C.blow b) := by
  simpa only [Prod.fst_sum, Prod.snd_sum, C.blow_apply] using Finset.sum_induction (s := .univ) (fun j => (C.v j * a * C.w j, C.v j * b * C.w j))
    (fun x => R θ x.1 x.2) (fun _ _ => h.add) (h.zero θ) fun j _ => h.right (h.left r (C.deep_v j) (o j).1 le_rfl) (C.deep_w j) (by simp)

structure Fills (Z : Set Site) (π : α → Bop K) (δ ε : ℝ) (p : Bop K) : Prop where
  off : p.On Zᶜ
  sum_mul : (∑ j, π j) * p = p
  count : (∑ j, π j).rank - p.count δ ≤ ε

namespace Trivial
section
variable {J t z : α → Bop K} (τ : Trivial Z J t U δ η) (o : Blocks S π) (d : Disjoint S Z) (c : Z.Countable) (f : Fills Z π δ ε p)
  (n : ∀ j, (z j).On Sᶜ) (i : ∀ j, J j * z j = z j)
include τ o d c f n i

theorem exists_relation (q : Bop K) : ∃ m e : Bop K, Deep (-(2 * δ)) m ∧ IsProj e ∧ e.rank ≤ (∑ j, π j).rank * η + U.rank * ε ∧
    mix π z * q * (1 - e) = mix π t * p * (τ.gen * (m * (mix π z * q) * (1 - e))) := by
  obtain ⟨b, -, x, r⟩ := τ.exists_quotient (q := q) o d c f.off f.sum_mul n i δ
  rw [← o.mix_mul_mix fun j => (τ.on_inv j).mono d.subset_compl_left] at r
  obtain ⟨e, i, s, h⟩ := exists_right_proj (mix π z * q - mix π t * p * (τ.gen * b * (mix π τ.inv * mix π z * q)))
  refine ⟨_, e, x.mul (o.deep τ.deep_inv), i, by linarith [mul_le_mul_of_nonneg_left f.count U.rank_nonneg], ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← mul_one_sub, sub_mul, sub_eq_zero] at h
  simpa only [mul_assoc] using h

theorem len_le (x : Deep 0 a) (y : Deep 0 b) (w : Deep 0 (mix π z * q)) (l : 0 ≤ θ)
    (h : ∀ u v, Deep 0 u → Deep 0 v → mix π z * q * u = mix π t * p * v → Deep (θ + 2 * δ) (a * u - b * v)) :
    a.len θ ≤ (mix π z * q).len (θ + 2 * δ) + (θ + 2 * δ) * ((∑ j, π j).rank * η + U.rank * ε) := by
  obtain ⟨m, e, dm, pe, r, k⟩ := τ.exists_relation o d c f n i q
  have := τ.nonneg
  have v := dm.mul w (θ := -(2 * δ))
  have A := (h ((1 - e) * (power K (2 * δ)).1) (τ.gen * (m * (mix π z * q) * (1 - e)) * (power K (2 * δ)).1) (pe.compl.deep.mul (.power _))
    ((τ.deep_gen.mul (v.mul pe.compl.deep le_rfl) le_rfl).mul (.power _)) (by rw [← mul_assoc, k, mul_assoc])).mul (θ := θ) (.power_inv (2 * δ))
  have B : Small θ _ (a - b * τ.gen * m * (mix π z * q)) := (((A.small le_rfl).add
    (small_of_rank ((rank_mul_le_right (a - b * τ.gen * m * (mix π z * q)) e).trans r))).of_eq (by
      rw [sub_mul _ _ (power K _)⁻¹.1]; simp only [mul_assoc, Units.mul_inv, mul_one]; noncomm_ring))
  have s := (y.mul τ.deep_gen le_rfl).mul dm (θ := -(2 * δ))
  linarith [B.len_le (s := -(2 * δ)) (x.mono.sub (s.mul w)), len_le_add θ a (b * τ.gen * m * (mix π z * q)),
    s.len_mul_left (θ := θ) (t := θ + 2 * δ) (mix π z * q)]

end

variable {J t s m : X → Bop K} (τ : Trivial Z J t U δ η) (C : Copies k U 1)

def form (x : X) : Bop K →+ Bop K := C.blow.comp (.mulLeft (τ.inv x))

theorem form_apply (x a) : τ.form C x a = C.blow (τ.inv x * a) := rfl
theorem deep_form {r : ℝ} (x) (h : Deep r a) (l : θ ≤ r - δ := by linarith) : Deep θ (τ.form C x a) := C.deep_blow ((τ.deep_inv x).mul h)

theorem small_form {r : ℝ} (x) (h : Small r ε a) (l : θ ≤ r - δ := by linarith) : Small θ (k * ε) (τ.form C x a) :=
  C.small_blow (h.mul_left (τ.deep_inv x))

theorem len_form_le (x a θ) : (τ.form C x a).len θ ≤ k * a.len (θ + δ) := by
  grw [form_apply, C.len_blow, τ.proj.deep.len_mul_left (θ := θ) (t := θ), τ.proj.deep.len_mul_right (θ := θ) (t := θ),
    (τ.deep_inv x).len_mul_left (θ := θ) (t := θ + δ)]

theorem le_len_form {x} (j : J x * a = a) (u : a * U = a) (d : Deep 0 a) (l : 0 ≤ θ) : k * a.len θ ≤ (τ.form C x a).len θ + k * ((θ + δ) * η) := by
  have n := τ.nonneg; have i := (τ.deep_frame x).mul (θ := 0) τ.deep_gen
  grw [form_apply, C.len_blow, mul_assoc _ a, u, ← mul_assoc U, τ.mul_inv, len_le_of_rank (θ := θ) (s := -δ) (τ.rank_sub j) d.mono
    (i.mul ((τ.deep_inv x).mul d le_rfl)), i.len_mul_left (θ := θ) (t := θ), mul_add, sub_neg_eq_add]

variable {C}

theorem on_form (h : C.On Z) (x) (o : a.On S) (l : Z ⊆ S) : (τ.form C x a).On S :=
  Copies.On.blow (fun j => ⟨(h j).1.mono l, (h j).2.mono l⟩) (((τ.on_inv x).mono l).mul o)

theorem mul_form (h : C.On Z) (x) (o : b.On Zᶜ) (a) : b * τ.form C x a = τ.form C x (b * a) := by
  rw [form_apply, h.mul_blow o disjoint_compl_right, form_apply, ((τ.on_inv x).commute o disjoint_compl_right).left_comm]

theorem exists_action {pt : α → X} {R : X → ℝ → Bop K → Bop K → Prop} (rel : ∀ x, IsRel S (R x)) (o : Blocks S π) (d : Disjoint S Z) (c : Z.Countable)
    (f : Fills Z π δ ε p) (oC : C.On Z) (n : ∀ x, (s x).On Sᶜ) (i : ∀ x, J x * s x = s x) (su : ∀ x, s x * U = s x)
    (w : Deep 0 (mix π (fun j => s (pt j)) * q)) (r : ∀ x, (J x - m x * J x).rank ≤ η)
    (h : ∀ u v, Deep 0 u → Deep 0 v → mix π (fun j => s (pt j)) * q * u = mix π (fun j => t (pt j)) * p * v →
      ∀ x, R x (θ + 3 * δ) (m x * s x * u) (m x * t x * v)) :
    ∃ A u : Bop K, Deep (-(2 * δ)) A ∧ Deep 0 u ∧ (1 - u).rank ≤ k * ((∑ j, π j).rank * η + U.rank * ε) ∧ ∀ x,
      (τ.form C x (s x) - τ.form C x (m x * s x)).rank ≤ k * η ∧ (1 - τ.form C x (m x * t x * τ.gen)).rank ≤ k * (η + η) ∧
        R x θ (τ.form C x (m x * s x) * u) (τ.form C x (m x * t x * τ.gen) * A) := by
  obtain ⟨b, e, db, pe, re, eq⟩ := (τ.comap pt).exists_relation o d c f (fun j => n (pt j)) (fun j => i (pt j)) q
  have := τ.nonneg; have l := d.subset_compl_left
  have dA := (db.mul w le_rfl).mul (θ := -(2 * δ)) pe.compl.deep
  generalize b * (mix π (fun j => s (pt j)) * q) * (1 - e) = A at dA eq
  have near (x) {a} (j : J x * a = a) : (τ.inv x * (a - m x * a)).rank ≤ η :=
    (rank_mul_le_right ..).trans (by simpa only [sub_mul, mul_assoc, j] using (rank_mul_le_left _ a).trans (r x))
  refine ⟨_, _, C.deep_blow dA, C.deep_blow pe.compl.deep, by grw [map_sub, C.blow_one, sub_sub_cancel, C.rank_blow_le, re], fun x => ⟨?_, ?_, ?_⟩⟩
  · grw [← map_sub, form_apply, C.rank_blow_le, near x (i x)]
  · have := (rank_add_le ..).trans (add_le_add (τ.left x) (near x (a := t x * τ.gen) (by rw [← mul_assoc, τ.mul_frame])))
    grw [← this, ← C.rank_blow_le]; simp [form_apply, mul_sub, mul_assoc]
  have := h ((1 - e) * (power K (2 * δ)).1) (τ.gen * A * (power K (2 * δ)).1) (pe.compl.deep.mul (.power _))
    ((τ.deep_gen.mul dA le_rfl).mul (.power _)) (by rw [← mul_assoc, eq, mul_assoc]; rfl) x
  simp only [form_apply, C.blow_mul]
  refine (rel x).blow (fun j => ⟨(oC j).1.mono l, (oC j).2.mono l⟩) ?_
  have := (rel x).left (r := θ) ((rel x).right this (.power_inv (2 * δ)) le_rfl) (τ.deep_inv x) ((τ.on_inv x).mono l) (by linarith)
  simpa only [mul_assoc, Units.mul_inv, mul_one, su, τ.gen_mul] using this

end Trivial
end SteinbergForms.Filling.Stage
