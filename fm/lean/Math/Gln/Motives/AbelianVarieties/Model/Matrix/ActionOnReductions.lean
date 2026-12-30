import Gln.Motives.AbelianVarieties.Model.Matrix.WeakApproximation
import Gln.Motives.AbelianVarieties.Model.Matrix.BlockAction
import Gln.Motives.AbelianVarieties.Model.Matrix.Pole

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.Mx
open GaussianFoundations (Lin Sheaves Places On Neutral rk)
open GaussianFoundations.Motives (Loc redAt imAt HasOrder)
open Filter

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : ModelOverPrimes.Zones L} {S : ModelOverPrimes.Sites Zn.D} (M : ModelOverPrimes.Mx Zn) (ω : ModelOverPrimes.Site S)
  {X Y Z : Space} {A A' : Mat X Y} {B : Mat Z X} {Δ c : ℝ}

section
variable (v : AlgebraicPrime) (c : ℝ) (X : Space)
theorem unif_ne (D) : unif v c D ≠ 0 := (exists_unif v c).choose_spec.1 D
theorem unif_zero : unif v 0 = 1 := (exists_unif v 0).choose_spec.2.1 rfl
theorem admissible_unif : Admissible (scal X (unif v c)) := ((exists_unif v c).choose_spec.2.2 X).1
theorem small_unif : Small v (-c) (scal X (unif v c)) := ((exists_unif v c).choose_spec.2.2 X).2.1
theorem admissible_unif_inv : Admissible (scal X (unif v c)⁻¹) := ((exists_unif v c).choose_spec.2.2 X).2.2.1
theorem small_unif_inv : Small v c (scal X (unif v c)⁻¹) := ((exists_unif v c).choose_spec.2.2 X).2.2.2
end

theorem Small.unif {v : AlgebraicPrime} {d : ℝ} (h : Small v d A) (c : ℝ) : Small v (d - c) fun D => A D * scal X (unif v c) D :=
  sub_eq_add_neg d c ▸ h.mul (small_unif v c X)

theorem Small.unif_self {v : AlgebraicPrime} (h : Small v c A) : Small v 0 fun D => A D * scal X (Mx.unif v c) D := sub_self c ▸ h.unif c

theorem poleAt_op (h : Admissible A) (k : Small ω.pri c A) : PoleAt ω.v (c * ω.ord) (op M A) := by
  obtain ⟨f, s, rfl⟩ := h.exists_sizeLe k
  have sp : AlgebraicPrime.Simple fun u => max (f u) 0 := ⟨s.simple.loc.map (max · 0), s.simple.supp.imp fun _ z u hu => by simp [z u hu]⟩
  have sn : AlgebraicPrime.Simple fun u => max (-f u) 0 := ⟨s.simple.loc.map fun x => max (-x) 0, s.simple.supp.imp fun _ z u hu => by simp [z u hu]⟩
  refine ⟨_, _, _, _, ω.hasOrder_div sp fun _ => le_max_right .., ω.hasOrder_div sn fun _ => le_max_right .., ?_, ?_⟩
  · rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  · have e : (fun u => max (f u) 0) - (fun u => max (-f u) 0) = f := funext fun u => max_zero_sub_max_neg_zero_eq_self _
    rw [← Zn.div_sub sp sn, e]
    exact mor_op M s

theorem poleAt_zero (h : Admissible A) (k : Small ω.pri 0 A) : PoleAt ω.v 0 (op M A) := by
  simpa only [zero_mul] using poleAt_op M ω h k

open Classical in
def act (Δ : ℝ) (A : Mat X Y) : (Loc ω.v (Δ * ω.ord)).Map X.ι Y.ι :=
  if h : Small ω.pri 0 A then locMap _ _ (op M (h.exists_admissible (-Δ)).choose) else 0

abbrev amb (Δ : ℝ) (X : Space) : (Loc ω.v (Δ * ω.ord)).Sub X.ι := redAt _ _ (X.ob M)

theorem rank_amb_eq_dim (X : Space) : rk (amb M ω Δ X) = X.dim M.ultra := (GaussianFoundations.Spec.rk_eq ..).trans (rank_object_eq_dim M X)

variable (p : 0 < Δ)
include p

theorem Small.of_sub {v : AlgebraicPrime} (h : Small v 0 A) (e : Small v (-Δ) fun D => A D - A' D) : Small v 0 A' :=
  (h.sub (e.mono (by linarith))).congr (.of_forall fun D => sub_sub_cancel ..)

theorem act_eq (h : Small ω.pri 0 A) (a : Admissible A') (e : Small ω.pri (-Δ) fun D => A D - A' D) :
    act M ω Δ A = locMap _ _ (op M A') := by
  have q := mul_pos p ω.ord_pos
  obtain ⟨b, k⟩ := (h.exists_admissible (-Δ)).choose_spec
  rw [act, dite_eq_left h]
  generalize (h.exists_admissible (-Δ)).choose = A'' at b k
  rw [← sub_eq_zero, ← locMap_sub ω.regular q (poleAt_zero M ω b (h.of_sub p k)) (poleAt_zero M ω a (h.of_sub p e)), ← op_sub M b a]
  refine locMap_eq_zero ω.regular q ?_
  rw [← neg_mul]
  exact poleAt_op M ω (b.sub a) ((e.sub k).congr (.of_forall fun D => sub_sub_sub_cancel_left ..))

theorem act_of_admissible (h : Small ω.pri 0 A) (a : Admissible A) : act M ω Δ A = locMap _ _ (op M A) :=
  act_eq M ω p h a (.of_eq_zero (.of_forall fun _ => sub_self _))

theorem act_congr (h : Small ω.pri 0 A) (e : Small ω.pri (-Δ) fun D => A D - A' D) : act M ω Δ A = act M ω Δ A' := by
  obtain ⟨A'', b, k⟩ := h.exists_admissible (-Δ)
  rw [act_eq M ω p h b k, act_eq M ω p (h.of_sub p e) b ((k.sub e).congr (.of_forall fun D => sub_sub_sub_cancel_left ..))]

theorem act_add (h : Small ω.pri 0 A) (k : Small ω.pri 0 A') : act M ω Δ (fun D => A D + A' D) = act M ω Δ A + act M ω Δ A' := by
  obtain ⟨C, a, e⟩ := h.exists_admissible (-Δ)
  obtain ⟨C', a', e'⟩ := k.exists_admissible (-Δ)
  rw [act_eq M ω p h a e, act_eq M ω p k a' e',
    act_eq M ω p (h.add k) (a.add a') ((e.add e').congr (.of_forall fun D => (add_sub_add_comm ..).symm)), op_add M a a',
    locMap_add ω.regular (mul_pos p ω.ord_pos) (poleAt_zero M ω a (h.of_sub p e)) (poleAt_zero M ω a' (k.of_sub p e'))]

theorem act_mul (h : Small ω.pri 0 A) (k : Small ω.pri 0 B) : act M ω Δ (fun D => A D * B D) = (act M ω Δ A).comp (act M ω Δ B) := by
  obtain ⟨C, a, e⟩ := h.exists_admissible (-Δ)
  obtain ⟨C', a', e'⟩ := k.exists_admissible (-Δ)
  rw [act_eq M ω p h a e, act_eq M ω p k a' e',
    act_eq M ω p (h.mul_zero k) (a.mul a') (((e.mul_zero k).add ((h.of_sub p e).zero_mul e')).congr (.of_forall fun D => by
      simp only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel])), op_mul M a a',
    locMap_comp ω.regular (mul_pos p ω.ord_pos) (poleAt_zero M ω a (h.of_sub p e)) (poleAt_zero M ω a' (k.of_sub p e'))]

theorem act_zero : act M ω Δ (0 : Mat X Y) = 0 := by
  rw [act_of_admissible M ω p .zero .zero]
  refine locMap_eq_zero ω.regular (mul_pos p ω.ord_pos) ?_
  rw [← neg_mul]
  exact poleAt_op M ω .zero .zero

theorem act_sum {ι : Type} (s : Finset ι) {A : ι → Mat X Y} (h : ∀ i, Small ω.pri 0 (A i)) :
    act M ω Δ (fun D => ∑ i ∈ s, A i D) = ∑ i ∈ s, act M ω Δ (A i) := by
  induction s using Finset.cons_induction with
  | empty => exact act_zero M ω p
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    rw [act_add M ω p (h a) (.sum fun i _ => h i), ih]

theorem act_mem {U : L.Sub X.ι} {V : L.Sub Y.ι} (h : ∀ A : Mat X Y, Admissible A → (op M A).image U ≤ V) (A : Mat X Y) {x}
    (m : x ∈ redAt ω.v (Δ * ω.ord) U) : act M ω Δ A x ∈ redAt ω.v (Δ * ω.ord) V := by
  by_cases k : Small ω.pri 0 A
  · obtain ⟨C, a, e⟩ := k.exists_admissible (-Δ)
    rw [act_eq M ω p k a e]
    exact (redAt _ _).mono (h C a)
      (locMap_redAt ω.regular (mul_pos p ω.ord_pos) (poleAt_zero M ω a (k.of_sub p e)) U (Lin.Map.mem_image.2 ⟨x, m, rfl⟩))
  · rw [act, dite_eq_right k, Lin.Map.zero_apply]
    exact zero_mem _

theorem act_mem_ambient (A : Mat X Y) (x) : act M ω Δ A x ∈ amb M ω Δ Y :=
  act_mem M ω p (U := ⊤) (fun A a => Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (operator_mem_object M a x)) A
    (by rw [GaussianFoundations.Lax.map_top]; trivial)

theorem act_mem_pow {Q : L.Sub Unit} (q : On M.sitesᶜ Q) (A : Mat X Y) {x} (m : x ∈ (redAt ω.v (Δ * ω.ord) Q).pow X.ι) :
    act M ω Δ A x ∈ (redAt ω.v (Δ * ω.ord) Q).pow Y.ι := by
  rw [← GaussianFoundations.Lax.map_pow] at m ⊢
  exact act_mem M ω p (fun A a => image_pow_le (on_op M a) q) A m

theorem act_one {x} (m : x ∈ amb M ω Δ X) : act M ω Δ (fun _ => 1 : Mat X X) x = x := by
  rw [act_of_admissible M ω p .one .one, locMap_congr ω.regular (mul_pos p ω.ord_pos) (poleAt_zero M ω .one .one) (.ofMat _ 1)
    (fun x m => by simpa using op_one_apply M m) x m, locMap_ofMat]
  simp

theorem imAt_eq {κ : Type} [Finite κ] {f : L.Map X.ι κ} {V : L.Div} (m : f.Mor (fun _ => 0) fun _ => V) (o : HasOrder ω.v V (c * ω.ord)) :
    imAt ω.v (Δ * ω.ord) (imSheaf f (X.ob M) V) =
      (locMap _ _ (f.comp (op M (scal X (unif ω.pri c))))).image (amb M ω Δ X) := by
  have a := admissible_unif ω.pri c X
  have b := admissible_unif_inv ω.pri c X
  refine imAt_imSheaf ω.regular (mul_pos p ω.ord_pos) m o (neutral_object M X).1 (neg_mul c _ ▸ poleAt_op M ω a (small_unif ..))
    (poleAt_op M ω b (small_unif_inv ..)) fun x h => ⟨operator_mem_object M a x, operator_mem_object M b x, ?_⟩
  have e : (fun D => scal X (unif ω.pri c) D * scal X (unif ω.pri c)⁻¹ D) = fun _ => 1 :=
    funext fun D => by simp [scal, smul_smul, unif_ne]
  rw [← Lin.Map.comp_apply, ← op_mul M a b, e]
  exact op_one_apply M h

theorem rk_unif {t : ℝ} (h : 0 ≤ t) (le : t ≤ Δ) (X : Space) :
    rk ((act M ω Δ (scal X (unif ω.pri t))).image (amb M ω Δ X)) = (1 - t / Δ) * X.dim M.ultra := by
  have q := ω.ord_pos
  obtain ⟨V, o⟩ := ω.regular.exists_order (mul_nonneg h q.le)
  have := imAt_eq M ω p (X := X) (.one fun _ => o.effective) o
  rw [Lin.Map.one_comp, ← act_of_admissible M ω p ((small_unif ..).mono (by linarith)) (admissible_unif ..)] at this
  rw [← this, imSheaf_one (neutral_object M X).1, ω.regular.imAt_inf_ideal (mul_pos p q) o, GaussianFoundations.Motives.imAt_sheaf _ _ (neutral_object M X).1,
    GaussianFoundations.Motives.rk_redAt_inf_twistAt, GaussianFoundations.Motives.rk_twistAt _ (mul_nonneg h q.le) (by gcongr), rank_object_eq_dim, mul_div_mul_right _ _ q.ne']

end ShtukaTheory.Theta.Mx
