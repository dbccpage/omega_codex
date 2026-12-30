import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.Main
import Gln.GaussianModel.QuaternionForms.Rings.Action.Main
import Gln.GaussianModel.QuaternionForms.Length.Rank.Theorems
import Gln.GaussianModel.QuaternionForms.Length.Level.Theorems

noncomputable section
namespace QuaternionForms.Square
open GaussianFoundations.Laurent PowerSeries Submodule MulOpposite
open scoped ENNReal

section
variable {B κ : Type} [Ring B] [Fintype κ] {a u : B⟦X⟧} {e : κ → B} {ι : κ → B⟦X⟧} {s : B} {S : Set B}

def Passes (a : B⟦X⟧) (e : κ → B) (ι : κ → B⟦X⟧) (s : B) : Prop := Commute (C s) a ∧ ∀ j, Commute s (e j) ∧ Commute (C s) (ι j)

theorem Passes.sum (c : Passes a e ι s) (r : κ → B) : ∑ j, ι j * C (s * r j) = C s * ∑ j, ι j * C (r j) := by
  simp only [Finset.mul_sum, map_mul, fun j => (c.2 j).2.left_comm]

theorem Passes.rem (c : Passes a e ι s) (h : Division a e ι) (u j) : h.rem (C s * u) j = s * h.rem u j := by
  rw [h.rem_eq (r := fun j => s * h.rem u j) (by rw [c.sum, ← mul_sub]; exact c.1.mem_stab _ (h.sub_rem u)), ← (c.2 j).1.left_comm, h.idem_rem]

variable (h : Division a e ι) (c : ∀ s ∈ S, Passes a e ι s)
include c

theorem divide_span (m : u ∈ span B⟦X⟧ᵐᵒᵖ (C '' S)) :
    (∀ j, h.rem u j ∈ span Bᵐᵒᵖ S) ∧ ∃ q ∈ span B⟦X⟧ᵐᵒᵖ (C '' S), u - ∑ j, ι j * C (h.rem u j) = a * q := by
  induction m using closure_induction with
  | zero => exact ⟨by simp, 0, by simp⟩
  | add x y _ _ p q =>
    obtain ⟨p, x', mx, ex⟩ := p; obtain ⟨q, y', my, ey⟩ := q
    exact ⟨fun j => by simpa using add_mem (p j) (q j), _, add_mem mx my, by simp [mul_add, ← ex, ← ey, Finset.sum_add_distrib, sub_add_sub_comm]⟩
  | smul_mem r _ m =>
    obtain ⟨s, m, rfl⟩ := m
    obtain ⟨q, o⟩ := mem_img.1 (h.sub_rem r.unop)
    simp only [smul_eq_mul_unop, (c s m).rem h, (c s m).sum, ← mul_sub, o]
    exact ⟨fun j => RIdeal.mul_mem (subset_span m) _, _, RIdeal.mul_mem (subset_span (Set.mem_image_of_mem _ m)) q, (c s m).1.left_comm _⟩

theorem mem_iff_rem : u ∈ span B⟦X⟧ᵐᵒᵖ (C '' S) ⊔ img a ↔ ∀ j, h.rem u j ∈ span Bᵐᵒᵖ S := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · obtain ⟨x, mx, y, my, rfl⟩ := mem_sup.1 m
    simpa [h.rem_eq_zero.2 my] using (divide_span h c mx).1
  have (j r) (m : r ∈ span Bᵐᵒᵖ S) : ι j * C r ∈ span B⟦X⟧ᵐᵒᵖ (C '' S) := by
    induction m using span_induction with
    | zero => simp
    | add _ _ _ _ p q => simpa [mul_add] using add_mem p q
    | smul r _ _ p => simpa [mul_assoc] using RIdeal.mul_mem p (C r.unop)
    | mem s m => exact ((c s m).2 j).2.eq ▸ RIdeal.mul_mem (subset_span (Set.mem_image_of_mem _ m)) _
  simpa using add_mem_sup (sum_mem fun j (_ : j ∈ Finset.univ) => this j _ (m j)) (h.sub_rem u)

end

variable {E B : Type} [VField E] [NRing B] {φ : 𝒪 E →ᵣ B} {I : RIdeal B} {m n : ℝ} {γ : Type*} [MulAction 𝔖 γ] {z : γ} {a b : B⟦X⟧}
  {M : Submonoid B} {S : Set B} {s g : B} {w : 𝒪 E}

def Free (φ : 𝒪 E →ᵣ B) (I : RIdeal B) (m : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (e : κ → 𝒪 E) (ι : κ → B), IsBasisMod φ.toRingHom I e ι ∧ ∑ j, ‖(e j : E)‖ = m

def Div (φ : 𝒪 E →ᵣ B) (M : Submonoid B) (a : B⟦X⟧) (m : ℝ) : Prop := ∃ (κ : Type) (_ : Fintype κ) (e : κ → 𝒪 E) (ι : κ → B⟦X⟧),
  Division a (fun j => φ (e j)) ι ∧ ∑ j, ‖(e j : E)‖ = m ∧ ∀ s ∈ M, Commute (C s) a ∧ ∀ j, e j ⫫ s ∧ Commute (C s) (ι j)

theorem passes {κ : Type} {e : κ → 𝒪 E} {ι : κ → B⟦X⟧} (h : Commute (C s) a ∧ ∀ j, e j ⫫ s ∧ Commute (C s) (ι j)) : Passes a (fun j => φ (e j)) ι s :=
  ⟨h.1, fun j => ⟨(φ.apart (h.2 j).1).symm.comm, (h.2 j).2⟩⟩

def up (φ : 𝒪 E →ᵣ B) : 𝒪 E →ᵣ B⟦X⟧ := (Series.constHom Unit B).comp φ

@[simp] theorem up_apply : up φ w = C (φ w) := rfl

namespace Free

theorem self : Free (.id (𝒪 E)) ⊥ 1 := ⟨Unit, inferInstance, 1, 1, ⟨by simp, by simp, fun f => ⟨fun _ => f, by simp⟩, by simp +contextual⟩, by simp⟩

theorem fresh (h : Free φ I m) (k : I ⫫ z) :
    ∃ (κ : Type) (_ : Fintype κ) (e : κ → 𝒪 E) (ι : κ → B), IsBasisMod φ.toRingHom I e ι ∧ ∑ j, ‖(e j : E)‖ = m ∧ e ⫫ z ∧ ι ⫫ z := by
  obtain ⟨κ, _, e, ι, h, r⟩ := h
  obtain ⟨g, i, o⟩ := k.exists_copy (e, ι)
  exact ⟨κ, _, g • e, g • ι, i ▸ h.smul (fun g b => (φ.map_smul' g b).symm) g, by simpa using r, prod_apart.1 o⟩

theorem along_eq {κ : Type} [Fintype κ] {e : κ → 𝒪 E} {ι : κ → B} (h : IsBasisMod φ.toRingHom I e ι) (G : Gauge (𝒪 E)ᵐᵒᵖ) (s : φ w ∈ RIdeal.stab I)
    (c : ∀ j, Commute (φ w) (ι j)) (d : ∀ j, Commute w (e j)) : G.along φ.toRingHom ⊤ (img (φ w) ⊔ I) = ∑ j, G (img (e j)) (img w) := by
  let f : (κ → 𝒪 E) →ₛₗ[φ.toRingHom.op] B :=
    ⟨⟨fun r => ∑ j, ι j * φ (r j), by simp [mul_add, Finset.sum_add_distrib]⟩, fun _ _ => by simp [Finset.sum_mul, mul_assoc]⟩
  have fw (r : κ → 𝒪 E) : f (fun j => w * r j) = φ w * f r := by simp [f, Finset.mul_sum, fun j => (c j).left_comm]
  rw [Gauge.along, G.comap_apply f (X := ⊤) (by simp) fun y _ => ⟨h.rem y, trivial, mem_sup_right (h.sub_rem y)⟩]
  simp only [G.img_left, ← G.pi (M := fun _ : κ => 𝒪 E), pi_top]; congr 1; ext r
  simp only [mem_comap, mem_img_sup, mem_pi, Set.mem_univ, RIdeal.mem_colon, mem_img, forall_const]
  refine ⟨fun ⟨x, m⟩ j => ⟨e j * h.rem x j, ?_⟩, fun m => ?_⟩
  · have : f (r - fun j => w * h.rem x j) ∈ I := by
      rw [map_sub, fw, ← sub_add_sub_cancel _ (φ w * x), ← mul_sub]; exact add_mem m (s _ (h.sub_rem x))
    simpa [mul_sub, sub_eq_zero, (d j).left_comm] using h.free _ this j
  · choose x o using m
    exact ⟨f x, by rw [← fw, ← funext o]; exact (sub_eq_zero.2 (h.sum_idem r).symm) ▸ I.zero_mem⟩

theorem len_eq (h : Free φ I m) (k : I ⫫ w) (s : φ w ∈ RIdeal.stab I) : Len.along φ.toRingHom ⊤ (img (φ w) ⊔ I) = .ofReal m * len (w : E) := by
  replace h := h.fresh k; obtain ⟨κ, _, e, ι, h, rfl, p, q⟩ := h
  rw [along_eq h _ s (fun j => (φ.apart (q.apply j).symm).comm) fun j => (p.apply j).symm.comm, ENNReal.ofReal_sum_of_nonneg (by simp), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by simpa using Len_img_idem_mul (a := 1) (h.idem j) one_apart.symm (p.apply j)

theorem reg (h : Free φ I m) (ps : s ∈ RIdeal.stab I) (pg : g ∈ RIdeal.stab I) (r : RIdeal.colon I s ≤ I) (l : img s ≤ I ⊔ img g) :
    RIdeal.colon I g ≤ I := by
  obtain ⟨κ, _, e, ι, h, -⟩ := h
  set G := Rk.along φ.toRingHom
  have fin : G ⊤ I ≠ ∞ := by have := along_eq (w := 0) h Rk (by simp) (by simp) (by simp); simp at this; simp [G, this]
  have le : G ⊤ I ≤ G ⊤ (RIdeal.colon I g) := by
    rw [← G.img_left, ← G.self_sup (img g)]; exact (G.anti_right r).trans (G.img_left s I ▸ G.mono_left l)
  have z : G (RIdeal.colon I g) I = 0 :=
    nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left fin).1 ((add_le_add le le_rfl).trans (by rw [G.add_of_le le_top pg, add_zero])))
  intro u m
  let F : (κ → 𝒪 E) →ₛₗ[φ.toRingHom.op] B :=
    ⟨⟨fun r => ∑ j, ι j * φ (r j), by simp [mul_add, Finset.sum_add_distrib]⟩, fun _ _ => by simp [Finset.sum_mul, mul_assoc]⟩
  let p : (κ → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] κ → 𝒪 E := ⟨⟨(e * ·), mul_add e⟩, fun _ _ => funext fun _ => (mul_assoc ..).symm⟩
  have o (y) (m : y ∈ RIdeal.colon I g) : F (h.rem y) ∈ RIdeal.colon I g := (Submodule.sub_mem_iff_right _ m).1 (pg _ (h.sub_rem y))
  rw [show G = Rk.comap _ from rfl, Rk.comap_apply F (X := (RIdeal.colon I g).comap F) (fun _ m => mem_sup_left (mem_comap.1 m))
    fun y m => ⟨_, o y m, h.sub_rem y⟩] at z
  have := (saturated_bot_pi (A := 𝒪 E) (ι := κ)).comap p
    (nonpos_iff_eq_zero.1 (le_of_le_of_eq (Rk.anti_right fun r m => funext (h.free r m)) z)) (o u m)
  exact h.rem_eq_zero.1 (funext fun j => (h.idem_rem u j).symm.trans (congrFun this j))

end Free

namespace Div

theorem one : Div φ M 1 0 := ⟨Empty, inferInstance, 0, 0, ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩, by simp, by simp⟩

theorem mul (h : Div φ M a m) (k : Div φ M b n) : Div φ M (a * b) (m + n) := by
  obtain ⟨κ, _, e, ι, h, rfl, p⟩ := h; obtain ⟨κ', _, e', ι', k, rfl, q⟩ := k
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim e e', Sum.elim ι fun j => a * ι' j, ?_, by simp, fun s m => ⟨(p s m).1.mul_right (q s m).1,
    Sum.forall.2 ⟨(p s m).2, fun j => ((q s m).2 j).imp_right (p s m).1.mul_right⟩⟩⟩
  convert h.times k with (j | j) <;> rfl

theorem pow (h : Div φ M a m) (n : ℕ) : Div φ M (a ^ n) (n * m) := by
  induction n with
  | zero => simpa using one
  | succ n q => simpa [pow_succ, add_mul] using q.mul h

theorem nonneg (h : Div φ M a m) : 0 ≤ m := by obtain ⟨κ, _, e, ι, h, rfl, p⟩ := h; positivity

theorem reg (h : Div φ M a m) (l : S ⊆ M) : RIdeal.colon (span B⟦X⟧ᵐᵒᵖ (C '' S)) a ≤ span _ (C '' S) := fun u o => by
  obtain ⟨κ, _, e, ι, h, -, p⟩ := h
  obtain ⟨q, m, e⟩ := (divide_span h (fun s m => passes (p s (l m))) (RIdeal.mem_colon.1 o)).2
  rwa [sub_eq_zero.1 (h.regular (f := u - q) (by simpa [h.rem_eq_zero.2 (mul_mem_img a u), mul_sub, sub_eq_zero] using e))]

theorem reg_sup (h : Div φ M a m) (l : S ⊆ M) (o : s ∈ M) (r : RIdeal.colon (span Bᵐᵒᵖ S) s ≤ span _ S) :
    RIdeal.colon (span B⟦X⟧ᵐᵒᵖ (insert a (C '' S))) (C s) ≤ span _ (insert a (C '' S)) := fun u => by
  obtain ⟨κ, _, e, ι, h, -, p⟩ := h
  rw [span_insert, sup_comm, ← img]
  simp only [RIdeal.mem_colon, mem_iff_rem h fun s m => passes (p s (l m)), (passes (p s o)).rem h]
  exact fun m j => r (m j)

theorem _root_.QuaternionForms.Square.span_apart [Nominal γ] (fin : S.Finite) (h : ∀ s ∈ S, s ⫫ z) : (span Bᵐᵒᵖ S : RIdeal B) ⫫ z := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact .of_fixed (by simp)
  | insert _ _ q => rw [span_insert]; exact RIdeal.sup_apart (img_apart (h _ (.inl rfl))) (q fun s m => h s (.inr m))

theorem free (h : Div φ M a m) (inj : Function.Injective φ) (l : S ⊆ M) (fin : S.Finite) (k : Free φ (span _ S) n) : Free (up φ) (span _ (insert a (C '' S))) (n * m) := by
  obtain ⟨κ, _, e, ι, h, rfl, p⟩ := h
  replace k := k.fresh (z := e) (span_apart fin fun s m => (pi_apart.2 fun j => ((p s (l m)).2 j).1).symm)
  obtain ⟨κ', _, e', ι', k, rfl, ae, aι⟩ := k
  replace ae (i j) : e' i ⫫ e j := ((ae.apply i).symm.apply j).symm
  replace aι (i j) : Commute (φ (e j)) (ι' i) := (φ.apart ((aι.apply i).symm.apply j)).comm
  have id (j) : e j * e j = e j := inj (by simpa using h.idem j)
  rw [span_insert, sup_comm, ← img]
  have c (s) (m : s ∈ S) := passes (φ := φ) (p s (l m))
  have st (j) : span Bᵐᵒᵖ S ≤ RIdeal.colon (span _ S) (φ (e j)) :=
    span_le.2 fun s m => RIdeal.mem_colon.2 (((c s m).2 j).1.eq ▸ RIdeal.mul_mem (subset_span m) _)
  have rem (r : κ × κ' → 𝒪 E) (j) : h.rem (∑ n, ι n.1 * C (ι' n.2) * (up φ).toRingHom (r n)) j = φ (e j) * ∑ i, ι' i * φ (r (j, i)) :=
    h.rem_eq (r := fun j => ∑ i, ι' i * φ (r (j, i))) (by simp [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]) j
  refine ⟨κ × κ', inferInstance, fun n => e' n.2 * e n.1, fun n => ι n.1 * C (ι' n.2), ⟨fun (j, i) => ?_, fun (j, i) => ?_,
    fun f => ⟨fun n => k.rem (h.rem f n.1) n.2, (mem_iff_rem h c).2 fun j => ?_⟩, fun r m (j, i) => ?_⟩, ?_⟩
  · rw [(ae i j).symm.comm.mul_mul_mul_comm, k.idem, id]
  · have : ι' i * φ (e' i) = ι' i := k.mul i
    change ι j * C (ι' i) * C (φ _) = _
    rw [mul_assoc, ← map_mul C, map_mul φ, ← mul_assoc, this, ← (aι i j).eq, map_mul, ← mul_assoc, h.mul]
  · rw [map_sub, Pi.sub_apply, rem]; simpa [mul_sub, h.idem_rem] using st j (k.sub_rem (h.rem f j))
  · have := (mem_iff_rem h c).1 m j
    rw [rem] at this
    rw [mul_assoc]; exact k.free (fun i => e j * r (j, i)) (by simpa [Finset.mul_sum, fun i => (aι i j).left_comm] using this) i
  · rw [Fintype.sum_prod_type_right, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Apart.rank_mul (x := (e' i : E)) (y := e j) (by have := ae i j; apart)

end Div
end QuaternionForms.Square
