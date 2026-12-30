import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ArtinMap
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.LieIdeleClassCodeGroup

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology RayClassTheory
open GaussianFoundations.Ideles (Place pnorm DegOne primeClass Onto U flow toFlow)
open Maass.Legs hiding Splits Artin
open Square (IsThetaCode)
variable {L : Lin} [World L] {F : Type} [Field F] [NumberField F] {Θ : Integers.Theta L} {Y Z : Flow}
  {div : Place F → L.Div} {N : Cover Θ Z} {M : ℕ} {z : Z} {c c' : Ideles.Class F}

structure Artin.Sharp [Sheaves L] [Places L] (A : Artin Z F) (N : Cover Θ Z) : Prop where
  prime {M : ℕ} : M ≠ 0 → ∀ᶠ w in Weil.usual N, ∀ c, (w, c) ∈ A.rel → ∃ 𝔭 : DegOne F, c / primeClass 𝔭.1 ∈ U F M
  mem : ∀ᶠ w in Weil.usual N, ∀ c g, (w, c) ∈ A.rel → (g⁻¹ * w * g, c) ∈ A.rel → g ∈ A.group

namespace Weil

theorem eq_one_of_levels (h : ∀ M ≠ 0, c ∈ U F M) : c = 1 := by_contra fun ne =>
  let ⟨M, n, s⟩ := Ideles.exists_U_subset (compl_singleton_mem_nhds (Ne.symm ne)); s (h M n) rfl

theorem div_mem_level (C : IdeleCode div M) (h : ∀ d, C.A (d * c) = C.A (d * c')) : c / c' ∈ U F M :=
  C.faithful _ fun d => by rw [← mul_comm_div, h, div_mul_cancel]

variable (div N) in
def HasCodes : Prop := ∀ M ≠ 0, ∃ C : IdeleCode div M, ∀ d, N.field (C.A d)

variable (f : Factors Θ.primes div)

variable (N) in
def family : Square.Family div {B // IsThetaCode div B ∧ ∀ d, N.field (B d)} N := ⟨(·.1), (·.2.1), (·.2.2), f⟩

variable {f} in
theorem act_code (h : (z, c) ∈ (family N f).rel) {B} (b : IsThetaCode div B) (m : ∀ d, N.field (B d)) (d) : N.act z (B d) = B (d * c) := h.2 ⟨B, b, m⟩ d

variable [Sheaves L] [Places L] [HasCopies L] (fields : HasNumberFields Θ)
include fields

section
variable {q : Onto F Y} {A : Y → L.Sub Unit} (C : LieCode div q A) (m : ∀ y, N.field (A y))
include C f

theorem group_le_group {Y : Flow} {ι : Type} [Finite ι] {θ : Classes Θ.primes Y} {B : Y → L.Sub ι} (b : θ.IsCode B) (n : ∀ y, N.field (B y))
    (h : ∀ᶠ 𝔭 in cofinite, Square.selecting Θ.primes div 𝔭 ⊆ θ.given) : group N m ≤ group N n := by
  refine group_le C f fields m (group_spec N n b).1 ?_
  filter_upwards [(group_spec N n b).2, most_le_likely (tendsto_fst_likely.eventually (eventually_primesAbove.2 h))] with x k h 𝔭 s
  exact k (h 𝔭 s.2.mem s)

theorem mem_group_iff : z ∈ group N m ↔ ∃ c, (z, c) ∈ (family N f).rel := by
  refine ⟨fun k => ?_, fun ⟨c, h⟩ => ⟨q.map c, by simpa using h.1.symm, q.surjective.forall.2 fun d => by simpa using act_code h C.code (fun _ => m _) d⟩⟩
  generalize family N f = T
  obtain ⟨θ, cls, code⟩ := Square.exists_classes f
  obtain ⟨w, p, h⟩ := ((flow F).isCompact_preimage_pos (isCompact_singleton (x := Z.pos z))).inter_iInter_nonempty
    (fun i => ⋂ d, {w | N.act z (T.A i d) = T.A i (d * (toFlow F).symm w)})
    (fun i => isClosed_iInter fun d => isClosed_eq continuous_const ((T.code i).continuous.comp (by fun_prop))) fun I => by
      obtain ⟨κ, _, B, b, mem, part⟩ : ∃ (κ : Type) (_ : Finite κ) (B : flow F → L.Sub κ), θ.IsCode B ∧ (∀ z, N.field (B z)) ∧
          ∀ w, (∀ y, N.act z (B y) = B (y * w)) → ∀ i ∈ I, ∀ d, N.act z (T.A i d) = T.A i (d * (toFlow F).symm w) := by
        induction I using Finset.cons_induction with
        | empty => exact ⟨_, _, _, θ.isCode_theta, fun _ => N.le (Θ.mem _), by simp⟩
        | cons i I _ h =>
          obtain ⟨κ, _, B, b, mem, part⟩ := h
          refine ⟨_, _, _, b.sum (code _ (T.code i)), fun z => Class.prod _ (mem z) (T.mem ..), fun w h => ?_⟩
          simp only [PHom.map_prod _ (mem _) (T.mem _ _), prod_eq_prod, forall_and] at h
          exact (Finset.forall_mem_cons ..).2 ⟨fun d => by simpa using h.2 (toFlow F d), part w h.1⟩
      exact (group_le_group f fields C m b mem (.of_forall fun 𝔭 x s => (cls 𝔭 x s).1) k).imp fun w h => ⟨h.1, by simpa only [Set.mem_iInter] using! part w h.2⟩
  exact ⟨(toFlow F).symm w, by simpa using p.symm, by simpa only [Set.mem_iInter] using! h⟩

end

theorem exists_rel (C : IdeleCode div M) (m : ∀ d, N.field (C.A d)) (p : Z.pos z = Ideles.pos c) (h : ∀ d, N.act z (C.A d) = C.A (d * c)) :
    ∃ u ∈ U F M, (z, c * u) ∈ (family N f).rel := by
  obtain ⟨Y, q, A, l, e⟩ := C.exists_lieCode
  obtain ⟨c', k⟩ := (mem_group_iff (z := z) f fields l (q.surjective.forall.2 fun d => e d ▸ m d)).1
    ⟨q.map c, by simp [p], q.surjective.forall.2 fun d => by rw [← map_mul, e, e, h]⟩
  exact ⟨c' / c, div_mem_level C fun d => by rw [← h, act_code k C.isThetaCode m], by simpa⟩

namespace HasCodes
variable (H : HasCodes div N)
include H

omit fields in
theorem exists_lie (n : M ≠ 0) : ∃ (Y : Flow) (q : Onto F Y) (A : _), LieCode div q A ∧ (∀ y, N.field (A y)) ∧
    ∀ {c c'}, (∀ d, A (q.map (d * c)) = A (q.map (d * c'))) → c / c' ∈ U F M := by
  obtain ⟨C, m⟩ := H M n
  obtain ⟨Y, q, A, l, e⟩ := C.exists_lieCode
  exact ⟨Y, q, A, l, q.surjective.forall.2 fun d => e d ▸ m d, fun h => div_mem_level C (by simpa only [e] using h)⟩

def artin : Artin Z F where
  rel := (family N f).rel
  closed := (family N f).closed
  isOpen := by
    obtain ⟨Y, q, A, C, m, -⟩ := H.exists_lie one_ne_zero
    simpa only [← mem_group_iff f fields C m] using! C.isOpen f N m
  pos_eq h := h.1
  surjective := (family N f).surjective
  eq_one h := eq_one_of_levels fun M n => (H M n).elim fun C m => C.faithful _ fun d => by rw [← act_code h C.isThetaCode m, N.act.one_apply (m d)]

theorem group_eq {q : Onto F Y} {A} (C : LieCode div q A) (m : ∀ y, N.field (A y)) : (H.artin f fields).group = group N m :=
  Subgroup.ext fun _ => (Artin.mem_group _).trans (mem_group_iff f fields C m).symm

theorem mem_rel (p : Z.pos z = Ideles.pos c) (h : ∀ M ≠ 0, ∃ C : IdeleCode div M, (∀ d, N.field (C.A d)) ∧ ∀ d, N.act z (C.A d) = C.A (d * c)) :
    (z, c) ∈ (H.artin f fields).rel := by
  have ex M n := (h M n).elim fun C m => exists_rel f fields C m.1 p m.2
  obtain ⟨u, -, k⟩ := ex 1 one_ne_zero
  obtain rfl : u = 1 := eq_one_of_levels fun M n => (ex M n).elim fun w l => mul_left_cancel ((H.artin f fields).unique k l.2) ▸ l.1
  rwa [mul_one] at k

theorem isTrue : (H.artin f fields).IsTrue N div := by
  obtain ⟨Y, q, A, C, m, -⟩ := H.exists_lie one_ne_zero
  have eq := H.group_eq f fields C m
  refine ⟨f, eq ▸ index_group C f fields m, fun n => ?_, fun b m h => act_code h b m, fun b n h => eq ▸ group_le_group f fields C m b n h⟩
  obtain ⟨C, m⟩ := H _ n
  obtain ⟨Y, q, A, l, e⟩ := C.exists_lieCode
  filter_upwards [l.frobenius f N (q.surjective.forall.2 fun d => e d ▸ m d)] with x h 𝔭 s z per p
  exact exists_rel f fields C m (by simpa) fun d => by simpa only [← map_mul, e] using h 𝔭 s z per p (q.map d)

theorem sharp : (H.artin f fields).Sharp N := by
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨Y, q, A, C, m, sep⟩ := H.exists_lie n
    filter_upwards [usual_class C f fields m] with w h c k
    exact (h ((mem_group_iff f fields C m).2 ⟨c, k⟩)).imp fun 𝔭 h => sep fun d => by rw [← act_code k C.code fun _ => m _, h.1, map_mul]
  obtain ⟨Y, q, A, C, m, -⟩ := H.exists_lie one_ne_zero
  filter_upwards [usual_class C f fields m] with w h c g k l
  obtain ⟨𝔭, e, h⟩ := h ((mem_group_iff f fields C m).2 ⟨c, k⟩)
  exact H.group_eq f fields C m ▸ h g (q.surjective.forall.2 fun d => by rw [act_code l C.code fun _ => m _, ← act_code k C.code fun _ => m _, e])

end HasCodes
end Weil
end SteinbergRankThree
