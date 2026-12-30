import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Order.Sub.Prod

namespace SteinbergRankThree.Picard.Slices
open DirectSum

variable {κ S S' : Type} [CommRing S] [CommRing S'] {sec : (κ → ℕ) → AddSubgroup S} {sec' : (κ → ℕ) → AddSubgroup S'}

variable (sec sec') in
structure Onto where
  map : (κ → ℕ) → S → S'
  mem_iff {a t} : t ∈ sec' a ↔ ∃ s ∈ sec a, map a s = t
  map_one : map 0 1 = 1
  map_add {a s t} : s ∈ sec a → t ∈ sec a → map a (s + t) = map a s + map a t
  map_mul {a b s t} : s ∈ sec a → t ∈ sec b → map (a + b) (s * t) = map a s * map b t

namespace Onto

variable (φ : Onto sec sec') {a : κ → ℕ} {s t : S}

theorem mem (h : s ∈ sec a) : φ.map a s ∈ sec' a := φ.mem_iff.2 ⟨s, h, rfl⟩

theorem map_zero : φ.map a 0 = 0 := by simpa using φ.map_add (zero_mem (sec a)) (zero_mem _)

theorem map_sub (h : s ∈ sec a) (k : t ∈ sec a) : φ.map a (s - t) = φ.map a s - φ.map a t := by
  rw [eq_sub_iff_add_eq, ← φ.map_add (sub_mem h k) k, sub_add_cancel]

def comap (a : κ → ℕ) (G : AddSubgroup S') : AddSubgroup S :=
  .ofSub {s | s ∈ sec a ∧ φ.map a s ∈ G} ⟨0, by simp [φ.map_zero]⟩ fun s h t k => by
    rw [← sub_eq_add_neg]; exact ⟨sub_mem h.1 k.1, φ.map_sub h.1 k.1 ▸ sub_mem h.2 k.2⟩

variable [SetLike.GradedMonoid sec]

theorem mul_mem_comap {b c} {G : AddSubgroup S'} (h : s ∈ sec a) (k : t ∈ sec b) (e : a + b = c) (m : φ.map a s * φ.map b t ∈ G) :
    s * t ∈ φ.comap c G := by subst e; exact ⟨SetLike.mul_mem_graded h k, φ.map_mul h k ▸ m⟩

theorem map_pow (h : s ∈ sec a) : ∀ n : ℕ, φ.map (n • a) (s ^ n) = φ.map a s ^ n
  | 0 => by simpa using φ.map_one
  | n + 1 => by rw [succ_nsmul, pow_succ, φ.map_mul (SetLike.pow_mem_graded n h) h, map_pow h n, pow_succ]

end Onto

variable (sec) in
theorem exists_onto [SetLike.GradedMonoid sec] (Z : Set ((κ → ℕ) × S)) :
    ∃ (S' : Type) (_ : CommRing S') (sec' : (κ → ℕ) → AddSubgroup S') (φ : Onto sec sec'), ∀ d, ∀ s ∈ sec d,
      φ.map d s = 0 ↔ ∀ D (E : Graded sec D), (∀ z ∈ Z, E.Kills z.1 z.2) → E.Kills d s := by
  classical
  have zero {D} (E : Graded sec D) (d) : E.Kills d 0 := fun a l x m => by rw [Graded.act_zero rfl l m]; exact zero_mem _
  have add {D} {E : Graded sec D} {d} {s t : sec d} (h : E.Kills d s) (k : E.Kills d t) : E.Kills d (s + t) := fun a l x m => by
    rw [E.act_add rfl l s.2 t.2 m]; exact add_mem (h a l x m) (k a l x m)
  let I : Ideal (⨁ a, sec a) :=
    { carrier := {f | ∀ D (E : Graded sec D), (∀ z ∈ Z, E.Kills z.1 z.2) → ∀ d, E.Kills d (f d)}
      zero_mem' := fun _ E _ => zero E
      add_mem' := fun h k D E z d => add (h D E z d) (k D E z d)
      smul_mem' := fun c f h D E z d => by
        rw [smul_eq_mul]
        induction c using DirectSum.induction_on with
        | zero => rw [zero_mul]; exact zero E d
        | add a b i j => rw [add_mul]; exact add i j
        | of e s =>
          by_cases o : e ≤ d
          · rw [coe_of_mul_apply_of_le _ _ _ _ o]
            intro a l x m
            have q : a + (d - e) + e = a + d := by rw [add_assoc, tsub_add_cancel_of_le o]
            rw [E.act_mul rfl q l s.2 (f _).2 m]
            exact E.act_bot q l s.2 (h D E z _ a (le_self_add.trans (q.trans_le l)) x m)
          · rw [coe_of_mul_apply_of_not_le _ _ _ _ o]; exact zero E d }
  let ψ (a) : sec a →+ _ ⧸ I := (Ideal.Quotient.mk I).toAddMonoidHom.comp (of (sec ·) a)
  refine ⟨_ ⧸ I, inferInstance, fun a => (ψ a).range,
    ⟨fun a s => if m : s ∈ sec a then ψ a ⟨s, m⟩ else 0, ?_, ?_, fun h k => ?_, fun h k => ?_⟩, fun d s m => ?_⟩
  · exact ⟨fun ⟨s, e⟩ => ⟨s, s.2, by simpa using e⟩, fun ⟨s, m, e⟩ => ⟨⟨s, m⟩, by simpa [m] using e⟩⟩
  · simp only [SetLike.one_mem_graded, dite_true]; rfl
  · simp only [h, k, add_mem h k, dite_true, ← map_add]; rfl
  · simp only [h, k, SetLike.mul_mem_graded h k, dite_true]
    exact (congrArg (Ideal.Quotient.mk I) (of_mul_of (A := (sec ·)) ⟨_, h⟩ ⟨_, k⟩)).symm
  · simp only [m, dite_true]
    refine Ideal.Quotient.eq_zero_iff_mem.trans (forall₃_congr fun D E _ => ⟨fun h => by simpa using h d, fun h e => ?_⟩)
    rw [coe_of_apply]
    split_ifs with q
    exacts [q ▸ h, zero E e]

end SteinbergRankThree.Picard.Slices
