import Gln.GaussianModel.Foundations.LinearAlgebra.Homomorphisms
import Gln.GaussianModel.Foundations.Classes.DirectSums

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Lin.Sub Function
variable {L : Lin} {ι R F G F' G' A Ω : Type} [Finite ι] [Finite F] [Finite G] [Finite F'] [Finite G']

def part (e : G → F) (N : L.Sub (F × ι)) : L.Sub (G × ι) := N.map (.pull fun p => (e p.1, p.2))

theorem mem_part {e : G → F} {N : L.Sub (F × ι)} {y} : y ∈ part e N ↔ ∃ x ∈ N, (fun p => x (e p.1, p.2)) = y := by simp [part]

theorem part_pi_le (e : G → F) (Y : F → L.Sub ι) : part e (pi Y) ≤ pi fun a => Y (e a) := by
  intro _ h; obtain ⟨x, m, rfl⟩ := mem_part.1 h; exact mem_pi.2 fun _ => mem_pi.1 m _

section
variable [Finite R] (e : R × G ≃ F) {N N' : R → L.Sub (G × ι)}

def glue (N : R → L.Sub (G × ι)) : L.Sub (F × ι) := (pi N).reindex ((Equiv.prodAssoc ..).symm.trans (e.prodCongr (.refl ι)))

@[simp] theorem mem_glue {x} : x ∈ glue e N ↔ ∀ r, (fun p => x (e (r, p.1), p.2)) ∈ N r := by simp [glue]

theorem glue_mono (l : ∀ r, N r ≤ N' r) : glue e N ≤ glue e N' := fun _ h => (mem_glue e).2 fun r => l r ((mem_glue e).1 h r)

theorem glue_pi (Y : F → L.Sub ι) : glue e (fun r => pi fun a => Y (e (r, a))) = pi Y := by ext; simp [← e.forall_congr_right]

theorem le_glue (N : L.Sub (F × ι)) : N ≤ glue e fun r => part (fun a => e (r, a)) N := fun x h => (mem_glue e).2 fun _ => mem_part.2 ⟨x, h, rfl⟩

theorem class_glue (P : Class L) (h : ∀ r, P (N r)) : P (glue e N) := P.reindex (P.pi h)

theorem glue_le_part (e' : R × G' ≃ F') {f : F' → F} {g : G' → G} (h : ∀ r a, f (e' (r, a)) = e (r, g a)) :
    glue e' (fun r => part g (N r)) ≤ part f (glue e N) := fun y m => by
  choose x m q using fun r => mem_part.1 ((mem_glue e').1 m r)
  refine mem_part.2 ⟨fun p => x (e.symm p.1).1 ((e.symm p.1).2, p.2), by simpa, funext fun ⟨b, i⟩ => ?_⟩
  obtain ⟨⟨r, a⟩, rfl⟩ := e'.surjective b
  simpa [h] using congrFun (q r) (a, i)

end

variable [Ranked L] [Fintype R]

@[simp] theorem rk_glue (e : R × G ≃ F) (N : R → L.Sub (G × ι)) : rk (glue e N) = ∑ r, rk (N r) := by simp [glue]

theorem excess_glue₂ (e : R × G ≃ F) (N N' : R → L.Sub (G × ι)) : exc (glue e N) (glue e N') = ∑ r, exc (N r) (N' r) := by
  simp only [excess_eq_rank_sub_rank_inf₂, show glue e N ⊓ glue e N' = glue e fun r => N r ⊓ N' r by ext; simp [forall_and], rk_glue, Finset.sum_sub_distrib]

variable [AddCommGroup A] [AddCommGroup Ω]

theorem exists_orbits [Finite Ω] (j : A →+ Ω) (i : Injective j) : ∃ (R : Type) (_ : Fintype R) (ρ : R → Ω), Fintype.card R * Nat.card A = Nat.card Ω ∧
    (∀ ω, ∃ r l, ρ r + j l = ω) ∧ ∀ {F : Type} (u : F → Ω), ∃ e : R × F × A ≃ F × Ω, ∀ r p, e (r, p) = (p.1, ρ r + (u p.1 + j p.2)) := by
  have b : Bijective fun p : (Ω ⧸ j.range) × A => p.1.out + j p.2 := by
    refine ⟨fun p q h => ?_, fun ω => ?_⟩
    · have z l : ((j l : Ω) : Ω ⧸ j.range) = 0 := by simp
      have e : p.1 = q.1 := by simpa only [QuotientAddGroup.mk_add, z, add_zero, QuotientAddGroup.out_eq'] using congrArg (QuotientAddGroup.mk (s := j.range)) h
      exact Prod.ext e (i (by simpa [e] using h))
    · obtain ⟨⟨_, l, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add j.range ω
      exact ⟨(ω, -l), by simp [h]⟩
  let := Fintype.ofFinite (Ω ⧸ j.range)
  refine ⟨Ω ⧸ j.range, this, (·.out), by simpa only [Nat.card_prod, Fintype.card_eq_nat_card] using Nat.card_eq_of_bijective _ b,
    fun ω => Prod.exists.1 (b.2 ω), fun u => ⟨((Equiv.prodAssoc ..).symm.trans (((Equiv.prodComm ..).prodCongr (.refl _)).trans (Equiv.prodAssoc ..))).trans
      (.prodCongrRight fun a => (Equiv.ofBijective _ b).trans (.addLeft (u a))), fun r p => Prod.ext rfl (add_left_comm ..)⟩⟩

end GaussianFoundations.Points.Construction.Transport
