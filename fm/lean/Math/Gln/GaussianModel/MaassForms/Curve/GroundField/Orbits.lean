import Gln.GaussianModel.MaassForms.Curve.Frames

noncomputable section

namespace Maass.GenericPoints

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function MulAction

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P]

open Classical in
theorem exists_part (E : Divisor G P) (x : P) : ∃ ψ : Profile G, ∀ y, ψ.about x y = if y ∈ orbit G x then E y else 0 := by
  let A : Divisor G P := ⟨fun y => if y ∈ orbit G x then E y else 0, fun y => by split <;> simp,
    fun y => by
      simp only [← orbit_eq_iff, orbit_smul]
      exact (E.continuous_orbit y).if_const _ continuous_const,
    E.eventually_zero.mono fun y h => by simp [h]⟩
  obtain ⟨ψ, e⟩ := Divisor.exists_about (E := A) (x := x) fun y h => by_contra fun n => h (ite_eq_right n)
  exact ⟨ψ, fun y => by rw [e]; rfl⟩

theorem class_K (N : Class Ω) {T : Frame Ω G P} {E : Divisor G P} (z : N (T.K 0)) (h : ∀ y, E y ≠ 0 → ∀ ψ : Profile G, N (T.K (ψ.about y))) :
    N (T.K E) := by
  obtain ⟨n, α, x, p, e⟩ := E.exists_cells univ_mem
  choose ψ a using fun i => exists_part E (x i)
  have : (Finset.univ.sup fun i => (ψ i).about (x i)) = E := by
    refine (Finset.sup_le fun i _ => Divisor.le_def.2 fun y => by rw [a]; split <;> simp).antisymm (Divisor.le_def.2 fun y => ?_)
    by_cases o : E y = 0
    · simp [o]
    rw [← e, Divisor.sum_apply] at o
    obtain ⟨i, m, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
    exact le_trans (by rw [a, ite_eq_left (Divisor.support_about _ _ o)]) (Divisor.le_def.1 (Finset.le_sup (f := fun i => (ψ i).about (x i)) m) y)
  exact this ▸ Finset.sup_induction (p := fun E => N (T.K E)) z (fun _ a _ b => T.K_sup .. ▸ N.inf a b) fun i _ => h _ (p i).2.ne' _

theorem rk_pi_inf_graph {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (X : Bool → Ω.Sub Unit) :
    rk (pi X ⊓ Θ.comap (.pull (Sum.elim (false, ·) (true, ·)))) = rk (turn Θ (X false) ⊓ X true) := by
  have e (x : Bool × Unit → Ω.M) : (fun k => x (Sum.elim (false, ·) (true, ·) k)) = Sum.elim (fun _ => x (false, ())) fun _ => x (true, ()) := by
    ext (_ | _) <;> rfl
  rw [← rk_map_eq (f := .pull (true, ·))]
  · congr 1; ext y
    simp only [Lin.Sub.mem_map, mem_inf, Lin.Sub.mem_pi, Lin.Sub.mem_comap, Mat.pull_app, e, mem_turn]
    constructor
    · rintro ⟨x, ⟨a, b⟩, rfl⟩; exact ⟨⟨_, a false, fun _ => b⟩, a true⟩
    · rintro ⟨⟨x, a, b⟩, c⟩; exact ⟨fun i => cond i.1 y x (), ⟨Bool.forall_bool.2 ⟨a, c⟩, b ()⟩, rfl⟩
  · simp only [mem_inf, Lin.Sub.mem_comap, Mat.pull_app, e]
    intro x m z
    ext ⟨_ | _, _⟩
    exacts [congrFun ((p.packs.zero_iff m.2).2 z) (), congrFun z ()]

end Maass.GenericPoints
