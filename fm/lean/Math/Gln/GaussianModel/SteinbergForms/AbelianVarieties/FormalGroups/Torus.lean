import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.PeriodicCurves
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.ArtinHasse

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open NumberField Formal Filter Topology PowerSeries

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} (α : A.Power κ M) {φ : Qbar →+* Qbar} {P : QPlace} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ]

theorem exists_torus [A.Algebraic] {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C] (s : P.Separates M)
    (f : P.Frobenius 1 φ) {b c} (fr : α.Frame Λ P.p b) {X : Model A Λ P} (n : α.Normal φ X b c) {i} (o : φ.comp (α.type i) = α.type i)
    (e : Qbar →+* C) (h : ∀ x, ‖e x‖₊ = P.v x) : ∃ Ω : C, ‖Ω‖ = ‖e (c (α.type i) 0)‖ ∧
    ∀ d, ‖PowerSeries.coeff d ((PowerSeries.exp C).subst (typical P.p (fun j => e (c (α.type i) j) / Ω) ()))‖ ≤ 1 := by
  let H := Host.mk Λ b fr X
  replace h x : ‖e x‖ = P.v x := congrArg NNReal.toReal (h x)
  have co d : (∃ j, P.p ^ j = d ∧ ∀ w : ℕ → C, coeff d (typical P.p w ()) = w j) ∨ (¬∃ j, P.p ^ j = d) ∧ ∀ w : ℕ → C, coeff d (typical P.p w ()) = 0 :=
    (em (∃ j, P.p ^ j = d)).imp (.imp (by rintro j rfl; exact ⟨rfl, fun _ => coeff_typical j⟩))
      fun z => ⟨z, fun _ => coeff_typical_eq_zero (by simpa [Finsupp.unique_single_eq_iff] using z)⟩
  have lim {x : ℕ → ℕ → C} {w} (a : ∀ m, Ghost (typical P.p (x m) ())) (t : ∀ j, Tendsto (x · j) atTop (𝓝 (w j))) : Ghost (typical P.p w ()) :=
    ghost_of_tendsto a fun d => by obtain ⟨j, -, k⟩ | ⟨-, k⟩ := co d <;> simp [k, t]
  have ratio (m : ℕ) : ∀ θ β, α.Top φ P (α.type i) θ → β ∈ α.good φ P (α.type i) 0 → ∃ w, Ghost (typical P.p w ()) ∧ ∀ j < m, w j = e (β j / θ j) := by
    induction m with
    | zero => exact fun _ _ _ _ => ⟨fun _ => 0, by simpa using ghost_zero, by simp⟩
    | succ m ih =>
      intro θ β t g
      obtain ⟨r, q, -⟩ := H.exists_ratio s f t g
      have d := good_div (sub_mem g (good_scale t.mem r)) (by simp [q]) one_pos
      rw [turn_one, o] at d
      obtain ⟨w, a, k⟩ := ih _ _ (H.top_shift s f t (l := 1) (k := i) o) d
      have z j : θ j ≠ 0 := by simpa using H.top_ne_zero s f (H.top_shift s f t (Function.iterate_fixed o j))
      refine ⟨fun j => e r ^ P.p ^ j + if j = 0 then 0 else P.p * w (j - 1), ?_, ?_⟩
      · convert (ghost_pow (p := P.p) (c := e r) (by rw [← map_natCast e, h]; exact P.v_lt) (by rw [h]; exact P.v_le r)).add (a.expand P.prime.ne_zero) using 1
        refine PowerSeries.ext fun d => ?_
        rw [map_add, coeff_smul, coeff_expand]
        obtain ⟨_ | j, rfl, k⟩ | ⟨z, k⟩ := co d <;> simp only [k]
        · simp [P.prime.ne_one]
        · simp [pow_succ, P.prime.ne_zero, coeff, coeff_typical]
        · obtain ⟨j, l, -⟩ | ⟨-, k⟩ := co (d / P.p)
          exacts [by simp [show ¬P.p ∣ d from fun m => z ⟨j + 1, by rw [pow_succ, l, Nat.div_mul_cancel m]⟩], by simp [k]]
      · rintro (_ | j) l
        · simp [q, z]
        · have := (map_ne_zero e).2 (z (j + 1))
          have := NeZero.ne (P.p : C)
          simp [k j (by omega)]; field_simp; ring
  have t := n.top fr s f i
  choose! next a l using fun N θ => H.exists_periodic_succ s f one_pos o (N := N) (θ := θ)
  obtain ⟨θ, p⟩ := H.exists_periodic s f one_pos o 0
  let x : ℕ → ℕ → Qbar := Nat.rec θ next
  replace p N : α.Periodic φ P (α.type i) 1 (N + 1) (x N) := N.rec p fun _ => a _ _
  have v N : P.v (x N 0) = P.v (c (α.type i) 0) := by simpa using t.v_eq (p N).1
  have near {N y} (k : P.v (y - x N 0) ≤ P.v P.p ^ (N + 1) * P.v (x N 0)) : dist (e (x N 0)) (e y) ≤ P.v (c (α.type i) 0) * P.v P.p * (P.v P.p : ℝ) ^ N := by
    rw [dist_eq_norm', ← map_sub, h]; exact mod_cast k.trans_eq (by rw [v]; ring)
  obtain ⟨Ω, u⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun N => e (x N 0)) _ _ (show (P.v P.p : ℝ) < 1 from P.v_lt) fun N => near (l N _ (p N)))
  have w : ‖Ω‖ = ‖e (c (α.type i) 0)‖ := Eq.symm (by simpa [h, v] using u.norm)
  have z : Ω ≠ 0 := norm_ne_zero_iff.1 (by simpa [w] using H.top_ne_zero s f t)
  have g := lim (fun N => by
    choose w a k using fun m => ratio m _ _ (p N).1 t.mem
    exact lim a fun j => tendsto_nhds_of_eventually_eq ((eventually_gt_atTop j).mono fun m l => (k m j l).trans (map_div₀ ..))) fun j =>
    (tendsto_const_nhds (x := e (c (α.type i) j * P.p ^ α.steps φ (α.type i) j))).div (u.congr_dist (f₂ := fun N => e (x N j))
      (squeeze_zero (fun _ => dist_nonneg) (fun N => near (by simpa using ((p N).mul o j).near))
        (mul_zero (_ : ℝ) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (P.v P.p).2 P.v_lt).const_mul _))) z
  refine ⟨Ω, w, Solves.norm_le (solves_exp ?_ fun d => ?_) (fun _ => g) fun _ => tendsto_const_nhds⟩
  · rw [← coeff_zero_eq_constantCoeff_apply]; exact ((co 0).resolve_left (by simp [P.prime.ne_zero])).2 _
  · obtain ⟨j, rfl, k⟩ | ⟨-, k⟩ := co d <;> simp [k]
    rw [show α.steps φ (α.type i) j = j by simpa using α.steps_mul (r := 1) o j]; ring

end SteinbergForms.Abelian.Torus.Power
