import Gln.GaussianModel.TensorProducts.HodgeSign.Real
import Gln.GaussianModel.TensorProducts.HodgeSign.LimitSign

noncomputable section
namespace GaussianTensorProducts.Sign
open Grand Finset Filter Topology
open FormsAsCovers.Graph.Measure (seq)
open Chow (of)

variable {E P : Type} [AddCommGroup E] [Module ℚ E] [Limit.Divisors P] {k d : ℕ} {Y : Numbers E (2 * k + 1 + 1)} {Ω : Val E → ℝ}
  {M : FormsAsCovers.Graph.Measure.Model P Y d Ω} {H : ℕ → Val E → ℝ}

theorem exists_apart {j} {u : Fin j → P → ℝ} (a : ∀ i, IsDivisor (u i)) (o : ∀ i, 0 ≤ u i) (z : ∀ p, ∃ i, u i p = 0) :
    ∃ T : Fin j → _, (∀ i, M.Near (u i) (T i)) ∧ ∏ i, seq (T i) = 0 := by
  choose T h using fun i => M.exists_near (a i)
  have ne : (univ : Finset (Fin j)).Nonempty := (z (Limit.Divisors.nonempty P).some).imp (by simp)
  have sup (s : Finset (Fin j)) (n : s.Nonempty) : M.Near (s.sup' n (-u)) (s.sup' n (-T)) := by
    induction n using Nonempty.cons_induction with
    | singleton i => exact (h i).neg
    | cons i s _ n ih => rw [sup'_cons n, sup'_cons n]; exact (h i).neg.sup ih
  have zero : univ.sup' ne (-u) = 0 := le_antisymm (sup'_le _ _ fun i _ => neg_nonpos.2 (o i)) fun p =>
    let ⟨i, e⟩ := z p; le_trans (by simp [e]) (le_sup' (-u) (mem_univ i) p)
  refine ⟨fun i => T i + univ.sup' ne (-T), fun i => by simpa only [zero, add_zero] using (h i).add (sup _ ne), funext fun n => ?_⟩
  rw [Finset.prod_apply]
  refine Chow.prod_eq_zero fun G => (exists_mem_eq_sup' ne fun i => -T i n G).imp fun i e => ⟨e.1, ?_⟩
  simp [e.2]

theorem exists_functional (b : M.Bounded H) (δ : (ℕ → Chow E) →ₗ[ℝ] ℝ) (kills : ∀ y ∈ small M H, δ y = 0) : ∃ g : Cls P →ₗ[ℂ] ℂ,
    ∀ {u T} {v : Fin (k + 1) → _} {L : Fin (k + 1) → _}, M.Near u T → (∀ i, M.Near (v i) (L i)) → g (cl u * ∏ i, cl (v i)) = δ (seq T * ∏ i, seq (L i)) := by
  obtain ⟨R, _, _, e, f, null, zero, eq⟩ := exists_graded (linear M) δ (k + 1)
  have (u : P → ℝ) : ∃ x : R, ∀ {T} (h : M.Near u T), x = e ⟨_, mem_linear h⟩ := by
    by_cases a : IsDivisor u
    swap; · exact ⟨0, fun h => (a h.1).elim⟩
    obtain ⟨T, h⟩ := M.exists_near a
    refine ⟨e ⟨_, mem_linear h⟩, fun {T'} h' => ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    refine null _ fun y m => kills _ ?_
    convert mul_mem_small b (add_neg_cancel u ▸ h.add h'.neg) m using 2
    exact funext fun n => (Chow.of_sub (h.toric n) (h'.toric n)).symm
  choose F h using this
  obtain ⟨g, val⟩ := Cls.exists_deg F (δ := f)
    (fun u v a b => by
      obtain ⟨T, a⟩ := M.exists_near a
      obtain ⟨T', b⟩ := M.exists_near b
      rw [h _ a, h _ b, h _ (a.add b), ← map_add]
      exact congrArg e (Subtype.ext (a.seq_add b)))
    (fun c u a => by
      obtain ⟨T, a⟩ := M.exists_near a
      have pos {c : ℝ} {u T} (z : 0 ≤ c) (a : M.Near u T) : F (c • u) = c • F u := by
        obtain ⟨q, t, n⟩ := a.smul z
        rw [h _ a, h _ n, ← map_smul, ← sub_eq_zero, ← map_sub]
        refine null _ fun y m => kills _ ?_
        convert smul_mem_small b a m (tendsto_sub_nhds_zero_iff.2 t) using 1
        ext1 n
        simp [FormsAsCovers.Graph.Measure.seq, Chow.of_ratCast_smul (a.toric n), sub_mul, sub_smul]
      obtain z | z := le_total 0 c
      · exact pos z a
      rw [← neg_smul_neg, pos (neg_nonneg.2 z) a.neg, h _ a, h _ a.neg, ← map_smul, ← map_smul]
      exact congrArg e (Subtype.ext (funext fun n => by simp [FormsAsCovers.Graph.Measure.seq])))
    (fun u m => by
      obtain ⟨φ, rfl⟩ := M.mem_units.1 m
      exact (h _ (M.near_const (isToric_unit φ))).trans ((congrArg e (Subtype.ext (funext fun _ => Chow.of_unit φ))).trans (map_zero e)))
    fun a o z => let ⟨T, n, z⟩ := exists_apart (M := M) a o z; (Fintype.prod_congr _ _ fun i => h _ (n i)).trans (zero _ z)
  refine ⟨g, fun {u T v L} a n => ?_⟩
  replace n : ∀ i : Fin (k + 1 + 1), M.Near (Matrix.vecCons u v i) (Matrix.vecCons T L i) := Fin.cases a n
  have := val fun i => (n i).1
  rw [Fintype.prod_congr _ _ fun i => h _ (n i), eq] at this
  simpa only [Fin.prod_univ_succ (n := k + 1), Matrix.cons_val_zero, Matrix.cons_val_succ] using this

theorem mem_of_forall_dual {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ V} {x} (h : ∀ δ : V →ₗ[ℝ] ℝ, (∀ y ∈ S, δ y = 0) → δ x = 0) : x ∈ S :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S x).1 fun δ m => h δ ((Submodule.mem_dualAnnihilator δ).1 m)

end GaussianTensorProducts.Sign
