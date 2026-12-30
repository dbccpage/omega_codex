import Gln.GaussianModel.RationalPoints.Construction.Reading.OperatorGraphs
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Defs
import Gln.GaussianModel.RationalPoints.Elliptic.CommutingPairs.PairOfPoint

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Module Construction
variable {k : Type} [Field k] [Ground k] {ι κ X : Type} [Finite ι] [Finite κ] [Variety k X] {L : Lin} [Ranked L] [Module k L.M] [Linear k L]

theorem LPoint.rk_tens (P : LPoint X L) [P.Full] {E : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)} (a : Subbundle E) (b : Subbundle F) :
    rk ((P E).tens (P F)) = rk (P E) * rk (P F) := by
  have p : X := Variety.proj.symm 0
  rw [← P.tensor_eq a b, P.rk_eq (a.tensor b) p, P.rk_eq a p, P.rk_eq b p, finrank_tensor]; simp

namespace Point
variable (P : Point k L)

theorem rk_pencil_eq : rk (P pencil) = 1 := by rw [P.rk_eq .pencil 0, pencil, finrank_span_singleton] <;> simp

private theorem sum_rk_le {n} (c : Fin n → k) (inj : c.Injective) : ∑ a, rk ((P pencil).scalarComap (.of fun i (_ : Unit) => ![1, c a] i)) ≤ 1 := by
  have key (n : ℕ) : ∃ (ι : Type) (_ : Finite ι) (E : M k → Submodule k (ι → k)) (u : k → ι → k), Subbundle E ∧ rk (P E) = 1 ∧
      (∀ c w, (fun i => ![1, c] i • w) ∈ P pencil → (fun i => u c i • w) ∈ P E) ∧ ∀ j ≤ n, ∃ i, ∀ c, u c i = c ^ j := by
    induction n with
    | zero => exact ⟨Unit, inferInstance, fun _ => ⊤, 1, by simp, by simp, by simp, by simp⟩
    | succ n h =>
      obtain ⟨ι, _, E, u, b, r, m, p⟩ := h
      have e : P _ = (P E).tens (P pencil) := P.toL.tensor_eq b .pencil
      refine ⟨_, inferInstance, _, fun c i => u c i.1 * ![1, c] i.2, b.tensor .pencil, ?_, fun c w h => ?_, ?_⟩
      · rw [e]; simpa [r, rk_pencil_eq] using P.toL.rk_tens b .pencil
      · rw [e, mem_tens]
        exact ⟨fun a => by simpa only [Pi.smul_def, smul_smul, mul_comm] using Lin.Sub.smul_mem _ (![1, c] a) (m c w h),
          fun a => by simpa only [Pi.smul_def, smul_smul] using Lin.Sub.smul_mem _ (u c a) h⟩
      · rintro (_ | j) l
        · exact (p 0 n.zero_le).elim fun i h => ⟨(i, 0), by simp [h]⟩
        · exact (p j (by omega)).elim fun i h => ⟨(i, 1), by simp [h, pow_succ]⟩
  obtain ⟨ι, _, E, u, -, r, m, p⟩ := key n
  rw [← rk_pi, ← r, ← rank_scalarMap_eq_of_injOn (f := .of fun i (a : Fin n × Unit) => u (c a.1) i)]
  · refine rk_mono (scalarMap_le_iff_le_scalarComap.2 fun x h => ?_)
    rw [mem_scalarComap, act_eq]
    exact fun_sum_mem fun a _ => m _ _ (by simpa [act_eq] using mem_pi.1 h a.1)
  · intro x _ e; ext ⟨a, ⟨⟩⟩
    refine (forall_dual_apply_eq_zero_iff k _).1 fun φ => congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun a => φ (x (a, ()))) inj fun j => ?_) a
    obtain ⟨i, h⟩ := p j j.2.le
    simpa [act_apply, Fintype.sum_prod_type, h, mul_comm] using congr(φ ($e i))

structure Chart where
  c : k
  (s t y : End k L.M)
  pencil : Param (P pencil) ![-c, 1] ![s, t]
  line : Param (P line) ![c ^ 2, -2 * c, 1, 0] ![s * s, s * t, t * t, y]

theorem nonempty_chart [Uncountable k] : Nonempty P.Chart := by
  obtain ⟨c, z⟩ : ∃ c : k, rk ((P pencil).scalarComap (.of fun i (_ : Unit) => ![1, c] i)) = 0 := by
    by_contra! h
    refine Set.not_countable_univ (α := k) ((summable_of_sum_le (c := 1) (fun _ => rk_nonneg _) fun F => ?_).countable_support.mono fun c _ => h c)
    rw [← F.sum_coe_sort, ← F.equivFin.symm.sum_comp]
    exact P.sum_rk_le _ (Subtype.val_injective.comp F.equivFin.symm.injective)
  have inj (v) (m : v ∈ P pencil) (e : ∑ i, ![-c, 1] i • v i = 0) : v = 0 := by
    have e : c • v 0 = v 1 := by simpa [neg_add_eq_zero] using e
    have : (fun _ => v 0) = (0 : Unit → L.M) := mem_bot.1 ((rk_eq_zero.1 z).le (by rw [mem_scalarComap]; convert m; simp [act_eq, funext_iff, e]))
    simp [funext_iff] at this; simp [funext_iff, ← e, this]
  have half {v} (m : v ∈ P line) : ![v 0, v 1] ∈ P pencil ∧ ![v 1, v 2] ∈ P pencil :=
    ⟨P.toL.toV.mem_pencil_iff.2 ⟨v, m, 0, ZeroMemClass.zero_mem _, by simp⟩, P.toL.toV.mem_pencil_iff.2 ⟨0, ZeroMemClass.zero_mem _, v, m, by simp⟩⟩
  obtain ⟨u, p⟩ := exists_param P.rk_pencil_eq inj
  have key {v} (m : v ∈ P line) {w} (e : ∑ i, ![c ^ 2, -2 * c, 1, 0] i • v i = w) : v 0 = u 0 (u 0 w) ∧ v 1 = u 0 (u 1 w) ∧ v 2 = u 1 (u 1 w) := by
    obtain ⟨a, b⟩ := half m
    have q i : u i w = (-c • ![v 0, v 1] + ![v 1, v 2]) i := by
      rw [← p.eq (add_mem (Lin.Sub.smul_mem _ (-c) a) b), ← e]; congr 1; simp [Fin.sum_univ_four]; module
    rw [q 0, q 1]
    exact ⟨(p.eq a 0).symm.trans (by simp), (p.eq b 0).symm.trans (by simp), (p.eq b 1).symm.trans (by simp)⟩
  obtain ⟨v, q⟩ := exists_param (ℓ := ![c ^ 2, -2 * c, 1, 0]) P.rk_line fun v m e =>
    P.toL.toV.eq_zero_of_line m (by simp [(key m e).1]) (by simp [(key m e).2.2])
  refine ⟨c, u 0, u 1, v 3, by convert p; simp [funext_iff], ?_⟩
  convert q; ext i w
  obtain ⟨a, b, d⟩ := key (q.mem w) (q.sum w)
  fin_cases i <;> simp [a, b, d]

variable [Uncountable k] {P} {G : L.Sub Unit}

variable (P) in
def coords : P.Chart := P.nonempty_chart.some

variable (P) in
def ring : Subalgebra k (End k L.M) := Algebra.adjoin k {P.coords.s, P.coords.t, P.coords.y}

theorem s_mem : P.coords.s ∈ P.ring := Algebra.subset_adjoin (by simp)
theorem t_mem : P.coords.t ∈ P.ring := Algebra.subset_adjoin (by simp)
theorem y_mem : P.coords.y ∈ P.ring := Algebra.subset_adjoin (by simp)

theorem Chart.t_eq (h : P.Chart) : h.t = 1 + h.c • h.s := by
  ext w; simpa [neg_add_eq_iff_eq_add, add_comm w] using h.pencil.sum w

theorem ring_le {R} : P.ring ≤ R ↔ ∀ i, ![P.coords.s * P.coords.s, P.coords.s * P.coords.t, P.coords.t * P.coords.t, P.coords.y] i ∈ R := by
  refine ⟨fun l i => l (by fin_cases i <;> simp [mul_mem, s_mem, t_mem, y_mem]), fun h => Algebra.adjoin_le ?_⟩
  have s : P.coords.s ∈ R := by simpa [Chart.t_eq, mul_add] using sub_mem (h 1) (R.smul_mem (h 0) P.coords.c)
  rintro _ (rfl | rfl | rfl)
  exacts [s, P.coords.t_eq ▸ add_mem R.one_mem (R.smul_mem s _), h 3]

theorem ring_le_ops {C : Class L} [C.HasScalars k] (h : C (P line)) : P.ring ≤ C.ops k := ring_le.2 (P.coords.line.mem_ops h)

theorem ring_le_keepers : P.ring ≤ G.stabilizerSubalgebra k ↔ rk (P line ⊓ G.pow _) = rk G := ring_le.trans P.coords.line.rk_inf_eq.symm

theorem mem_keepers {r} : r ∈ (P line).stabilizerSubalgebra k ↔ ∀ a ∈ P.ring, Commute a r := by
  have := ring_le (P := P) (R := .centralizer k {r})
  simp only [SetLike.le_def, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, eq_comm (a := r * _)] at this
  exact P.coords.line.mem_keepers.trans this.symm

theorem commute_ring {Q : Point k L} (h : rk ((P line).tens (Q line)) = 1) {a b} (p : a ∈ P.ring) (q : b ∈ Q.ring) : Commute a b :=
  mem_keepers.1 (ring_le.2 (fun j => P.coords.line.mem_keepers.2 fun i => P.coords.line.commute Q.coords.line h i j) q) a p

variable (P) in
theorem rk_tens_line : rk ((P line).tens (P line)) = 1 := by simpa using P.toL.rk_tens .line .line

theorem Chart.equation (h : P.Chart) : h.y * h.y = h.s * h.t * (h.t * h.t) - h.s * h.s * (h.s * h.t) := by
  have p := h.line
  generalize e : ![h.s * h.s, h.s * h.t, h.t * h.t, h.y] = u at p
  ext w
  have m : (fun i : Fin 4 × Fin 4 => u i.1 (u i.2 w)) ∈ (P Points.line).tens (P Points.line) :=
    mem_tens.2 ⟨fun j => p.mem (u j w), fun i => p.mem_keepers.2 (fun j => p.commute p P.rk_tens_line j i) _ (p.mem w)⟩
  let f : Mat (Fin 4 × Fin 4) Unit := .pull (fun _ => (3, 3)) - (.pull (fun _ => (1, 2)) - .pull fun _ => (0, 1))
  have := P.toL.le_scalarComap (f.toK k) (.tensor .line .line) (.const ⊥) (fun q v m => ?_) ((P.toL.tensor_eq .line .line).ge m)
  · subst e; simpa [f, funext_iff, sub_eq_zero, -toL_apply] using this
  simp only [mem_tensor, Points.line, Submodule.mem_span_singleton] at m
  obtain ⟨a, a'⟩ := m.1 3; obtain ⟨b, b'⟩ := m.1 2; obtain ⟨c, c'⟩ := m.2 0
  simp [funext_iff, Fin.forall_fin_succ] at a' b' c'
  induction q using M.cases <;> simp [f, funext_iff] at a' b' c' ⊢ <;> grind

end Point
end GaussianFoundations.Points
