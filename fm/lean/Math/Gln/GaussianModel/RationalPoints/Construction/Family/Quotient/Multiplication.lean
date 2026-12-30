import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Sections

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Curve
variable {k : Type} [Field k] {ι β β' : Type} [Finite ι] [Finite β] [Finite β'] {L : Lin} [Module k L.M] [Linear k L]
  {w : β → M k → k} {w' : β' → M k → k} {f : Matrix β' β k} {g : M k → k} {a : ℤ} {u : M k}

def Multiplies (f : Matrix β' β k) (g : M k → k) (w : β → M k → k) (w' : β' → M k → k) : Prop := ∀ b u, ∑ᶠ b', w' b' u * f b' b = g u * w b u

omit [Finite β] in
theorem exists_multiplies (h : ∀ b, g * w b ∈ Submodule.span k (.range w')) : ∃ f, Multiplies f g w w' := by
  have := Fintype.ofFinite β'
  choose c e using fun b => (Submodule.mem_span_range_iff_exists_fun k).1 (h b)
  exact ⟨.of fun b' b => c b b', fun b u => by simpa [finsum_eq_sum_of_fintype, mul_comm] using congrFun (e b) u⟩

namespace Multiplies
variable (h : Multiplies f g w w')
include h

theorem act_eq {V : Type} [AddCommGroup V] [Module k V] (u) (x : β × ι → V) : act (evalAt ι w' u) (act (kroneckerOneRight ι f) x) = g u • act (evalAt ι w u) x := by
  have := Fintype.ofFinite β; have := Fintype.ofFinite β'
  ext i
  rw [act_evalAt, act_evalAt, act_kroneckerOneRight]
  simp only [act_apply, Pi.smul_apply, Finset.smul_sum, smul_smul, ← h _ u, finsum_eq_sum_of_fintype, Finset.sum_smul]
  exact Finset.sum_comm

theorem kcomap_eq (n : g u ≠ 0) (N : L.Sub ι) : (N.scalarComap (evalAt ι w' u)).scalarComap (kroneckerOneRight ι f) = N.scalarComap (evalAt ι w u) := by
  ext x; simp only [mem_scalarComap, h.act_eq, smul_mem_iff _ n]

theorem scalarMap_kronecker_evalAt_eq (n : g u ≠ 0) (N : L.Sub (β × ι)) : (N.scalarMap₂ (kroneckerOneRight ι f)).scalarMap₂ (evalAt ι w' u) = N.scalarMap₂ (evalAt ι w u) :=
  eq_of_forall_ge_iff fun _ => by simp only [scalarMap_le_iff_le_scalarComap, h.kcomap_eq n]

theorem scalarMap_kronecker_le_comap {N : L.Sub (β × ι)} {Y : L.Sub ι} (l : g u ≠ 0 → N ≤ Y.scalarComap (evalAt ι w u)) : N.scalarMap₂ (kroneckerOneRight ι f) ≤ Y.scalarComap (evalAt ι w' u) := by
  by_cases n : g u = 0
  · exact scalarMap_le_iff_le_scalarComap.2 fun x _ => by simp only [mem_scalarComap, h.act_eq, n, zero_smul, zero_mem]
  · rw [scalarMap_le_iff_le_scalarComap, h.kcomap_eq n]; exact l n

theorem kcomap_sections [Ground k] [Uncountable k] [Ranked L] [Complete L] (n : ∀ᶠ u in cofinite, g u ≠ 0) (F : M k → L.Sub ι) :
    (sections w' F).scalarComap (kroneckerOneRight ι f) = sections w F := eq_of_forall_le_iff fun N => by
  rw [← scalarMap_le_iff_le_scalarComap, le_sections, le_sections]
  exact eventually_congr ((n.filter_mono general_le_cofinite).mono fun u n => by rw [scalarMap_le_iff_le_scalarComap, h.kcomap_eq n])

end Multiplies

theorem Curve.inf_cut_insert [DecidableEq (M k)] (N : L.Sub (β × ι)) (S) (F : M k → L.Sub ι) :
    N ⊓ Curve.cut w (insert u S) F = N ⊓ Curve.cut w S F ⊓ (F u).scalarComap (evalAt ι w u) := by
  simp only [Curve.cut, Finset.inf_insert]; ac_rfl

theorem Curve.rk_cut_insert [DecidableEq (M k)] [Ranked L] (w : β → M k → k) (N : L.Sub (β × ι)) (S) (F : M k → L.Sub ι) (u) :
    rk (N ⊓ Curve.cut w S F) - rk (N ⊓ Curve.cut w (insert u S) F) = rk ((N ⊓ Curve.cut w S F).scalarMap₂ (evalAt ι w u) ⊔ F u) - rk (F u) := by
  rw [inf_cut_insert, ← excess_eq_rank_sub_rank_inf₂, ← excess_scalarMap_eq_excess_scalarComap]; rfl

theorem IsBasis.exists_vanishing [Ground k] (h : IsBasis w a) (S : Finset (M k)) : ∃ (n : ℕ) (w' : Fin n → M k → k) (f : Matrix β (Fin n) k),
    IsBasis w' (a - S.card) ∧ Multiplies f (theta S) w' w ∧ (∃ g : Matrix (Fin n) β k, scalarComp g f = 1) ∧
      ∀ (L : Lin) [Module k L.M] [Linear k L] (ι : Type) [Finite ι], scalarMap₂ (kroneckerOneRight ι f) ⊤ = Curve.cut w S fun _ => (⊥ : L.Sub ι) := by
  have := Fintype.ofFinite β
  obtain ⟨W, s, e⟩ := h.system.vanishing S
  obtain ⟨n, w', b, rfl⟩ := s.exists_basis
  obtain ⟨f, m⟩ := exists_multiplies (g := theta S) (w := w') (w' := w) fun i => (e.ge ⟨_, mem_span_self w' i, rfl⟩).1
  have key (c : Fin n → k) : ∑ i, act f c i • w i = theta S * ∑ i, c i • w' i := funext fun u => by
    simpa [act_evalAt, mul_comm] using congrFun (m.act_eq (ι := Unit) u (c ·.1)) ()
  obtain ⟨g, inv⟩ := (actₗ k f).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun c (z : act f c = 0) =>
    funext <| Fintype.linearIndependent_iff.1 b.indep c <| by_contra fun n => by
      obtain ⟨u, n, o⟩ := ((s.eventually_ne_zero ((Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, rfl⟩) n).and S.eventually_cofinite_notMem).exists
      exact n (by simpa [z, o] using congrFun (key c) u)
  replace inv (c) : g (act f c) = c := LinearMap.congr_fun inv c
  refine ⟨n, w', f, b, m, ⟨matrixOf g, ext_act (by simp [inv])⟩, fun L _ _ ι _ => le_antisymm (le_cut.2 fun u o => m.scalarMap_kronecker_le_comap (by simp [o])) fun x o => ?_⟩
  refine mem_scalarMap.2 ⟨act (kroneckerOneRight ι (matrixOf g)) x, trivial, funext fun ⟨j, i⟩ => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun l => ?_)⟩
  obtain ⟨_, q, r⟩ := mem_scaled.1 (e.le (mem_vanishing.2 ⟨coeff_mem (x := x) (mem_span_self w) i l,
    fun u c => evalAt_eq_zero.1 (by simpa using le_cut.1 le_rfl u c o) i l⟩))
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 q
  rw [coeff_eq, ← key] at r
  have r := Fintype.linearIndependent_iffₛ.1 h.indep _ _ r
  simp [← act_natural, ← r, inv]

end GaussianFoundations.Points.Construction
