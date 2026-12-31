import Gln.GaussianModel.MaassForms.Descent.CompleteSystems.LatticeSubsystemFactor
import Gln.GaussianModel.MaassForms.Descent.Counting.Hull

namespace Maass.Descent.Systems
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory
open scoped Finset

variable {Ω : Lin} [World Ω] {k : SubField Ω} {T : Class Ω} {A K V C D V' : Ω.Sub Unit} {Λ m m' η γ ε w : ℝ}

theorem cost_hull_le_corank_add_excess (p : 0 ≤ Λ) (n : Neutral K) : hull A Λ ≤ 1 - rk K + Λ * exc K A := Descent.cost_hull_le_hullFunctional A p n

theorem Subsystem.hull_le (s : Subsystem V C D V') (p : 0 ≤ Λ) (n : Neutral K) (c : Neutral C) (d : Neutral D) :
    hull V' Λ ≤ exc C K + Λ * exc K V := by
  have e : exc (K ⊓ C ⊔ D) V' ≤ exc K V := by grw [excess_sup_le₂, excess_eq_zero₂.2 s.le, ← s.inf_le, excess_inf_right_le, add_zero]
  have z : K ⊓ C ⊓ D = ⊥ := by have := s.disjoint; order
  have := rk_sup_add_inf (K ⊓ C) D
  grw [cost_hull_le_corank_add_excess (K := K ⊓ C ⊔ D) p (by in_class), e, excess_eq_rank_sub_rank_inf₂ C, inf_comm C]
  rw [z, rk_bot] at this; linarith [s.corank]

theorem Over.exists_source (h : Over k T) (a : T A) (mult : HasMultiplicity (γ ^ 2) A m) (m0 : 0 < m) (γ0 : 0 < γ) (γ1 : γ ≤ 1) :
    ∃ N, k N ∧ (1 - 3 * γ) * m * (1 - rk A) ≤ rk N ∧ ∀ X, Neutral X → X ≤ N → rk X ≤ (1 + γ) * m * exc X A := by
  have p : 0 ≤ (1 + γ) * m := by positivity
  obtain ⟨K, c, e⟩ := h.minimiser a p
  obtain ⟨N, n, compl⟩ := h.rich.exists_isCompl (le_baseConstantPart c)
  unfold cost at e
  refine ⟨N, n, ?_, fun X x l => ?_⟩
  · have r := rk_sup_add_inf K N
    simp [compl.sup_eq_top, compl.inf_eq_bot] at r
    have lo := mult.le_hull.trans (cost_hull_le_corank_add_excess m0.le (h.neutral c))
    have hi := hull_mono A p (Λ' := 2 * m) (by nlinarith)
    have s : m * exc K A ≤ 2 * γ * m * (1 - rk A) := le_of_mul_le_mul_left (by linarith [mult.hull_le]) γ0
    have := sub_nonneg.2 (rk_le_one A); have := sub_nonneg.2 γ1
    linarith [show 0 ≤ (1 - γ) * γ * m * (1 - rk A) by positivity]
  · have t := cost_hull_le_corank_add_excess (A := A) p (Neutral.sup (h.neutral c) x)
    grw [excess_sup_le₂] at t
    have := rk_sup_add_inf K X
    rw [(compl.disjoint.mono_right l).eq_bot, rk_bot] at this; linarith

variable [Sheaves Ω] [Places Ω] {J : Ω.Place → ℝ}

namespace Over
variable (h : Over k T)
include h

theorem exists_complete (a : T A) (ne : A ≠ ⊤) (mult : HasMultiplicity (γ ^ 2) A m) (m0 : 0 < m) (γ0 : 0 < γ) (w0 : 0 < w) (ε0 : 0 < ε)
    (small : 1 + γ ≤ (1 + ε) * (1 - 3 * γ)) (slopes : h0 A ⊤ (-w) ≤ ε * w * (1 - rk A)) :
    ∃ N, k N ∧ IsComplete w ε N A ∧ ∀ J K, IsIdeal J → k K → 1 - rk K ≤ ((∫ v, J v) / w + ε) * ((1 - 3 * γ) * m * (1 - rk A)) →
      van J K A ≤ ε * w * (1 - rk A) → IsKernel w ε N A J (K ⊓ N) := by
  have γ1 : 0 < 1 - 3 * γ := by nlinarith
  obtain ⟨N, n, big, le⟩ := h.exists_source a mult m0 γ0 (by linarith)
  have e0 := corank_pos ne
  have N0 : 0 < rk N := lt_of_lt_of_le (by positivity) big
  refine ⟨N, n, ⟨h.neutral n, by simpa using N0.ne', h.bdl a, ne, fun {X} x l => ?_, slopes⟩, fun J K j c r v => ?_⟩
  · have s : exc X A / (1 - rk A) ≤ 1 := (div_le_one e0).2 (sub_le_sub_right (rk_le_one _) _)
    have := exc_nonneg X A
    have t : rk X / rk N ≤ (1 + ε) * (exc X A / (1 - rk A)) := by grw [le X x l, ← big, small]; generalize 1 - 3 * γ = z at *; field_simp; rfl
    nlinarith
  · refine ⟨h.neutral (k.inf c n), inf_le_right, ?_, (van_mono j (h.neutral c).1 inf_le_left _).trans v⟩
    have := j.integral_nonneg
    grw [big] at r
    rw [le_div_iff₀ N0]; linarith [rk_sup_add_inf K N, rk_le_one (K ⊔ N)]

theorem exists_sum (j : IsIdeal J) (s : Subsystem V C D V') (v : T V) (c : k C) (d : k D) (mult : HasMultiplicity η V m)
    (mult' : HasMultiplicity η V' m') (m0 : 0 < m) (m0' : 0 ≤ m') :
    ∃ K, k K ∧ 1 - rk K ≤ (m - m' + η * (m + 3 * m')) * (1 - rk V) ∧ van J K V ≤ 2 * η * (1 - rk V) * (∫ v, J v) + van J C V := by
  obtain ⟨K, n, e⟩ := h.minimiser (Λ := 2 * m) v (by positivity)
  have lo := mult.le_hull.trans (cost_hull_le_corank_add_excess m0.le (h.neutral n))
  have hi := e ▸ mult.hull_le
  unfold cost at hi
  have share : exc K V ≤ 2 * η * (1 - rk V) := le_of_mul_le_mul_left (by linarith) m0
  refine ⟨K ⊔ C, k.toClass.sup n c, ?_, ?_⟩
  · have := mult'.le_hull.trans (s.hull_le m0' (h.neutral n) (h.neutral c) (h.neutral d))
    grw [share, s.rk_eq, exc, sup_comm] at this
    linarith [mul_nonneg m0.le (exc_nonneg K V)]
  · have := j.integral_nonneg
    grw [van_sup_le j (h.neutral n) (h.neutral c), van_le_excess_mul_integral j (h.neutral n).1 (h.bdl v), share]

theorem exists_kernel {δ θ b R u x L H : ℝ} {S U g d} (j : IsIdeal J) (f : IsFactor J δ θ b V C D V') (a : T A) (ne : A ≠ ⊤) (t : T V ∧ k C ∧ k D)
    (c : Copies ∅ S g) (off : ∀ i ∈ d, g i '' S ⊆ Uᶜ) (oA : On U A) (o : On S V ∧ On S C ∧ On S D ∧ On S V')
    (mult : HasMultiplicity η (A ⊔ power g d V) (u * (x + #d * degree V)))
    (mult' : HasMultiplicity η (A ⊔ power g d V') (u * (x + #d * degree V'))) (v' : 0 ≤ degree V') (u0 : 0 < u) (x0 : 0 < x) (L0 : 0 ≤ L)
    (R0 : 0 ≤ R) (l : R ≤ #d * θ)
    (lt : #d * (degree V - degree V') + η * (4 * x + #d * (degree V + 3 * degree V')) + L * (R * (δ + 2 * η * ∫ v, J v) + b) < H) :
    ∃ K, k K ∧ 1 - rk K + u * L * van (fun v => R * J v) K A < u * (1 - rk A) * H := by
  have o' := (⟨on_power o.1 off, on_source o.2.1 off, on_power o.2.2.1 off, on_power o.2.2.2 off⟩ : _ ∧ _ ∧ _ ∧ _)
  have p : T (power g d V) := T.finsetSup fun _ _ => h.copy _ t.1
  have s : k (source g d C) := Class.finsetInf _ fun _ _ => k.perm_mem _ t.2.1
  have i : Indep A (power g d V) := ⟨U, oA, o'.1⟩
  have := degree_nonneg (h.bdl t.1)
  obtain ⟨K, n, r, v⟩ := h.exists_sum (j.mul R0) ((Subsystem.refl A).mul (f.pow c o d) (by simpa) o') (T.sup a p) (k.inf k.top s)
    (Class.sup _ (Class.bot _) (Class.finsetSup _ fun _ _ => k.perm_mem _ t.2.2)) mult mult' (by positivity) (by positivity)
  refine exists_remove h.neutral (j.mul R0) n (h.bdl a) (h.bdl p) i (by positivity) ?_
  rw [top_inf_eq, van_sup_left (h.neutral s).1 (h.bdl a) (h.bdl p) ⟨U, oA, o'.2.1⟩ i (j.mul R0)] at v
  have e := corank_pos ne
  have e' : 0 < 1 - rk (power g d V) := corank_power c o.1 ▸ pow_pos (corank_pos f.ne_top) _
  grw [r, v, f.van_le c o.2.1 o.1 R0 l, corank_sup i, integral_const_mul]
  linarith [mul_lt_mul_of_pos_left lt (mul_pos u0 (mul_pos e e'))]

end Over
end Maass.Descent.Systems
