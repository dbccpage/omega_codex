import Gln.GaussianModel.RankTwo.Planes.Polynomials.Moebius

noncomputable section
namespace RankTwoForms.Congruence.Rows.Block
open GaussianFoundations Maass Planes Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} [Q.Linear] {R : (τ → Qbar) → Prop} [PolyClosed R] {L : Lin} [Ranked L] (ℬ : Acts Q R L)
  {n : ℕ} {c c' : Fin n → Qbar} {A : Fin n → L.Sub Unit} {s t e ϱ : ℝ}

def conds (e : ℝ) (c : Fin n → Qbar) (A : Fin n → L.Sub Unit) : L.Sub Unit := univ.inf fun i => (ℬ.jet Unit (c i) e).preimage (A i)

theorem excess_le_of_map_unit (f : L.Map Unit Unit) {X C X' C' : L.Sub Unit} (h : ∀ x ∈ X, f x ∈ X' ∧ (f x ∈ C' → x ∈ C)) : exc X C ≤ exc X' C' :=
  calc _ ≤ exc X (X ⊓ f.preimage C') := excess_mono₃ le_rfl fun x m => (h x m.1).2 (Lin.Map.mem_preimage.1 m.2)
    _ = exc X (f.preimage C') := by simp [excess_eq_rank_sub_rank_inf₂]
    _ ≤ _ := (excess_mono₃ (fun x m => Lin.Map.mem_preimage.2 (h x m).1) le_rfl).trans (f.excess_preimage_le₄ ..)

theorem excess_inf_le_sum_unit {α : Type} (X : L.Sub Unit) (S : Finset α) (Z : α → L.Sub Unit) : exc X (S.inf Z) ≤ ∑ j ∈ S, exc X (Z j) :=
  (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ ..)

variable (st : ∀ i, ℬ.Stable (A i)) (hc : ∀ i, Powers R (c i))
include st hc

omit [Ranked L] in
theorem conds_anti (l : e ≤ t) : conds ℬ t c A ≤ conds ℬ e c A := inf_mono_fun fun i _ x m => by
  simpa [ℬ.cut_jet (hc i) l] using ℬ.jet_mem (x := ℬ.jet Unit (c i) t x) .zero e (st i) (by simpa using m)

variable (he : 0 ≤ e) (hs : 0 ≤ s)
include he hs

theorem rankModulo_polys_moebius_le {g : Matrix (Fin 2) (Fin 2) Qbar} (hg : ∀ a b, Powers R (g a b)) (d : Distinct R g.det 0) (hc' : ∀ i, Powers R (c' i)) (l : s ≤ 1)
    (h : ∀ i, g 0 0 * c' i + g 0 1 = c i * (g 1 0 * c' i + g 1 1)) : exc (ℬ.polys Unit s) (conds ℬ e c A) ≤ exc (ℬ.polys Unit s) (conds ℬ e c' A) := by
  have inv a b : Powers R (g⁻¹ a b) := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]
    refine Powers.mul (by simpa using d.2) ?_
    fin_cases a <;> fin_cases b <;> simp [hg, Powers.neg]
  refine excess_le_of_map_unit (ℬ.moebius Unit s g) fun x m => ⟨ℬ.moebius_mem_polys hg hs m, ?_⟩
  simpa [conds] using forall_imp fun i =>
    (ℬ.jet_moebius_mem_iff hg hs (by simpa) (hc' i) (hc i) (h i) he inv (g.mul_nonsing_inv d.1.isUnit) m (st i)).1

theorem excess_add_sum_excess_le {α : Type} {S : Finset α} {w : α → Qbar} (hw : ∀ j ∈ S, Powers R (w j)) (d : (S : Set α).Pairwise fun j k => Distinct R (w j) (w k))
    (dc : ∀ i, ∀ j ∈ S, Distinct R (c i) (w j)) (z : 0 ≤ ϱ) (o : ϱ ≤ 1) (l : s + #S * ϱ ≤ t) (ht : t ≤ 1) :
    exc (ℬ.polys Unit s) (conds ℬ e c A) + ∑ j ∈ S, exc ⊤ (ℬ.polys Unit t ⊓ conds ℬ e c A ⊔ ℬ.kernel Unit 1 (w j) ϱ) ≤
      exc (ℬ.polys Unit t) (conds ℬ e c A) := by
  have q : IsMonic R Q (Q.equation S w fun _ => ϱ) (#S * ϱ) := by simpa using IsMonic.equation (Q := Q) hw fun _ _ => z
  set C := conds ℬ e c A
  let M := ℬ.multiples Unit t (Q.equation S w fun _ => ϱ)
  have rank : rk M = _ := ℬ.rk_multiples q (by linarith) (by simpa)
  have a : exc (ℬ.polys Unit s) C ≤ exc M C := excess_le_of_map_unit (ℬ.mul Unit _) fun x m =>
    ⟨(ℬ.multiples_eq q (by linarith) (by simpa)).ge (Lin.Map.mem_image.2 ⟨x, ℬ.polys_mono (by linarith) m, rfl⟩), by
      simpa [C, conds] using forall_imp fun i => (ℬ.jet_mul_mem_iff (hc i) he q.poly q.degLe (.root_equation (hc i) hw (dc i)) m hs (by simp; linarith) (st i)).1⟩
  have e : ℬ.polys Unit t ⊓ S.inf (fun j => ℬ.kernel Unit 1 (w j) ϱ) = M := by
    ext x; simp [M, Acts.multiples, Acts.kernel, ℬ.polys_eq_top (κ := Unit) (v := 1), ℬ.rem_equation_eq_zero_iff hw (fun _ _ => z) d]
  have b := excess_inf_le_sum_unit (ℬ.polys Unit t ⊓ C) S fun j => ℬ.kernel Unit 1 (w j) ϱ
  rw [sum_congr rfl fun j m => show _ = ϱ - exc (ℬ.polys Unit t ⊓ C) (ℬ.kernel Unit 1 (w j) ϱ) by simp [exc, ℬ.rk_kernel (κ := Unit) (hw j m) z o]; ring]
  rw [excess_eq_rank_sub_rank_inf₂ _ (S.inf _), inf_right_comm, e] at b
  rw [excess_eq_rank_sub_rank_inf₂ M] at a; rw [excess_eq_rank_sub_rank_inf₂ (ℬ.polys Unit t), ℬ.rk_polys (le_trans (by positivity) l) (by simpa)]; simp; linarith

end RankTwoForms.Congruence.Rows.Block
