import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.StateCocycles

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Filter Topology NefGradedModule Function Numbers
universe u
variable {M M' : Weights} {R : Type u} [Ring R] [Length R] {e e' : ℕ} {P Q N T : NefGradedModule M R} {C C' : Coefficients} {a b : M.nef} {δ ε : M.Vert}

def Weights.Map.Scales (f : M'.Map M) (o : M.nef) (c : ℝ) (ρ' : State M' R e') (T' : NefGradedModule M' R) (ρ : State M R e) (T : NefGradedModule M R) : Prop :=
  ∀ {a b : M'.nef} {δ}, 0 ≤ δ → b - a = M'.wt δ →
    ρ.size (T.quot (o + ⟨_, f.nef a.2⟩) (o + ⟨_, f.nef b.2⟩)) = c * ρ'.size (T'.quot a b)

theorem Weights.Map.Scales.next {f : M'.Map M} {o c} {ρ' : State M' R e'} {T'} {ρ : State M R e} (h : f.Scales o c ρ' T' ρ T) (t' : T'.Flat)
    (t : T.Flat) {F' : Factor M' C} {F : Factor M C} (bump : ∀ U, MeasurableSet U → F.bump U = f.ψ (F'.bump U))
    (curve : ∀ t i, F.curve t i = f.φ (F'.curve t i)) (base : F.base = f.φ F'.base) : f.Scales o c (F'.next ρ') T' (F.next ρ) T := by
  intro a b δ p w
  have u := (step_next F ρ t).pull f o.2 bump (by simp [pt, curve, base])
  have v := step_next F' ρ' t'
  rw [size_quot _ t' p w]
  refine (size_quot _ t (f.nonneg p) (f.up_sub w o)).trans (congrFun (u.unique v (fun δ p => ?_) p) a)
  exact eq_of_quot (u.old.poly p) ((v.old.smul c).poly p) δ fun a b w =>
    (size_quot ρ t (f.nonneg p) (f.up_sub w o)).symm.trans ((h p w).trans (congrArg _ (size_quot ρ' t' p w)))

theorem Weights.Hom.next (f : M'.Hom M) {ρ' : State M' R e'} {ρ : State M R e} (t : T.Flat)
    (h : ∀ {a b : M.nef} {δ}, 0 ≤ δ → b - a = M.wt δ → ρ.size (T.quot a b) = ρ'.size ((T.quot a b).comap f))
    {F' : Factor M' C} {F : Factor M C} (bump : ∀ U, MeasurableSet U → F.bump U = f.ψ (F'.bump U))
    (curve : ∀ t i, F.curve t i = f.φ (F'.curve t i)) (base : F.base = f.φ F'.base) (p : 0 ≤ δ) (w : b - a = M.wt δ) :
    (F.next ρ).size (T.quot a b) = (F'.next ρ').size ((T.quot a b).comap f) := by
  have u := step_next F ρ t
  have v := step_comap f ρ' t bump (by simp [pt, curve, base])
  rw [size_quot _ t p w, u.unique v (c := 1) (fun δ p => ?_) p, one_smul]
  · exact (stands_quot t p w).eq _
  rw [one_smul]
  exact eq_of_quot (u.old.poly p) (v.old.poly p) δ fun a b w => by simp only [(stands_quot t p w).eq]; exact h p w

theorem State.size_quot_comap (ρ : State M' R e) (f : M'.Hom M) (t : T.Flat) (o : M.nef) {a b : M'.nef} {δ} (p : 0 ≤ δ) (w : b - a = M'.wt δ) :
    ρ.size ((T.quot (o + f.up a) (o + f.up b)).comap f) = ρ.size (((T.shift o).comap f).quot a b) :=
  ρ.size_congr ((t.good (f.nonneg p) (f.up_sub w o)).comap f) (((t.shift o).comap f).good p w) (quot_comap T f (one_mem_sub p w) o).some.symm

theorem Factor.next_comm (F : Factor M C) (F' : Factor M C') (ρ : State M R e) (t : T.Flat) (p : 0 ≤ δ) (h : b - a = M.wt δ) :
    (F.next (F'.next ρ)).size (T.quot a b) = (F'.next (F.next ρ)).size (T.quot a b) := by
  rw [size_quot _ t p h, size_quot _ t p h, (step_next F' ρ t).comm (step_next F _ t) (step_next F ρ t) (step_next F' _ t) p]

theorem NefGradedModule.IsTop.number {B : _ →+ MultilinearMap ℤ (fun _ : Fin 6 => M.Λ) ℝ} (h : T.IsTop B) (t : T.Flat) (F : Factor M C) (F' : Factor M C')
    (e : b - a = M.wt δ) : ∃ K : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ (ι : Type) [Fintype ι] (x : ι → M.Vert) (v : ι → C.T → ℝ) (v' : ι → C'.T → ℝ),
      (∀ i, 0 ≤ x i ∧ F.Near θ (x i) (v i) ∧ F'.Near θ (x i) (v' i)) → ∑ i, x i = δ →
      |(F'.next (F.next (.start M R))).size (T.quot a b) -
        ∑ i, ∑ t, ∑ t', v i t * v' i t' * B (x i) (Fin.append (F.curve t) (F'.curve t'))| ≤ K * θ := by
  obtain ⟨W, w, k⟩ := (step_next F (.start M R) t).two (step_next F' _ t)
  obtain ⟨K, u⟩ := abs_coef_le C
  obtain ⟨K', u'⟩ := abs_coef_le C'
  let A (s : C.T × C'.T) : M.Vert →+ ℝ := .mk' (B · (Fin.append (F.curve s.1) (F'.curve s.2))) (by simp)
  refine ⟨(K + K' + 1) * ∑ s, A s δ, fun θ ⟨p, l⟩ ι _ x v v' n s => ?_⟩
  subst s
  rw [size_quot _ t (Finset.sum_nonneg fun i _ => (n i).1) e, mul_right_comm]
  refine le_of_eq_of_le (by simp only [Fintype.sum_prod_type]; rfl) <| (step_next F' (F.next (.start M R)) t).new.number A (fun v v' s => v s.1 * v' s.2) w
    (fun p f n n' => ?_) (fun δ p s => h.nonneg p (append_mem F s.1 fun i => cone_le F' (F'.curve_mem s.2 i)))
    (fun y y' v v' z z' s => ?_) x v v' n a
  · rw [Fintype.sum_prod_type]; exact op_op h t F F' _ f.nonneg .. ▸ k p f n n'
  · have (x y v w : ℝ) : x * y - v * w = x * (y - w) + y * (x - v) - (x - v) * (y - w) := by ring
    grw [this, abs_sub, abs_add_le, abs_mul, abs_mul, abs_mul, z, z', u, u']; nlinarith

end SteinbergRankThree.Bundles.Curves
