import Gln.GaussianModel.RationalPoints.Construction.Family.Probe.Sections

noncomputable section
namespace GaussianFoundations.Points.Construction.Grid
open Lin.Sub Rules Filter Topology
variable {k : Type} [Field k] [Ground k] [Uncountable k] {X : Type} [Variety k X] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  {ι : Type} [Finite ι] {A B : X → L.Sub ι} [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral]
  [c.spectrum.Growth] {F : Axis c} {V : Vars c} {D : Axis c → Z → ℝ} {Q : L.Sub Unit} {η : ℝ}

section
variable (f : V.Fits D) (h : IsFamily A) (h' : IsFamily B) (a : ∀ᶠ p in general X, V.SubsheafClass (A p) ∧ F.Off (V.ev D (A p)) ∧ Bdl (V.ev D (A p)))
  (b : ∀ᶠ p in general X, V.SubsheafClass (B p) ∧ F.Off (V.ev D (B p)) ∧ Bdl (V.ev D (B p)))

omit [Uncountable k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] in
include a in
private theorem eventually_moving_fibre : ∀ᶠ p in general X, V.Mov (A p) := a.mono fun _ a => Vars.moving_of_subsheaf a.1

include f h h' a

theorem rk_le_family (b : ∀ᶠ p in general X, F.Off (B p) ∧ IsSubbundlePair (V.ev D (A p)) (B p)) (ℓ : ℝ) (pos : 0 < η) :
    ∀ᶠ g in thin c, ∀ s t : Finset ℕ, Disjoint s t → s.card * g.ε ≤ ℓ → ∀ w ≤ F.width, ∀ᶠ p in general X,
      F.width * rk (F.Γ (B p) ⊓ (t.inf (g.J · F) ⊓ F.T w).pow ι ⊓ s.inf fun j => (g.J j F).pow ι ⊔ V.tr g.y (list j D) (A p)) ≤
        h0 ⊥ (V.ev D (A p)) (w - t.card * g.ε) + h0 (V.ev D (A p)) (B p) (w - t.card * g.ε - s.card * g.ε) + η := by
  have v := h.pemb (eventually_moving_fibre a) (V.ev D)
  obtain ⟨r, e⟩ := (IsFamily.const ⊥).exists_h0 v (.of_forall fun _ => c.Alg.bot) (a.mono fun _ a => a.2.1.1) (a.mono fun _ a => isSubbundlePair_bot a.2.2)
  obtain ⟨r', e'⟩ := v.exists_h0 h' (a.mono fun _ a => a.2.1.1) (b.mono fun _ b => b.1.1) (b.mono fun _ b => b.2)
  obtain ⟨S, m, o, o', e⟩ := ((h'.Γ (b.mono fun _ b => b.1) (b.mono fun _ b => b.2.2)).formulaOn.and
    ((h.familyOn V.Mov (eventually_moving_fibre a)).and (eventually_smallSets_forall.2 (e.and e')))).exists_mem_of_smallSets
  have := (a.and b).mono fun p ⟨a, b⟩ => (val_ev f a.1).and (rk_le a.2.1 b.1 b.2 ℓ pos)
  refine (swap_general m this).mono fun g h s t d n w l => ?_
  obtain ⟨_, lim⟩ := ((o.inf (.const ((t.inf (g.J · F) ⊓ F.T w).pow ι))).inf
    (.finsetInf (fun j => (FormulaOn.const ((g.J j F).pow ι)).sup (o' (V.tr g.y (list j D))).formulaOn) s)).tendsto_rk m
  have := le_general_of_frequently (t := r (w - t.card * g.ε) + r' (w - t.card * g.ε - s.card * g.ε) + η) m ⟨_, lim.const_mul F.width⟩
    (h.mp (mem_inf_of_right fun p i h => by simpa only [h.1, e p i] using h.2 s t d n w l))
  filter_upwards [this, m] with p l i; simpa only [e p i] using l

include b

theorem eventually_excess_moving_pole_le (q : F.Off Q) (q' : Bdl Q) (pos : 0 < η) : ∀ᶠ g in thin c, ∀ᶠ p in general X, ∀ j,
    exc (F.Γ (V.ev D (A p) ⊔ V.ev D (B p) ⊓ Q.pow ι))
      ((g.J j F).pow ι ⊔ (V.tr g.y (list j D) (A p) ⊔ V.tr g.y (list j D) (B p) ⊓ (g.val j Q).pow ι)) ≤ η * g.ε := by
  have off := (a.and b).mono fun p ⟨a, b⟩ => F.Off.sup a.2.1 (F.Off.inf b.2.1 (F.Off.pow q))
  have v := ((h.pemb (eventually_moving_fibre a) (V.ev D)).sup ((h'.pemb (eventually_moving_fibre b) (V.ev D)).inf (.const (Q.pow ι)))).Γ off
    ((a.and b).mono fun p ⟨a, b⟩ => Bdl.sup a.2.2 (Bdl.inf b.2.2 (Bdl.pow q')))
  obtain ⟨S, s, o, x, y⟩ := (v.formulaOn.and ((h.familyOn V.Mov (eventually_moving_fibre a)).and (h'.familyOn V.Mov (eventually_moving_fibre b)))).exists_mem_of_smallSets
  have dom {κ : Type} [Finite κ] {Y : L.Sub κ} (o : F.Off Y) : ∀ᶠ g in thin c, ∀ j, g.y.Dom (c.tr (offset Z j) Y) :=
    tendsto_y.eventually (eventually_countable_forall.2 fun _ => c.eventually_dom (c.alg_tr _ o.1))
  have : ∀ᶠ p in general X, ∀ᶠ g in thin c, ∀ j, exc (F.Γ (V.ev D (A p) ⊔ V.ev D (B p) ⊓ Q.pow ι))
      ((g.J j F).pow ι ⊔ (V.tr g.y (list j D) (A p) ⊔ V.tr g.y (list j D) (B p) ⊓ (g.val j Q).pow ι)) ≤ η * g.ε := by
    filter_upwards [a, b, off] with p a b off
    filter_upwards [exc_sections_grid_le off pos, val_ev f a.1, val_ev f b.1, dom a.2.1, dom b.2.1, dom q] with g l e e' da db dq j
    have := l j
    rw [val, (c.tr _).map_sup a.2.1.1 (c.Alg.inf b.2.1.1 (c.Alg.pow q.1)), (c.tr _).map_inf b.2.1.1 (c.Alg.pow q.1), (c.tr _).map_pow q.1,
      PHom.map_sup _ (da j) (Class.inf _ (db j) (Class.pow _ (dq j))), PHom.map_inf _ (db j) (Class.pow _ (dq j)), PHom.map_pow _ (dq j)] at this
    rwa [← e, ← e']
  refine (swap_general s this).mono fun g h => eventually_countable_forall.2 fun j => le_general_of_frequently s ?_ (h.mono fun _ h => h j)
  exact o.tendsto_excess₂ s (.sup (.const _) (.sup (x _).formulaOn (.inf (y _).formulaOn (.const _))))

theorem rk_le_pole (q : F.Off Q) (q' : Bdl Q) (ℓ : ℝ) (pos : 0 < η) :
    ∀ᶠ g in thin c, ∀ s t : Finset ℕ, Disjoint s t → s.card * g.ε ≤ ℓ → ∀ w ≤ F.width, ∀ᶠ p in general X,
      F.width * rk (F.Γ (V.ev D (A p) ⊔ V.ev D (B p) ⊓ Q.pow ι) ⊓ (t.inf (g.J · F) ⊓ F.T w).pow ι ⊓
        s.inf fun j => (g.J j F).pow ι ⊔ V.tr g.y (list j D) (A p)) ≤ h0 ⊥ (V.ev D (A p)) (w - t.card * g.ε) +
          h0 (V.ev D (A p)) (V.ev D (A p) ⊔ V.ev D (B p) ⊓ Q.pow ι) (w - t.card * g.ε - s.card * g.ε) + η :=
  rk_le_family f h ((h.pemb (eventually_moving_fibre a) (V.ev D)).sup ((h'.pemb (eventually_moving_fibre b) (V.ev D)).inf (.const _))) a
    ((a.and b).mono fun _ ⟨⟨_, _, x⟩, _, _, _⟩ => ⟨by in_class, x, by in_class, le_sup_left⟩) ℓ pos

theorem rk_le_general (le : ∀ᶠ p in general X, A p ≤ B p) (ℓ : ℝ) (pos : 0 < η) :
    ∀ᶠ g in thin c, ∀ s t : Finset ℕ, Disjoint s t → s.card * g.ε ≤ ℓ → ∀ w ≤ F.width, ∀ᶠ p in general X,
      F.width * rk (F.Γ (V.ev D (B p)) ⊓ (t.inf (g.J · F) ⊓ F.T w).pow ι ⊓ s.inf fun j => (g.J j F).pow ι ⊔ V.tr g.y (list j D) (A p)) ≤
        h0 ⊥ (V.ev D (A p)) (w - t.card * g.ε) + h0 (V.ev D (A p)) (V.ev D (B p)) (w - t.card * g.ε - s.card * g.ε) + η :=
  rk_le_family f h (h'.pemb (eventually_moving_fibre b) (V.ev D)) a
    (by filter_upwards [a, b, le, eventually_moving_fibre a, eventually_moving_fibre b] with p a b l x y using ⟨b.2.1, a.2.2, b.2.2, (V.ev D).mono x y l⟩) ℓ pos

omit h' b in
theorem eventually_excess_sections_le_general (pos : 0 < η) :
    ∀ᶠ g in thin c, ∀ᶠ p in general X, ∀ j, exc (F.Γ (V.ev D (A p))) ((g.J j F).pow ι ⊔ V.tr g.y (list j D) (A p)) ≤ η * g.ε := by
  simpa only [sup_inf_self] using eventually_excess_moving_pole_le f h h a a (Class.top _) (Class.top _) pos

end
end GaussianFoundations.Points.Construction.Grid
