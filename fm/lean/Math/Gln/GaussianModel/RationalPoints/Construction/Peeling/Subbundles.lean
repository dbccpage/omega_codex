import Gln.GaussianModel.RationalPoints.Construction.Peeling.SingleFibre

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Lin.Sub Rules Filter Topology Peel Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {σ : Type*} [Fintype σ]
  {V : Vars c} {F : Axis c} {x v : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {P : Peel.Mixture c σ} {A S Y Y' : L.Sub ι} {a w δ : ℝ}

theorem _root_.GaussianFoundations.Points.Construction.Peel.drops_bundles {T H : L.Sub ι} (q : GaussianFoundations.IsSubbundlePair Y Y') (r : GaussianFoundations.IsSubbundlePair Y' T) (l : H ≤ T) {s K : ℝ} (z : K ≤ s) :
    (Deg.bundles L ι).Drops H Y s (GaussianFoundations.h0 Y Y' s + GaussianFoundations.h0 Y' T K + (s - K) * exc H Y') := .of_bound q.left fun S m h => by
  have u := Class.sup Bdl m q.left
  have i := (Deg.bundles L ι).super u q.right
  have j := rk_sup_add_inf (S ⊔ Y) Y'
  have := sub_nonneg.2 z
  rw [sup_assoc, sup_eq_right.2 q.le] at i j
  grw [← excess_mono₃ h le_rfl]; simp only [Deg.bundles_d, exc] at i ⊢
  linear_combination i - s * j + GaussianFoundations.le_h0 q (Class.inf _ u q.right) (le_inf le_sup_right q.le) inf_le_right s +
    GaussianFoundations.le_h0 r (Class.sup Bdl m q.right) le_sup_right (sup_le (h.trans l) r.le) K

theorem IsFiniteDegreeSubquotient.h0_trans_le (q : V.IsFiniteDegreeSubquotient v Y Y') (r : V.IsFiniteDegreeSubquotient v Y' A) (t) : V.h0 v Y A t ≤ V.h0 v Y Y' t + V.h0 v Y' A t :=
  h0_subadd ((V.lifts v).isFiniteDegreeSubquotient_eval q) ((V.lifts v).isFiniteDegreeSubquotient_eval r) _

theorem IsFiniteDegreeSubquotient.halves {Q : L.Sub Unit} {U} (q : V.IsFiniteDegreeSubquotient v Y Y') (s : V.sites ⊆ U) (o : On U Y) (o' : On U Y') (h : c.C Q) (k : On Uᶜ Q) (r : rk Q = 2⁻¹) :
    V.IsFiniteDegreeSubquotient v Y (Y ⊔ Y' ⊓ Q.pow ι) ∧ V.IsFiniteDegreeSubquotient v (Y ⊔ Y' ⊓ Q.pow ι) Y' ∧
      ∀ t, V.h0 v Y (Y ⊔ Y' ⊓ Q.pow ι) t = V.h0 v Y Y' t / 2 ∧ V.h0 v (Y ⊔ Y' ⊓ Q.pow ι) Y' t = V.h0 v Y Y' t / 2 := by
  have C : V.Coef (Q.pow ι) := Class.pow _ ⟨h, On.mono k (Set.compl_subset_compl.2 s)⟩
  have f := Class.sup _ q.left (Class.inf _ q.right (fin_of_coef C))
  have l : Y ⊔ Y' ⊓ Q.pow ι ≤ Y' := sup_le q.le inf_le_left
  refine ⟨⟨q.left, f, le_sup_left, l.trans q.le_ambient_pow⟩, ⟨f, q.right, l, q.le_ambient_pow⟩, fun t => ?_⟩
  have a := moving_of_subsheaf (sh_of_fin q.left); have b := moving_of_subsheaf (sh_of_fin q.right); have m := moving_of_subsheaf (sh_of_coef C)
  have i := On.indep_compl (Class.prod _ ((V.lifts v).fits.on_ev a s o) ((V.lifts v).fits.on_ev b s o')) k
  have n := c.C.neutral h
  simp only [Vars.h0, (V.ev _).map_sup a (Class.inf _ b m), (V.ev _).map_inf b m, ev_rat (rat_of_coef C),
    Alike.h0_eq ((adds_moving ((V.lifts v).isFiniteDegreeSubquotient_eval q) n.1 i).alike_left (Class.bot _) n), Alike.h0_eq ((adds_pow_quot ((V.lifts v).isFiniteDegreeSubquotient_eval q) n.1 i).alike_left n (Class.top _))]
  simp [r, rk_bot]; constructor <;> ring

theorem IsFiniteDegreeSubquotient.at_point {Q : L.Sub Unit} {U} {g : Grid c} (q : V.IsFiniteDegreeSubquotient v Y Y') (s : V.sites ⊆ U) (o : On U Y) (o' : On U Y') (h : c.C Q) (oQ : On Uᶜ Q) (r : rk Q = 2⁻¹)
    (f : V.Fits D) {W} (e : f.wide = W) (n : W.New F w) (o₁ : On F.sitesᶜ Y) (o₂ : On F.sitesᶜ Y') (o₃ : On F.sitesᶜ Q) (good : g.Good) (thin : g.ε < w) (k φ) :
    let lo := (Spectator.point n good thin k).times (W.amb.pow ι) (V.tr g.y D Y)
    let hi := (Spectator.point n good thin k).times (W.amb.pow ι) (V.tr g.y D Y ⊔ V.tr g.y D Y' ⊓ Q.pow ι)
    n.vars.IsFiniteDegreeSubquotient (Function.update v F φ) lo hi ∧ n.vars.IsFiniteDegreeSubquotient (Function.update v F φ) hi (n.vars.amb.pow ι) ∧
      (∀ t, n.vars.h0 (Function.update v F φ) lo hi t ≤ g.ε / F.width * (V.h0 v Y Y' t / 2)) ∧
      ∀ t ≤ 0, n.vars.h0 (Function.update v F φ) hi (n.vars.amb.pow ι) t ≤ g.ε / F.width * (V.h0 v Y Y' t / 2 + V.h0 v Y' (V.amb.pow ι) t) := by
  subst e
  have T {X X' : L.Sub ι} (q : V.IsFiniteDegreeSubquotient v X X') : f.wide.IsFiniteDegreeSubquotient v (V.tr g.y D X) (V.tr g.y D X') ∧ f.wide.h0 v (V.tr g.y D X) (V.tr g.y D X') = V.h0 v X X' :=
    have a := And.intro (sh_of_fin q.left) (q.le.trans q.le_ambient_pow); have b := And.intro (sh_of_fin q.right) q.le_ambient_pow
    have A := f.agree (ι := ι) good.general v; have m := V.moving_of_subsheaf V.subsheaf_ambient
    ⟨⟨(A.fin a).2 q.left, (A.fin b).2 q.right, (V.tr _ _).mono (moving_of_subsheaf a.1) (moving_of_subsheaf b.1) q.le,
      by grw [(V.tr _ _).mono (moving_of_subsheaf b.1) (Class.pow _ m) b.2, (V.tr _ _).map_pow m, f.translate_ambient_le_wide good.general]⟩, A.h0 a b q⟩
  have O {U} {X : L.Sub ι} (x : V.Fin v X) (s : V.sites ⊆ U) := f.on_tr good.general (moving_of_subsheaf (sh_of_fin x)) s
  obtain ⟨q₁, q₂, H⟩ := (T q).1.halves s (O q.left s o) (O q.right s o') h oQ r
  obtain ⟨q₃, H₃⟩ := T ⟨q.right, Class.pow _ finite_ambient, q.le_ambient_pow, le_rfl⟩
  obtain ⟨q₄, H₄⟩ := h0_translate_ambient_nonpos (ι := ι) f good.general v
  rw [(V.tr _ _).map_pow (V.moving_of_subsheaf V.subsheaf_ambient)] at q₃ H₃
  obtain ⟨e₁, -, e₂⟩ := Vars.congr (ι := ι) (V := f.wide) (x := Function.update v F φ) (v := v) fun G m => Function.update_of_ne (ne_of_mem_of_not_mem m n.notMem) ..
  have P {X X' : L.Sub ι} (q : f.wide.IsFiniteDegreeSubquotient v X X') o o' := (Spectator.flat_point n good thin k).alike (v := Function.update v F φ) (φ := φ)
    (Spectator.union_point n good thin k) (fun G m => by simp [mem_singleton.1 m]) ⟨e₁ ▸ q.left, e₁ ▸ q.right, q.le, q.le_ambient_pow⟩
    ⟨e₁ ▸ q.right, Class.pow _ finite_ambient, q.le_ambient_pow, le_rfl⟩ o o' (Class.pow _ (On.mono f.wide.on_sites_ambient n.disjoint.subset_compl_right))
  have a := O q.left n.disjoint.subset_compl_right o₁
  have b := Class.sup _ a (Class.inf _ (O q.right n.disjoint.subset_compl_right o₂) (Class.pow _ o₃))
  obtain ⟨r₁, -, l₁⟩ := P q₁ a b
  obtain ⟨r₂, -, l₂⟩ := P ⟨q₁.right, q₄.right, q₁.le_ambient_pow, le_rfl⟩ b (Class.pow _ (On.mono f.wide.on_sites_ambient n.disjoint.subset_compl_right))
  rw [Spectator.times_self, ← pow_inf, inf_comm f.wide.amb, Spectator.point_hi, ← n.newVars_ambient] at r₂ l₂
  rw [e₂, show (Spectator.point n good thin k).ε = g.ε / F.width from Spectator.rk_point n good thin k] at l₁ l₂
  refine ⟨r₁, r₂, fun t => by simpa only [(H t).1, (T q).2] using l₁ t, fun t z => (l₂ t).trans (mul_le_mul_of_nonneg_left ?_ (div_pos good.pos F.width_pos).le)⟩
  grw [q₂.h0_trans_le ⟨q₂.right, q₄.right, q₂.le_ambient_pow, le_rfl⟩, q₃.h0_trans_le q₄, (H t).2, (T q).2, H₃, ← add_assoc]
  exact add_le_of_nonpos_right ((h0_mono ((lifts _ v).isFiniteDegreeSubquotient_eval q₄) (add_le_add_left z _)).trans H₄)

end GaussianFoundations.Points.Construction.Vars
