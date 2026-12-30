import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Links.Defs
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Links.HardFlags
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Main
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main
import Gln.GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Lin.Sub Recording Filter Topology
variable {k : Type} [Field k] [Ground k] {L : Lin} [World L] [Module k L.M] [Scalars k L]

theorem simple_lines {R : ℕ} {p q : Fin R → M k} (z : ∀ i, p i ≠ 0) (z' : ∀ j, q j ≠ 0) (e : ∀ i j, p i - q j ≠ 0) (e' : ∀ i j, p i + q j ≠ 0) (A B) :
    Simple 10 0 A B fun i j => lineAt L (p i - q j) := by
  let f (c : Fin 4 → k) (σ : Bool) : Fin 4 → k := bif σ then ![c 2, -2 * c 1, c 0, 0] else ![c 1, c 0 - c 2, -c 1, -2 * c 3]
  refine (simple_scalarKer (κ := Unit) (μ := Bool × Fin 4) (fun i => .of fun _ a => f (coord (p i)) a.1 a.2)
    (fun j => .of fun a b => if b.1 = a.1 then coord (q j) a.2 else 0) (fun i j v => ?_) (fun _ _ => rk_lineAt _) A B).mono (by simp) le_rfl (by simp) (by simp)
  specialize z i; specialize z' j; specialize e i j; specialize e' i j
  generalize p i = P at *; generalize q j = Q at *
  cases P using M.cases with | zero => simp at z | mk x y h =>
  cases Q using M.cases with | zero => simp at z' | mk x' y' h' =>
  have n : x - x' ≠ 0 := fun n => by
    obtain rfl := sub_eq_zero.1 n
    obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans h'.symm)
    exacts [e (sub_self _), e' (by rw [← M.neg_mk h', neg_add_cancel])]
  obtain ⟨l, hl⟩ : ∃ l, y - -y' = l * (x - x') := ⟨_, (div_mul_cancel₀ _ n).symm⟩
  rw [sub_eq_add_neg, M.neg_mk, M.mk_add_mk _ _ l hl (mul_right_cancel₀ n (by grind)), mem_lineAt]
  trans (x - x') ^ 2 • (v (true, ()) - (l ^ 2 - x - x') • v (false, ())) = 0
  · simp [funext_iff, lineVector, n, sub_eq_zero, Unique.forall_iff]
  · simp only [funext_iff, Unique.forall_iff]
    refine Eq.congr_left ?_
    simp [act_eq, Fintype.sum_prod_type, Fin.sum_univ_four, f]
    match_scalars <;> grind

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth]

theorem closure_Γ (F : Axis c) {S : Set Site} {B : L.Sub Unit} (f : F.Off B) (b : Bdl B) (o : On S B) : (On S ⊔ On F.sites : Class L).closure (F.Γ B) := by
  refine Metric.mem_closure_iff.2 fun ε p => ?_
  have w := F.width_pos
  obtain ⟨t, ht, t0⟩ := (((tendsto_h0 (isSubbundlePair_top b)).eventually (gt_mem_nhds (by positivity : 0 < F.width * ε / 8))).and (eventually_lt_atBot 0)).exists
  have l : 0 < F.width - t + 1 := by linarith
  have v (k) : ∀ᶠ y in c.generic, On S (y (c.tr (Grid.offset Z k) B)) := .of_forall fun y => y.on (c.on_tr _ o)
  obtain ⟨g, good, one, e, r, v⟩ := (Grid.eventually_good.and <| (Grid.tendsto_ε.eventually (gt_mem_nhds one_pos)).and <|
    (Grid.exc_sections_grid_le f (by positivity : 0 < ε / 8 / (F.width - t + 1))).and <|
    (Grid.rk_le f (Class.top _) (isSubbundlePair_top b) (F.width - t + 1) (by positivity : 0 < F.width * ε / 8)).and <|
    Grid.tendsto_y.eventually (eventually_countable_forall.2 v)).exists
  have pos := good.pos
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, F.width - t ≤ m * g.ε ∧ m * g.ε ≤ F.width - t + 1 := by
    refine ⟨⌈(F.width - t) / g.ε⌉₊, (div_le_iff₀ pos).1 (Nat.le_ceil _), ?_⟩
    grw [Nat.ceil_lt_add_one (div_nonneg (by linarith) pos.le), add_mul, div_mul_cancel₀ _ pos.ne']; linarith
  specialize r (range m) ∅ (by simp) (by simpa) _ le_rfl
  simp only [Lin.Sub.pow_unit] at e r
  refine ⟨(range m).inf fun k => g.J k F ⊔ g.val k B, Class.finsetInf _ fun k _ => Class.sup _
    ((le_sup_right : On F.sites ≤ (On S ⊔ On F.sites : Class L)) (F.on_value le_rfl)) ((le_sup_left : On S ≤ (On S ⊔ On F.sites : Class L)) (v k)), ?_⟩
  have x (m : ℕ) : exc (F.Γ B) ((range m).inf fun k => g.J k F ⊔ g.val k B) ≤ ε / 8 / (F.width - t + 1) * (m * g.ε) := by
    induction m with
    | zero => simp [excess_eq_zero₂.2]
    | succ m h => grw [range_add_one, inf_insert, excess_inf_le₂, h, e m]; push_cast; linarith
  specialize x m
  grw [hi, div_mul_cancel₀ _ l.ne'] at x
  have h := h0_mono (isSubbundlePair_top b) (show F.width - m * g.ε ≤ t by linarith)
  simp [← F.rk_Γ f] at r
  rw [dist_eq_two_mul_excess]; nlinarith

omit [c.Spectral] [c.spectrum.Growth] in
theorem perm_Γ_eq (F : Axis c) {g g' : Equiv.Perm Site} (e : ∀ s ∈ F.sites, g s = g' s) (A : L.Sub Unit) : perm g (F.Γ A) = (F.copy g').Γ (perm g A) := by
  rw [← mul_inv_cancel_left g' g, perm_mul g', perm_mul g', F.copy_Γ, F.perm_Γ fun s m => by simp [e s m]]

variable (k) [Uncountable k] [CharZero k] [c.Equipped k]

theorem exists_setup {L₀ : Lin} [World L₀] (φ : GaussianFoundations.Ext L₀ L) (const : ∀ {X : L₀.Sub Unit}, Neutral X → c.C (φ X)) (hard : Hard L₀) :
    ∃ C > 0, ∀ (b : WeightedConfiguration.Bond c.spectrum) (N : ℕ), ∀ η > 0, ∀ᶠ n in atTop, ∃ s : Setup b C n N, ∀ᶠ p in general (s.Pt k), (s.fibre (s.lines p)).Recorded η := by
  obtain ⟨C, pos, hard⟩ := hard
  refine ⟨C, pos, fun b N η p => ?_⟩
  obtain ⟨ε, ε0, H⟩ := recording (Fin N) Bool Unit pos p
  obtain ⟨F, wF, -⟩ := Axis.exists_eq c Set.countable_empty two_pos
  obtain ⟨G, wG, d⟩ := Axis.exists_eq c F.countable two_pos
  have m : (On F.sites ⊔ On G.sites : Class L).closure (G.Γ (F.K b.ψ) ⊓ (F.T 1 ⊓ G.T 1)) :=
    Class.inf _ (closure_Γ G (by in_class) (F.bundle_kernel b.divisor.smooth) (F.on_K le_rfl)) <| subset_closure <| Class.inf _
      ((le_sup_left : On F.sites ≤ (On F.sites ⊔ On G.sites : Class L)) (F.on_T le_rfl)) ((le_sup_right : On G.sites ≤ (On F.sites ⊔ On G.sites : Class L)) (G.on_T le_rfl))
  obtain ⟨K, simple⟩ := simple_copies d m ε0
  filter_upwards [hard, H (K + 10)] with n ⟨h₀⟩ H
  let h := h₀.image φ.toEmb φ.neutral_iff.2
  have := h.finite.to_subtype
  obtain ⟨S, cS, oH⟩ := exists_on_family h.H
  obtain ⟨T, cT, oF⟩ := exists_on_family fun X : Set.range h.F => X.1
  obtain ⟨g, copies, new⟩ := exists_copies (Bool × Fin N × Fin h.R) Set.countable_empty (F.countable.union G.countable) (cS.union cT) (by simp)
  have sub (v : Bool × Fin N × Fin h.R) : ((bif v.1 then G else F).copy (g v)).sites ⊆ g v '' (F.sites ∪ G.sites) := by
    rw [Axis.copy_sites]; gcongr; cases v.1 <;> simp
  let s : Setup b C n N :=
    { h, S := S ∪ T
      const_H π := const (h₀.const π)
      const_F u := const (h₀.const_F u)
      on_H π := On.mono (oH π) Set.subset_union_left
      on_F u := On.mono (oF ⟨_, u, rfl⟩) Set.subset_union_right
      axis v := (bif v.1 then G else F).copy (g v)
      width v := by cases v.1 <;> simp [wF, wG]
      apart v := (new v).mono_right (sub v)
      disjoint v w e := (copies.pairwise e).mono (sub v) (sub w) }
  have z (f : s.Pt k → M k) (o : f.Surjective) (m : Morphism f) : ∀ᶠ p in general _, f p ≠ 0 := (m.general o).eventually (general_ne 0)
  refine ⟨s, ?_⟩
  filter_upwards [eventually_all.2 fun v => z (· v) (fun u => ⟨fun _ => u, rfl⟩) (by fun_prop),
    eventually_all.2 fun i => eventually_all.2 fun j => z _ (s.surjective_sub k i j) (by fun_prop),
    eventually_all.2 fun i => eventually_all.2 fun j => z (fun p => p (false, i) + p (true, j)) (fun u => ⟨fun v => bif v.1 then 0 else u, by simp⟩) (by fun_prop)]
    with p z₁ z₂ z₃
  have := halves (L := L) k
  refine H (fun g R r e ι _ X ε p => ?_) _ ⟨fun ℓ => ?_,
    (simple_lines (fun _ => z₁ _) (fun _ => z₁ _) z₂ z₃ _ _).mono (by simp) ε0.le (fun _ => le_rfl) fun _ => le_rfl⟩
  · obtain ⟨θ, G, Y, a, b⟩ := Curve.Equipped.swaps (c := c) k g R r e X ε p
    exact ⟨θ, G, Y, c.C.neutral a, b⟩
  choose γ left right using fun i j => Site.exists_glue₂ F.countable G.countable (g (false, ℓ, i)) (g (true, ℓ, j)) d
    (by simpa [s] using s.disjoint (i := (false, ℓ, i)) (j := (true, ℓ, j)) (by simp))
  have e : s.bond ℓ = fun i j => perm (γ i j) (G.Γ (F.K b.ψ) ⊓ (F.T 1 ⊓ G.T 1)) := funext₂ fun i j => by
    rw [Hom.map_inf, Hom.map_inf, perm_Γ_eq G (right i j), On.congr (F.on_K le_rfl) (left i j), On.congr (F.on_T le_rfl) (left i j),
      On.congr (G.on_T le_rfl) (right i j), ← F.copy_K b.divisor.profile, ← F.copy_T, ← G.copy_T]
    rfl
  have := (simple _ _ γ fun i j => ⟨left i j, right i j⟩).mono (Nat.le_add_right K 10) le_rfl (fun i => (F.copy_sites _).ge) fun j => (G.copy_sites _).ge
  exact e.substr (p := Simple _ _ _ _) this

end GaussianFoundations.Points.Construction.GaussianMixingBounds
