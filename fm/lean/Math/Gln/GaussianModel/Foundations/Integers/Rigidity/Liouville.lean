import Gln.GaussianModel.Foundations.Integers.Rigidity.WeightedPrimeCount
import Gln.GaussianModel.Foundations.Orbits.IndependentConditions
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra

noncomputable section
namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Filter Topology Places Sheaf Orbits MeasureTheory Finset
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X Y N : L.Sub Unit}

theorem exists_perm_off (n : S.Countable) (o : On Sᶜ X) (Y : L.Sub ι) : ∃ g, perm g X = X ∧ On Sᶜ (perm g Y) := by
  obtain ⟨T, l, t, e⟩ := o
  obtain ⟨T', t', d, o⟩ := exists_on_union T Y
  obtain ⟨g, fix, off⟩ := exists_copy t t' n d
  refine ⟨g, e g fix, On.mono (On.image o g) ?_⟩
  rintro _ ⟨s, m | m, rfl⟩
  exacts [(fix s m).symm ▸ l m, off.notMem_of_mem_right ⟨s, m, rfl⟩]

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}

theorem le_excess_val (v : L.Place) {K : L.Sub κ} {G G' : L.Sub (κ × Unit)} (k : On S K) (x : On Sᶜ X) (y : On Sᶜ Y) (o : On Sᶜ N)
    (g : Neutral G) (g' : Neutral G') (n : Neutral N) : exc ⊤ K * (1 - rk (val v X ⊔ val v Y) - rk N) ≤
      exc ⊤ (val v (G ⊔ G' ⊔ N.right κ) ⊔ (val v K).left Unit) + exc G (K.left Unit ⊔ X.right κ) + exc G' (K.left Unit ⊔ Y.right κ) := by
  have e := Galois.excess_tensor₂ (On S).top (on_val v k) (On Sᶜ).top ((On Sᶜ).sup ((On Sᶜ).sup (on_val v x) (on_val v y)) (on_val v o))
  have l (G) {X : L.Sub Unit} (x : On Sᶜ X) := val_left_sup_right v (On.indep_compl k x) ▸ (val v).excess_spec_le G (K.left Unit ⊔ X.right κ)
  calc
    _ ≤ exc ⊤ (val v K) * exc ⊤ (val v X ⊔ val v Y ⊔ val v N) := by
      rw [show exc ⊤ (val v K) = exc ⊤ K by simp [exc]]
      refine mul_le_mul_of_nonneg_left ?_ (exc_nonneg ..)
      have := rk_sup_le (val v X ⊔ val v Y) (val v N)
      simp [exc] at this ⊢; linarith
    _ ≤ _ := by
      rw [← e, val_sup v (by in_class) (by in_class), val_sup v g g', Lax.map_right, add_assoc, right_sup, right_sup]
      refine (excess_triangle₄ _ _ _).trans (add_le_add (excess_mono₃ le_top le_rfl) ?_)
      grw [← l G x, ← l G' y, ← excess_sup_sup, ← excess_sup_right_le (val v G ⊔ val v G') _ ((val v N).right κ ⊔ (val v K).left Unit)]
      apply excess_mono₃ <;> order

theorem le_rk_sup_Γ {k : ℕ} {E} (x : c.σ.Dom (sheaf X)) (y : c.σ.Dom (sheaf Y)) (b : Bdl X) (b' : Bdl Y) (l : E ≤ c.σ.Γ k (sheaf X)) :
    k * rk (X ⊔ Y) - rk (E ⊔ c.σ.Γ k (sheaf Y)) ≤ k * rk X - rk E + ht Y := by
  have h := c.σ.rk_Γ_le (k := k) (c.σ.Dom.inf x y)
  have r := c.σ.le_rk_Γ (k := k) y
  grw [c.σ.Γ_inf k x y, ← l] at h
  simp [b, b'] at h r
  linarith [rk_sup_add_inf E (c.σ.Γ k (sheaf Y)), congr(k * $(rk_sup_add_inf X Y))]

theorem corank_sections (k : ℕ) (x : c.Expr X) (y : c.Expr Y) (n : c.C N) (ox : On c.σ.sitesᶜ X) (oy : On c.σ.sitesᶜ Y) (o : On c.σ.sitesᶜ N) :
    exc ⊤ (c.σ.Γ k (sheaf X) ⊔ c.σ.Γ k (sheaf Y) ⊔ N.right (Fin k)) ≤ k * exc ⊤ (X ⊔ Y ⊔ N) + ht X + ht Y := by
  have d {X : L.Sub Unit} (x : c.Expr X) := c.σ.dom_sheaf (c.reg_of_alg (c.alg_of_expr x))
  have b {X : L.Sub Unit} := c.isBundle_of_expr (X := X)
  have s := c.Expr.sup x y
  have ds := d s (by in_class)
  have h := le_rk_sup_Γ (k := k) ds (c.σ.dom_const n o) (b s) (c.finiteHeight_of_const n)
    (sup_le (c.σ.Γ_mono (d x ox) ds (sheaf_mono (b s) le_sup_left)) (c.σ.Γ_mono (d y oy) ds (sheaf_mono (b s) le_sup_right)))
  have r := c.σ.le_rk_Γ (k := k) (d x ox)
  rw [c.σ.Γ_const k n o, (c.C.neutral n).2] at h
  simp [exc, b x] at r ⊢
  linarith [le_rk_sup_Γ (k := k) (d x ox) (d y oy) (b x) (b y) le_rfl]

def Complemented (c : Curve L Z) (X : L.Sub Unit) : Prop := ∀ ε > 0, ∃ N, c.C N ∧ rk (X ⊓ N) ≤ ε ∧ exc ⊤ (X ⊔ N) ≤ ε

variable [RegularDivisors L] [MovingDivisors c] [Graphs c]

theorem high_piece (x : c.Expr X) (o : On c.σ.sitesᶜ X) {η : ℝ} (p : 0 < η) : ∃ r, ∃ δ > 0, ∀ u, r ≤ Z.pos u → ∀ I z, IsCompact I → I ⊆ Metric.ball z δ →
    ∀ k, exc (c.σ.Γ k (sheaf (c.tr u X))) ((c.K k (I.indicator fun _ => 1)).left Unit ⊔ (c.tr z (c.tr u X)).right (Fin k)) ≤ η * volume.real I := by
  obtain ⟨r, δ, d, h⟩ := c.high_translates x o one_pos p
  refine ⟨r, δ, d, fun u l I z i s k => ?_⟩
  have j : IsCompact ((· * z) ⁻¹' I) := (Homeomorph.mulRight z).isCompact_preimage.2 i
  have a := c.alg_tr u (c.alg_of_expr x)
  have g := c.σ.const_Γ k (sheaf (c.tr u X))
  have := h u l _ j.measurableSet (fun y m => by simpa [← dist_mul_right y 1 z] using s m) k
  rw [← (c.tr z).exc_apply_apply (c.alg_of_const g) (c.Alg.sup (c.Alg.left (c.alg_K _ _)) (c.Alg.right a)), c.tr_const g,
    PHom.map_sup _ (c.Alg.left (c.alg_K _ _)) (c.Alg.right a), PHom.map_left _ (c.alg_K _ _), PHom.map_right _ a,
    ← c.K_shift (.const j.measurableSet j.isBounded zero_le_one), Measure.real, measure_preimage_mul_right] at this
  rwa [show Z.shift z _ = I.indicator fun _ => 1 by ext y; by_cases m : y ∈ I <;> simp [Flow.shift, m]] at this

theorem liouville [Fibres c] (x : c.Expr X) (y : c.Expr Y) (ox : On c.σ.sitesᶜ X) (oy : On c.σ.sitesᶜ Y) {δ : ℝ} (d : 0 < δ) :
    ∃ r, ∀ u u', r ≤ Z.pos u → r ≤ Z.pos u' → Complemented c (c.tr u X ⊔ c.tr u' Y) →
      ∀ {α : Type} [Fintype α] (v : α → c.Periodic), (Pairwise fun i j => ¬v i ≈ v j) →
        δ / 8 * ∑ i, volume.real (drops (v i) (c.tr u X) (c.tr u' Y) δ) ≤ ht (c.tr u X) + ht (c.tr u' Y) + 2 := by
  have p : 0 < δ / 8 := by positivity
  obtain ⟨r, ρ, pos, high⟩ := high_piece x ox p
  obtain ⟨r', ρ', pos', high'⟩ := high_piece y oy p
  refine ⟨max r r', fun u u' l l' compl α _ v ne => ?_⟩
  replace high := high u (le_of_max_le_left l); replace high' := high' u' (le_of_max_le_right l')
  replace x := c.expr_tr u x; replace y := c.expr_tr u' y; replace ox := c.on_tr u ox; replace oy := c.on_tr u' oy
  generalize c.tr u X = X at *; generalize c.tr u' Y = Y at *
  have b i : Bornology.IsBounded (drops (v i) X Y δ) := isBounded_domain.subset Set.inter_subset_left
  have _ i : (fine (drops (v i) X Y δ)).NeBot :=
    fine_neBot (measurableSet_domain.inter (isClosed_le (by fun_prop) continuous_const).measurableSet) (b i)
  have t := tendsto_eval_pi fun i => fine (drops (v i) X Y δ)
  refine le_of_tendsto ((tendsto_finsetSum _ fun i _ => (tendsto_sum_vol (b i)).comp (t i)).const_mul _) ?_
  filter_upwards [eventually_all.2 fun i => (t i).eventually ((eventually_fine pos).and (eventually_fine pos'))] with P fine
  obtain ⟨k, add, k₀, wide⟩ := ((Curve.Periodic.sum_conditions_le univ v (fun _ _ _ _ e => ne.eq (not_not.2 e)) one_pos
    (fun i => { P i with subset j := ((P i).subset j).trans Set.inter_subset_left }) one_pos).and
    (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop 0).and
      (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop ((P i).vol j))))).exists
  obtain ⟨N, n, o, small, full⟩ : ∃ N, c.C N ∧ On c.σ.sitesᶜ N ∧ rk ((X ⊔ Y) ⊓ N) ≤ δ / 8 ∧ exc ⊤ (X ⊔ Y ⊔ N) ≤ 1 / k := by
    obtain ⟨N, n, s, f⟩ := compl _ (lt_min p (one_div_pos.2 k₀))
    obtain ⟨g, e, o⟩ := exists_perm_off c.σ.countable ((On _).sup ox oy) N
    rw [← (perm g).rk_eq, Hom.map_inf, e] at s
    rw [← (perm g).excess_hom_eq, Hom.map_sup, e, Lax.map_top] at f
    exact ⟨_, c.const_perm.2 n, o, s.trans (min_le_left ..), f.trans (min_le_right ..)⟩
  have g := c.σ.const_Γ (ι := Unit) k
  replace add := add _ (c.σ.Γ k (sheaf X) ⊔ c.σ.Γ k (sheaf Y) ⊔ N.right (Fin k)) (c.C.neutral (by in_class))
  simp only [Curve.conditions, c.place_apply, bar, Nat.card_unique, Nat.cast_one] at add
  refine le_trans ?_ (add.trans (by linarith [corank_sections k x y n ox oy o, (le_div_iff₀' k₀).1 full]))
  simp only [Function.comp, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  set z := (P i).pt j
  have h := le_excess_val (v i).place (c.on_K k (((P i).set j).indicator fun _ => 1)) (c.on_tr z ox) (c.on_tr z oy) o
    (c.C.neutral (g (sheaf X))) (c.C.neutral (g (sheaf Y))) (c.C.neutral n)
  have s := (P i).compact j
  rw [show exc ⊤ (c.K k _) = (P i).vol j by
    simp [exc, c.rk_K (.const s.measurableSet s.isBounded zero_le_one), s.measurableSet, wide i j]] at h
  have near : dist _ _ + δ ≤ dist X Y := ((P i).subset j ((P i).pt_mem j)).2
  simp only [dist_eq_two_mul_excess, exc, Spec.rk_eq, c.rk_tr] at near
  grw [← show 3 * (δ / 8) ≤ 1 - rk (val (v i).place (c.tr z X) ⊔ val (v i).place (c.tr z Y)) - rk N by
    linarith [rk_sup_add_inf (X ⊔ Y) N, rk_le_one (X ⊔ Y ⊔ N)]] at h
  linarith [high _ z s ((fine i).1.2 j) k, high' _ z s ((fine i).2.2 j) k]

end GaussianFoundations.Integers.Rigid
