import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.GenericMatrixComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ConeSlicing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Finset Filter RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Transport Ranks
open FormsAsCovers.Rate.Fast (Models exists_models)
open Language.Thick (coh len_coh)
open Transport.Frame (rowsOf irreg IsSharp Case)
open FormsAsCovers.Shear (tw sec)
open scoped ENNReal Real

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {K : GradedComplex 𝒜 R} {X : 𝔸.Mod R} {κ Φ : Type} [Fintype κ] {h g : G} {M : Rate.Moves 𝒜 .univ}

def smooth (F : List (Factor M)) (X : 𝔸.Mod R) : 𝔸.Mod R := (ons F X)⟦-(2 * (r + 1) : ℤ)⟧

theorem irreg_shift (o : ℤ) : irreg (X⟦o⟧) g = side {o}ᶜ X g := by
  rw [irreg, Tests.Mods.row_shift, len_coh, Frame.homologyLength_shift, zero_add, ← len_coh]
  exact ((hasSum_row X g).sub (hasSum_ite_eq o _)).unique ((hasSum_side ..).congr_fun fun j => by by_cases e : j = o <;> simp [e])

theorem sec_shift (y : Axes.Form 𝒜) (z : sec y.cen y.g X = 0) (o : ℤ) : sec y.cen y.g (X⟦o⟧) = 0 := by
  refine ObjectProperty.hom_ext _ (zero_of_comp_mono ((𝔸.twist R y.g).map (FinPart.shiftIso X o).hom) (((𝔸.toTwist R y.cen y.g).naturality _).symm.trans ((_ ≫= ?_).trans comp_zero)))
  rw [NatTrans.app_shift, show (𝔸.toTwist R y.cen y.g).app X.obj = 0 from congrArg (·.hom) z]; simp

variable [Module ℝ G] {A : FormsAsCovers.Language.Rich 𝔸}

theorem diff_chi (nef : h ∈ A.nef) (X : 𝔸.Mod R) : (fwdDiff h)^[r + 1] X.obj.chi = 0 := by
  refine .trans ?_ (Frame.op_chi nef X)
  generalize r + 1 = n, X.obj.chi = p
  induction n generalizing p with
  | zero => simp
  | succ n ih => rw [pow_succ, map_mul, Function.iterate_succ_apply, ih]; exact congrArg (Frame.op h _) (by simp [Frame.op]; rfl)

theorem exists_coef (r : ℕ) (l : List (Step ℝ)) (ok : ∀ s ∈ l, 0 < s.g ∧ s.a ≠ s.b) : ∃ (I : Type) (_ : Fintype I) (c t : I → ℝ), (∀ i, t i ∈ Set.Icc 0 ((r + 1) * (l.map (·.g)).sum)) ∧
    (∀ Γ : Subring ℝ, (∀ s ∈ l, s.g ∈ Γ) → ∀ i, t i ∈ Γ) ∧
    ∀ (i : Case r) {M h} (f : Step ℝ → Factor (𝒜 := i.𝒜) M), h ∈ i.A.nef → (∀ s ∈ l, (f s).toStep = s.on h) → ∀ (X : i.𝔸.Mod i.c.R) a,
      X.obj.chi a = ∑ k, c k * (ons (l.map f) X).obj.chi (a + t k • h) := by
  induction l with
  | nil => exact ⟨Unit, inferInstance, 1, 0, by simp, by simp, by simp [ons]⟩
  | cons s l ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨⟨I, _, c, t, m, p, ih⟩, J, _, d, u, n, q, inv⟩ := And.intro (ih ok.2) (exists_inverse (r + 1) s ok.1.1.le ok.1.2)
    refine ⟨I × J, inferInstance, fun k => c k.1 * d k.2, fun k => t k.1 + u k.2, fun k => ⟨add_nonneg (m _).1 (n _).1, (add_le_add (m _).2 (n _).2).trans (by simp; linarith)⟩,
      fun Γ h k => add_mem (p Γ (fun s m => h s (.tail _ m)) _) ((q k.2).choose_spec ▸ nsmul_mem (h s (.head _)) _), fun i M h f nef eq X a => ?_⟩
    rw [List.forall_mem_cons] at eq
    rw [ih i f nef eq.2, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [inv h _ (diff_chi (i.A.nef.smul_mem ok.1.1.le nef) _), mul_sum]
    refine sum_congr rfl fun j _ => (mul_assoc ..).symm.trans (congrArg _ (.trans ?_ ((f s).chi_on (ons (l.map f) X) _).symm))
    rw [eq.1, add_smul, ← add_assoc]

variable [Gauged R]

structure Plan.Has (p : Plan) (h : G) (𝒮 : Sites 𝒜) (E : Φ → Φ → 𝒮.consts) (w : ℝ → κ → B) (F : List (Factor 𝒮.toMoves)) : Prop where
  uses : ∀ f ∈ F, ∃ t ∈ p.steps, f.g = t • h ∧ 𝒮.Uses E (w t) f
  rows (l : List _) : l.Sublist F → ∃ t ∈ p.rows, t • h = (l.map (·.g)).sum
  big : 21 * (4 * F.length + 2) * (F.map fun f => 3 * (f.a + 1) * (f.b + 1)).prod ≤ p.C

theorem Sites.grows (𝒮 : Sites 𝒜) {μ : 𝔸.Mod R → ℝ} {c W : ℝ} {k : G} (size : IsSize μ) (same : ∀ g X, μ ((𝒮.on g).obj X) = μ ((tw _ _ g).obj X))
    (twist : ∀ {g}, Dom A k g → ∀ X, μ ((tw _ _ g).obj X) ≤ c * μ X) (f : Factor 𝒮.toMoves) (d : Dom A k f.g) (e : Dom A k g) (le : (f.a + f.b) * c ≤ W) (X) :
    μ (f.on X) ≤ W * μ X ∧ ∀ {x : Arrow _} {n : ℕ}, HasCopies (line 𝒜 0) x.left (n * f.a) → HasCopies (line 𝒜 g) x.right (n * f.b) → μ (Ordinary.apply [x] X) ≤ n * (W * μ X) := by
  have := size.nonneg X
  refine ⟨?_, fun p q => ?_⟩
  · grw [f.on_le size, same, same, twist d, twist (.zero d.nef), ← le]; linarith only
  · grw [apply_le p q size, twist e, twist (.zero d.nef), ← le]; push_cast; linarith only

def Plan.lost (p : Plan) (h : G) (ζ : ℝ) (τ : ℝ → B) (X : 𝔸.Mod R) : ℝ := ∑ t ∈ p.steps, loss h (t • ζ • h) (τ t) X

set_option maxHeartbeats 1000000 in
theorem exists_core (r : ℕ) [NeZero r] : ∃ (p : Plan) (C : ℝ) (z : Fin (r + 1) → ℂ),
    (1 ≤ C ∧ ∑ n, z n = 1 ∧ ∀ (i : Case r) h, IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ) ∧ ∀ (i : Case r) [Gauged i.c.R] {k}, IsAmple i.A k →
    ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A k C z σ ∧ ∀ (𝒮 : Sites i.𝒜) {h ζ}, ζ ∈ Set.Icc (0 : ℝ) (1 / 2) → (1 - ζ) • h = k →
      ∀ {κ Φ : Type} [Fintype κ] [Finite Φ] {τ} {w : ℝ → κ → i.B} (E : Φ → Φ → 𝒮.consts), p.Letters h i.A ζ τ w → (∀ t ∈ p.steps, ∀ k, w t k ∈ 𝒮.free) → ∀ m, ∀ ε > 0, ∃ F, p.Has h 𝒮 E w F ∧
        ∀ {X}, σ.Between (-(2 * π / 3)) (π / 6) X → size h X ≤ m → p.Smoothed h i.A (ε + p.C * p.lost h ζ τ X) X (smooth F X) := by
  classical
  obtain ⟨l, ok, w, ⟨w0, w1⟩, short, C₀, z, unit, main⟩ := exists_steps r
  choose ok rational using ok
  obtain ⟨I, _, c, t, mem, grid, inv⟩ := exists_coef r l ok
  obtain ⟨W, one, bound⟩ := ((eventually_ge_atTop (1 : ℝ)).and (l.finite_toSet.eventually_all.2 fun s _ =>
    (eventually_ge_atTop ((s.a + s.b) * cost r w)).and (eventually_ge_atTop (s.b * cost r (3 * w))))).exists
  obtain ⟨C, ⟨big, c₁⟩, c₂⟩ := (((eventually_ge_atTop (21 * (4 * l.length + 2) * (l.map fun s => 3 * (s.a + 1) * (s.b + 1)).prod)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (W ^ l.length))).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 * r + 4) ^ l.length * W ^ l.length * ((2 * r + 3) * (2 * W))))).exists
  have pos : ∀ x ∈ l.map (·.g), 0 ≤ x := List.forall_mem_map.2 fun s m => (ok s m).1.le
  rw [le_div_iff₀ (by positivity)] at short
  have total : (l.map (·.g)).sum ≤ w / 8 := by linarith only [short, mul_nonneg (List.sum_nonneg pos) r.cast_nonneg]
  have step s (m : s ∈ l) := (List.single_le_sum pos _ (List.mem_map_of_mem m)).trans total
  obtain ⟨p, hw, rfl, steps, rows, coef⟩ : ∃ p : Plan, p.w = w / 4 ∧ p.C = C ∧ (∀ s ∈ l, s.g ∈ p.steps) ∧ (∀ k : List _, k.Sublist l → (k.map (·.g)).sum ∈ p.rows) ∧
      ∀ φ : ℝ → ℝ, ∑ k, c k * φ (t k) = ∑ x ∈ p.rows, p.coef x * φ x := by
    refine ⟨⟨w / 4, l.toFinset.image (·.g), univ.image t ∪ l.sublists.toFinset.image fun k => (k.map (·.g)).sum, fun x => ∑ k with t k = x, c k, C, by positivity, by linarith only [w1],
      forall_mem_image.2 fun s m => ⟨(ok s (by simpa using m)).1, (step s (by simpa using m)).trans (by linarith only)⟩,
      forall_mem_image.2 fun s m => rational s (by simpa using m), forall_mem_union.2 ⟨forall_mem_image.2 fun k _ => grid (Rat.castHom ℝ).range rational k,
        forall_mem_image.2 fun k m => by exact (Rat.castHom ℝ).range.list_sum_mem (List.forall_mem_map.2 fun s n => rational s ((show k.Sublist l by simpa using m).subset n))⟩,
      forall_mem_union.2 ⟨forall_mem_image.2 fun k _ => ⟨(mem k).1, by linarith only [(mem k).2, short]⟩, forall_mem_image.2 fun k m => ?_⟩⟩, rfl, rfl,
      fun s m => mem_image_of_mem _ (by simpa), fun k m => mem_union_right _ (mem_image.2 ⟨k, by simpa, rfl⟩), fun φ => ?_⟩
    · have s := (show k.Sublist l by simpa using m).map (·.g)
      exact ⟨List.sum_nonneg fun x m => pos x (s.subset m), by linarith only [s.sum_le_sum pos, total]⟩
    refine (sum_fiberwise_of_maps_to (g := t) (by simp) _).symm.trans (sum_congr rfl fun x _ => (sum_congr rfl (by simp +contextual)).trans (sum_mul ..).symm)
  refine ⟨p, C₀, z, ⟨unit.1, unit.2, fun i h am => (main i h am).imp fun _ => And.left⟩, fun i _ k am => (main i k am).imp fun σ ⟨sharp, smooths⟩ => ⟨sharp, ?_⟩⟩
  rintro 𝒮 h ζ ⟨ζ0, ζ1⟩ rfl κ Φ _ _ τ y E letters free m ε ε0
  replace am : IsAmple i.A h := have z : 0 < 1 - ζ := (by linarith only [ζ1]); inv_smul_smul₀ z.ne' h ▸ am.smul (inv_pos.2 z)
  have nef := am.nef; have := cost_twist_constant_pos r w; have := cost_twist_constant_pos r (3 * w)
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt ε0 ((2 * r + 3) ^ l.length + (2 * r + 4) ^ l.length * W ^ l.length * (2 * cost r w * m))
  have : Nonempty (Factor 𝒮.toMoves) := ⟨⟨0, 0, 0⟩, nofun⟩
  choose! e de gen using letters.gen
  choose! f eq out using fun s (m : s ∈ l) => 𝒮.exists_factor i.𝔸 i.c.R E (s.on h) (g := s.g • (1 - ζ) • h) (free _ (steps s m))
    (by convert letters.narrow _ (steps s m) using 2; module) (gen _ (steps s m)) δ0
  have sum {k : List _} (sub : k ⊆ l) : (k.map (f · |>.g)).sum = (k.map (·.g)).sum • h := by
    rw [List.sum_smul, List.map_map]; exact congrArg _ (List.map_congr_left fun s m => congrArg Step.g (eq s (sub m)).1)
  have reach (k : List _) (s : k.Sublist (l.map f)) : ∃ t ∈ p.rows, t • h = (k.map (·.g)).sum := by
    obtain ⟨k, t, rfl⟩ := List.sublist_map_iff.1 s; exact ⟨_, rows k t, by rw [← sum t.subset, List.map_map]; rfl⟩
  have wide {a} (d : Dom i.A (w • (1 - ζ) • h) a) : Dom i.A (w • h) a := (smul_smul w _ h ▸ d).of_le nef (by nlinarith only [w0, ζ0])
  have dom {s} (m : s ∈ l) {h} (n : h ∈ i.A.nef) : Dom i.A (w • h) (s.g • h) := .of_abs n (by rw [abs_of_pos (ok s m).1]; linarith only [step s m, w0])
  have grows {s} (m : s ∈ l) {μ} (size : IsSize μ) same twist := 𝒮.grows (𝔸 := i.𝔸) (R := i.c.R) (c := cost r w) (W := W) size same twist (f s)
    ((eq s m).1 ▸ dom m nef) (wide (dom m sharp.ample.nef)) (by rw [(eq s m).1]; exact (bound s m).1)
  have sizes {s} (m : s ∈ l) := grows m (isSize_size h) (fun _ _ => size_on) (size_tw nef)
  have losses {s} (m : s ∈ l) g x := grows m (isSize_loss h g x) (fun _ _ => 𝒮.loss_on) (loss_tw nef · g x)
  clear grows
  refine ⟨l.map f, ⟨List.forall_mem_map.2 fun s m => ⟨_, steps s m, congrArg Step.g (eq s m).1, (eq s m).2⟩, reach, le_of_eq_of_le (by
    rw [List.length_map, List.map_map]; exact congrArg (_ * List.prod ·) (List.map_congr_left fun s m => by simp [(eq s m).1])) big⟩,
    fun {X} b le => ⟨fun {a} d => ?_, fun a => ?_, ?_, fun g x => ?_, fun y z => sec_shift y ?_ _⟩⟩
  · obtain ⟨V, N, N0, term, good⟩ := smooths (size ((1 - ζ) • h) X) δ δ0
    have lost0 (X : i.𝔸.Mod i.c.R) : 0 ≤ p.lost h ζ τ X := sum_nonneg fun _ _ => loss_nonneg ..
    refine (irreg_shift _).trans_le ((generic_complex_bound_pow_length (A := i.A) (h := w • h) (x := δ) (μ := fun X => 2 * δ * cost r w * size h X + (2 * r + 3) * (2 * W) * p.lost h ζ τ X) one
      (fun X => by have := lost0 X; have := size_nonneg h X; positivity) (fun s m => ⟨?_, fun X => ?_, fun {x n} n0 u v X => ⟨?_, fun J a k d side => ?_⟩⟩) term N0.ne' (fun g d => ?_) d).2.trans ?_)
    · rw [(eq s m).1]; exact i.A.nef.smul_mem (ok s m).1.le nef
    · grw [(sizes m X).1, Plan.lost, sum_le_sum fun t _ => (losses m (t • ζ • h) (τ t) X).1, ← mul_sum, ← Plan.lost]; linarith only
    · rw [show (s.on _).a = (f s).a by rw [(eq s m).1]] at u; rw [show (s.on _).b = (f s).b by rw [(eq s m).1]] at v
      grw [(sizes m X).2 u v, Plan.lost, sum_le_sum fun t _ => (losses m (t • ζ • h) (τ t) X).2 u v, ← mul_sum, ← mul_sum, ← Plan.lost]; linarith only
    · rw [(eq s m).1] at side
      have key {b} (e : Dom i.A (s.g • h) b) : s.b * lossAt (a + b + s.g • (1 - ζ) • h) (a + b + s.g • h) (τ s.g) X ≤ W * p.lost h ζ τ X := by
        have := loss_nonneg h (s.g • ζ • h) (τ s.g) X
        grw [show a + b + s.g • h = a + b + s.g • (1 - ζ) • h + s.g • ζ • h by module,
          cost_lossAt_le_const_mul_loss (K := 3 * w) nef (((d.add ((dom m nef).trans e)).add (wide (dom m sharp.ample.nef))).congr (e' := rfl)), ← mul_assoc, (bound s m).2]
        gcongr; exact single_le_sum (f := fun t => loss h (t • ζ • h) (τ t) X) (fun _ _ => loss_nonneg ..) (steps s m)
      replace key {b} (e : Dom i.A (s.g • h) b) := add_le_add (side b e) (mul_le_mul_of_nonneg_left (add_le_add (key e) (key e)) n.cast_nonneg)
      have u := mul_le_mul_of_nonneg_left (add_le_add (key (de _ (steps s m))) (key (de _ (steps s m)).neg)) (r.cast_add_one_pos (α := ℝ)).le
      have v := key (.zero (de _ (steps s m)).nef)
      rw [← sub_eq_add_neg] at u; rw [add_zero] at v
      exact le_of_mul_le_mul_left ((out s m n0 ‹_› ‹_› X J a).trans (by linarith only [u, v, mul_le_mul_of_nonneg_left (row_le nef d X) (mul_nonneg n.cast_nonneg δ0.le)])) (mod_cast n0)
    · rw [sum (List.Subset.refl l), ← add_smul, hw] at d
      replace d := mul_smul w _ h ▸ d.of_le (y := w * (1 - ζ)) nef (by nlinarith only [total, w0, ζ1])
      exact ⟨wide d, good X b le_rfl g d⟩
    have := lost0 X
    grw [le, ← small.le, ← c₂]; linarith only
  · rw [inv i f nef (fun s m => (eq s m).1), coef fun t => (ons (l.map f) X).obj.chi (a + t • h)]
    exact sum_congr rfl fun t _ => congrArg _ (((chi_additive _ _ (a + t • h)).shift _ _).trans (by simp [Int.negOnePow_even])).symm
  · have := size_nonneg h X
    grw [smooth, (isSize_size h).shift, iterate_factors_le_pow (W := W) (by positivity) (List.forall_mem_map.2 fun s m X => (sizes m X).1), List.length_map, c₁]
  · have := loss_nonneg h g x X
    grw [smooth, (isSize_loss h g x).shift, iterate_factors_le_pow (W := W) (by positivity) (List.forall_mem_map.2 fun s m X => (losses m g x X).1), List.length_map, c₁]
  exact List.rec z (fun f _ => f.sec_on y) (l.map f)

end FormsAsCovers.Summit.Robustness.Exact
