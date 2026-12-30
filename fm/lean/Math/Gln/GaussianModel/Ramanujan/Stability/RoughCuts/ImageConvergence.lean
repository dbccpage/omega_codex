import Gln.GaussianModel.Ramanujan.Stability.RoughCuts.BelowCut
import Gln.GaussianModel.Ramanujan.Stability.Mass
import Gln.GaussianModel.Ramanujan.Stability.Milnor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace RamanujanBound
open CategoryTheory Limits Real Slicing

private theorem exists_flat {α : Type*} [Nonempty α] (R : α → α → Prop) (ρ : α → ℝ) (refl : ∀ x, R x x)
    (trans : ∀ x y z, R x y → R y z → R x z) (mono : ∀ x y, R x y → ρ x ≤ ρ y) {c : ℝ} (bdd : ∀ x, ρ x ≤ c)
    (seq : ∀ x : ℕ → α, (∀ n, R (x n) (x (n + 1))) → ∃ y, ∀ n, R (x n) y) : ∃ x, ∀ y, R x y → ρ y ≤ ρ x := by
  have step (n : ℕ) x : ∃ x', R x x' ∧ ∀ y, R x y → ρ y ≤ ρ x' + 1 / (n + 1) := by
    obtain ⟨_, ⟨x', h, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := ρ '' {y | R x y}) ⟨_, x, refl x, rfl⟩ (sub_lt_self _ n.one_div_pos_of_nat)
    exact ⟨x', h, fun y k => by linarith [le_csSup (s := ρ '' {y | R x y}) ⟨c, Set.forall_mem_image.2 fun _ _ => bdd _⟩ ⟨y, k, rfl⟩]⟩
  choose next h k using step
  let x (n : ℕ) : α := n.rec (Classical.arbitrary α) next
  obtain ⟨y, hy⟩ := seq x fun _ => h ..
  refine ⟨y, fun z hz => le_of_forall_pos_le_add fun ε e => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt e
  exact (k n _ z (trans _ _ _ (hy n) hz)).trans (add_le_add (mono _ _ (hy (n + 1))) hn.le)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] [HasCoproducts.{0} D] [HasProductsOfShape ℕ D] [Sized D] {σ : Stability (FinPart D)} {θ : ℝ} {J J' B : FinPart D} {Y : D}

structure Stability.Spacious (σ : Stability (FinPart D)) : Prop where
  milnor : σ.Milnor
  norm_le : ∃ C ≥ (0 : ℝ), ∀ E, ‖E‖ ≤ C * σ.mass E
  mass_le : ∃ C, ∀ E, σ.mass E ≤ C * ‖E‖

theorem Slicing.Into.coneLE {j : J ⟶ B} {j' : J' ⟶ B} (i : σ.Into θ j) (i' : σ.Into θ j') (b : σ.below (θ + 1) J) (b' : σ.below (θ + 1) J')
    {f : J ⟶ J'} (e : f ≫ j' = j) : ConeLE σ.mass f (2 * (σ.proj θ J' - σ.proj θ J)) := by
  obtain ⟨_, _, t, a⟩ := i
  obtain ⟨_, _, t', a'⟩ := i'
  obtain ⟨C, g, s⟩ := IsTri.cone f
  obtain ⟨_, _, o, -⟩ := s.exists_octahedron t' (e ▸ t)
  have := σ.mass_mul_cos_le (θ := θ) (w := 1) ⟨(o.isExt.above₁ a a').mono, s.isExt.below₃ b b'⟩ (by linarith [two_le_pi])
  exact ⟨C, g, s, by nlinarith [σ.proj_additive θ s.isExt, σ.mass_nonneg C, one_sub_sq_div_two_le_cos (x := 1)]⟩

theorem Slicing.Into.proj_le {j : J ⟶ B} {j' : J' ⟶ B} (i : σ.Into θ j) (i' : σ.Into θ j') (b : σ.below (θ + 1) J) (b' : σ.below (θ + 1) J')
    {f : J ⟶ J'} (e : f ≫ j' = j) : σ.proj θ J ≤ σ.proj θ J' := by
  obtain ⟨C, -, -, h⟩ := i.coneLE i' b b' e
  linarith [σ.mass_nonneg C]

namespace Stability.Spacious
variable (h : σ.Spacious)
include h

theorem isFin_colimit (A : ℕ → FinPart D) (f : ∀ n, A n ⟶ A (n + 1)) {δ : ℕ → ℝ} (b : σ.Bounded A) (s : Summable δ)
    (c : ∀ n, ConeLE σ.mass (f n) (δ n)) {L : D} {i : ∀ n, _ ⟶ L} (t : IsHocolim (A := fun n => (A n).obj) (fun n => (f n).hom) i) :
    isFin D L := by
  obtain ⟨C, p, l⟩ := h.norm_le
  exact h.milnor.fin_colimit b (ne_top_of_le_ne_top (s.mul_left C).tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum fun n => (FinPart.coneLE_iff.1 ((c n).of_le p l)).2)) t

theorem exists_greatest (S : ∀ {Y : D}, (Y ⟶ B.obj) → Prop) (low : ∀ {Y} {y : Y ⟶ _}, S y → σ.Lower (θ + 1) Y)
    (sum : ∀ {ι : Type} {Y : ι → D} (y : ∀ i, Y i ⟶ _), (∀ i, S (y i)) → S (Sigma.desc y))
    (onto : ∀ {X Y} {u : X ⟶ Y} {y}, σ.Onto θ u → S (u ≫ y) → S y) :
    ∃ (J : FinPart D) (j : J ⟶ B), S j.hom ∧ σ.Into θ j ∧ ∀ {Y} {y : Y ⟶ _}, S y → σ.Tame θ Y → ∃ u, u ≫ j.hom = y := by
  let α := {x : Σ J, J ⟶ B // S x.2.hom ∧ σ.Into θ x.2}
  have b (x : α) : σ.below (θ + 1) x.1.1 := (low x.2.1).below
  have grow {Y} {y : Y ⟶ _} (s : S y) (t : σ.Tame θ Y) : ∃ (x : α) (u : _), u ≫ x.1.2.hom = y := by
    obtain ⟨J, u, j, rfl, o, i⟩ := t.factor y
    exact ⟨⟨⟨J, j⟩, onto o s, i⟩, u, rfl⟩
  have : Nonempty α := ⟨(grow (sum (Y := Empty.elim) (·.elim) (·.elim)) (.of_lower (.sigma (·.elim)))).choose⟩
  have bdd (x : α) : σ.proj θ x.1.1 ≤ σ.proj θ (σ.lo (θ + 1) B) :=
    x.2.2.proj_le ⟨_, _, σ.isTri .., (σ.above_hi (θ + 1) B).mono⟩ (b x) (σ.below_lo ..) ((b x).lift_ι _)
  obtain ⟨x, max⟩ := exists_flat (fun x y : α => ∃ f, f ≫ y.1.2 = x.1.2) (fun x => σ.proj θ x.1.1) (fun _ => ⟨𝟙 _, by simp⟩)
    (fun _ _ _ ⟨f, e⟩ ⟨g, e'⟩ => ⟨f ≫ g, by simp [e, e']⟩) (fun x y ⟨_, e⟩ => x.2.2.proj_le y.2.2 (b x) (b y) e) bdd fun x k => by
      choose f e using k
      obtain ⟨L, g, t⟩ := exists_isHocolim (A := fun n => (x n).1.1.obj) fun n => (f n).hom
      obtain ⟨y, hy⟩ := t.desc (fun n => (x n).1.2.hom) fun n => by simp [← e n]
      obtain ⟨a, ha⟩ := σ.exists_above B
      have fin : isFin D L := by
        refine h.isFin_colimit (fun n => (x n).1.1) f ⟨min a θ, θ + 1, fun n => ⟨?_, b _⟩⟩ (Summable.mul_left 2 ?_)
          (fun n => (x n).2.2.coneLE (x (n + 1)).2.2 (b _) (b _) (e n)) t
        · obtain ⟨_, _, t, k⟩ := (x n).2.2
          exact t.isExt.above₁ (ha.mono (min_le_left ..)) (k.mono (min_le_right a θ))
        · refine summable_of_sum_range_le (c := σ.proj θ (σ.lo (θ + 1) B) - σ.proj θ (x 0).1.1)
            (fun n => sub_nonneg.2 ((x n).2.2.proj_le (x (n + 1)).2.2 (b _) (b _) (e n))) fun n => ?_
          rw [Finset.sum_range_sub fun n => σ.proj θ (x n).1.1]; linarith [bdd (x n)]
      obtain ⟨z, u, rfl⟩ := grow (y := y) (onto ⟨_, _, (IsTri.rot t).choose_spec,
        Lower.shift_one (a := θ + 1) (.sigma fun n => (b (x n)).lower) (by linarith [two_le_pi])⟩
        (by convert sum _ fun n => (x n).2.1; ext; simp [hy])) (.fin fin)
      exact ⟨z, fun n => ⟨ObjectProperty.homMk (g n ≫ u), by ext; simp [hy]⟩⟩
  refine ⟨_, _, x.2.1, x.2.2, fun {Y y} s t => ?_⟩
  let P (i : WalkingPair) : D := i.casesOn x.1.1.obj Y
  obtain ⟨z, u, e⟩ := grow (sum (Y := P) (fun i => i.casesOn x.1.2.hom y) (·.casesOn x.2.1 s))
    (.ext ((IsExt.biprod ..).iso₂ (biprod.isoCoprod x.1.1.obj Y)) (.fin x.1.1.property) t)
  have e₁ : ObjectProperty.homMk (Sigma.ι P .left ≫ u) ≫ z.1.2 = x.1.2 := by ext; simp [e]
  obtain ⟨C, _, t, m⟩ := x.2.2.coneLE z.2.2 (b x) (b z) e₁
  obtain ⟨v, -, hv⟩ := t.isIso_left.2 (σ.mass_eq_zero.1 (by linarith [σ.mass_nonneg C, max z ⟨_, e₁⟩]))
  have : v ≫ x.1.2 = z.1.2 := by rw [← e₁, reassoc_of% hv]
  exact ⟨Sigma.ι P .right ≫ u ≫ v.hom, by simpa [← this] using Sigma.ι P .right ≫= e⟩

theorem tame (l : σ.Lower (θ + 1) Y) : σ.Tame θ Y := by
  induction l with
  | of l => obtain ⟨A, -, rfl⟩ := l; exact .fin A.property
  | ext t _ _ a b => exact .ext t a b
  | shift l => exact .of_lower (Lower.shift_one l (by linarith [two_le_pi]))
  | @sum ι A Y i c l ih =>
    refine .of_factor fun B y => ?_
    obtain ⟨J, j, ⟨X, u, v, lx, ⟨_, _, s, ls⟩, e⟩, ⟨Q, _, t, a⟩, all⟩ := h.exists_greatest (θ := θ) (B := B)
      (fun {W} w => ∃ (X : D) (u : X ⟶ W) (v : X ⟶ Y), σ.Lower (θ + 1) X ∧ σ.Onto θ u ∧ v ≫ y = u ≫ w)
      (fun ⟨_, _, _, l, o, _⟩ => o.lower l)
      (fun w k => by
        choose X u v l o e using k
        exact ⟨_, Limits.Sigma.map u, Sigma.desc v, .sigma l, .sigma o, by ext; simp [e]⟩)
      fun o ⟨X, u, v, l, o', e⟩ => ⟨X, _, v, l, o'.comp o, by simpa⟩
    choose w hw using fun a => all (y := i a ≫ y) ⟨_, 𝟙 _, i a, l a, .id _, by simp⟩ (ih a)
    obtain ⟨W, hW⟩ : ∃ W : Y ⟶ J.obj, ∀ a, i a ≫ W = w a := ⟨_, Cofan.IsColimit.fac c w⟩
    have f : W ≫ j.hom = y := Cofan.IsColimit.hom_ext c _ _ fun a => show i a ≫ W ≫ _ = i a ≫ y by rw [reassoc_of% hW, hw]
    obtain rfl : v ≫ W = u := (FinPart.isTri_iff.1 t).cancel_left (lx.perp (a.upper.shift (-1) (by push_cast; linarith [two_le_pi]))) (by simpa [f])
    obtain ⟨_, _, t₁⟩ := IsTri.cone v
    obtain ⟨_, _, t₂⟩ := IsTri.cone W
    obtain ⟨_, _, o, -⟩ := t₁.exists_octahedron t₂ s
    exact ⟨J, W, _, f, _, _, t₂, .ext o.isExt.rot ls (Lower.shift_one (a := θ + 1) (.cone t₁.isExt lx (.sum i c l)) (by linarith [two_le_pi]))⟩

end Stability.Spacious
end RamanujanBound
