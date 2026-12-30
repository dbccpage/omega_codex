import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.NearlyAdditiveValue

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (twAdd)
open Products.Rough (twisting twisting_pow twisting_eq)
open Grand.GradedComplexes
open FormsAsCovers.Tests.Mods hiding twAdd

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {h : G} {X Y Z : 𝔸.Mod R} {κ : Kind 𝒜} {y : Form 𝒜} {t : 𝔸.Mod R → ℝ}

variable (A) in
def IsPoly (p : G → ℝ) : Prop := ∀ g ∈ A.nef, twisting ℝ g ((.X - .C 1) ^ (r + 1)) p = 0

theorem exists_inner (am : IsAmple A h) (f : G →₀ ℝ) : ∃ k : G →₀ ℝ, ↑k.support ⊆ between A h 3 ∧ ∀ p, IsPoly A p → f.linearCombination ℝ p = k.linearCombination ℝ p := by
  let V := Finsupp.supported ℝ ℝ (between A h 3) ⊔ ⨅ p : {p // IsPoly A p}, (Finsupp.linearCombination ℝ p.1).ker
  suffices k : ∀ a, .single a 1 ∈ V by
    obtain ⟨k, m, n, z, rfl⟩ := Submodule.mem_sup.1 (show f ∈ V from f.induction_linear (zero_mem _) (fun _ _ => add_mem) fun a x => by simpa using V.smul_mem x (k a))
    exact ⟨k, m, fun p o => by simpa using (Submodule.mem_iInf _).1 z ⟨p, o⟩⟩
  have line {g c} (m : g ∈ A.nef) (k : ∀ j ≤ r, .single (c + j • g) 1 ∈ V) (n : ℤ) : .single (c + n • g) 1 ∈ V := by
    let P : Polynomial ℝ := (.X - .C 1) ^ (r + 1)
    have deg : P.natDegree = r + 1 := by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have last (c i) (l : i < r + 2) (ne : P.coeff i ≠ 0) (k : ∀ j < r + 2, j ≠ i → .single (c + j • g) 1 ∈ V) : .single (c + i • g) 1 ∈ V := by
      have sum : ∑ j ∈ range (r + 2), P.coeff j • .single (c + j • g) 1 ∈ V := Submodule.mem_sup_right ((Submodule.mem_iInf _).2 fun p => by
        simpa using (twisting_eq (P := P) (n := r + 2) (p := p.1) (by omega) g c).symm.trans (congrFun (p.2 g m) c))
      rw [← add_sum_erase _ _ (mem_range.2 l)] at sum
      exact (V.smul_mem_iff ne).1 ((V.add_mem_iff_left (sum_mem fun j o => V.smul_mem _ (k j (mem_range.1 (mem_of_mem_erase o)) (ne_of_mem_erase o)))).1 sum)
    suffices ∀ j ≤ r, .single (c + n • g + j • g) 1 ∈ V by simpa using this 0
    induction n with
    | zero => simpa using k
    | succ n ih =>
      intro j l
      rw [show c + (n + 1 : ℤ) • g + j • g = c + (n : ℤ) • g + (j + 1) • g by module]
      obtain l | rfl := l.lt_or_eq
      exacts [ih _ l, last _ _ (by omega) (deg ▸ Polynomial.leadingCoeff_ne_zero.2 (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))) fun i _ _ => ih i (by omega)]
    | pred n ih =>
      have k (j) (l : j < r + 2) (ne : j ≠ 0) : .single (c + (-n - 1 : ℤ) • g + j • g) 1 ∈ V := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ne
        convert ih j (by omega) using 2; module
      rintro (_ | j) l
      exacts [last _ 0 (by omega) (by simp [P, Polynomial.coeff_zero_eq_eval_zero]) k, k _ (by omega) (by omega)]
  intro a
  have nef := am.nef
  obtain ⟨x, d, pos⟩ := ((am.eventually (a - 2 • h)).and (eventually_ge_atTop 0)).exists
  obtain ⟨n, big⟩ := exists_nat_gt (3 * r * x)
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) big
  have p := A.nef.smul_mem pos nef
  convert line (A.nef.smul_mem (inv_pos.2 n0).le p) (c := 2 • h + (n : ℤ) • (n : ℝ)⁻¹ • (x • h + (a - 2 • h))) (fun j l => ?_) (-n) using 2
  · match_scalars <;> field
  rw [add_right_comm]
  refine line (A.nef.smul_mem (inv_pos.2 n0).le d.1) (fun i o => Submodule.mem_sup_left (Finsupp.single_mem_supported _ _ ?_)) n
  rw [add_assoc]
  refine mem_between ((Dom.of_le (x := (j + 2 * i) * x / n) (g := j • (n : ℝ)⁻¹ • x • h + i • (n : ℝ)⁻¹ • (x • h + (a - 2 • h))) nef ((((Dom.refl p).smul (show (0 : ℝ) ≤ j / n by positivity)).add
    (((Dom.refl p).add d).smul (show (0 : ℝ) ≤ i / n by positivity))).congr (by module) (by module)) ?_).congr (one_smul ℝ h) rfl)
  grw [div_le_one n0, l, o]; linarith only [big]

variable (κ h y) in
def IsNil (X : 𝔸.Mod R) : Prop := κ.loose.Has h X ∧ ∃ b : ℕ, Kills (y ^ b) (𝟙 X.obj)

theorem kills_third {z} (e : IsExt X Y Z) (p : Kills y (𝟙 X.obj)) (q : Kills z (𝟙 Y.obj)) : Kills (z * y) (𝟙 Z.obj) := kills_ext (FinPart.isExt_iff.1 e).rot q ((kills_shift _).2 p)

theorem IsNil.third (e : IsExt X Y Z) : IsNil h κ y X → IsNil h κ y Y → IsNil h κ y Z
  | ⟨x, a, p⟩, ⟨k, b, q⟩ => ⟨x.of_le k fun _ m => m.le₃ e, b + a, pow_add y b a ▸ kills_third e p q⟩

theorem IsNil.twist (k : IsNil h κ y X) (am : IsAmple A h) (g) : IsNil h κ y ((Shear.tw 𝔸 R g).obj X) := ⟨loose_tw am k.1 g, k.2.imp fun _ => kills_twist_obj.2⟩

theorem IsNil.zero (z : IsZero X) : IsNil h κ y X := ⟨.zero z, 0, (FinPart.isZero_iff.1 z).eq_of_src ..⟩

variable (κ h y) in
def Adds (t : 𝔸.Mod R → ℝ) : Prop := ∀ ⦃X Y Z⦄, IsExt X Y Z → IsNil h κ y X → IsNil h κ y Y → t Y = t X + t Z

theorem Adds.iso (k : Adds h κ y t) (x : IsNil h κ y X) (e : X ≅ Y) : t X = t Y := by
  linarith [k (ext_self X) (.zero (isZero_zero _)) x, k ((ext_self X).iso₃ e) (.zero (isZero_zero _)) x]

theorem Adds.isPoly (add : Adds h κ y t) (am : IsAmple A h) (k : IsNil h κ y X) : IsPoly A fun g => t ((Shear.tw 𝔸 R g).obj X) := fun g m => by
  obtain ⟨s, deg, no⟩ := A.sections m
  suffices ∀ l, Covers l X.obj → (∀ z ∈ l, z.g = g) → twisting ℝ g ((.X - .C 1) ^ l.length) (fun g => t ((Shear.tw 𝔸 R g).obj X)) = 0 by
    simpa only [List.length_ofFn] using this _ (covers_ofFn no _) (List.forall_mem_ofFn_iff.2 deg)
  intro l c deg
  induction l generalizing X with
  | nil =>
    funext a
    have z := (Shear.tw 𝔸 R a).map_isZero (FinPart.isZero_iff.2 c.isZero)
    simpa using (add.iso (.zero z) z.isoZero).trans (by linarith [add (ext_self X) (.zero (isZero_zero _)) k] : _ = (0 : ℝ))
  | cons z l ih =>
    obtain ⟨e, deg⟩ := List.forall_mem_cons.1 deg
    rw [List.length_cons, pow_succ, map_mul, Module.End.mul_apply,
      ← ih (k.third (ext_res z X) (k.twist am _)) (c.tail (fun _ n => nil_cone' n _) (nil_of_pow (n := 2) (nil_of_kills (sq z ▸ kills_cone ..)))) deg]
    refine congrArg _ (funext fun a => ?_)
    rw [map_sub, Polynomial.C_1, map_one, ← pow_one Polynomial.X, LinearMap.sub_apply, twisting_pow]
    exact sub_eq_of_eq_add' ((add.iso ((k.twist am _).twist am a) (twAdd (by rw [e]; module) X)).symm.trans
      (add ((ext_res z X).map (Shear.tw 𝔸 R a)) (k.twist am _) ((k.twist am z.g).twist am a)))

theorem Adds.isAdditive (k : Adds h κ y t) (nil : ∀ X : 𝔸.Mod R, κ.Has h X → IsNil h κ y X) : κ.IsAdditive h t := fun _ _ _ e x y _ => k e (nil _ x) (nil _ y)

theorem Adds.isFirm {b ω ε} (k : Adds h κ y t) (m : y ^ (b : ℕ) ∈ κ.kill) (l : ∀ X, κ.loose.Has h X → Kills (y ^ (3 * b)) (𝟙 X.obj) → κ.Under h ω X → |t X| ≤ size h X + ε) : IsFirm κ h t ω ε := by
  have kill {X : 𝔸.Mod R} (x : κ.Has h X) := kills_iff.2 (x.kill _ m)
  have nil (X : 𝔸.Mod R) (x : κ.Has h X) : IsNil h κ y X := ⟨x.loose, b, kill x⟩
  refine ⟨k.isAdditive nil, fun {X Y Z W D} p q x y' z u => ?_⟩
  have w := (nil _ x).third p (nil _ y')
  rw [k p (nil _ x) (nil _ y'), k q w (nil _ z)]
  simpa using l D (w.third q (nil _ z)).1 ((kills_third q (kills_third p (kill x) (kill y')) (kill z)).of_dvd (by rw [← pow_add, ← pow_add]; exact pow_dvd_pow _ (by omega))) u

end FormsAsCovers.Summit.Prime.Lift.First
