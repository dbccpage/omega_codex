import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

noncomputable section
namespace FormsAsCovers.Tests
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Mods Filter Topology Limit Cox Space Sheaves Bound.Lift

namespace Cox
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [NeZero r] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)

def toTest (D : P → ℝ) (τ : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) : Test 𝔸 :=
  ⟨{K.form (K.deg D)}, ∅, fun R _ _ _ E => τ (K.sheaves reg R) (fun M => (IsomorphismClass.out M).obj.chi 0) (ob E)⟩

theorem exists_degree (ζ : Poly P) : ∃ f : G →₀ ℝ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : 𝔸.Mod R),
    (K.sheaves reg R).op ζ (fun M => (IsomorphismClass.out M).obj.chi 0) (ob E) = f.sum fun a x => x * E.obj.chi a := by
  by_cases h : ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R), Nonempty (BigLength R)
  swap; · exact ⟨0, fun R _ _ _ => (h ⟨R, ‹_›, ‹_›, ⟨‹_›⟩⟩).elim⟩
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := h
  suffices ∀ x : AddMonoidAlgebra ℝ (Submodule.span ℝ (K.nef.map K.ord : Set (P → ℝ))), ∃ f : G →₀ ℝ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : 𝔸.Mod R),
      (K.sheaves reg R).act x (fun M => (IsomorphismClass.out M).obj.chi 0) (ob E) = Finsupp.linearCombination ℝ E.obj.chi f from this (MvPolynomial.aeval (K.sheaves reg R₀).log ζ)
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun R _ _ _ E => congr($(map_zero (K.sheaves reg R).act) _ (ob E))⟩
  | add x y a b =>
    obtain ⟨⟨f, a⟩, g, b⟩ := And.intro a b
    exact ⟨f + g, fun R _ _ _ E => by rw [map_add _ f, ← a, ← b]; exact congrFun (LinearMap.congr_fun (map_add (K.sheaves reg R).act x y) _) _⟩
  | single u c =>
    refine ⟨.single (K.deg u) c, fun R _ _ _ E => (act_single (T := K.sheaves reg R) u).trans ?_⟩
    change c * ((ob E).twist (K.deg u)).out.obj.chi 0 = _
    rw [twist_isoClass, (𝔸.chi_additive R 0).iso (outIso _)]; simp

end Cox

variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {D H : P → ℝ} {c : ℝ}

variable (Y D) in
def IsNatural (τ : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) : Prop := ∃ s ∈ Y.rich, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B]
  [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [NeZero r] [Module ℝ G] (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀),
    (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], K.sheaves reg R ∈ s) → D ∈ Set.range K.ord → ∀ e, (K.toTest reg D τ).Agrees e (K.toTest reg D τ) 0

theorem exists_values : ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R), Nonempty (BigLength R) :=
  ⟨ℚ, inferInstance, inferInstance, ⟨⟨fun _ => 0, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩⟩

theorem Patch.isNatural (π : Patch Y k Λ) {w} (h : π.Admits w D c) : IsNatural Y D fun T => π.test T w D := by
  obtain ⟨n, l⟩ := exists_nat_ge c
  let F x := (2 * n + 2 : ℝ) • ((D ⊓ π.part D n x) ⊔ 0)
  have pos x : 0 ≤ F x := smul_nonneg (by positivity) le_sup_right
  have div x : F x ∈ Y.Div := Y.Div.smul_mem _ (sup_div (inf_div h.div (π.part_div h.div n x)) (zero_mem _))
  refine ⟨_, (π.isFar h).and ((eventually_all.2 fun x => eventually_div (div x)).and (π.vanishes (w := w) h.div (π.part_div h.div n none) h.pos.le fun p _ q z => by
    have := h.le p q z; change D p - n * π.e p ≤ _; nlinarith)), @fun G _ _ _ _ _ _ _ _ _ r 𝔸 _ _ K n₀ reg rich ⟨g, eg⟩ => ?_⟩
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := exists_values
  choose d ed using fun x => K.mem_div.1 ((rich R₀).2.1 x)
  subst eg
  have test (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (Q : _) := K.isTest_chi reg (R := R) Q
  have far (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] := (rich R).1 _ _ (test R _)
  obtain ⟨u, onto⟩ := exists_surjective_nat (Option (Fin k × Fin k))
  choose v uv using onto
  obtain ⟨m, lm⟩ := Finite.exists_le v
  refine IsPiecewise.agrees K.toAmple reg (Y := K.form g) ⟨fun R _ _ _ _ _ _ t a b => ?_, m + 1, fun i => K.form (d (u i)), ?_, fun i => ?_⟩ (by simp [toTest])
  · have e {M} := (K.liesOn_ord (R := R) (C := 0) (M := M) h.nonneg).2
    exact (far R).1 (ext_ob_iff_isExt.2 t) (e a) (e (.ext (FinPart.isExt_iff.1 t) a b)) (e b)
  · have p j : 0 ≤ K.ord (∑ i ∈ .range j, d (u i)) := by simpa only [map_sum, ed] using Finset.sum_nonneg fun i _ => pos (u i)
    have e j : ∏ i ∈ .range j, K.form (d (u i)) = K.form (∑ i ∈ .range j, d (u i)) := by
      induction j with
      | zero => exact K.form_zero.symm
      | succ j ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, K.form_add (p j) (ed _ ▸ pos _), ih]
    refine ⟨_, (e _).trans (K.form_sub h.nonneg fun q => ?_).symm⟩
    obtain z | z := le_or_gt (K.ord g q) 0
    · exact z.trans (p _ q)
    obtain ⟨x, a⟩ := π.exists_part _ n q z
    simp only [map_sum, ed]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => pos (u i)) (Finset.mem_range_succ_iff.2 (lm x)) q)
    rw [uv]; change _ ≤ (2 * n + 2) * max (min (K.ord g q) _) 0
    grw [← le_max_left, mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (by nlinarith [n.cast_nonneg (α := ℝ)]) a
  dsimp only
  generalize u i = x
  have on (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] {E : 𝔸.Mod R} (z : Nil (K.form (d x)) E.obj) :
      (K.sheaves reg R).LiesOn (K.ord g) (ob E) ∧ (K.sheaves reg R).LiesOn (π.part (K.ord g) n x) (ob E) := by
    have : (K.sheaves reg R).LiesOn (F x) (ob E) := ed x ▸ (K.liesOn_ord (ed x ▸ pos x)).2 z
    replace := Objects.LiesOn.of_smul this
    rw [liesOn_sup_zero] at this
    exact ⟨this.mono (by simp), this.mono (by simp)⟩
  obtain _ | x := x
  · exact ⟨0, fun R _ _ _ E z => ⟨(K.liesOn_ord h.nonneg).1 (on R z).1, (rich R).2.2 _ _ _ (test R _) (far R) _ (on R z).1 (on R z).2⟩⟩
  · exact (K.exists_degree reg (π.form w x.1 x.2)).imp fun f e R _ _ _ E z =>
      ⟨(K.liesOn_ord h.nonneg).1 (on R z).1, ((far R).cycle (on R z).1 (on R z).2).trans (e R E)⟩

theorem IsNatural.tsum {τ : ℕ → ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ} (h : ∀ l, IsNatural Y D (τ l)) (pos : 0 ≤ D) (cv : H ∈ Y.Convex) {a : ℕ → ℝ → ℕ → ℝ}
    (sum : ∀ C x, Summable (a C x)) (le : ∀ᶠ T in Y.rich, ∀ (x : ℝ) χ l, 1 ≤ x → x • T.H - H ∈ T.Nef → T.IsTest (T.LiesOn D) 1 χ →
      T.IsTest (T.LiesOn D) (a T.C x l) (τ l T χ)) : IsNatural Y D fun T χ M => ∑' l, τ l T χ M := by
  choose s mem h using h
  refine ⟨_, le.and ((eventually_absorbs cv).and (eventually_countable_forall.2 mem)), @fun G _ _ _ _ _ _ _ _ _ r 𝔸 _ _ K n₀ reg rich d e P I _ _ _ l V W alike b M m m' ε p => ?_⟩
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := exists_values
  obtain ⟨x, o, nef⟩ := (rich R₀).2.1
  have bound {V : I → View P} (m : ∀ i, (K.toTest reg D (τ 0)).Deep b (M.map (V i).F)) (u : ∀ X : P, ∃ b, ∀ᶠ i in l, (V i).rank (𝟙 X) ≤ b) :
      ∃ y, ∀ᶠ i in l, ∀ j, |(V i).c * (K.toTest reg D (τ j)).t _ (complex 𝔸 e (m i).good)| ≤ a (const r n₀) x j * y := by
    choose y u using fun n : ℕ => u (M.obj (n • 𝔸.h))
    refine ⟨(r + 1) * ∑ n ∈ .range (r + 1), y n, ((Finset.range (r + 1)).eventually_all.2 fun n _ => u n).mono fun i u j => ?_⟩
    have t := (rich (e (V i).C).R).1 x _ j o nef (K.isTest_chi reg _)
    have q := (V i).pos
    obtain ⟨g, rfl⟩ := d
    have z := nil_of_pow (nil_of_kills (kills_of (𝔸 := 𝔸) (y := K.form g ^ b) (M := (M.map (V i).F).map (e _).F) fun a a' =>
      (congrArg (e _).F.map ((m i).nil (K.form g) (by simp [toTest]) a a')).trans (Functor.map_zero ..)))
    have k : |(K.toTest reg (K.ord g) (τ j)).t _ (complex 𝔸 e (m i).good)| ≤ a (const r n₀) x j * (ob (complex 𝔸 e (m i).good)).mass := t.le ((K.liesOn_ord pos).2 z)
    grw [abs_mul, abs_of_pos q, k, mul_left_comm, mass_isoClass]
    refine mul_le_mul_of_nonneg_left ?_ t.2
    grw [complex, norm_of_le _ fun n => zero_add (n • 𝔸.h) ▸ Grand.good_transfer (m i).good (e _).F n, mul_left_comm, Finset.mul_sum, ← Finset.sum_le_sum u]
    simp [View.rank, (e _).elen_obj]
  obtain ⟨y, u⟩ := bound (fun i => ⟨(m i).1, (m i).2, (m i).3⟩) alike.bdd
  obtain ⟨y', u'⟩ := bound (fun i => ⟨(m' i).1, (m' i).2, (m' i).3⟩) fun X => let ⟨b, u⟩ := alike.bdd X
    ⟨b + 1, by filter_upwards [u, (alike.tendsto (𝟙 X)).eventually (lt_mem_nhds neg_one_lt_zero)] with i _ _; linarith⟩
  have := tendsto_tsum_of_dominated_convergence (𝓕 := l) (g := fun _ : ℕ => (0 : ℝ)) (((sum _ x).mul_right y).add ((sum _ x).mul_right y'))
    (fun j => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (h j K reg (fun R _ _ _ => (rich R).2.2 j) d e alike
      (fun i => ⟨(m i).1, (m i).2, (m i).3⟩) (fun i => ⟨(m' i).1, (m' i).2, (m' i).3⟩) ε p).mono fun i k => mem_closedBall_zero_iff.2 (k.trans (by simp)))
    ((u.and u').mono fun i k j => (abs_sub ..).trans (add_le_add (k.1 j) (k.2 j)))
  filter_upwards [u, u', this.abs.eventually (ge_mem_nhds (a := ε) (by simpa))] with i u u' k
  rw [(((sum _ x).mul_right y).of_norm_bounded u).tsum_sub (((sum _ x).mul_right y').of_norm_bounded u'), tsum_mul_left, tsum_mul_left] at k
  exact k.trans (by simp)

theorem Atlas.Net.isNatural {A : Atlas Y k Λ ι L} (N : A.Net) {m S f} (h : N.Bounded H m) (b : A.Admits S D c) (cv : Y.ConvexOn {p | 0 < D p} (-D))
    (r : N.Rapid S f) : IsNatural Y D fun T => N.test T f D := by
  choose n price using price_exists_degreeNormBound_eq_pow
  choose K pos dec using fun C => r.decays (m * (n C * k) + 2)
  have sum : Summable fun l : ℕ => ((l + 1 : ℝ) ^ 2)⁻¹ := by simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine .tsum (fun l => (A.patch (N.chart l)).isNatural (b.patch (N.part_smooth l r.1) (N.part_core l f) fun _ h => r.2 (right_ne_zero_of_mul h)))
    b.nonneg h.convex (fun C x => sum.mul_right (k * (2 * x) ^ (n C * k) * K C)) ?_
  let s C (l : ℕ) := K C / (l + 1) ^ (m * (n C * k) + 2)
  have p C l : 0 < s C l := div_pos (pos C) (by positivity)
  filter_upwards [N.isFar b r.1 r.2, eventually_countable_forall.2 fun C => eventually_countable_forall.2 fun l : ℕ =>
    (A.patch (N.chart l)).isTest (h l) b.div b.nonneg cv (w := s C l • ((s C l)⁻¹ • A.weight (N.chart l) (N.part l * f)).clip) (p C l)
      fun x => by grw [Weight.smul_apply, abs_mul, Weight.abs_clip_apply_le_one, mul_one, abs_of_pos (p C l)]] with T far le x χ l o nef t
  refine (le T.C l ((l + 1) ^ m * x) 1 χ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) o)
    (by rw [mul_smul, ← smul_sub]; exact T.Nef.smul_mem (by positivity) nef) (t.mono fun _ m => m.mono (by simp))
    ((far l 1 χ t).congr fun v q => (Weight.mul_clip_inv_smul_of_abs_le (p ..) ?_).symm)).of_le ?_
  · rw [weight_eq (N.part_smooth l r.1) q, Pi.mul_apply]
    by_cases z : N.part l (A.point (N.chart l) v) = 0
    · rw [z, zero_mul, abs_zero]; exact (p ..).le
    · grw [abs_mul, N.abs_part, one_mul]; exact dec _ l _ fun j h e => z (N.part_eq_zero h e)
  · rw [price _ T rfl]
    apply le_of_eq
    simp only [s, pow_add (l + 1 : ℝ) (_ * _) 2, mul_pow, ← pow_mul, mul_assoc]
    field_simp

end FormsAsCovers.Tests
