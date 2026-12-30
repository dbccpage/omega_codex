import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.CutAlongForm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.LargerAlgebra
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.SlightDivisors
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Finset FormsAsCovers.Language Transport Robustness.Hodge Filter
open FormsAsCovers.Tests (Cox Sheaves RegularFrom)
open FormsAsCovers.Tests.Mods (row res row_iso row_ext kills_iso)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso ext_ob_iff_isExt outIso isoClass_out)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {y w e : Form 𝒜} {M X Y Z V : IsomorphismClass 𝔸 R} {E : 𝔸.Mod R} {h g z z' U L : G} {P : Type} {a b c : ℝ}

def rowOf (M : IsomorphismClass 𝔸 R) (g : G) : ℝ := row M.out g

theorem rowOf_obj : rowOf (ob E) g = row E g := row_iso (outIso E)
@[simp] theorem rowOf_twist : rowOf (M.twist h) g = rowOf M (g + h) := rowOf_obj.trans Tests.Mods.row_tw

theorem rowOf_le (y : Form 𝒜) : rowOf M g ≤ rowOf M (g - y.g) + rowOf (M.cone y) g := by rw [sub_eq_add_neg, ← rowOf_twist]; exact row_ext (ext_cone y M) g

theorem rowOf_cone : rowOf (M.cone y) g ≤ rowOf M g + rowOf M (g - y.g) := by
  rw [sub_eq_add_neg, ← rowOf_twist]; simpa only [Tests.Mods.row_shift] using! row_ext (IsExt.rot (ext_cone y M)) g

theorem mass_cone : (M.cone y).mass ≤ M.mass + (M.twist (-y.g)).mass := by
  simpa [IsomorphismClass.mass] using FinPart.isNorm.le_add (IsExt.rot (ext_cone y M))

theorem lossAt_eq : lossAt (g - e.g) g e.x M.out = rowOf (M.cone e) g := by
  have := size_res 0 e ((Shear.tw 𝔸 R (g - e.g)).obj M.out)
  simp only [size_eq_sum, loss_eq_sum, smul_zero, sum_const, card_range, smul_right_inj r.succ_ne_zero, lossAt_tw, zero_add, add_sub_cancel] at this
  have e := congr(rowOf $((Cox.cone_isoClass (y := e)).symm.trans (M.cone_twist (g := g - e.g) e)) e.g)
  rwa [rowOf_twist, rowOf_twist, add_neg_cancel, add_sub_cancel, rowOf_obj, this] at e

def Annihilates₂ (y : Form 𝒜) (M : IsomorphismClass 𝔸 R) : Prop := Kills y (𝟙 M.out.obj)
def NilpotentlyAnnihilates (y : Form 𝒜) (M : IsomorphismClass 𝔸 R) : Prop := ∃ n : ℕ, Annihilates₂ (y ^ n) M

theorem annihilates_ob_iff : Annihilates₂ y (ob E) ↔ Kills y (𝟙 E.obj) := ⟨kills_iso ((isFin _).ι.mapIso (outIso E)), kills_iso ((isFin _).ι.mapIso (outIso E)).symm⟩
theorem fades_ob_iff_nil : NilpotentlyAnnihilates y (ob E) ↔ Nil y E.obj := by simp only [NilpotentlyAnnihilates, annihilates_ob_iff, nil_iff]
theorem Annihilates₂.twist (k : Annihilates₂ y M) (g) : Annihilates₂ y (M.twist g) := annihilates_ob_iff.2 (Tests.Mods.kills_twist_obj.2 k)
theorem sq_annihilates_cone (y : Form 𝒜) (M : IsomorphismClass 𝔸 R) : Annihilates₂ (y ^ 2) (M.cone y) := sq y ▸ (annihilates_ob_iff.2 (Tests.Mods.kills_cone ..)).twist _

theorem Annihilates₂.cone (k : Annihilates₂ y M) (e) : Annihilates₂ (y ^ 2) (M.cone e) :=
  sq y ▸ Tests.Mods.kills_ext (FinPart.isExt_iff.1 (ext_cone e M)).rot k ((Tests.Mods.kills_shift 1).2 (k.twist _))

theorem Annihilates₂.dvd (k : Annihilates₂ y M) : y ∣ w → Annihilates₂ w M := Kills.of_dvd k

theorem NilpotentlyAnnihilates.of_pow {n : ℕ} : NilpotentlyAnnihilates (y ^ n) M → NilpotentlyAnnihilates y M | ⟨m, k⟩ => ⟨n * m, by rwa [pow_mul]⟩
theorem NilpotentlyAnnihilates.twist (k : NilpotentlyAnnihilates y M) (g) : NilpotentlyAnnihilates y (M.twist g) := k.imp fun _ k => k.twist g
theorem NilpotentlyAnnihilates.cone (k : NilpotentlyAnnihilates y M) (e) : NilpotentlyAnnihilates y (M.cone e) := let ⟨_, k⟩ := k; .of_pow ⟨2, k.cone e⟩
theorem fades_cone (y : Form 𝒜) (M : IsomorphismClass 𝔸 R) : NilpotentlyAnnihilates y (M.cone y) := ⟨2, sq_annihilates_cone y M⟩

theorem mass_flat {T : Sheaves P} {D u M} (f : T.Flat D u) (on : T.LiesOn D M) : T.mass (T.twist u M) ≤ T.cost 1 * T.mass M := by
  obtain ⟨⟨v, a, x⟩, w, b, y⟩ := And.intro (f.nef 1) (f.nef (-1))
  simp only [one_smul, neg_smul] at x y
  have e := congrArg (T.twist (-w)) (y _ ((Sheaves.thick_liesOn D).twist u on))
  rw [← T.twist_add (neg_mem f.div) f.div, ← T.twist_add (neg_mem (Sheaves.mem_div b)) (Sheaves.mem_div b)] at e
  simp only [neg_add_cancel, T.twist_zero, x M on] at e ⊢
  exact T.mass_twist le_rfl (by simpa using add_mem T.nef a) (by simpa using add_mem T.nef b) e.symm

variable (K : Cox 𝔸 P)

def flats (D : P → ℝ) : Submodule ℝ G where
  carrier := {g | ∀ T : Sheaves P, T.Nef = K.nef.map K.ord → T.Flat D (K.ord g)}
  zero_mem' _ _ := map_zero K.ord ▸ .zero
  add_mem' a b T e := map_add K.ord _ _ ▸ (a T e).add (b T e)
  smul_mem' c _ a T e := map_smul K.ord c _ ▸ ⟨Submodule.smul_mem _ _ (a T e).1, fun b => mul_smul b c (K.ord _) ▸ (a T e).2 _⟩

variable (z z') in
structure Spot where
  (leg leg' : G)
  wide : P → ℝ
  nonneg : 0 ≤ K.ord leg ∧ 0 ≤ K.ord leg'
  mem : wide ∈ Set.Icc (K.ord leg ⊓ K.ord leg') (K.ord leg)
  div : ∃ g, K.ord g = K.ord leg ⊓ K.ord leg'
  nef : z ∈ K.nef
  flat : z ∈ flats K wide ∧ z' ∈ flats K wide ∧ leg' ∈ flats K wide
  steady (T : Sheaves P) : T.Nef = K.nef.map K.ord → ∀ M, T.LiesOn wide M → ∀ a b : ℝ, T.twist (K.ord (a • z + b • z')) M = M
  grows (T : Sheaves P) : T.Nef = K.nef.map K.ord → ∃ c ≥ 0, ∀ M, T.LiesOn (K.ord leg) M → ∀ a : ℝ, ∀ b ≥ 0,
    T.mass M + T.mass (T.twist (K.ord (-(a • z + b • z'))) M) ≤ c * T.mass M * (b + 1)

variable (z z') in
def Slow (g : G) (b : ℝ) : Prop := 0 ≤ b ∧ ∃ a : ℝ, g = a • z + b • z'

theorem Slow.add : Slow z z' g b → Slow z z' h c → Slow z z' (g + h) (b + c) | ⟨p, a, x⟩, ⟨q, a', y⟩ => ⟨add_nonneg p q, a + a', by rw [x, y]; module⟩

theorem Slow.pow (m : ℕ) : Slow z z' y.g b → Slow z z' (y ^ m).g (b * m) | ⟨p, a, x⟩ => ⟨by positivity, a * m, by change m • y.g = _; rw [x]; module⟩

variable {K} [NeZero r] [Algebra ℚ R] {A : Rich 𝔸}

omit [NeZero r] in
theorem Slow.flat (x : Spot z z' K) : Slow z z' g b → g ∈ flats K x.wide
  | ⟨_, _, e⟩ => e ▸ add_mem (Submodule.smul_mem _ _ x.flat.1) (Submodule.smul_mem _ _ x.flat.2.1)

omit [NeZero r] in
theorem dom_smul (d : Dom A h g) (l : |c| ≤ a) : Dom A (a • h) (c • g) := by
  have p : 0 ≤ (a + c) / 2 := by linarith [neg_abs_le c]
  have q : 0 ≤ (a - c) / 2 := by linarith [le_abs_self c]
  exact ⟨by convert add_mem (A.nef.smul_mem p d.1) (A.nef.smul_mem q d.2) using 1; module,
    by convert add_mem (A.nef.smul_mem q d.1) (A.nef.smul_mem p d.2) using 1; module⟩

section
variable {reg : RegularFrom 𝔸 0}

local notation "𝕋" => K.sheaves reg R

@[simp] theorem twist_ord : (𝕋).twist (K.ord g) M = M.twist g := congrArg (IsomorphismClass.twist · M) (K.deg_ord g)

theorem liesOn_iff (p : 0 ≤ K.ord g) : (𝕋).LiesOn (K.ord g) M ↔ NilpotentlyAnnihilates (K.form g) M := by induction M with | _ M => exact (K.liesOn_ord p).trans fades_ob_iff_nil.symm

theorem Spot.liesOn (x : Spot z z' K) (a : (𝕋).LiesOn (K.ord x.leg) M) (b : NilpotentlyAnnihilates (K.form x.leg') M) : (𝕋).LiesOn (K.ord x.leg ⊓ K.ord x.leg') M :=
  a.inf ((liesOn_iff x.nonneg.2).2 b) ⟨K.mem_div.2 ⟨_, rfl⟩, x.nonneg.1⟩ ⟨K.mem_div.2 ⟨_, rfl⟩, x.nonneg.2⟩ (K.mem_div.2 x.div)

end

local notation "𝕋" => K.sheaves A.regular R

variable (K A z z' V) in
structure Fibre extends Spot z z' K where
  j : Form 𝒜
  deg : j.g = z
  𝓡 : Set (Form 𝒜)
  finite : 𝓡.Finite
  dies : ∀ ρ ∈ 𝓡, Annihilates₂ ρ V
  lies {N : IsomorphismClass 𝔸 R} : (∀ ρ ∈ 𝓡, NilpotentlyAnnihilates ρ N) → NilpotentlyAnnihilates j N → (𝕋).LiesOn (K.ord leg) N

namespace Fibre
variable (f : Fibre V z z' K A)

def Meets (y : Form 𝒜) : Prop := ∀ ⦃N : IsomorphismClass 𝔸 R⦄, (∀ ρ ∈ f.𝓡, NilpotentlyAnnihilates ρ N) → NilpotentlyAnnihilates f.j N → NilpotentlyAnnihilates y N → (𝕋).LiesOn f.wide N

theorem fades (y) : ∀ ρ ∈ f.𝓡, NilpotentlyAnnihilates ρ (V.cone y) := fun ρ m => ⟨2, (f.dies ρ m).cone y⟩

abbrev box (y : Form 𝒜) : IsomorphismClass 𝔸 R := (V.cone f.j).cone y

variable {f} in
theorem Meets.pow (k : f.Meets y) (m : ℕ) : f.Meets (y ^ m) := fun _ a b c => k a b c.of_pow

variable {f} in
theorem Meets.box (k : f.Meets y) : (𝕋).LiesOn f.wide (f.box y) := k (f.fades _ · · |>.cone y) ((fades_cone ..).cone y) (fades_cone ..)

variable (V A) in
theorem _root_.FormsAsCovers.Summit.Fibres.Finer.Spot.exists_mass (x : Spot z z' K) : ∃ c ≥ 0, ∀ f : Fibre V z z' K A, f.toSpot = x → ∀ ⦃g b⦄, Slow z z' g b →
    (V.cone f.j).mass + ((V.cone f.j).twist (-g)).mass ≤ c * (b + 1) := by
  obtain ⟨c, pos, l⟩ := x.grows 𝕋 rfl
  refine ⟨c * (V.mass + (V.twist (-z)).mass), mul_nonneg pos (add_nonneg ((𝕋).mass_nonneg _) ((𝕋).mass_nonneg _)), ?_⟩
  rintro f rfl _ b ⟨p, a, rfl⟩
  replace l := l _ (f.lies (f.fades _) (fades_cone ..)) a b p
  rw [twist_ord] at l
  exact l.trans (by gcongr; simpa only [f.deg] using! mass_cone (M := V) (y := f.j))

theorem exists_mass : ∃ c ≥ 0, ∀ ⦃g b⦄, Slow z z' g b → (V.cone f.j).mass + ((V.cone f.j).twist (-g)).mass ≤ c * (b + 1) :=
  (f.toSpot.exists_mass V A).imp fun _ => .imp_right (· f rfl)

variable {f} in
theorem twist_eq (on : (𝕋).LiesOn f.wide M) : Slow z z' g b → M.twist (-g) = M
  | ⟨_, a, e⟩ => by simpa only [twist_ord, neg_smul, ← neg_add, ← e] using f.steady 𝕋 rfl M on (-a) (-b)

variable (U) in
structure Holds : Prop where
  nonneg : 0 ≤ K.ord U
  flat : U ∈ flats K f.wide
  cross {N : IsomorphismClass 𝔸 R} : (𝕋).LiesOn (K.ord f.leg) N → (𝕋).LiesOn (K.ord U) N → (𝕋).LiesOn (K.ord f.leg ⊓ K.ord f.leg') N
  dom : ∃ L ∈ flats K f.wide, Dom A L U ∧ Dom A L z' ∧ Dom A L f.leg'

variable {f} (nef : A.nef = K.nef) (u : f.Holds U)
include nef u

theorem exists_split {𝒦 : Set (Form 𝒜)} (fin : 𝒦.Finite) (dies : ∀ w ∈ 𝒦, Annihilates₂ w M) (b₀ : ℝ) : ∃ C ≥ 0, ∀ ⦃y : Form 𝒜⦄ ⦃b⦄, Slow z z' y.g b → b ≤ b₀ → ∀ m : ℕ, 0 < m → ∃ h,
    (∀ n ≤ reach r + r, ∀ u ∈ flats K f.wide, ∀ X, (𝕋).LiesOn f.wide X → rowOf X (n • h + u) ≤ C * IsomorphismClass.mass X) ∧ ∀ᶠ p : ℕ in atTop, ∀ μ ≥ 0, letI E := M.cone (y ^ m)
    (∀ k ∈ range (factors r), ∀ n ∈ range (reach r + 1), rk (K.form U ^ m) E.out (n • h + k • m • U + (n * p) • z) ≤ μ) → ∃ s t, Made IsomorphismClass.Ext s t E ∧
      (∀ N ∈ s + t, NilpotentlyAnnihilates y N ∧ ∀ w ∈ 𝒦, Annihilates₂ (w ^ 2) N) ∧ (∀ N ∈ s, (𝕋).LiesOn (K.ord U) N) ∧ tot t (fun N => N.mass + (N.twist (-(p • z))).mass) ≤ C * μ ∧
      ∀ β, (∀ n ≤ r, ∀ u ∈ flats K f.wide, rowOf (E.cone (K.form f.leg')) (n • h + u) ≤ β ∧ rowOf E (n • h + u) ≤ m * β) →
        tot s (fun N => (N.cone (K.form f.leg')).mass) ≤ C * β := by
  obtain ⟨L, flat, dU, dz, dl⟩ := u.dom
  obtain ⟨c, ⟨am, dH⟩, dK⟩ := ((eventually_dom A 𝔸.h).and (fin.eventually_all.2 fun w _ => eventually_dom A (w ^ 2).g)).exists
  obtain ⟨C₁, p₁, made⟩ := exists_made R A
  have p₂ := (Transport.cost_twist_constant_pos (r := r) (K := 1)).le
  have rows (n : ℕ) : ∀ᶠ C in atTop, ∀ u ∈ flats K f.wide, ∀ X, (𝕋).LiesOn f.wide X → rowOf X (n • c • 𝔸.h + u) ≤ C * IsomorphismClass.mass X := by
    obtain ⟨k, -, d⟩ := (eventually_dom A (n • c • 𝔸.h)).exists
    filter_upwards [eventually_ge_atTop (cost r k * (𝕋).cost 1)] with C l u m X on
    have := Transport.cost_twist_constant_pos (r := r) (K := k); have : 0 ≤ IsomorphismClass.mass X := (𝕋).mass_nonneg X
    have le : ‖(IsomorphismClass.twist u X).out‖ ≤ (𝕋).cost 1 * IsomorphismClass.mass X := by simpa only [twist_ord] using! mass_flat (m 𝕋 rfl) on
    grw [← rowOf_twist, rowOf, row_le A.mem d, size_polar, le, ← l, mul_assoc]
  obtain ⟨C, rows, pos, l₁, l₂⟩ := (((Set.finite_Iic (reach r + r)).eventually_all.2 fun n _ => rows n).and <| (eventually_ge_atTop 0).and <|
    (eventually_ge_atTop (2 * cost r 1 ^ 2 * C₁)).and (eventually_ge_atTop (cost r 1 ^ 2 * C₁ * (2 * (r + 1))))).exists
  refine ⟨C, pos, fun y b ⟨b0, a, deg⟩ le m m0 => ?_⟩
  obtain ⟨k, k₁, k₂, k₃⟩ := ((eventually_ge_atTop |(factors r : ℝ)|).and ((eventually_ge_atTop |2 * b|).and (eventually_ge_atTop |(1 : ℝ)|))).exists
  refine ⟨c • 𝔸.h + m • k • L, fun n l u x => by rw [smul_add, add_assoc]; exact rows n l _ (add_mem (nsmul_mem (nsmul_mem (Submodule.smul_mem _ _ flat) _) _) x), ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |2 * m * a|] with p big μ μ0 bound
  generalize e : c • 𝔸.h + m • k • L + p • z = h
  have zero {h g} (d : Dom A h g) : Dom A h 0 := by simpa using dom_smul (a := 1) (c := 0) d (by simp)
  have dom {g g₁ g₂ a} (x : Dom A (c • 𝔸.h) g₁) (y : Dom A (k • L) g₂) (l : |a| ≤ (p : ℝ)) (eq : g = g₁ + m • g₂ + a • z) : Dom A h g := by
    have w := dom_smul (A := A) (h := z) (g := z) ⟨nef ▸ add_mem f.nef f.nef, by simp⟩ l
    subst e eq
    exact ⟨by convert add_mem (add_mem x.1 (nsmul_mem y.1 m)) w.1 using 1; module, by convert add_mem (add_mem x.2 (nsmul_mem y.2 m)) w.2 using 1; module⟩
  replace dl := dom_smul dl k₃
  have polar : Dom A h 𝔸.h := dom (a := 0) dH (zero dl) (by simp) (by simp)
  have ample : IsAmple A h := ⟨1, one_pos, by simpa using polar.2⟩
  have m1 : (m : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one m
  have leg (a : ℝ) (l : (m : ℝ)⁻¹ ≤ a) : Dom A (a • h) f.leg' := by
    simpa [smul_smul, m0.ne'] using dom_smul (c := (m : ℝ)⁻¹) (dom (g := (m : ℝ) • f.leg') (a := 0) (zero dH) dl (by simp) (by module)) (by simpa using l)
  have mass {g} (d : Dom A h g) (N : 𝔸.Mod R) : ((ob N).twist g).mass ≤ cost r 1 ^ 2 * size h N := by
    rw [← one_smul ℝ h] at d polar
    grw [Cox.twist_isoClass, Cox.mass_isoClass, ← size_polar, Transport.size_le ample.nef polar, size_tw ample.nef d, sq, mul_assoc]
  obtain ⟨s, t, made, good, bad, small, gauge⟩ := made (y := K.form U ^ m) μ0 ample (dom (a := 0) (zero dH) (dom_smul dU k₁) (by simp) (by change _ • m • U = _; module))
    fun i x n y => (bound i x n y).trans' (congrArg _ (by change _ + _ • m • U = _; subst e; module)).le
  have like {N} (k : Like A h h N (M.cone (y ^ m)).out) : NilpotentlyAnnihilates y (ob N) ∧ ∀ w ∈ 𝒦, Annihilates₂ (w ^ 2) (ob N) :=
    ⟨.of_pow ⟨2, annihilates_ob_iff.2 (k.kills (dom (zero dH) (dom_smul dz k₂) big (by change 2 • m • y.g = _; rw [deg]; module)) (sq_annihilates_cone ..))⟩,
      fun w x => annihilates_ob_iff.2 (k.kills (dom (a := 0) (dK w x).2 (zero dl) (by simp) (by simp)) ((dies w x).cone _))⟩
  refine ⟨_, _, isoClass_out (M.cone _) ▸ made, Multiset.map_add ob s t ▸ Multiset.forall_mem_map_iff.2 fun N m => like ((Multiset.mem_add.1 m).elim (good N · |>.1) (bad N)),
    Multiset.forall_mem_map_iff.2 fun N x => (liesOn_iff u.nonneg).2 (fades_ob_iff_nil.2 (good N x).2).of_pow, ?_, fun β le => ?_⟩
  · grw [tot_map, tot_le_mul (c := 2 * cost r 1 ^ 2) (g := size h) fun N _ => ?_, small, ← l₁, ← mul_assoc]
    linarith [twist_zero (ob N) ▸ mass (zero polar) N, mass (dom (g := -(p • z)) (a := -p) (zero dH) (zero dl) (by simp) (by module)) N]
  have β0 : 0 ≤ β := Tests.Mods.row_nonneg.trans (le 0 r.zero_le 0 (zero_mem _)).1
  have sum {N : 𝔸.Mod R} {x} (l : ∀ n ≤ r, row N (n • h) ≤ x) : size h N ≤ (r + 1) * x := by
    simpa [size_eq_sum] using sum_le_sum fun n k => l n (mem_range_succ_iff.1 k)
  have x : size h (res (K.form f.leg') (M.cone (y ^ m)).out) ≤ (r + 1) * β := sum fun n l =>
    (le n l _ (add_mem (nsmul_mem (nsmul_mem f.flat.1 p) n) f.flat.2.2)).1.trans' (by rw [IsomorphismClass.cone.eq_1 (K.form _), rowOf_twist, rowOf_obj, ← e]; exact (congrArg _ (by rw [Cox.form_g]; module)).le)
  have x' : size h (M.cone (y ^ m)).out ≤ (r + 1) * (m * β) := sum fun n l => by rw [← e, smul_add]; exact (le n l _ (nsmul_mem (nsmul_mem f.flat.1 p) n)).2
  rw [size_res] at x
  grw [tot_map, tot_le_mul (c := cost r 1 ^ 2) fun N _ => ?_, gauge (.loss (K.form f.leg').x (by positivity) m1 (leg _ le_rfl)), ← l₂]
  · erw [Cox.form_g] at x; grw [x, x']; field_simp; linarith
  · have := size_nonneg h N
    grw [Cox.cone_isoClass, mass (by simpa using dom_smul (c := -1) (a := 1) (leg 1 m1) (by simp)), size_res]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

omit nef u in
variable (f) in
def Divides (y w : Form 𝒜) : Prop := ∀ (m : ℕ) (N : IsomorphismClass 𝔸 R), Annihilates₂ (((y ^ m) ^ 2) ^ 2) N → (∀ ρ, Annihilates₂ ρ V → Annihilates₂ ((ρ ^ 2) ^ 2) N) →
  NilpotentlyAnnihilates f.j N → (w ^ m).x ∈ dead N.out

omit nef u in
theorem rows_cone {n : ℕ} (l : ∀ u ∈ flats K f.wide, rowOf M (n • h + u) ≤ c) (s : Slow z z' y.g b) : ∀ u ∈ flats K f.wide, rowOf (M.cone y) (n • h + u) ≤ 2 * c :=
  fun u m => by grw [rowOf_cone, l u m, add_sub_assoc, l _ (sub_mem m (s.flat _)), two_mul]

theorem exists_local (b₀ : ℝ) : ∃ (n : ℕ) (C : ℝ), ∀ ⦃y e : Form 𝒜⦄ ⦃b ε⦄, Slow z z' y.g b → b ≤ b₀ → Slow z z' e.g ε → f.Meets y → f.Meets e → f.Divides y (K.form U * e) →
    ∀ m : ℕ, 0 < m → ∃ s t, Made IsomorphismClass.Ext s t (f.box (y ^ m)) ∧ (∀ N ∈ s, (𝕋).LiesOn (K.ord U) N ∧ Annihilates₂ (K.form f.leg ^ n) N) ∧ (∀ N ∈ t, (𝕋).LiesOn f.wide N) ∧
      tot t IsomorphismClass.mass ≤ C * (ε * m + 1) ∧ tot s (fun N => (N.cone (K.form f.leg')).mass) ≤ C := by
  have on := f.lies (f.fades _) (fades_cone ..)
  obtain ⟨n, dies⟩ := (liesOn_iff f.nonneg.1).1 on
  obtain ⟨c, c0, mass⟩ := f.exists_mass
  obtain ⟨C, C0, split⟩ := exists_split (M := V.cone f.j) nef u (((f.finite.image (· ^ 2)).insert (f.j ^ 2)).insert (K.form f.leg ^ n))
    (by simpa using ⟨dies, sq_annihilates_cone .., fun ρ m => (f.dies ρ m).cone _⟩) b₀
  let β := 2 * (C * (f.box (K.form f.leg')).mass) ⊔ C * (c * (b₀ + 1))
  refine ⟨n * 2, C * (2 * (C * c)) ⊔ C * β, fun y e b ε sy le se my me div m m0 => ?_⟩
  obtain ⟨h, rows, split⟩ := split sy le m m0
  obtain ⟨p, split⟩ := split.exists
  have box {y : Form 𝒜} {b} (s : Slow z z' y.g b) (k : f.Meets y) (n) (l : n ≤ reach r + r) (u) (x : u ∈ flats K f.wide) : rowOf (f.box (y ^ m)) (n • h + u) ≤ C * (c * (b * m + 1)) := by
    grw [rows n l u x _ (k.pow m).box, mass_cone, mass (s.pow m)]
  obtain ⟨s, t, made, like, good, small, gauge⟩ := split (2 * (C * (c * (ε * m + 1)))) (by have := se.1; positivity) fun k _ n l => by
    grw [rk_le_loss (e ^ m), ← mul_pow, rk_eq_zero_of_mem_nullForms (div m _ ((sq_annihilates_cone ..).dvd (dvd_pow_self _ two_ne_zero)) (fun _ k => (k.cone _).cone _) ((fades_cone ..).cone _)),
      add_zero, lossAt_eq, cone_comm, add_assoc]
    exact rows_cone (box se me n (by grind)) (sy.pow m) _ (add_mem (nsmul_mem (nsmul_mem u.flat _) _) (nsmul_mem f.flat.1 _))
  simp only [Multiset.mem_add, Set.forall_mem_insert, Set.forall_mem_image] at like
  have := se.1
  refine ⟨s, t, made, fun N m => ⟨good N m, pow_mul (K.form _) n 2 ▸ (like N (.inl m)).2.1⟩,
    fun N m => have k := like N (.inr m); my (fun _ m => .of_pow ⟨_, k.2.2.2 m⟩) (.of_pow ⟨_, k.2.2.1⟩) k.1, ?_, (gauge β fun n l u x => ⟨?_, ?_⟩).trans le_sup_right⟩
  · grw [← le_sup_left]
    exact (tot_le fun N _ => le_add_of_nonneg_right ((𝕋).mass_nonneg _)).trans (small.trans_eq (by ring))
  · rw [cone_comm]
    exact le_sup_of_le_left (rows_cone (fun u x => rows n (by omega) u x _ ((f.liesOn ((liesOn_iff f.nonneg.1).2 (NilpotentlyAnnihilates.cone ⟨_, dies⟩ _))
      (fades_cone ..)).mono fun p _ => f.mem.1 p)) (sy.pow m) u x)
  · have : (1 : ℝ) ≤ m := mod_cast m0
    grw [box sy my n (by omega) u x, le, show β ≥ _ from le_sup_right]; nlinarith [mul_nonneg C0 c0]

theorem exists_global {𝒦 : Set (Form 𝒜)} (fin : 𝒦.Finite) (dies : ∀ w ∈ 𝒦, Annihilates₂ w V) (b₀ : ℝ) : ∃ C, ∀ ⦃y e : Form 𝒜⦄ ⦃b ε⦄, Slow z z' y.g b → b ≤ b₀ → Slow z z' e.g ε →
    f.Meets e → f.Divides y (K.form U * e) → ∀ m : ℕ, 0 < m → ∃ p : ℕ, 0 < p ∧ ∃ s t, Made IsomorphismClass.Ext s t (V.cone (y ^ m)) ∧ (∀ N ∈ s + t, NilpotentlyAnnihilates y N ∧ ∀ w ∈ 𝒦, NilpotentlyAnnihilates w N) ∧
      (∀ N ∈ s, (𝕋).LiesOn (K.ord U) N) ∧ tot t (fun N => N.mass + (N.twist (-(p • z))).mass) ≤ p * (C * (ε * m + 1)) := by
  obtain ⟨c, c0, mass⟩ := f.exists_mass
  obtain ⟨C, C0, split⟩ := exists_split nef u fin dies b₀
  refine ⟨C * (1 + reach r * (2 * (C * c))), fun y e b ε sy le se me div m m0 => ?_⟩
  obtain ⟨h, rows, split⟩ := split sy le m m0
  have := se.1
  have long (n) (l : n ≤ reach r) (k p : ℕ) : letI X := (V.cone (y ^ m)).cone (e ^ m)
      rowOf X (n • h + k • m • U + p • z) ≤ rowOf X (n • h + k • m • U) + p * (2 * (C * (c * (ε * m + 1)))) := by
    induction p with
    | zero => simp
    | succ p ih =>
      have := rows_cone (M := f.box (e ^ m)) (fun u x => by grw [rows n (by omega) u x _ (me.pow m).box, mass_cone, mass (se.pow m)]) (sy.pow m) _
        (add_mem (nsmul_mem (nsmul_mem u.flat m) k) (nsmul_mem f.flat.1 (p + 1)))
      rw [box, cone_comm (e ^ m), cone_comm f.j, cone_comm f.j, ← add_assoc] at this
      grw [rowOf_le f.j, this, f.deg, succ_nsmul, ← add_assoc, add_sub_cancel_right, ih]; push_cast; linarith
  obtain ⟨p, pos, split, big⟩ := ((eventually_gt_atTop 0).and <| split.and <| (range (factors r)).eventually_all.2 fun k _ => (range (reach r + 1)).eventually_all.2 fun n _ =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (rowOf ((V.cone (y ^ m)).cone (e ^ m)) (n • h + k • m • U) + rowOf (V.cone (y ^ m)) (n • h + k • m • U + m • U))).exists
  obtain ⟨s, t, made, like, good, small, -⟩ := split (p * (1 + reach r * (2 * (C * c))) * (ε * m + 1)) (by positivity) fun k x n l => by
    have le := mem_range_succ_iff.1 l
    grw [rk_le_loss (e ^ m), ← mul_pow, rk_ext (ext_cone (f.j ^ (n * p)) _),
      rk_eq_zero_of_mem_nullForms (div m _ ((sq_annihilates_cone ..).cone _) (fun _ k => (k.cone _).cone _) (fades_cone ..).of_pow), lossAt_eq, long n le, ← rowOf, rowOf_twist,
      show n • h + k • m • U + (n * p) • z - (e ^ m).g + ((K.form U * e) ^ m).g + -(f.j ^ (n * p)).g = n • h + k • m • U + m • U by
        simp only [pow_g, mul_g, Cox.form_g, f.deg]; module,
      Nat.cast_mul, show (n : ℝ) ≤ reach r from mod_cast le]
    linarith [big k x n l, show 0 ≤ p * (ε * m) by positivity]
  exact ⟨p, pos, s, t, made, fun N m => (like N m).imp_right (⟨2, · · ·⟩), good, small.trans_eq (by ring)⟩

end Fibre
end FormsAsCovers.Summit.Fibres.Finer
