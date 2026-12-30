import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.ApproximateAdditivity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ThickComplexes

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks ZeroObject
open FormsAsCovers.Shear (tw twAdd)
open Transport.Frame (irreg)
open Hall.Angles.Regular (pow powMap)
open Products.Rough (twisting twisting_pow)
open Grand.GradedComplexes (Kills)
open scoped Grand.GradedComplexes Pointwise

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r a b c m n t μ : ℕ} [NeZero r]
  {𝔸 𝔹 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {h : G} {X Y Z : 𝔸.Mod R} {P : Polynomial ℝ}

theorem irreg_tw (X : 𝔸.Mod R) (e g) : irreg ((tw 𝔸 R e).obj X) g = irreg X (g + e) := by simp [irreg_eq, side]

theorem irreg_iso (e : X ≅ Y) (g) : irreg X g = irreg Y g := by simp only [irreg_eq, side, show X.obj.hl = Y.obj.hl from funext₂ fun _ _ => cohomologyLength_congr₂ ((isFin _).ι.mapIso e) ..]

def powIso (e : X ≅ Y) : ∀ n, pow X n ≅ pow Y n
  | 0 => .refl _
  | n + 1 => biprod.mapIso (powIso e n) e

def twSwap (X : 𝔸.Mod R) (e g) : (tw 𝔸 R e).obj ((tw 𝔸 R g).obj X) ≅ (tw 𝔸 R g).obj ((tw 𝔸 R e).obj X) := twAdd (add_comm ..) X ≪≫ (twAdd rfl X).symm

structure IsStep (h : G) (c m a b t : ℕ) (X Z : 𝔸.Mod R) : Prop where
  le : a ≠ b ∧ a ≤ c ∧ b ≤ c ∧ t ≤ c
  ext : letI U := pow X (m * a); letI V := pow ((tw 𝔸 R (t • h)).obj X) (m * b); a < b ∧ IsExt U V Z ∨ ¬a < b ∧ IsExt Z U V
  irreg {g : G} {δ : ℝ} : (∀ j : ℤ, j.natAbs ≤ c → irreg X (g + j • h) ≤ δ) → irreg Z g ≤ m * c * δ

theorem IsStep.map (s : IsStep h c m a b t X Z) (Φ : 𝔸.Mod R ⥤ 𝔹.Mod R) [Φ.CommShift ℤ] [Φ.IsTriangulated] (i : ∀ g X, Φ.obj ((tw 𝔸 R g).obj X) ≅ (tw 𝔹 R g).obj (Φ.obj X)) {e}
    (same : ∀ X g, Frame.irreg (Φ.obj X) g = Frame.irreg X (g + e)) {X'} (j : Φ.obj X ≅ X') : IsStep h c m a b t X' (Φ.obj Z) :=
  have u := powMap Φ X (m * a) ≪≫ powIso j _
  have k := i (t • h) X ≪≫ (tw 𝔹 R (t • h)).mapIso j
  have v := powMap Φ _ (m * b) ≪≫ powIso k (m * b)
  ⟨s.le, s.ext.imp (.imp_right fun k => ((k.map Φ).iso₁ u).iso₂ v) (.imp_right fun k => ((k.map Φ).iso₂ u).iso₃ v),
    fun l => (same ..).trans_le (s.irreg fun n o => by rw [add_right_comm, ← same, irreg_iso j]; exact l n o)⟩

def poly (a b t : ℕ) : Polynomial ℝ := (if a < b then 1 else -1 : ℝ) • ((b : ℝ) • .X ^ t - (a : ℝ) • 1)

inductive AreSteps (h : G) (c : ℕ) : ℕ → ℕ → Polynomial ℝ → 𝔸.Mod R → 𝔸.Mod R → Prop
  | nil {X Z : 𝔸.Mod R} : (X ≅ Z) → AreSteps h c 0 1 1 X Z
  | cons {m a b t n μ : ℕ} {P : Polynomial ℝ} {X Y Z : 𝔸.Mod R} : IsStep h c m a b t X Y → AreSteps h c n μ P Y Z → AreSteps h c (n + 1) (μ * m) (P * poly a b t) X Z

theorem AreSteps.map (s : AreSteps h c n μ P X Z) (Φ : 𝔸.Mod R ⥤ 𝔹.Mod R) [Φ.CommShift ℤ] [Φ.IsTriangulated] (i : ∀ g X, Φ.obj ((tw 𝔸 R g).obj X) ≅ (tw 𝔹 R g).obj (Φ.obj X)) {e}
    (same : ∀ X g, irreg (Φ.obj X) g = irreg X (g + e)) {X'} (j : Φ.obj X ≅ X') : AreSteps h c n μ P X' (Φ.obj Z) := by
  induction s generalizing X' with
  | nil k => exact .nil (j.symm ≪≫ Φ.mapIso k)
  | cons s _ ih => exact .cons (s.map Φ i same j) (ih (.refl _))

variable (c n) in
def polys : Set (Polynomial ℝ) := ((fun x : ℕ × ℕ × ℕ => poly x.1 x.2.1 x.2.2) '' {x | x.1 ≠ x.2.1 ∧ x ≤ (c, c, c)}) ^ n

theorem AreSteps.mem (s : AreSteps h c n μ P X Z) : P ∈ polys c n := by
  induction s with
  | nil => simp [polys]
  | cons s _ ih => rw [polys, pow_succ]; exact Set.mul_mem_mul ih ⟨(_, _, _), s.le, rfl⟩

variable (r c n) in
theorem exists_inverse (e : ℕ) : ∃ C ≥ (0 : ℝ), ∀ P ∈ polys c n, ∀ {G : Type} [AddCommGroup G] [DecidableEq G] {h : G} {p x}, twisting ℝ h ((.X - .C 1) ^ (r + 1)) p = 0 →
    (∀ j ≤ r, |twisting ℝ h P (fun g => p (g + e • h)) (j • h)| ≤ x) → |p 0| ≤ C * x := by
  have k : (polys c n).Finite ∧ ∀ P ∈ polys c n, P.eval 1 ≠ 0 := by
    induction n with
    | zero => simp [polys]
    | succ n ih =>
      rw [polys, pow_succ]; refine ⟨ih.1.mul (((Set.finite_Iic _).subset fun _ m => m.2).image _), ?_⟩
      rintro _ ⟨P, m, _, ⟨x, o, rfl⟩, rfl⟩
      simp only [poly]; split <;> simp [ih.2 P m, sub_eq_zero, o.1, o.1.symm]
  choose! q deg z inv using fun P m => Transport.Frame.exists_quot r (p := P * .X ^ e) (by simpa using k.2 P m) 1
  obtain ⟨C, pos, le⟩ := ((eventually_ge_atTop 0).and (k.1.eventually_all.2 fun P _ => eventually_ge_atTop (∑ j ∈ range (r + 1), |(q P).coeff j|))).exists
  refine ⟨C, pos, fun P m G _ _ h p x zero l => ?_⟩
  have eq := congr(twisting ℝ h $((inv P m).trans (mul_comm ..)) p 0)
  rw [map_mul _ (z P), Module.End.mul_apply, zero] at eq
  simp only [map_sub, map_mul, Module.End.mul_apply, LinearMap.sub_apply, map_zero, map_one, twisting_pow] at eq
  replace eq := sub_eq_zero.1 eq
  rw [twisting, Polynomial.aeval_eq_sum_range' (deg P m), LinearMap.sum_apply, Finset.sum_apply] at eq
  have := (abs_nonneg _).trans (l 0 r.zero_le)
  grw [← le P m, ← show _ = p 0 from eq, abs_sum_le_sum_abs, sum_mul]
  refine sum_le_sum fun j o => ?_
  grw [← l j (mem_range_succ_iff.1 o), ← abs_mul, ← Polynomial.aeval_X_pow (R := ℝ)]
  exact (congrArg _ (congrArg ((q P).coeff j * ·) ((congrFun (twisting_pow h j _) 0).trans (congrArg _ (zero_add _))))).le

variable (A) in
structure Ruler where
  κ : Kind 𝒜
  h : G
  z : Form 𝒜
  ω : ℝ → ℝ
  η : ℝ
  ample : IsAmple A h
  nonneg : 0 ≤ η ∧ ∀ θ ∈ Set.Icc 0 1, 0 ≤ ω θ

structure Ruler.Fit (U : Ruler A) (b : ℕ) (W x : ℝ) (X : 𝔸.Mod R) : Prop where
  has : U.κ.loose.Has U.h X
  under : U.κ.Under U.h (x • U.ω) X
  kills : Kills (U.z ^ b) (𝟙 X.obj)
  irreg {g : G} : Dom A (W • U.h) g → irreg X g ≤ x * U.η

variable {U : Ruler A} {W W' x y u v C : ℝ}

theorem Ruler.Fit.mono (k : U.Fit a W x X) (l : x ≤ y) (w : W' ≤ W) (e : a ≤ b) : U.Fit b W' y X :=
  ⟨k.has, fun θ m => (k.under θ m).trans (mul_le_mul_of_nonneg_right l (U.nonneg.2 θ m)), k.kills.of_dvd (pow_dvd_pow _ e),
    fun d => (k.irreg (d.of_le U.ample.nef w)).trans (mul_le_mul_of_nonneg_right l U.nonneg.1)⟩

theorem Ruler.Fit.zero : U.Fit b W 0 (0 : 𝔸.Mod R) := ⟨.zero (isZero_zero _), fun _ _ => by simp [Kind.gauge_zero (isZero_zero _)], (FinPart.isZero_iff.1 (isZero_zero _)).eq_of_src ..,
  fun _ => (irreg_le_row ..).trans (by simp [(isSize_row _).zero])⟩

theorem Ruler.Fit.iso (k : U.Fit b W x X) (e : X ≅ Y) : U.Fit b W x Y :=
  have l (μ) (m : IsSize μ) := m.le₃ ((ext_self X).iso₃ e)
  ⟨(zero (b := b) (W := W)).has.of_le k.has l, zero_add x ▸ under_le (zero (b := b) (W := W)).under k.under l, Tests.Mods.kills_iso ((isFin _).ι.mapIso e) k.kills,
    fun d => irreg_iso e _ ▸ k.irreg d⟩

theorem Ruler.Fit.sum (k : U.Fit b W x X) (l : U.Fit b W y Y) : U.Fit b W (x + y) (X ⊞ Y) :=
  ⟨k.has.sum l.has, under_le k.under l.under fun _ m => m.le_add (.biprod ..), Robustness.Hodge.kills_sum k.kills l.kills,
    fun d => by grw [irreg_ext (.biprod X Y), k.irreg d, l.irreg d, add_mul]⟩

structure Ruler.Rating (U : Ruler A) (b : ℕ) (W C : ℝ) (Has : ℝ → 𝔸.Mod R → ℝ → Prop) : Prop where
  one_le : 1 ≤ C
  mono {x y v : ℝ} {X : 𝔸.Mod R} : Has x X v → x ≤ y → Has y X v
  iso {x v : ℝ} {X Y : 𝔸.Mod R} : Has x X v → (X ≅ Y) → Has x Y v
  zero : Has 0 0 0
  sum {x y u v : ℝ} {X Y : 𝔸.Mod R} : Has x X u → Has y Y v → Has (x + y) (X ⊞ Y) (u + v)
  ext {x u v : ℝ} {X Y Z : 𝔸.Mod R} : IsExt X Y Z → 0 < x → U.Fit b W x X → U.Fit b W x Y → U.Fit b W x Z → Has x Y v → (Has x X u → Has (C * x) Z (v - u)) ∧ (Has x Z u → Has (C * x) X (v - u))

namespace Ruler.Rating

variable {Has : ℝ → 𝔸.Mod R → ℝ → Prop} {b₀ e : ℕ} {W₀ : ℝ} (ρ : U.Rating b₀ W₀ C Has)
include ρ

theorem power (k : U.Fit b W x X ∧ Has x X u) : ∀ n : ℕ, U.Fit b W (n * x) (pow X n) ∧ Has (n * x) (pow X n) (n * u)
  | 0 => by simpa using! And.intro Fit.zero ρ.zero
  | n + 1 => by simpa [add_mul] using! And.intro ((power k n).1.sum k.1) (ρ.sum (power k n).2 k.2)

theorem step (s : IsStep U.h c m a b t X Z) (pos : 0 < m * x) (l : e + e ≤ b₀) (w : W₀ ≤ W) (k : U.Fit e (W + c) x X ∧ Has x X u)
    (k' : U.Fit e (W + c) x ((tw 𝔸 R (t • U.h)).obj X) ∧ Has x ((tw 𝔸 R (t • U.h)).obj X) v) :
    U.Fit (e + e) W (2 * c * C * (m * x)) Z ∧ Has (2 * c * C * (m * x)) Z (m * ((if a < b then 1 else -1) * (b * v - a * u))) := by
  have c0 : 0 < c := by have := s.le; omega
  have many {X u a} (k : U.Fit e (W + c) x X ∧ Has x X u) (l : a ≤ c) : U.Fit e W (c * (m * x)) (pow X (m * a)) ∧ Has (c * (m * x) + c * (m * x)) (pow X (m * a)) (m * a * u) :=
    have l : (m * a : ℕ) * x ≤ c * (m * x) := by grw [← l]; push_cast; linarith only
    ⟨(ρ.power k _).1.mono l (by simp) le_rfl, Nat.cast_mul (α := ℝ) m a ▸ ρ.mono (ρ.power k _).2 (le_add_of_le_of_nonneg l (by positivity))⟩
  obtain ⟨⟨f, p⟩, g, q⟩ := And.intro (many k s.le.2.1) (many k' s.le.2.2.1)
  have fit (l : ∀ μ : 𝔸.Mod R → ℝ, IsSize μ → _) (z : Kills (U.z ^ e * U.z ^ e) (𝟙 Z.obj)) : U.Fit (e + e) W (c * (m * x) + c * (m * x)) Z :=
    ⟨f.has.of_le g.has l, under_le f.under g.under l, pow_add U.z e e ▸ z, fun d => (s.irreg fun j o => k.1.irreg <|
      (d.add (.of_abs (x := j) (y := c) U.ample.nef (by norm_cast; rw [abs_le]; omega))).congr (add_smul ..).symm (by module)).trans
        (by linarith only [show 0 ≤ c * (m * x) * U.η from mul_nonneg (by positivity) U.nonneg.1])⟩
  have up {X : 𝔸.Mod R} (f : U.Fit e W (c * (m * x)) X) : U.Fit b₀ W₀ (c * (m * x) + c * (m * x)) X := f.mono (le_add_of_nonneg_left (by positivity)) w (by omega)
  have le : c * (m * x) + c * (m * x) ≤ 2 * c * C * (m * x) := by grw [← ρ.one_le]; linarith only
  obtain ⟨o, t⟩ | ⟨o, t⟩ := s.ext
  · have z := fit (fun _ m => m.le₃ t) (Tests.Mods.kills_ext (FinPart.isExt_iff.1 t).rot g.kills ((Tests.Mods.kills_shift _).2 f.kills))
    refine ⟨z.mono le le_rfl le_rfl, ?_⟩
    rw [ite_eq_left o]; convert (ρ.ext t (by positivity) (up f) (up g) (z.mono le_rfl w l) q).1 p using 1 <;> ring
  have z := fit (fun _ m => m.le₁ t) (Tests.Mods.kills_ext (FinPart.isExt_iff.1 t).inv ((Tests.Mods.kills_shift _).2 g.kills) f.kills)
  refine ⟨z.mono le le_rfl le_rfl, ?_⟩
  rw [ite_eq_right o]; convert (ρ.ext t (by positivity) (z.mono le_rfl w l) (up f) (up g) p).2 q using 1 <;> ring

theorem made (s : AreSteps U.h c n μ P X Z) {J} {p : G → ℝ} (μ0 : 0 < μ) (pos : 0 < x) (l : 2 ^ n * e ≤ b₀) (w : W₀ ≤ W)
    (k : ∀ j ≤ J + n * c, U.Fit e (W + n * c) x ((tw 𝔸 R (j • U.h)).obj X) ∧ Has x ((tw 𝔸 R (j • U.h)).obj X) (p (j • U.h))) : ∀ j ≤ J,
    U.Fit (2 ^ n * e) W ((2 * c * C) ^ n * (μ * x)) ((tw 𝔸 R (j • U.h)).obj Z) ∧ Has ((2 * c * C) ^ n * (μ * x)) ((tw 𝔸 R (j • U.h)).obj Z) (μ * twisting ℝ U.h P p (j • U.h)) := by
  induction s generalizing x e p with
  | nil i => exact fun j o => by simpa using (k j (by omega)).imp (·.iso ((tw ..).mapIso i)) (ρ.iso · ((tw ..).mapIso i))
  | @cons m a b t n μ P X Y Z s _ ih =>
    intro j o
    have c0 : 0 < c := by have := s.le; omega
    have := one_pos.trans_le ρ.one_le; have := Nat.pos_of_mul_pos_left μ0
    have eq : 2 ^ (n + 1) * e = 2 ^ n * (e + e) := by ring
    rw [show W + (n + 1 : ℕ) * c = W + n * c + c by push_cast; ring] at k
    have main := ih (e := e + e) (x := 2 * c * C * (m * x)) (p := (m : ℝ) • twisting ℝ U.h (poly a b t) p) (Nat.pos_of_mul_pos_right μ0) (by positivity) (eq ▸ l) (fun j o => by
      have i := (twAdd (𝔸 := 𝔸) (add_smul j t U.h).symm X).symm
      convert ρ.step (W := W + n * c) (s.map (tw 𝔸 R (j • U.h)) (fun _ _ => twSwap ..) (irreg_tw · _) (.refl _)) (by positivity) ((Nat.le_mul_of_pos_left _ (by positivity)).trans (eq ▸ l))
        (le_add_of_le_of_nonneg w (by positivity)) (k j (by linarith)) ((k (j + t) (by linarith [s.le.2.2.2])).imp (·.iso i) (ρ.iso · i)) using 2
      simp only [poly, map_smul, map_sub, map_one, LinearMap.smul_apply, LinearMap.sub_apply, twisting_pow, add_smul]; rfl) j o
    rw [eq, show (2 * c * C) ^ (n + 1) * ((μ * m : ℕ) * x) = (2 * c * C) ^ n * (μ * (2 * c * C * (m * x))) by push_cast; ring]
    simpa [mul_assoc] using main

end Ruler.Rating

theorem gauge_tw {κ : Kind 𝒜} {g} (nef : h ∈ A.nef) (d : Dom A (y • h) g) (p : 0 ≤ x) : κ.gauge h x ((tw 𝔸 R g).obj X) ≤ cost r y * κ.gauge h x X := by
  have := cost_twist_constant_pos r y
  grw [Kind.gauge, size_tw nef d, thin_le_of (c := cost r y * thin κ.U h (x • h) X) (mul_nonneg (by positivity) (thin_nonneg ..)) fun s u m => by grw [loss_tw nef d, loss_le_thin u m], Kind.gauge]
  linarith only

theorem Ruler.Fit.twist (k : U.Fit b (W + y) x X) {g} (d : Dom A (y • U.h) g) : U.Fit b W (cost r y * x) ((tw 𝔸 R g).obj X) := by
  have nef := U.ample.nef; have := cost_twist_constant_pos r y
  refine ⟨Generic.loose_tw U.ample k.has g, fun θ m => ?_, Tests.Mods.kills_twist_obj.2 k.kills, fun e => ?_⟩
  · exact (gauge_tw nef d m.1).trans ((mul_le_mul_of_nonneg_left (k.under θ m) this.le).trans (mul_assoc ..).ge)
  have l := k.irreg (add_smul W y U.h ▸ e.add d)
  rw [irreg_tw, mul_assoc]; exact l.trans (le_mul_of_one_le_left ((Frame.irreg_nonneg ..).trans l) (cost_one_le_constant ..))

theorem Ruler.Fit.made {J j : ℕ} (k : U.Fit 1 (W + n * c + (J + n * c : ℕ)) 1 X) (s : AreSteps U.h c n μ P X Z) (pos : 0 < μ) (l : j ≤ J) :
    U.Fit (2 ^ n) W ((2 * c) ^ n * (μ * cost r (J + n * c : ℕ))) ((tw 𝔸 R (j • U.h)).obj Z) := by
  have ρ : U.Rating (R := R) (2 ^ n * 1) W 1 fun _ _ _ => True := by constructor <;> simp
  simpa only [mul_one] using (ρ.made (p := 0) s pos (mul_pos (cost_twist_constant_pos ..) one_pos) le_rfl le_rfl
    (fun j o => ⟨k.twist ((Dom.of_abs (x := j) U.ample.nef (by simpa only [Nat.abs_cast, Nat.cast_le] using o)).congr rfl), trivial⟩) j l).1

end FormsAsCovers.Summit.Prime.Lift.First
