import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingSupports
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PiecewisePolynomialClass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.AmpleMass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Filter Topology Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests.Space (polar sup_div inf_div)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open Period.Local (euler)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {h : Deg H} {Ω : Set P} {Z U u υ f D D' G : P → ℝ}
  {r : ℝ} {N : ℕ} {L : List (P → ℝ)}

theorem eventually_polars_of_eventually_rich {Φ : Sheaves P → Prop} (k : ∀ᶠ T in (whole P).rich, Φ T) :
    ∀ᶠ H in polars P, ∀ T : Sheaves P, (∀ g : Deg H, IsConvex g.1 → g.1 ∈ T.Nef) → Φ T := by
  obtain ⟨s, l, c, k⟩ := mem_countableGenerate_iff.1 k
  choose! u m e using l
  exact ((eventually_countable_ball c).2 fun t o => polars_mem (Space.mem_div (m o))).mono fun H a T n => k fun t o => e o ▸ n ⟨_, a t o⟩ (m o)

variable (X) in
theorem polars_true {Φ : Sheaves P → Prop} (k : ∀ᶠ T in theories P d, Φ T) : ∀ᶠ H in polars P, ∀ Y : X.Over, Φ (theory H Y) :=
  (eventually_polars_of_eventually_rich (eventually_theories.1 k)).mono fun H k Y => k _ (fun g c => ⟨g, c, rfl⟩) (isTrue_theory H Y)

abbrev sized (am : IsAmple (Y.all.rich H) h) : Sheaves P := resize Y.Cᵐᵒᵖ (Y.all.cox H) (Y.all.regular H) rfl am

variable (X) in
theorem polars_sized {Φ : Sheaves P → Prop} (k : ∀ᶠ T in (whole P).rich, Φ T) : ∀ᶠ H in polars P, ∀ {Y : X.Over} {h} (am : IsAmple (Y.all.rich H) h), Φ (sized am) :=
  (eventually_polars_of_eventually_rich k).mono fun _ k _ _ _ => k _ fun g c => ⟨g, c, rfl⟩

theorem sized_dom (am : IsAmple (Y.all.rich H) h) {g} (k : Dom (Y.all.rich H) (r • h) g) : (sized am).Dom r g.1 := ⟨⟨_, k.1, rfl⟩, _, k.2, rfl⟩

theorem sized_euler (am : IsAmple (Y.all.rich H) h) : (sized am).IsTest (fun _ => True) 1 euler :=
  ⟨((Y.all.cox H).isTest_chi (R := Y.Cᵐᵒᵖ) (Y.all.regular H) _).1, zero_le_one, fun _ => (Frame.abs_chi_le_row ..).trans ((row_le_size h _).trans (one_mul _).ge)⟩

def points (N : ℕ) (L : List (P → ℝ)) : Tests.Poly P := (L.map fun υ => .X ((N : ℝ) • (υ ⊔ 0))).prod

omit [Divisors P] in
theorem isTest_points {T : Sheaves P} {χ} (t : T.IsTest (fun _ => True) 1 χ) (one : 1 ≤ r) (k : ∀ υ ∈ L, T.Dom r ((N : ℝ) • (υ ⊔ 0))) :
    T.IsTest (fun _ => True) (T.price r ^ L.length) (T.op (points N L) χ) := by
  induction L with
  | nil => simpa [points]
  | cons υ L i =>
    rw [List.forall_mem_cons] at k
    rw [points, List.map_cons, List.prod_cons, op_mul, List.length_cons, pow_succ']; exact thick_top.isTest_X (i k.2) one k.1

variable (H d) in
def polyTest (ξ : Tests.Poly P) (L : List (P → ℝ)) (N : ℕ) : Test H := (N : ℝ) • (.proj 0 ∘ₗ derive H (Cox.const d 0) (ξ * points N L))

theorem value_poly {ξ} (E : Y.Cx H) : value (polyTest d H ξ L N) E = N * (theory H Y).op ξ ((theory H Y).op (points N L) euler) (ob E) := by
  rw [value, chi_eq_euler, ← op_mul]
  exact congrArg (_ * ·) ((congrFun (derive_eq (div_theory H Y) _ euler (ob E)) 0).trans (congrArg _ ((theory H Y).twist_zero _)))

theorem killed_liesOn {g : Deg H} {E : Y.Cx H} (p : 0 ≤ g.1) (k : Killed g E) : (theory H Y).LiesOn g.1 (ob E) :=
  Objects.Kills.liesOn (T := theory H Y) (((Y.all.cox H).killed_ord p).2 k)

theorem res_eq_on (d : D ∈ (whole P).Div) (d' : D' ∈ (whole P).Div) (dG : G ∈ (whole P).Div) (p : 0 ≤ D') (l : D' ≤ D) (e : ∀ p, 0 < G p → D p = D' p) :
    ∀ᶠ T in (whole P).rich, ∀ ⦃t M⦄, T.Additive (fun N => T.LiesOn G N ∧ T.LiesOn D N) t → T.LiesOn G M → T.res D t M = T.res D' t M := by
  filter_upwards [Space.eventually_div d, Space.eventually_div d', Space.eventually_inf dG (sub_mem d d')] with T d d' inf t M add on
  refine res_drop (thick_liesOn G) ⟨d', p⟩ ⟨sub_mem d d', sub_nonneg.2 l⟩ add (fun N a b => ?_) on
  have z := (inf N a b).mass_eq fun p => not_lt.1 fun q => (lt_inf_iff.1 q).2.ne' (sub_eq_zero.2 (e p (lt_inf_iff.1 q).1))
  exact add.zero ⟨a, (thick_liesOn _).zero z⟩ z

def slow (u υ : P → ℝ) (L : List (P → ℝ)) : P → ℝ := |u| + ((υ :: L).map abs).sum + u ⊔ (υ ⊔ 0)

variable (X H) in
def IsPencil (A f : P → ℝ) : Prop := ∀ ⦃a b : Deg H⦄, a.1 = A → b.1 = f → ∀ᶠ q : ℕ in atTop, ∃ g : ℕ → ℕ, Tendsto (fun N => (g N / N : ℝ)) atTop (𝓝[>] 0) ∧
  ArePolar X (H := fun _ => H) atTop (fun N => polar H + N • a + q • g N • b) (g · • b)

namespace Class
variable (c : Class Z) (node : IsNode Ω Z)

variable (d) in
def PolynomialsVanishOn (F : P → ℝ) : Prop := ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∃ t, c.Gives T χ t ∧ ∀ M, T.LiesOn Z M → T.LiesOn F M → t M = 0

include node

variable (X) in
theorem exists_norm : ∀ᶠ H in polars P, ∀ r > (0 : ℝ), ∃ b > 0, ∀ {Y : X.Over} {h} (am : IsAmple (Y.all.rich H) h), h - r • polar H ∈ nefs H → ∀ ⦃a χ t⦄,
    (sized am).IsTest ((sized am).LiesOn Z) a χ → c.Gives (theory H Y) χ t → (sized am).IsTest ((sized am).LiesOn Z) (b * a) t := by
  filter_upwards [polars_sized X (c.isTest node)] with H k r r0
  choose! R dom pos using fun u (m : u ∈ Deg H) => (((IsAmple.polar (A := X.self.all.rich H)).smul r0).eventually ⟨u, m⟩ |>.and (eventually_ge_atTop 0)).exists
  choose E e using fun x => exists_norm_op (c.ζ x) (Cox.const d 0) R
  obtain ⟨b, l, p⟩ := ((eventually_all.2 fun x => eventually_ge_atTop (E x)).and (eventually_gt_atTop 0)).exists
  refine ⟨b * ((2 * 1) ^ Cox.const d 0) ^ 2, by positivity, fun {Y h} am n a χ t x g => (k am p.le (fun x => (e x _ rfl fun u m => ?_).mono (l x)) x g).of_le
    (mul_right_comm ..).le⟩
  replace m := (div_theory H Y).le m
  exact sized_dom (g := ⟨u, m⟩) am (((dom u m).add (.zero ((nefs H).smul_mem (pos u m) n))).congr (by change _ • r • polar H + _ = _; module))

end Class
end FormsAsCovers.Summit.Hecke
