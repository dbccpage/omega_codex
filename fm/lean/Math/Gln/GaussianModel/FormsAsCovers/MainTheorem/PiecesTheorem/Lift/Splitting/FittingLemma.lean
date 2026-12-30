import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.BarEndpoints

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Filter Products Products.Rough
open Grand.Limit (Divisors IsConvex)

variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (U : GradedSubmodules M) {a b c e x z w : Deg H} {δ : ℝ}

macro "places" "[" hs:term,* "]" : tactic =>
  `(tactic| (intro p; $[have := (Pi.le_def.1 (Subtype.coe_le_coe.2 $hs)) p];*; simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower, Submodule.coe_zero, Submodule.coe_neg, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply] at *; (try simp only [nsmul_eq_mul, zsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at *); linarith))

variable (M) in
abbrev equation (a b : Deg H) : M.obj a →ₗ[Kᵐᵒᵖ] M.obj b := (M.act a b (Y.all.of (b - a) 1)).hom

theorem equation_comp (l : a ≤ b) (k : b ≤ c) : equation M b c ∘ₗ equation M a b = equation M a c := LinearMap.ext fun v =>
  (act_act (Tests.Filtration.of_mem (b - a) _) (add_sub_cancel ..) _ v).trans <| by
    rw [← Tests.Filtration.of_mul (Y.all.one (sub_nonneg.2 k)) (Y.all.one (sub_nonneg.2 l)) (sub_add_sub_cancel c b a), mul_one]

def bar (a b : Deg H) : ℝ := ex (equation M a b).range (U.1 b)

variable (M) in
abbrev times (e : Deg H) : Shifted M e := .central M e (Y.all.cen e 1)

def inner (e : Deg H) : GradedSubmodules M := (times M e).comap U

def outer (e : Deg H) : GradedSubmodules M := (times M e).map ⊤ ⊔ U

theorem inner_apply : (inner U e).1 a = (U.1 (a + e)).comap (equation M a (a + e)) := by rw [equation, add_sub_cancel_left]; rfl

theorem outer_apply : (outer U e).1 a = (equation M (a - e) a).range ⊔ U.1 a := by rw [equation, sub_sub_cancel, ← Submodule.map_top]; rfl

theorem le_inner : U ≤ inner U e := fun a => U.2 a _ _

theorem le_outer : U ≤ outer U e := le_sup_right

theorem bar_eq (a b) : bar U a b = ex ⊤ ((U.1 b).comap (equation M a b)) := by rw [← ex_map, Submodule.map_top, bar]

theorem bar_comp (l : a ≤ b) (k : b ≤ c) : bar U a c = ex (equation M a b).range ((U.1 c).comap (equation M b c)) := by
  rw [← ex_map, ← LinearMap.range_comp, equation_comp l k, bar]

abbrev row (a : Deg H) : ℝ := ex ⊤ (U.1 a)

theorem row_inner : row (inner U e) a = bar U a (a + e) := by rw [bar_eq, row, inner_apply]

theorem bar_inner (l : a ≤ b) (k : b ≤ b + e) : bar (inner U e) a b = bar U a (b + e) := by rw [bar_comp U l k, bar, inner_apply]

variable [HasLengths M]

theorem bar_le_left (a b) : bar U a b ≤ row U a := (bar_eq ..).trans_le (ex_mono le_rfl (U.2 ..))

theorem bar_le_right (a b) : bar U a b ≤ row U b := ex_mono le_top le_rfl

theorem bar_mono (l : a ≤ b) (k : b ≤ c) (m : c ≤ e) : bar U a e ≤ bar U b c :=
  (bar_comp U (l.trans k) m).trans_le (ex_mono (equation_comp (M := M) l k ▸ LinearMap.range_comp_le_range ..) (U.2 ..))

theorem le_bar (l : a ≤ b) (k : b ≤ c) : bar U a b + bar U b c ≤ bar U a c + row U b := by
  have le : U.1 b ≤ (U.1 c).comap (equation M b c) := U.2 ..
  rw [bar_comp U l k, bar_eq U b, bar, row, ex_eq' _ (U.1 b), ex_of_le le_top, ex_of_le le_top, ex_eq' _ (comap ..)]
  linarith [dim_submodule_mono (sup_le_sup_left le (equation M a b).range)]

def loss (a b : Deg H) : ℝ := row U a + row U b - 2 * bar U a b

def Onto (w x : Deg H) (δ : ℝ) : Prop := row U x ≤ bar U (x - w) x + δ

def Into (w x : Deg H) (δ : ℝ) : Prop := row U x ≤ bar U x (x + w) + δ

variable {U} in
theorem Onto.le (h : Onto U w b δ) (l : b - w ≤ a) (m : a ≤ b) (k : b ≤ c) : bar U b c ≤ bar U a c + δ := by
  unfold Onto at h; linarith [le_bar U m k, bar_mono U l m le_rfl]

variable {U} in
theorem Into.le (h : Into U w b δ) (m : a ≤ b) (k : b ≤ c) (l : c ≤ b + w) : bar U a b ≤ bar U a c + δ := by
  unfold Into at h; linarith [le_bar U m k, bar_mono U le_rfl k l]

structure Splits (z w x : Deg H) (δ : ℝ) : Prop where
  pos : 0 ≤ z
  nonneg : 0 ≤ w
  left : bar U (x - 2 • z - w) (x - z + w) ≤ bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) + δ
  right : bar U (x + z - w) (x + 2 • z + w) ≤ bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) + δ

theorem eventually_splits (N : ℕ) {μ : ℝ} (pos : 0 < μ) : ∀ᶠ T : ℕ in atTop, ∀ {P K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H}
    {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] (U : GradedSubmodules M) (Γ : Finset (Deg H)) {y z w : Deg H} {m δ : ℝ}, #Γ ≤ N → 0 ≤ z → y ≤ z → T • (z - y) ≤ w → 0 ≤ m →
    (∀ a ∈ Γ, ∀ n ≤ T, row U (a + n • y) ≤ m ∧ Onto U (4 • w) (a + n • y) δ ∧ Into U (4 • w) (a + n • y) δ) →
      ∃ t l : ℕ, 0 < l ∧ 4 * l ≤ t ∧ t + 4 * l ≤ T ∧ ∀ a ∈ Γ, Splits U (l • z) w (a + t • z) (μ * m + 2 * δ) := by
  filter_upwards [eventually_flat 8 (by norm_num) (show 0 < μ / (N + 1) by positivity)] with T h P K _ _ d X Y H M _ U Γ y z w m δ few z0 yz big m0 good
  have w0 : 0 ≤ w := (nsmul_nonneg (sub_nonneg.2 yz) T).trans big
  have le (a : Deg H) {i j : ℕ} (l : i ≤ j) : a + i • z ≤ a + j • z := by gcongr
  have near (a : Deg H) {n : ℕ} (l : n ≤ T) : a + n • z - w ≤ a + n • y ∧ a + n • y ≤ a + n • z :=
    ⟨sub_le_comm.2 (by rw [add_sub_add_left_eq_sub, ← nsmul_sub]; exact (nsmul_le_nsmul_left (sub_nonneg.2 yz) l).trans big), by gcongr⟩
  have wide {a b : Deg H} (l : a ≤ b) : a - w ≤ b + w := (sub_le_self _ w0).trans (le_add_of_le_of_nonneg l w0)
  obtain ⟨t, l, l0, lt, flat⟩ := h (fun t l => ∑ a ∈ Γ, bar U (a + t • z - w) (a + (t + l) • z + w)) ((N + 1) * m) fun t l k => ⟨sum_nonneg fun _ _ => ex_nonneg ..,
    (sum_le_sum fun a p => (bar_mono U (near a (n := t) (by omega)).1 le_rfl (le_add_of_le_of_nonneg ((near a (by omega)).2.trans (le a (by omega))) w0)).trans
      ((bar_le_right ..).trans (good a p t (by omega)).1)).trans (by rw [sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast few.trans N.le_succ)⟩
  refine ⟨t + 4 * l, l, l0, by omega, by omega, fun a p => ?_⟩
  have nn (a i) (k : i ∈ range 8) : 0 ≤ bar U (a + (t + i * l) • z - w) (a + (t + i * l + l) • z + w) - bar U (a + t • z - w) (a + (t + 8 * l) • z + w) :=
    sub_nonneg.2 (bar_mono U (sub_le_sub_right (le a (by omega)) w) (wide (le a (by omega))) (add_le_add (le a (by nlinarith [Finset.mem_range.1 k])) le_rfl))
  simp only [← sum_sub_distrib, ← mul_assoc, div_mul_cancel₀ μ (Nat.cast_add_one_ne_zero N)] at flat
  have one (i) (k : i ∈ range 8) := (single_le_sum (fun a _ => nn a i k) p).trans ((single_le_sum (fun i k => sum_nonneg fun a _ => nn a i k) k).trans flat)
  have f₂ := one 2 (by simp)
  have f₅ := one 5 (by simp)
  obtain ⟨⟨-, g₀, -⟩, a₀, b₀⟩ := And.intro (good a p t (by omega)) (near a (n := t) (by omega))
  obtain ⟨⟨-, -, g₈⟩, a₈, b₈⟩ := And.intro (good a p _ lt) (near a lt)
  have v0 : 0 ≤ l • z := nsmul_nonneg z0 l
  obtain ⟨x, ex⟩ : ∃ x, x = a + (t + 4 * l) • z := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = l • z := ⟨_, rfl⟩
  simp only [← ex, ← ev, show a + t • z = x - 4 • v by subst_vars; module, show a + (t + 2 * l) • z = x - 2 • v by subst_vars; module,
    show a + (t + 2 * l + l) • z = x - v by subst_vars; module, show a + (t + 5 * l) • z = x + v by subst_vars; module,
    show a + (t + 5 * l + l) • z = x + 2 • v by subst_vars; module, show a + (t + 8 * l) • z = x + 4 • v by subst_vars; module] at f₂ f₅ a₀ b₀ a₈ b₈ v0 ⊢
  generalize a + t • y = r at g₀ a₀ b₀
  generalize a + (t + 8 * l) • y = s at g₈ a₈ b₈
  clear ex ev one nn flat le good h near wide
  have l₀ : x - 4 • v - w ≤ s := by places [a₈, v0]
  have := bar_mono U (a := x - 4 • v - w) (e := x + 4 • v + w) le_rfl l₀ (by places [b₈, w0])
  have := g₈.le (c := x + 4 • v + 3 • w) l₀ (by places [b₈, w0]) (by places [a₈])
  have l₁ : r ≤ x + 4 • v + 3 • w := by places [b₀, v0, w0]
  have := bar_mono U a₀ l₁ le_rfl
  have := g₀.le (a := x - 4 • v - 3 • w) (by places [b₀, w0]) (by places [a₀, w0]) l₁
  exact ⟨v0, w0, by linarith, by linarith⟩

def around (z w x : Deg H) : Set (Deg H) := .Icc (x - z - w) (x + z + w)

namespace Splits

variable {U} (h : Splits U z w x δ) {η : ℝ}
include h

local notation "𝐉" => inner U (3 • z + 2 • w)
local notation "𝐍" => outer U (3 • z + 2 • w)

theorem le_bar (m : a ∈ around z w x) (n : b ∈ around z w x) (l : a ≤ b) : bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) ≤ bar 𝐉 (a - (3 • z + 2 • w)) b := by
  obtain ⟨p, q, -, -⟩ := h
  rw [bar_inner U (by places [p, q, l]) (by places [p, q])]
  exact bar_mono U (by places [m.1]) (by places [p, q, l]) (by places [n.2])

theorem row_le (m : a ∈ around z w x) (o : Onto U (4 • w) a η) : row 𝐉 a ≤ bar U (x - 4 • z - 3 • w) (x + 4 • z + 3 • w) + (δ + η) := by
  obtain ⟨p, q, -, r⟩ := h
  have := o.le (a := a - 2 • w) (c := a + (3 • z + 2 • w)) (by places [q]) (by places [q]) (by places [p, q])
  have := bar_mono U (a := a - 2 • w) (b := x + z - w) (c := x + 2 • z + w) (e := a + (3 • z + 2 • w)) (by places [m.2]) (by places [p, q]) (by places [m.1])
  rw [row_inner]; linarith

theorem through (m : a ∈ around z w x) (o : Onto U (4 • w) a η) : row 𝐉 a ≤ bar 𝐉 (x - z - w) (x + z + w) + (δ + η) := by
  have l := m.1.trans m.2
  grw [h.row_le m o, h.le_bar ⟨le_rfl, l⟩ ⟨l, le_rfl⟩ l]
  exact add_le_add (bar_mono _ (by obtain ⟨p, q, -, -⟩ := h; places [p, q]) l le_rfl) le_rfl

theorem compl (m : a ∈ around z w x) (o : Onto U (4 • w) a η) (i : Into U (4 • w) a η) : row (𝐉 ⊔ 𝐍) a ≤ δ + η ∧ ex ((𝐉 ⊓ 𝐍).1 a) (U.1 a) ≤ δ + η := by
  have s := h.le_bar m m le_rfl
  have r := h.row_le m o
  obtain ⟨p, q, l, -⟩ := h
  have := i.le (a := a - (3 • z + 2 • w)) (c := a + 2 • w) (by places [p, q]) (by places [q]) (by places [q])
  have := bar_mono U (a := a - (3 • z + 2 • w)) (b := x - 2 • z - w) (c := x - z + w) (e := a + 2 • w) (by places [m.2]) (by places [p, q]) (by places [m.1])
  have b : bar U (a - (3 • z + 2 • w)) a = ex ((𝐍).1 a) (U.1 a) := by rw [bar, outer_apply, ex_eq', ex_of_le le_sup_right]
  have c : bar 𝐉 (a - (3 • z + 2 • w)) a = ex ((𝐍).1 a) ((𝐉).1 a) := by
    rw [bar, outer_apply, ex_eq', ex_eq' (_ ⊔ _) ((𝐉).1 a), sup_assoc, sup_of_le_right (le_inner U a)]
  rw [ex_of_le (le_outer U a)] at b
  rw [row, ex_of_le le_top] at r
  change ex ⊤ ((𝐉).1 a ⊔ (𝐍).1 a) ≤ _ ∧ ex ((𝐉).1 a ⊓ (𝐍).1 a) _ ≤ _
  rw [ex_of_le le_top, ex_of_le (le_inf (le_inner U a) (le_outer U a)), sup_comm, inf_comm]
  constructor <;> linarith [ex_eq ((𝐍).1 a) ((𝐉).1 a), ex_eq' ((𝐍).1 a) ((𝐉).1 a)]

end Splits

end FormsAsCovers.Summit.Prime.Split
