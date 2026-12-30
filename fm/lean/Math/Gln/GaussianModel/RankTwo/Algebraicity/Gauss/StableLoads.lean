import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.LinearFormulas
import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Main

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {F A : Ground} {Λ ε : ℝ} {a : Fin 2 → ℝ} {X X' : Sys (Fun F.k)} {Y Y' : (Fun A.k).Sub Unit}

abbrev lift (f : F.Hom A) (X : Sys (Fun F.k)) : Sys (Fun A.k) := Fun.sys f.emb.toPoint X

def change (f : F.Hom A) : Change F.S.V A.S.V := f.change.choose

theorem lift_eq (f : F.Hom A) (X) : lift f X = X.map ((Fun.map f.emb).toPartialFieldEmb ⊤).toPPoint := by
  have (Y : (Fun F.k).Sub Unit) : Fun.point f.emb.toPoint Y = Fun.map f.emb Y := by obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y; simp
  exact congrArg₂ sys (this _) (this _)

@[simp] theorem change_sys (f : F.Hom A) : (change f).sys = lift f := by
  ext; rw [Change.sys, change, f.change.choose_spec, lift_eq]; rfl

@[simp] theorem lift_sys (f : F.Hom A) (N B) : lift f (sys N B) = sys (Fun.map f.emb N) (Fun.map f.emb B) := (lift_eq ..).trans (Sys.map_sys _ (by simp) (by simp))

theorem lift_mul (f : F.Hom A) (x : X.Over F.S.V.const F.S.V.field) (y : X'.Over F.S.V.const F.S.V.field) : lift f (X * X') = lift f X * lift f X' :=
  Sys.map_mul _ le_top x.top y.top

theorem lift_pow (f : F.Hom A) (x : X.Over F.S.V.const F.S.V.field) (m : ℕ) : lift f (X ^ m) = lift f X ^ m := Sys.map_pow _ le_top x.top m

theorem over_lift (f : F.Hom A) (x : X.Over F.S.V.const F.S.V.field) : (lift f X).Over A.S.V.const A.S.V.field :=
  change_sys f ▸ x.map _ F.S.V.le (fun _ => (change f).const) fun _ => (change f).field

@[simp] theorem excess_top_left (Y : (Fun A.k).Sub Unit) : exc ⊤ Y = 1 - rk Y := by simp [exc]

theorem over_quot (y : A.S.V.field Y) (p : rk Y < 1) : (sys ⊤ Y).Over A.S.V.const A.S.V.field := Sys.over_sys.2 ⟨Class.top _, y, by simpa⟩

theorem exists_copy (x : X.Over F.S.V.const F.S.V.field) {U : Set Site} (u : U.Countable) :
    ∃ (N B : _) (P : Set Site), P.Countable ∧ Disjoint U P ∧ On P N ∧ On P B ∧ F.S.V.field B ∧ 0 < exc (Fun.const F.k N) B ∧ sys (Fun.const F.k N) B = X := by
  obtain ⟨N, B, P, p, d, n, b, rfl⟩ := X.exists_off u
  obtain ⟨c, f, e⟩ := Sys.over_sys.1 x
  obtain ⟨N, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 (F.S.const_eq ▸ c)
  exact ⟨N, B, P, p, d, (SitedFieldEmbedding.on_iff _).1 n, b, f, e, rfl⟩

theorem abs_load_sub_le {T : Sys (Fun A.k)} (t : T.Over A.S.V.const A.S.V.field) (l : 0 ≤ Λ) (Y Y') : |load T Λ Y - load T Λ Y'| ≤ Λ * dist Y Y' := by
  obtain ⟨U, u, y, y'⟩ := Sys.exists_sites Y Y'
  obtain ⟨N, B, P, -, d, n, b, -, p, rfl⟩ := exists_copy t u
  replace y : On Pᶜ Y := by sites
  replace y' : On Pᶜ Y' := by sites
  have e {Y} := excess_inf_sup_of_on_compl₂ (A' := Y) ((Fun.const _).on n) b (Class.top _)
  simp only [inf_top_eq, excess_top_left] at e
  have k {Y Y'} (y : On Pᶜ Y) (y' : On Pᶜ Y') : load (sys (Fun.const _ N) B) Λ Y - load (sys (Fun.const _ N) B) Λ Y' ≤ Λ * dist Y Y' := by
    rw [load_sys n b y l, load_sys n b y' l, ← sub_div, div_le_iff₀ p, dist_comm]
    have h := unnormalisedHull_le_add_inf ((Fun.const _).range_self N) l (B ⊔ Y) (B ⊔ (Y' ⊔ Y))
    have i := Hulls.excess_inf_eq_add₂ (Fun.const _ N) (B ⊔ (Y' ⊔ Y)) (B ⊔ Y)
    rw [inf_eq_right.2 (sup_le_sup_left le_sup_right _), e y, e (Class.sup _ y' y)] at i
    have j := unnormalisedHull_mono (k := (Fun.const _).range) (N := Fun.const _ N) l le_rfl le_rfl (sup_le_sup_left (le_sup_left (a := Y') (b := Y)) B)
    have d : rk (Y' ⊔ Y) - rk Y ≤ _ := excess_le_dist₂ Y' Y
    linear_combination h + j - Λ * i + Λ * exc (Fun.const _ N) B * d
  exact abs_sub_le_iff.2 ⟨k y y', dist_comm Y Y' ▸ k y' y⟩

def stable (f : F.Hom A) (X : Sys (Fun F.k)) (a : Fin 2 → ℝ) (Λ : ℝ) (Y : (Fun A.k).Sub Unit) : ℝ := (1 - rk Y) * A.S.V.hull (lift f X * sys ⊤ Y) a Λ

theorem abs_load_sub_stable {f : F.Hom A} {T κ} (e : 0 ≤ ε)
    (h : rk Y < 1 → |(T * (lift f X * sys ⊤ Y)).hull A.S.V.const (Λ * κ) / κ - A.S.V.hull (lift f X * sys ⊤ Y) a Λ| ≤ ε) :
    |load (T * lift f X) (Λ * κ) Y / κ - stable f X a Λ Y| ≤ ε := by
  rw [load, stable, mul_div_assoc, ← mul_sub, abs_mul, mul_assoc, ← A.S.const_eq]
  obtain z | z := (rk_le_one Y).eq_or_lt
  · simpa [z]
  · exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by simp⟩)).trans (h z)

theorem stable_le_add (f : F.Hom A) (x : X.Over F.S.V.const F.S.V.field) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) (y : A.S.V.field Y) (y' : A.S.V.field Y') :
    stable f X a Λ Y ≤ stable f X a Λ Y' + Λ * dist Y Y' := le_of_forall_pos_le_add fun ε e => by
  classical
  obtain ⟨V, κ, v, k, h⟩ := A.S.V.exists_pad {(lift f X * sys ⊤ Y, Λ), (lift f X * sys ⊤ Y', Λ)} p (half_pos e)
  have u := abs_load_sub_stable (f := f) (X := X) (Y := Y) (half_pos e).le fun r => h (_, Λ) (by simp) ((over_lift f x).mul (over_quot y r)) l
  have u' := abs_load_sub_stable (f := f) (X := X) (Y := Y') (half_pos e).le fun r => h (_, Λ) (by simp) ((over_lift f x).mul (over_quot y' r)) l
  have := div_le_div_of_nonneg_right (le_of_abs_le (abs_load_sub_le ((Sys.Over.prod (s := .univ) fun i _ => v.over i).mul (over_lift f x)) (mul_nonneg l k.le) Y Y')) k.le
  rw [sub_div, mul_right_comm Λ κ, mul_div_cancel_right₀ _ k.ne'] at this
  linarith [(abs_le.1 u).1, (abs_le.1 u').2]

theorem choose_ground {l : Filter ℕ} [l.NeBot] {β : Ground → Type} {p : ℕ → ∀ A, F.Hom A → β A → Prop} (h : ∀ᶠ n in l, ∃ A f b, p n A f b) :
    ∃ (A : ℕ → Ground) (f : ∀ n, F.Hom (A n)) (b : ∀ n, β (A n)), ∀ᶠ n in l, p n (A n) (f n) (b n) :=
  have ⟨_, h⟩ := Eventually.choice (r := fun n (q : Σ A, F.Hom A × β A) => p n q.1 q.2.1 q.2.2) (h.mono fun _ ⟨A, f, b, h⟩ => ⟨⟨A, f, b⟩, h⟩)
  ⟨_, _, _, h⟩

@[simps] def family (A : ℕ → Ground) : Varieties (fun n => Fun (A n).k) (Fin 2) := { 𝒰 := hyperfilter ℕ, term n := (A n).S.V, unit _ := 1, unit_pos _ := one_pos }

def changes {A : ℕ → Ground} (f : ∀ n, F.Hom (A n)) : Changes F.S.V.family (family A) := { term n := change (f n) }

@[simp] theorem changes_sys {A : ℕ → Ground} (f : ∀ n, F.Hom (A n)) (X) : (changes f).sys X = fun n => lift (f n) (X n) := funext fun n => congrFun (change_sys (f n)) _

end RankTwoForms.Algebraicity₂.Gauss
