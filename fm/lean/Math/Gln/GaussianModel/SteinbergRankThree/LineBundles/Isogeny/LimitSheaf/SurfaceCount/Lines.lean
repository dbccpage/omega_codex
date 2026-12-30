import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.MixtureChain
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Planes
open Finset Matrix
open scoped UpperHalfPlane

inductive Kind | row | col | diag deriving DecidableEq

instance : Fintype Kind := ⟨{.row, .col, .diag}, by rintro ⟨⟩ <;> simp⟩

variable {G : Type} [CommRing G] {κ κ' : Kind} {b b' : ℂ} {w : ℂ × ℂ}

theorem sum_kind {G : Type} [AddCommMonoid G] (F : Kind → G) : ∑ κ, F κ = F .row + F .col + F .diag := by
  simp [show (univ : Finset Kind) = {.row, .col, .diag} from rfl, add_assoc]

@[simp] def three {X : Type} (r c d : X) : Kind → X | .row => r | .col => c | .diag => d

def pt (κ : Kind) (b y : ℂ) : ℂ × ℂ := three (y, b) (b, y) (y + b, y) κ

def offset (κ : Kind) (w : ℂ × ℂ) : ℂ := three w.2 w.1 (w.1 - w.2) κ

def cross (κ : Kind) (b : G) (κ' : Kind) (b' : G) : G := three (three 0 b' (b + b') κ') (three b' 0 (b - b') κ') (three b' (b' - b) 0 κ') κ

theorem offset_cross (n : κ' ≠ κ) : offset κ' (pt κ b (cross κ b κ' b')) = b' := by cases κ <;> cases κ' <;> simp_all [offset, pt, cross]

theorem exists_pt (h : offset κ w = b) : ∃ y, pt κ b y = w := ⟨three w.1 w.2 w.2 κ, by cases κ <;> simp [← h, offset, pt]⟩

abbrev Twist := (Kind → ℤ) × ℂ × ℂ

def deg (κ : Kind) (n : Kind → G) : G := three (n .col + n .diag) (n .row + n .diag) (n .col + n .row) κ

def vol (n : Kind → G) : G := n .row * n .col + n .row * n .diag + n .col * n .diag

def tw (κ : Kind) (b : ℂ) : Twist →+ ℂ :=
  .mk' (fun A => three (A.2.1 - A.1 .diag * b) (A.2.2 - A.1 .diag * b) (A.2.1 + A.1 .col * b + A.2.2) κ) fun _ _ => by cases κ <;> simp <;> ring

theorem deg_add (m n : Kind → G) : deg κ (m + n) = deg κ m + deg κ n := by cases κ <;> simp [deg] <;> ring

@[simp] theorem deg_zero : deg κ (0 : Kind → G) = 0 := by cases κ <;> simp [deg]

def ofLine (κ : Kind) (b : ℂ) : Twist := (Pi.single κ 1, three 0 (-b) (-b) κ, three (-b) 0 b κ)

variable {τ : Bool → ℍ} {ι : Type} (q : Pair ι) (x : Bool → ι → ℂ) {A B : Twist}

def Valid (κ : Kind) : Prop := κ = .diag → q.f = q.f'

@[simp] theorem valid_row : Valid q .row := nofun
@[simp] theorem valid_col : Valid q .col := nofun
@[simp] theorem valid_diag : Valid q .diag ↔ q.f = q.f' := by simp [Valid]

def flavour : Kind → Bool := three q.f q.f' q.f

def dir : Kind → ι → ℤ := three q.s q.t (q.s + q.t)

def place (w : ℂ × ℂ) : Bool → ι → ℂ := x + along q.f q.s w.1 + along q.f' q.t w.2

def base (κ : Kind) (b : ℂ) : Bool → ι → ℂ := x + three (along q.f' q.t b) (along q.f q.s b) (along q.f q.s b) κ

variable (τ) in
def sections (A : Twist) : Submodule ℂ (ℂ × ℂ → ℂ) where
  carrier := {g | ∀ κ, Valid q κ → ∀ b, (fun y => g (pt κ b y)) ∈ Sec (τ (flavour q κ)) (deg κ A.1) (tw κ b A)}
  zero_mem' _ _ _ := zero_mem _
  add_mem' h k κ v b := add_mem (h κ v b) (k κ v b)
  smul_mem' r _ h κ v b := Submodule.smul_mem _ r (h κ v b)

variable (τ) in
def equation (κ : Kind) (b : ℂ) (w : ℂ × ℂ) : ℂ := sigma (τ (three q.f' q.f q.f κ)) (offset κ w - b)

variable {q x}

theorem base_add (v : Valid q κ) (b y) : base q x κ b + along (flavour q κ) (dir q κ) y = place q x (pt κ b y) := by
  cases κ
  · exact add_right_comm ..
  · rfl
  · ext f i; by_cases e : f = q.f <;> simp [base, place, pt, flavour, dir, along, ← v rfl, e]; ring

theorem equation_mem (v : Valid q κ') (b' : ℂ) : equation τ q κ' b' ∈ sections τ q (ofLine κ' b') := by
  intro κ u b
  by_cases e : κ' = κ
  · subst e; cases κ' <;> simpa [equation, offset, pt, deg, tw, ofLine] using Sec.const _
  convert sigma_affine_mem (τ (flavour q κ)) (if κ = .col ∧ κ' = .diag then -1 else 1) (offset κ' (pt κ b 0) - b') using 2 <;>
    cases κ <;> cases κ' <;> simp_all [equation, offset, pt, deg, tw, ofLine, flavour] <;> ring_nf

theorem prod_mem_sections {J : Type} (s : Finset J) {A : J → Twist} {g : J → ℂ × ℂ → ℂ} (h : ∀ j, g j ∈ sections τ q (A j)) :
    (fun w => ∏ j ∈ s, g j w) ∈ sections τ q (∑ j ∈ s, A j) := fun κ v b =>
  Sec.cast (Sec.prod s fun j _ => h j κ v b) (by cases κ <;> simp [deg, Prod.fst_sum, sum_add_distrib]) (map_sum ..).symm

theorem int_mul_mem {P : Submodule ℚ ℂ} (n : ℤ) (h : b ∈ P) : n * b ∈ P := by simpa using zsmul_mem h n

theorem over_add {P : Submodule ℚ ℂ} (h : Over P x) (m : b ∈ P) (f s) : Over P (x + along f s b) := fun f' i =>
  add_mem (h f' i) (by by_cases e : f' = f <;> simp [along, e, int_mul_mem _ m])

theorem over_base {P : Submodule ℚ ℂ} (h : Over P x) (m : b ∈ P) : Over P (base q x κ b) := by cases κ <;> exact over_add h m _ _

theorem over_place {P : Submodule ℚ ℂ} (h : Over P x) (m : w.1 ∈ P) (n : w.2 ∈ P) : Over P (place q x w) := over_add (over_add h m _ _) n _ _

variable [Fintype ι] (q x)

def coef (g : Bool → (ι → ℤ) → (ι → ℤ) → G) : Kind → G :=
  let h := if q.f = q.f' then g q.f q.s q.t else 0
  three (g q.f' q.t q.t + h) (g q.f q.s q.s + h) (-h)

def ofBundle (L : Bundle τ ι) : Twist :=
  (coef q fun f s t => s ⬝ᵥ L.M f *ᵥ t, lineTwist (L.M q.f) (L.c q.f) (x q.f) q.s, lineTwist (L.M q.f') (L.c q.f') (x q.f') q.t)

variable {q} (L : Bundle τ ι)

theorem bundle_symm (f) (s t : ι → ℤ) : t ⬝ᵥ L.M f *ᵥ s = s ⬝ᵥ L.M f *ᵥ t := by
  rw [dotProduct_mulVec, ← mulVec_transpose, (L.symm f).eq, dotProduct_comm]

theorem deg_ofBundle (v : Valid q κ) : dir q κ ⬝ᵥ L.M (flavour q κ) *ᵥ dir q κ = deg κ (ofBundle q x L).1 := by
  cases κ <;> simp_all [deg, ofBundle, coef, dir, flavour, mulVec_add]
  rw [bundle_symm L _ q.s q.t]; ring

theorem tw_ofBundle (v : Valid q κ) (b) :
    lineTwist (L.M (flavour q κ)) (L.c (flavour q κ)) (base q x κ b (flavour q κ)) (dir q κ) = tw κ b (ofBundle q x L) := by
  obtain ⟨f, f', s, t⟩ := q
  obtain rfl | n := eq_or_ne f f'
  · cases κ <;> simp [tw, ofBundle, coef, dir, flavour, base, along, lineTwist_shift, lineTwist_add, bundle_symm L _ s t]; ring
  · cases κ <;> simp [tw, ofBundle, coef, dir, flavour, base, along, n, n.symm] at v ⊢

theorem automorphic_bundle (v : Valid q κ) (b) :
    Automorphic (τ (flavour q κ)) (deg κ (ofBundle q x L).1) (tw κ b (ofBundle q x L)) fun y => L.θ (place q x (pt κ b y)) := by
  simpa only [base_add v, deg_ofBundle x L v, tw_ofBundle x L v] using L.automorphic (flavour q κ) (base q x κ b) (dir q κ)
