import Gln.GaussianModel.Foundations.Lines.Flags

noncomputable section
namespace GaussianFoundations.Lines
open Filter Topology ENNReal NNReal

class LegData (Λ : outParam Type) (L : Type) where
  Free (i : Λ) : L → Prop
  excess (S : Set Λ) (X Y : L) : ℝ≥0∞

export LegData (Free excess)

variable {Λ N L : Type}

def Lies [LegData Λ L] (S : Set Λ) (X : L) : Prop := ∀ i ∉ S, Free i X

variable [CompleteLattice L]

abbrev rank [LegData Λ L] (S : Set Λ) (X : L) : ℝ≥0∞ := excess S X ⊥

class Legs (Λ : outParam Type) (L : Type) [CompleteLattice L] extends LegData Λ L where
  finite : Finite Λ
  elements : ∃ (M : Type) (_ : AddCommGroup M) (e : BoundedLatticeHom L (AddSubgroup M)), Function.Injective e
  inf_sSup {s : Set L} (X : L) : DirectedOn (· ≤ ·) s → X ⊓ sSup s = ⨆ Y ∈ s, X ⊓ Y
  free_sSup {i} {s : Set L} : (∀ X ∈ s, Free i X) → Free i (sSup s)
  free_sInf {i} {s : Set L} : (∀ X ∈ s, Free i X) → Free i (sInf s)
  union (i : Λ) : sSup {X : L | Lies {i} X ∧ excess {i} X ⊥ ≠ ∞} = ⊤
  excess_empty : excess ∅ (⊤ : L) ⊥ = 1
  excess_eq_zero {S} {X Y : L} : Lies S X → Lies S Y → (excess S X Y = 0 ↔ X ≤ Y)
  excess_sup {S} {X Y : L} : Lies S X → Lies S Y → excess S (X ⊔ Y) Y = excess S X Y
  excess_inf {S} {X Y : L} : Lies S X → Lies S Y → excess S X (X ⊓ Y) = excess S X Y
  excess_add {S} {X Y Z : L} : Lies S X → Lies S Y → Lies S Z → Y ≤ X → Z ≤ Y → excess S X Z = excess S X Y + excess S Y Z
  excess_sSup {S} {s : Set L} {Y : L} : (∀ X ∈ s, Lies S X) → Lies S Y → DirectedOn (· ≤ ·) s → excess S (sSup s) Y = ⨆ X ∈ s, excess S X Y
  excess_sInf {S} {s : Set L} {X : L} : Lies S X → (∀ Y ∈ s, Lies S Y) → DirectedOn (· ≥ ·) s → excess S X (sInf s) = ⨆ Y ∈ s, excess S X Y
  excess_mul {S T} {X Y X' Y' : L} : Disjoint S T → Lies S X → Lies S Y → Lies T X' → Lies T Y' →
    excess (S ∪ T) (X ⊓ X') (Y ⊔ Y') = excess S X Y * excess T X' Y'
  exists_span {R S} {X K : L} : Disjoint R S → Lies (R ∪ S) X → Lies S K → ∃ W, Lies R W ∧ X ≤ W ⊔ K ∧
    ∀ W₀ ≤ W, Lies R W₀ → excess R W₀ ⊥ ≠ ∞ → ∀ η : ℝ≥0, 0 < η → ∃ C : ℝ≥0, ∀ {T} {V Z : L}, Disjoint (R ∪ S) T → Lies T V →
      Lies (R ∪ T) Z → excess (R ∪ T) (W₀ ⊓ V) Z ≤ η * excess T V ⊥ + C * excess (R ∪ S ∪ T) (X ⊓ V) (Z ⊔ K)

variable (Λ L) in
structure Relabel [Legs Λ L] where
  leg : Equiv.Perm Λ
  map : L ≃o L
  free_iff {i X} : Free (leg i) (map X) ↔ Free i X
  excess_eq {S X Y} : Lies S X → Lies S Y → excess (leg '' S) (map X) (map Y) = excess S X Y
  fixed {X} : Lies {i | leg i = i} X → map X = X

def proj (C K X : L) : L := (X ⊔ K) ⊓ C

def total (u v : ℝ → L) (t : ℝ) : L := ⨆ s, u s ⊓ v (t - s)

def Box (D a b : ℝ → L) : Prop := ∀ u v, D (u + v) ≤ a u ⊔ b v

section
variable [Legs Λ L] {i j : Λ}

def span (S : Set Λ) (K X : L) : L := sInf {Z | Lies Sᶜ Z ∧ X ≤ Z ⊔ K}

structure IsGround (P : L → Prop) : Prop where
  sSup {s : Set L} : (∀ X ∈ s, P X) → P (sSup s)
  sInf {s : Set L} : (∀ X ∈ s, P X) → P (sInf s)
  span {S : Set Λ} {K X : L} : Lies S K → P K → P X → P (span S K X)

variable (L i) in
structure Graded where
  unit : ℝ
  (deg x : ℝ → L)
  unit_pos : 0 < unit
  mono : Monotone deg
  union : ⨆ t, deg t = ⊤
  flag_x : IsFlag x
  lies_deg (t) : Lies {i} (deg t)
  lies_x (a) : Lies {i} (x a)
  rank_piece (t) {a} : 0 ≤ a → rank {i} (deg t ⊓ x a) = .ofReal (unit * (t - a))

variable (L i) in
structure Tripod extends Graded L i where
  m : ℝ → L
  flag_m : IsFlag m
  lies_m (c) : Lies {i} (m c)
  rank_eq (t) {a c} : 0 ≤ a → 0 ≤ c → rank {i} (deg t ⊓ x a ⊓ m c) = .ofReal (unit * (t - a - c))

namespace Tripod
variable (T : Tripod L i) (T' : Tripod L j)

@[simps!] def flip : Tripod L i :=
  { T with
    x := T.m, m := T.x, flag_x := T.flag_m, flag_m := T.flag_x, lies_x := T.lies_m, lies_m := T.lies_x
    rank_piece := fun t a h => by simpa [T.flag_x.top] using T.rank_eq t le_rfl h
    rank_eq := fun t a c h h' => by rw [inf_right_comm, T.rank_eq t h' h, sub_right_comm] }

theorem _root_.GaussianFoundations.Lines.IsFlag.div {u : ℝ → L} (h : IsFlag u) {q : ℝ} (hq : 0 < q) : IsFlag fun c => u (c / q) :=
  ⟨fun _ _ l => h.anti (by gcongr), fun l => h.top (div_nonpos_of_nonpos_of_nonneg l hq.le)⟩

@[simps!] def rescale (q : ℝ) (hq : 0 < q) : Tripod L i where
  unit := T.unit / q
  deg t := T.deg (t / q)
  x c := T.x (c / q)
  m c := T.m (c / q)
  unit_pos := div_pos T.unit_pos hq
  mono _ _ l := T.mono (by gcongr)
  union := top_unique (T.union ▸ iSup_le fun t => le_iSup_of_le (t * q) (by rw [mul_div_cancel_right₀ _ hq.ne']))
  flag_x := T.flag_x.div hq
  flag_m := T.flag_m.div hq
  lies_deg _ := T.lies_deg _
  lies_x _ := T.lies_x _
  lies_m _ := T.lies_m _
  rank_piece t a h := by rw [T.rank_piece _ (by positivity)]; congr 1; ring
  rank_eq t a c h h' := by rw [T.rank_eq _ (by positivity) (by positivity)]; congr 1; ring

structure IsGraph (D : ℝ → L) : Prop where
  ne : i ≠ j
  flag : IsFlag D
  lies (c) : Lies {i, j} (D c)
  homogeneous {c} : 0 < c → Homogeneous (total T.deg T'.deg) (total T.x T'.x) (D c)
  density {c} (t) : 0 < c → rank {i, j} (D c ⊓ total T.deg T'.deg t) = .ofReal (T.unit * T'.unit * (max (t - c) 0 ^ 2 / 2))
  box : Box D T.m T'.m

def HasGraph : Prop := ∃ D, IsGraph T T' D

def Straight (D : ℝ → L) : Prop := ∀ c, 0 < c → Homogeneous (total T.deg T'.deg) (total T.m T'.m) (D c)

end Tripod
end

variable [Legs (N × Fin 8) L] {r r' : N}

variable (L r) in
structure Line where
  unit : ℝ
  tripod (k : Fin 8) : Tripod L (r, k)
  diag (k l : Fin 8) : ℝ → L
  unit_eq (k) : (tripod k).unit = unit
  isGraph {k l} : k ≠ l → (tripod k).IsGraph (tripod l) (diag k l)
  straight {k l} : k ≠ l → (tripod k).Straight (tripod l) (diag k l)
  copy (σ : Equiv.Perm (Fin 8)) : ∃ e : Relabel (N × Fin 8) L, (∀ k, e.leg (r, k) = (r, σ k)) ∧ (∀ i, i.1 ≠ r → e.leg i = i) ∧
    ∀ k t, e.map ((tripod k).deg t) = (tripod (σ k)).deg t ∧ e.map ((tripod k).x t) = (tripod (σ k)).x t ∧
      e.map ((tripod k).m t) = (tripod (σ k)).m t

namespace Line
variable (A : Line L r) (A' : Line L r')

@[ext] structure Point where
  step (k : Fin 8) : ℝ → L
  flag (k) : IsFlag (step k)
  lies (k c) : Lies {(r, k)} (step k c)
  corank (k) {c} : 0 ≤ c → excess {(r, k)} ⊤ (step k c) = .ofReal (A.unit * c)
  box {k l} : k ≠ l → Box (A.diag k l) (step k) (step l)

def rem (k l : Fin 8) (c : ℝ) (X : L) : L := proj ((A.tripod k).deg c) (A.diag k l c) X

class Closed : Prop where
  infinite : Infinite A.Point
  exists_point {k l} {𝔞 U : L} {c w} : k ≠ l → Lies {(r, l)} 𝔞 → 𝔞 ≠ ⊤ → (∀ c, 0 < c → A.rem k l c 𝔞 ≤ 𝔞) →
    Lies {(r, k)} U → U ≤ (A.tripod k).deg w → 0 < c → A.rem k l c U ≤ 𝔞 → ∃ z : A.Point, U ≤ z.step k c

attribute [instance] Closed.infinite

def Saturated : Prop := ∀ {k l}, k ≠ l → ∀ (a : ℕ → A.Point) (b : ℕ → A'.Point) (s : Set L), s.Countable →
  ∃ (a' : A.Point) (b' : A'.Point), ∀ Y ∈ s, ∀ w u v, Lies {(r, k), (r', l)} Y → Y ≤ (A.tripod k).deg w ⊓ (A'.tripod l).deg w →
    Tendsto (fun n => excess {(r, k), (r', l)} Y ((a n).step k u ⊔ (b n).step l v)) (hyperfilter ℕ)
      (𝓝 (excess {(r, k), (r', l)} Y (a'.step k u ⊔ b'.step l v)))

def HasGraph : Prop := ∀ {k l}, k ≠ l → (A.tripod k).HasGraph (A'.tripod l)

end Line
end GaussianFoundations.Lines
