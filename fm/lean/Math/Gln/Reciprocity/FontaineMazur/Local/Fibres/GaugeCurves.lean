import Gln.Reciprocity.FontaineMazur.Local.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Defs

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {E : Bundle Λ}

namespace Gauge

variable (g : Gauge K)

structure IsDivisor (D : Pt K → ℝ) : Prop where
  nonneg : 0 ≤ D
  hasCompactSupport : HasCompactSupport D
  lipschitz : ∃ A, g.Lipschitz A D

def Doubling (M : ℝ) : Prop :=
  ∀ r, 0 < r → r ≤ 1 / 2 → volume.real (g.ball 1 (2 * r)) ≤ M * volume.real (g.ball 1 r)

structure Form where
  toFun : (Pt K → ℝ) → Pt K → ℝ
  map_add' : ∀ {D D'}, g.IsDivisor D → g.IsDivisor D' → ∀ x, toFun (D + D') x = toFun D x + toFun D' x
  map_smul' : ∀ {D}, g.IsDivisor D → ∀ {a : ℝ}, 0 ≤ a → ∀ x, toFun (a • D) x = a * toFun D x
  continuous' : ∀ {D}, g.IsDivisor D → Continuous (toFun D)
  congr' : ∀ {D}, g.IsDivisor D → ∀ {x y}, g.dist x y = 0 → toFun D x = toFun D y
  map_base' : ∀ {D}, Weil.IsTest D → 0 ≤ D → ∀ x, toFun (base D) x = Weil.pairing D x.u

instance : CoeFun g.Form fun _ => (Pt K → ℝ) → Pt K → ℝ := ⟨Form.toFun⟩

variable {g} in
def Form.ConductorLE (Q : g.Form) (M : ℝ) : Prop :=
  ∀ {D}, g.IsDivisor D → D ≤ 1 → g.Lipschitz 1 D → ∀ x, -(M * x.freq) ≤ Q D x

end Gauge

namespace Sites

variable (T : Sites K Λ) {g : Gauge K}

def weight (D : Pt K → ℝ) (X : Pt K) (v : T.Place) : ℝ := D ((T.frob v)⁻¹ * X) / T.prime v

structure IsCurve (bad : Finset ℕ) (Q : g.Form) (d : ℝ) (S : (Pt K → ℝ) → E.Sub) : Prop where
  pos : 0 < d
  dim_eq : E.dim = 1
  map_sup : ∀ {D D'}, g.IsDivisor D → g.IsDivisor D' → S (D ⊔ D') = S D ⊓ S D'
  val_eq : ∀ {D}, g.IsDivisor D → d * val (S D) = max (d - ∫ x, D x) 0
  fermat : ∀ {p : ℕ} {j : ℤ} {δ : ℝ} {A : Set T.Place} {L D D'}, p.Prime → p ∉ bad → j ≠ 0 → 0 < δ →
    MeasurableSet A → g.IsDivisor L → g.IsDivisor D → g.IsDivisor D' → Admissible d (L + D') →
    (∀ v ∈ A, T.prime v = p ∧ Dominates (T.frob v ^ j) δ D D') →
    (S (L + D)).red (δ • T.depth A) ≤ (S (L + D')).red (δ • T.depth A)
  slopesLE : ∀ {L D} {a : ℝ}, g.IsDivisor L → g.IsDivisor D → Admissible d (L + D) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → d * x.freq - (Q L x + t * Q D x) ≤ a) →
    SlopesLE Bundle.Sub.deg (S (L + D)) (S L) a
  le_deg : ∀ {L D} {a : ℝ}, g.IsDivisor L → g.IsDivisor D → Admissible d (L + D) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → a ≤ d * x.freq - (Q L x + t * Q D x)) →
    a * ∫ x, D x ≤ d * ((S L).deg - (S (L + D)).deg)
  deg_base : ∀ {N}, Weil.IsTest N → 0 ≤ N → Weil.deg N < d →
    d * (S (base N)).deg = -((d - Weil.deg N) * Weil.wt N + Weil.Q N)
  slopesLE_base : ∀ {N}, Weil.IsTest N → 0 ≤ N → Weil.deg N < d →
    SlopesLE Bundle.Sub.deg ⊥ (S (base N)) (-Weil.wt N)

structure Curves (G : Ground Λ) (g : Gauge K) where
  bad : Finset ℕ
  form : g.Form
  curve : ℝ → (Pt K → ℝ) → G.Sub
  isCurve : ∀ {d}, 0 < d → T.IsCurve bad form d (curve d)
  equidistributed : ∀ {D}, g.IsDivisor D → Tendsto (fun u => ∫ v, T.weight D (.central u) v) atTop (𝓝 (∫ x, D x))

variable {T} in
structure Curves.BoundedBy {G : Ground Λ} (C : T.Curves G g) (M : ℝ) : Prop where
  two_le : 2 ≤ M
  bad_le : ∀ p ∈ C.bad, (p : ℝ) ≤ M
  doubling : g.Doubling M
  conductor : C.form.ConductorLE M

end Sites

end FontaineMazurTheory.Local
