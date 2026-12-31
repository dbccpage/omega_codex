import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Main
import Gln.GaussianModel.AllRanks.ShtukaField.FarValues

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss
open GaussianFoundations hiding Spot
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C R η : ℝ}

def val (X : (Sht (matrices L) n).Sub ι) : FarPoint n → L.Sub ι := (Sht.exists_values X).choose

theorem hasValues_val (X : (Sht (matrices L) n).Sub ι) : Sht.HasValues X (val X) := (Sht.exists_values X).choose_spec.1

def IsWide (P : (σ → Qbar) → Prop) : Prop := ∀ x, P x → ∀ d, ∀ᶠ c : Qbar in cofinite, P (x + c • d)

variable (σ) in
def general : Filter (σ → Qbar) where
  sets := {s | ∃ P, IsWide P ∧ (∃ x, P x) ∧ ∀ x, P x → x ∈ s}
  univ_sets := ⟨fun _ => True, by simp [IsWide], ⟨0, trivial⟩, by simp⟩
  sets_of_superset := fun ⟨P, o, e, h⟩ l => ⟨P, o, e, fun x a => l (h x a)⟩
  inter_sets := fun ⟨P, o, ⟨x, a⟩, h⟩ ⟨P', o', ⟨y, b⟩, h'⟩ => by
    obtain ⟨c, u, w⟩ := ((o x a (y - x)).and ((sub_left_injective (b := 1)).tendsto_cofinite.eventually (o' y b (y - x)))).exists
    exact ⟨fun x => P x ∧ P' x, fun x a d => (o x a.1 d).and (o' x a.2 d), ⟨_, u, by convert w using 1; module⟩, fun x => And.imp (h x) (h' x)⟩

def shift {p : ℕ} (Λ : Lifts p σ η) (h : σ → ℤ) : Lifts p σ η :=
  { Λ with h i := Λ.h i + h, near f a b m := by simpa only [add_right_comm] using Λ.near (fun x => f (x + h)) a b fun _ _ => m _ _ }

abbrev relax {p : ℕ} (Λ : Lifts p σ η) {δ : ℝ} (l : η ≤ δ) : Lifts p σ δ := { Λ with near f a b m := (Λ.near f a b m).trans l }

variable (L σ β γ C R) in
structure Batch where
  S : Gauss.Stage (matrices L) n σ β γ C R
  η : ℝ
  Λ : Lifts S.p σ η
  v : Spot (matrices L) S.p

namespace Batch
variable (b : Batch L σ β γ C R)

abbrev Dir : Type := b.S.grid.P × b.Λ.H

def left (ω : b.Dir) : FarPoint n := b.S.Y.point (b.S.left b.v b.Λ ω.1 ω.2)

def scale : ℝ := ((b.S.p : ℕ) ^ b.v.level * b.S.Y.scale).log

def value (f : FarPoint n → L.Sub ι) (ω : b.Dir) : L.Sub ι := frob L b.scale (f (b.left ω))

end Batch

variable (L σ β γ C R) in
open Classical in
def stages : Filter (Gauss.Stage (matrices L) n σ β γ C R) := comap (·.X) (map Nat.cast (hyperfilter ℕ).toFilter) ⊓ comap (fun S => (S.p : ℕ) / S.X ^ n) atTop ⊓
  ⨅ d : GenericityCondition L n, comap (fun S => 𝔼 x, if (S.Y.centre x).Meets d then (0 : ℝ) else 1) (𝓝 0)

def residuePlaces (S : Gauss.Stage (matrices L) n σ β γ C R) : Ultrafilter (Spot (matrices L) S.p) := @Ultrafilter.of _ _ S.valued.choose_spec.1

variable (L σ β γ C R) in
def batchFilter : Filter (Batch L σ β γ C R) := (stages L σ β γ C R).bind fun S => (atTop : Filter ℕ).bind fun k => (comap (fun (h : σ → ℤ) j => (h j : Qbar)) (general σ)).bind fun h =>
  map (Batch.mk S _ (shift (nonempty_lifts (Nat.one_div_pos_of_nat (n := k))).some h)) (residuePlaces S).toFilter

end FormsAsCovers.Blur.Thick.Lines
