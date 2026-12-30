import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.ShortCellSeries
import Gln.GaussianModel.RankTwo.SecondReduction.Series.BoundedFunctions
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Submodules
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Cells

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {a D D' : ℝ}

variable (Q) in
abbrev Cells.Stage := ℕ × Posn × ℝ × Q.Factor

variable (Q) in
def Cells.stages (S : Set Site) : Filter (Stage Q) := (hyperfilter ℕ : Filter ℕ).curry (.curry ⊤ (cells Q S))

theorem Cells.eventually_stages {P : Stage Q → Prop} : (∀ᶠ s in stages Q S, P s) ↔ ∀ᶠ n in hyperfilter ℕ, ∀ u, ∀ᶠ s in cells Q S, P (n, u, s) := Iff.rfl

namespace HugePrime
variable [Q.Crossings] (Φ : HugePrime Q W)

def limRed (D : ℝ) (A : ℕ → Φ.K.Mod ι) : (Φ.Star.Red D).Sub ι := fibMod D (ValuedProd.limMod Φ.pow A)

def Germ (S : Set Site) (V : (Φ.Star.Red D).Sub ι) (Z : Stage Q → L.Sub ι) : Prop :=
  ∃ A, Φ.limRed D A = V ∧ ∀ n u, Φ.Near S u D (A n) fun s => Z (n, u, s)

private theorem one : ∀ᶠ _ in (hyperfilter ℕ : Filter ℕ), (0 : ℝ) < 1 := .of_forall fun _ => one_pos

theorem limRed_lat (X : ℕ → Φ.K.Sub ι) : Φ.limRed D (fun n => lat (X n)) = redMod D (Φ.pow.lim X) := by
  rw [limRed, ValuedProd.limMod_lat _ one, fibMod_lat]

private theorem lim_ball (n : 0 ≤ a) : ValuedProd.limMod Φ.pow (fun _ => (ball a : Φ.K.Mod ι)) = ball a := by
  simpa using ValuedProd.limMod_ball (ι := ι) Φ.pow one n

variable {Φ} {V V' : (Φ.Star.Red D).Sub ι} {T : (Φ.Star.Red D).Sub κ} {Z Z' : Stage Q → L.Sub ι} {Y : Stage Q → L.Sub κ}

theorem germ_redMod_diag_baseSubspace {X : L.Sub ι} (o : On S X) : Φ.Germ S (redMod D (Φ.diag (Φ.old X))) fun s => X ⊔ (Φ.deep s.2.1 D s.2.2).pow ι :=
  ⟨_, Φ.limRed_lat _, fun _ u => near_baseSubspace o u D⟩

theorem germ_top : Φ.Germ S (⊤ : (Φ.Star.Red D).Sub ι) fun _ => ⊤ := by simpa using germ_redMod_diag_baseSubspace (Φ := Φ) (D := D) (ι := ι) (On S).top

theorem germ_ball (n : 0 ≤ a) (l : a ≤ D) : Φ.Germ S (fibMod D (ball a)) fun s => (Φ.deep s.2.1 a s.2.2).pow ι :=
  ⟨_, by rw [limRed, lim_ball Φ n], fun _ => near_ball n l⟩

theorem exists_germ {A : ℕ → Φ.K.Mod ι} (h : ∀ n u, ∃ R, Φ.Analytic S R ∧ R u = A n) (D) : ∃ Z, Φ.Germ S (Φ.limRed D A) Z := by
  choose R a e using h
  choose Z z using fun n u => (a n u).exists_near u D
  exact ⟨fun s => Z s.1 s.2.1 s.2.2, A, rfl, fun n u => e n u ▸ z n u⟩

namespace Germ
variable (z : Φ.Germ S V Z)
include z

theorem map (f : Mat ι κ) : Φ.Germ S (V.map f) fun s => (Z s).map f ⊔ (Φ.deep s.2.1 D s.2.2).pow κ := by
  obtain ⟨A, rfl, z⟩ := z
  exact ⟨_, by rw [limRed, ValuedProd.limMod_map _ one f (.of_forall fun n => (z n 0).le), fibMod_map f (by simp), limRed], fun n u => (z n u).map f⟩

theorem sup (z' : Φ.Germ S V' Z') : Φ.Germ S (V ⊔ V') fun s => Z s ⊔ Z' s := by
  obtain ⟨A, rfl, z⟩ := z; obtain ⟨B, rfl, z'⟩ := z'
  refine ⟨_, ?_, fun n u => (z n u).sup (z' n u)⟩
  rw [limRed, ValuedProd.limMod_sup _ one (.of_forall fun n => (z n 0).le) (.of_forall fun n => (z' n 0).le), fibMod_sup (by simp)]; rfl

variable (p : 0 < D)
include p

theorem shallower (q : 0 < D') (l : D' ≤ D) : Φ.Germ S (fibMod D' (raiseMod V)) fun s => Z s ⊔ (Φ.deep s.2.1 D' s.2.2).pow ι := by
  obtain ⟨A, rfl, z⟩ := z
  refine ⟨A, ?_, fun n u => (z n u).shallower q.le l⟩
  rw [limRed, limRed, raiseMod_fibMod _, fibMod_sup inf_le_right, (fibMod_eq_bot q).2 (inf_le_left.trans (ball_le_ball l))]; simp

theorem exists_inf_comap (y : Φ.Germ S T Y) (f : Mat ι κ) : ∃ Z, Φ.Germ S (V ⊓ T.comap f) Z := by
  obtain ⟨A, rfl, z⟩ := z; obtain ⟨B, rfl, y⟩ := y
  choose X x using fun n u => (z n u).exists_inf_comap (y n u) p.le f
  refine ⟨fun s => X s.1 s.2.1 s.2.2, _, ?_, x⟩
  have b {K : Lin} [Tensor K] [ValuedField K] (M : K.Mod κ) : ball D ≤ (M ⊔ ball D).comap f := (ball_le_comap f D).trans (by gcongr; exact le_sup_right)
  rw [limRed, ValuedProd.limMod_inf _ one (s := D) (by simp [b]), ValuedProd.limMod_comap _ one (s := D) f (by simp),
    ValuedProd.limMod_sup _ one (.of_forall fun n => (y n 0).le) (.of_forall fun _ => ball_le_ball p.le), lim_ball Φ p.le, ← inf_assoc, fibMod_inf_ball,
    inf_comm, fibMod_inf (b _), fibMod_comap f le_sup_right, fibMod_sup_ball _, inf_comm]; rfl

theorem tendsto_excess₂ (y : Φ.Germ S T Y) (f : Mat ι κ) :
    Tendsto (fun s => Φ.weight s.2.1 s.2.2 * exc ((Z s).map f) (Y s)) (stages Q S) (𝓝 (D * exc (V.map f) T)) := by
  obtain ⟨A, rfl, z⟩ := z; obtain ⟨B, rfl, y⟩ := y
  have t := ValuedProd.tendsto_len_limMod Φ.pow one (fun n => (A n).map f) B p
  simp only [mul_one, div_one, fun n => inf_eq_left.2 ((z n 0).map f).le] at t
  rw [limRed, limRed, ← fibMod_map f (by simp), ← ValuedProd.limMod_map _ one f (.of_forall fun n => (z n 0).le), excess_fibMod _ _, mul_div_cancel₀ _ p.ne',
    inf_eq_left.2 (by simp)]
  exact tendsto_nhds.2 fun U o m => eventually_stages.2 ((t.eventually (o.mem_nhds m)).mono fun n m u => (z n u).tendsto_excess₂ (y n u) p.le f (o.mem_nhds m))

end Germ

variable (Φ) in
def germs (S : Set Site) (p : 0 < D) : Class (Φ.Star.Red D) where
  Mem V := ∃ Z, Φ.Germ S V Z
  top := ⟨_, germ_top⟩
  inf := fun ⟨_, z⟩ ⟨_, y⟩ => by simpa using z.exists_inf_comap p y 1
  map := fun ⟨_, z⟩ => ⟨_, z.map _⟩
  comap := fun ⟨_, y⟩ => by simpa using germ_top.exists_inf_comap p y _

end HugePrime
end RankTwoForms.Integers
