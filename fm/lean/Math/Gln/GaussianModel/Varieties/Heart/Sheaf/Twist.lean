import Gln.GaussianModel.Varieties.Jets.ShortExact
import Gln.GaussianModel.Varieties.Jets.Taylor
import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.Existence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large GaussianCohomology GaussianCohomology.Cut Jets
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra Qbar R] (n : ℕ) [NeZero n]

variable (X) in
abbrev polar : Polar X S.width := ⟨e.axes (S.units n), e.polarises (S.units_pos (NeZero.pos n))⟩

def Within (B : ℕ) (g : X.G) : Prop := ∀ i, |e.degree.symm g i| ≤ B * (S.units n i : ℕ)

variable (X R) in
abbrev push : Cx X R ⥤ (space S.width).Large R := (polar X n).toLarge R ⋙ (polar X n).axes.toSpace.push R

def pushTwist (a : ℤ) (E : Cx X R) : (push X R n).obj ((Cx.twist X R (a • (polar X n).deg)).obj E) ≅ ((space _).twist R a).obj ((push X R n).obj E) :=
  ((polar X n).axes.toSpace.push R).mapIso (((polar X n).toLargeTwist R _).app E) ≪≫ ((polar X n).axes.toSpace.pushTwist R a _ rfl).app _

theorem cohomologyLength_push₃ (E : Cx X R) (a j) : ((push X R n).obj E).hl a j = E.hl (a • (polar X n).deg) j := (Axes.Hom.cohomologyLength_push₂ ..).trans (Polar.cohomologyDim_toLarge ..)

variable (X R)
include e

theorem exists_spread (B : ℕ) : ∃ C M : ℕ, ∀ (n) [NeZero n] (g), Within n B g → ∀ (ρ : ℕ → RankFn ((space S.width).Large R)) (ε : ℤˣ), Steps ρ ε → ∀ E c,
    (∀ k, ∀ a : ℤ, |a| ≤ M → (ρ k).rk (𝟙 (((space _).twist R a).obj ((push X R n).obj E))) ≤ c) → (ρ 0).rk (𝟙 ((push X R n).obj ((Cx.twist X R g).obj E))) ≤ C * c := by
  obtain ⟨C, M, h⟩ := (space S.width).exists_rk_le (2 * B)
  refine ⟨C, M + B, fun n _ g w ρ ε steps E c z => ?_⟩
  have iso (τ : RankFn ((space S.width).Large R)) {A B} (i : A ≅ B) : τ.rk (𝟙 A) ≤ τ.rk (𝟙 B) := i.hom_inv_id ▸ τ.le_mid ..
  refine (iso _ (((polar X n).axes.toSpace.push R).mapIso (((polar X n).toLargeTwist R g).app E))).trans (h R ρ ε steps _ _ fun i => spread_le.2 fun k m _ _ => ?_)
  let v i := (B * (S.units n i : ℕ) - e.degree.symm g i).toNat
  replace w i := abs_le.1 (w i)
  have mem : mon e (S.axis i) v ∈ X.deg (-g + (B : ℤ) • e.unit (S.units n)) := by
    convert mon_mem e _ v using 2
    exact e.degree.symm.injective (funext fun i => by have := w i; simp [Embedded.unit, v] at this ⊢; omega)
  refine ((polar X n).axes.rk_times_push_le (d := 1) (c := fun _ => mon e (S.axis i) ((2 * B) • S.units n - v)) _ (fun _ => mem)
    ((ρ k).comap ((space _).twist R (m • (space S.width).h)) (·.map _)) ?_).trans ?_
  · rw [Fin.sum_univ_one, smul_eq_mul, ← mon_add, tsub_add_cancel_of_le fun i => by have := w i; simp [v] at this ⊢; linarith, mon_smul, ← axes_val]; rfl
  rw [Fin.sum_univ_one]
  exact (congrArg (ρ k).rk (CategoryTheory.Functor.map_id ..)).trans_le ((iso _ (((space _).twistAdd R B _ (B + m) (by simp)).app _)).trans (z k _ (by grind)))

theorem exists_induction (B : ℕ) : ∃ M : ℕ, ∀ (n) [NeZero n] (g), Within n B g → ∀ (E) (ε : ℤˣ) (P : (space S.width).Large R → Prop),
    (∀ A B C, IsExt A B C → P A → P C → P B) → (∀ A B, Retract A B → P B → P A) → (∀ A, P A → P (A⟦(ε : ℤ)⟧)) →
    (∀ a : ℤ, |a| ≤ M → P (((space _).twist R a).obj ((push X R n).obj E))) → P ((push X R n).obj ((Cx.twist X R g).obj E)) := by
  obtain ⟨C, M, h⟩ := exists_spread X R B
  refine ⟨M, fun n _ g w E ε P ext ret sh z => ?_⟩
  let ρ := RankFn.factors ext (z 0 (by simp))
  obtain ⟨_, a, b, p, k⟩ : Factors P (𝟙 ((push X R n).obj ((Cx.twist X R g).obj E))) := by
    simpa [ρ] using h n g w (fun _ => ρ) ε (fun _ _ _ f => by
      have : Factors P f → Factors P (f⟦(ε : ℤ)⟧') := fun ⟨S, a, b, p, e⟩ => ⟨_, _, _, sh S p, e ▸ (Functor.map_comp ..).symm⟩
      by_cases k : Factors P f <;> simp [ρ, k, this]) E 0 fun _ a l => (ite_eq_left ⟨_, _, _, z a l, Category.id_comp _⟩).le
  exact ret _ _ ⟨a, b, k⟩ p

theorem exists_cohomologyLength_le (B : ℕ) : ∃ C M : ℕ, ∀ (n) [NeZero n] (g), Within n B g → ∀ (E : Cx X R) (b j : ℤ) (c),
    (∀ i ≥ j, ∀ a : ℤ, |a| ≤ M → E.hl ((b + a) • (polar X n).deg) i ≤ c) → E.hl (b • (polar X n).deg + g) j ≤ C * c := by
  refine (exists_spread X R B).imp fun C => .imp fun M h n _ g w E b j c z => ?_
  have := h n g w (fun k => (space _).rankFn R b (j + k)) 1 (fun k _ _ f => (hrank_shift f ..).le.trans (by simp [hrank, add_assoc])) E c fun k a l =>
    ((Axes.cohomologyLength_twist₂ ..).trans (cohomologyLength_push₃ ..)).trans_le (z _ (by simp) a l)
  simpa using (cohomologyLength_push₃ n _ b _).ge.trans this

end GaussianVarieties.Heart
