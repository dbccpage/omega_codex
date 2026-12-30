import Gln.GaussianModel.RankTwo.Points.Grid.TwoVariablePolynomials
import Gln.GaussianModel.RankTwo.Points.Grid.Defs

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Planes Filter
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Λ Λ' : Levels W)

abbrev base : Base := ⟨F.I × τ, F.𝒰.bind fun i => τ.𝒰.map (i, ·), (F.p ·.1), (τ.N ·.2), fun _ m => univ_mem' (f := (F.𝒰 : Filter F.I)) fun _ => τ.tendsto_N m⟩

structure Frames (M : ℕ) extends Pair F.K (base F) Λ.sites Λ'.sites M where
  level_fst (j) : a.ℓ j = F.p j.1
  level_snd (j) : b.ℓ j = 1
  hasSquare : both.HasSquare
  zeros_fst (c : ∀ i, LocalRingAtPrime (F.p i)) (n) : fst.zeros (c ·.1) n = zeros F Λ (fun i => F.p i * M) (fun i => LocalRingAtPrime.toQbar _ (c i)) n
  zeros_snd (c : ∀ i, LocalRingAtPrime (F.p i)) (n) : snd.zeros (c ·.1) n = zeros F Λ' (fun _ => M) (fun i => LocalRingAtPrime.toQbar _ (c i)) n
  polys_fst {v} : 0 ≤ v → fst.polys v = polys F Λ (fun i => F.p i * M) v
  polys_snd {v} : 0 ≤ v → snd.polys v = polys F Λ' (fun _ => M) v

end RankTwoForms.Points.Grid
