import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations.Degree
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations.BoundedParts

namespace SteinbergRankThree.Descent.Base.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

variable {G : HaarGroup} {A : Base G} {F : A.Over} {𝓕 : Family F.V} (t : Twist F 𝓕) {T : Frame A.Ω G A.P} {N B : ℕ → F.Ω.Sub Unit} {d : ℝ}

theorem thin_degree_jets (m : T ∈ A.v.frames) (b : ∀ n, F.v.const (N n) ∧ F.v.field (B n)) (o : ∀ n, On T.sitesᶜ (N n) ∧ On T.sitesᶜ (B n))
    (r : 𝓕.Rational fun n => sys (N n) (B n)) (l : F.H ⬝ 𝓕.proj (fun n => sys (N n) (B n)) + T.width < d) : ∃ᶠ ψ : Profile G in thin G,
    letI L n := F.ground.frame (t.frame n T); letI J n := sys (N n ⊓ (L n).space) (F.v.jets (L n) (𝓕.unit n • ψ) (B n))
    𝓕.Rational J ∧ F.H ⬝ 𝓕.proj J ≤ d :=
  Relations.thin_degree_jets (fun n => F.ground.mem (t.mem n m)) (fun n => (t.term_width m n).trans (mul_comm ..)) b (by simpa only [t.term_sites m]) r l

end SteinbergRankThree.Descent.Base.Twist
