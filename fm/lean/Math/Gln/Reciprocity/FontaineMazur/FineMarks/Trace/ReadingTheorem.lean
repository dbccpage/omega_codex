import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PlacesOverPrime
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingSeparatesNumbers
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.SheetPatterns
import Gln.Reciprocity.FontaineMazur.FineMarks.PureTraceLattice
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.Model

noncomputable section

open Finset Filter Real NumberField FontaineMazurTheory.Boxes FontaineMazurTheory.Registers FontaineMazurTheory.Monodromy
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Fine

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (bad : Finset ℕ) {Λ : DepthSpace} {G : Ground Λ} [Registers G]
  (V : Places Λ) {U : Subgroup Gal(Ω/ℚ)} {p : ℕ}

variable (Ω) in
def deepLevels : Filter (Subgroup Gal(Ω/ℚ)) where
  sets := {s | ∃ U, IsLevel bad U ∧ ∀ U', IsLevel bad U' → U' ≤ U → U' ∈ s}
  univ_sets := ⟨⊤, isLevel_top, by simp⟩
  sets_of_superset := fun ⟨U, l, h⟩ sub => ⟨U, l, fun U' l' le => sub (h U' l' le)⟩
  inter_sets := fun ⟨_, l, h⟩ ⟨_, l', h'⟩ => ⟨_, l.inf l', fun U k le => (le_inf_iff.1 le).imp (h U k) (h' U k)⟩

instance : (deepLevels Ω bad).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨U, l, h⟩ => ⟨U, h U l le_rfl⟩

theorem eventually_isLevel : ∀ᶠ U in deepLevels Ω bad, IsLevel bad U := ⟨⊤, isLevel_top, fun _ h _ => h⟩

variable (U p) in
abbrev Spot : Type := frobenii (Primes.ramified (fieldOf U)) (Primes.law (fieldOf U)) p

abbrev spotDepth (v : Spot U p) : Λ := V.galoisIn Ω (fieldOf U) p v.1

abbrev spotFrob (v : Spot U p) : Gal(Ω/ℚ) := liftFrob Ω p v.1

variable {B : Base} {W : FrobeniusSetting Gal(Ω/ℚ)} (T : Member B W) (w : InfinitePlace B.E)

def Member.normalised (p i : ℕ) (φ : Gal(Ω/ℚ)) : ℂ := B.emb (T.trace (φ ^ i)) w / (√p : ℝ) ^ (i * T.w)

structure Member.Reads (range : Filter ℝ) (e : ℝ) {t n : ℕ} (x : ℝ → G.points.Point (T.Reg n × B.Digits t))
    (l : ℝ → G.points.Point (T.Reg t × B.Digits t)) : Prop where
  vector : ∀ᶠ u in range, IsVectorUpTo e (B.shift t n) (x u)
  form : ∀ᶠ u in range, IsFormUpTo e (l u)
  pole : ∀ {p : ℕ}, p.Prime → p ∉ bad → ∀ θ > (0 : ℝ), ∀ᶠ u in range,
    vectorPole (G.pairingAt ((θ * exp u) • V.primes p)) (B.shift t n) (x u) ≤ e ∧
      formPole (G.pairingAt ((θ * exp u) • V.primes p)) (l u) ≤ e
  agrees : ∀ {p : ℕ}, p.Prime → p ∉ bad → ∀ i : ℕ, ∀ᶠ U in deepLevels Ω bad, ∀ᶠ u in range,
    ∑ v : Spot U p, size (spotDepth V v) * miss (G.pairingAt (exp u • spotDepth V v))
      ((B.shift t n).comp (T.rep t (spotFrob v ^ i)).toAddMonoidHom) (x (u + i * log p)) (l u)
      (seedMul B w t (T.normalised w p i (spotFrob v))) ≤ e * log p

variable {K : Type} [Group K] [CompactGroup K] (Cov : Set (K → ℝ → RealFiltration G.Sub))

def Member.HasSheets : Prop := ∀ δ > (0 : ℝ), ∃ᶠ t : ℕ in atTop, ∃ n ≥ t, ∃ (x : ℝ → Point G (T.Reg n × B.Digits t)) (l : _),
  T.Reads (G := G) bad V w ⊤ (δ * t) x l ∧ ∃ y ∈ Cov, ∀ u, dist (y 1 u) (x u).filt ≤ 1 / 5

variable {V} (F : Frobenius V.primes K)

def Usually (q : Filter ℕ) (ε : ℝ) (Q : ℕ → K → Gal(Ω/ℚ) → Prop) : Prop :=
  ∀ᶠ p in q, p.Prime → p ∉ bad → ∀ᶠ U in deepLevels Ω bad,
    AtMost ε F p (fun v : Spot U p => spotDepth V v) fun k v => Q p k (spotFrob v)

variable (proj : ∀ U : OpenNormalSubgroup Gal(Ω/ℚ), K →* Gal(Ω/ℚ) ⧸ U.toSubgroup)

structure ActsAlong (q : Filter ℕ) : Prop where
  congruent : ∀ y ∈ Cov, F.CongruentFor (fun δ a b => defect δ a b) q y
  above : ∀ U : OpenNormalSubgroup _, Character.inertiaOutside Ω bad ≤ U.toSubgroup → ∀ ε > 0,
    Usually bad F q ε fun _ k (φ : Gal(Ω/ℚ)) => proj U k = φ

structure IsSteadyCoverFamily : Prop where
  steady : ∃ 𝒮, IsSteady 𝒮 ∧ ∀ y ∈ Cov, ∀ u, (fun k => y k⁻¹ u) ∈ 𝒮
  continuous : ∀ y ∈ Cov, ∀ u, Continuous (y · u)
  isOpen : ∀ U : OpenNormalSubgroup _, Character.inertiaOutside Ω bad ≤ U.toSubgroup → IsOpen ((proj U).ker : Set K)
  large : ActsAlong bad Cov F proj atTop
  fixed : ∀ {p : ℕ}, p.Prime → p ∉ bad → F.Separates G p {1}ᶜ → ActsAlong bad Cov F proj (pure p)
  separates : ∀ {p : ℕ} {N : Set K} (a z : ℕ → ℝ → RealFiltration G.Sub) {E ε : ℕ → ℝ}, p.Prime → (∀ j, 0 < E j) →
    (∀ j, 0 ≤ ε j) → Summable ε →
    (∀ j u, ∀ θ > (0 : ℝ), pairing (θ • V.primes p) (a j u) (z j u) ≤ θ * log p * (⟪a j u, z j u⟫ + ε j * E j)) →
    (∀ k ∈ N, ∃ᶠ j in atTop, ∃ y ∈ Cov, ∀ u δ, 0 < δ →
      pairing δ (a j u) (z j u) ≤ size δ * (⟪a j u, z j u⟫ + E j) → size δ ≤ defect δ (y 1 u) (y k u)) → F.Separates G p N

end FontaineMazurTheory.Fine
