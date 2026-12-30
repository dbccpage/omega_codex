import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.ResidueFields
import Gln.GaussianModel.RankTwo.Descent.Main

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} (R : S.Realises Y) {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

structure Data where
  {𝒞 : Choice S W}
  diagonals : HasDiagonals S
  {φ : Lattices.Lat → ℝ}
  {b : RayPrime → ℝ}
  {t d : ℕ → ℝ}
  same (p) : Θ.primes.div p = W.primes.div p
  isType : IsType φ
  one : ∫ Λ, φ Λ ^ 2 = 1
  tendsto : Tendsto t atTop atTop
  depths : Arithmetic.Depths t d
  chosen : HasChosen R 𝒞 Θ
  near : NearSide R 𝒞 Q (classes diagonals) φ t d
  far : FarSide R 𝒞 Q (classes diagonals) φ b t d

namespace Data
variable {R Q} (G : Data R Q)

abbrev 𝒦 := classes G.diagonals

theorem norm_le {A : Coeff S} {B : Shallow S} {x : A.Spec B.coeff} {η} (h : G.𝒦.IsNear x G.φ η) : ‖η‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).1 ((G.𝒦.norm h).trans_eq G.one)

def IsNear (𝒰 : Ultrafilter ℕ) (ξ : LogLeg) (N : Coeff S) (y : ℕ → N.k.Sub Unit) (η : N.surf.Prim) : Prop :=
  ∀ (P : Path W) (B : P.Chosen R G.𝒞) (n : P.I → ℕ) (A : B.Residue Q (G.d ∘ n)) (e : N.Hom A.toCoeff) (k), Tendsto n P.𝒰 𝒰 → P.ξ = ξ →
    (∀ᶠ i in P.𝒰, (P.σ i, P.x i) ∉ G.near.bad k (n i)) → (∀ j, e.emb (y j) = A.red (ulim P.𝒰 fun i => G.near.y j (n i) (posn (P.σ i)))) →
      G.𝒦.IsNear (A.spec.comp e.spec) G.φ η

structure Avoid where
  (far near : ℕ)
  c : ℝ
  bad : Set (PrimePlace L)
  chosen (P : Path W) : (∀ᶠ i in P.𝒰, P.x i ∉ bad) → Nonempty (P.Chosen R G.𝒞)

variable {G} in
structure Avoid.Good (a : G.Avoid) (n m : ℕ) (y : LogLeg × PrimePlace L) : Prop where
  far : y ∉ G.far.bad a.far m
  near : y ∉ G.near.bad a.near m
  old : y ∉ G.near.bad a.near n
  chosen : y.2 ∉ a.bad
  sound : Sound Q a.c y.2

theorem exists_avoid {δ} (p : 0 < δ) : ∃ a : G.Avoid, ∀ᶠ n in atTop, ∀ m ≥ n, G.t n ≤ G.t m → legs Θ 1 (G.t m) {y | ¬a.Good n m y} ≤ δ := by
  have e : 0 < δ / 7 := ENNReal.div_pos p.ne' (by simp)
  obtain ⟨i, far⟩ := G.far.small _ e
  obtain ⟨j, near⟩ := G.near.small _ e
  obtain ⟨c, sound⟩ := exists_sound Q e
  obtain ⟨bad, few, chosen⟩ := G.chosen _ e
  use ⟨i, j, c, bad, chosen⟩
  filter_upwards [near, eventually_forall_ge_atTop.2 (far.and (near.and (G.tendsto.eventually (few.and sound))))] with n old h m l k
  obtain ⟨far, near, few, sound⟩ := h m l
  have two (S) : legs Θ 1 (G.t m) {y | y.2 ∈ S} ≤ 2 * window Θ.primes 1 (G.t m) S := (legs_le_window S).trans' (measure_mono fun _ m _ => m)
  refine le_trans (measure_mono (t := G.far.bad i m ∪ G.near.bad j m ∪ G.near.bad j n ∪ {y | y.2 ∈ bad} ∪ {y | y.2 ∈ {x | ¬Sound Q c x}}) fun y k => ?_) ?_
  · by_contra h
    simp only [mem_union, mem_ofPred, not_or, not_not] at h
    exact k ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  grw [measure_union_le, measure_union_le, measure_union_le, measure_union_le, far, near _ le_rfl, old _ k, two, two, few, sound]
  exact le_trans (le_of_eq (by ring)) (ENNReal.mul_div_le (a := 7))

variable [HasCopies L] {G} {P : Path W}

theorem Avoid.exists_deep (a : G.Avoid) (B : P.Chosen R G.𝒞) {n m : P.I → ℕ} (tn : Tendsto n P.𝒰 atTop) (tm : Tendsto m P.𝒰 atTop)
    (le : ∀ᶠ i in P.𝒰, G.d (n i) ≤ G.d (m i)) (good : ∀ᶠ i in P.𝒰, a.Good (n i) (m i) (P.σ i, P.x i)) :
    ∃ (A : B.Residue Q (G.d ∘ n)) (A' : B.Residue Q (G.d ∘ m)) (y : A'.Spec A.toCoeff) (η' : _),
      (∀ {ι : Type} [Finite ι] (X : (FieldUltrapower P.𝒰 L).Sub ι), y.point (A'.red X) = A.red X) ∧ G.𝒦.IsNear A'.spec G.φ η' ∧
      ∀ {η F} {e' : Coeff.Hom F _} {e : F.Hom _}, G.𝒦.IsNear A.spec G.φ η → y.comp e'.spec = e.spec → ∀ X, ⟪e'.prim X, η'⟫ = ⟪e.prim X, η⟫ := by
  have sound := good.mono fun _ => (·.sound)
  have ex {n : P.I → ℕ} (t : Tendsto n P.𝒰 atTop) : Nonempty (B.Residue Q (G.d ∘ n)) := by
    replace t := G.depths.tendsto.comp t
    obtain ⟨_, _, _, x, r, -⟩ := Remote.Reductions.out P.𝒰 P.v ((sound.and (t.eventually_gt_atTop 0)).mono fun _ h => ⟨h.1.regular, mul_pos h.2 h.1.unit_pos⟩) (.inl rfl)
    exact (exists_residue G.same B sound t r).nonempty
  obtain ⟨⟨A⟩, ⟨A'⟩⟩ := And.intro (ex tn) (ex tm)
  obtain ⟨z, e⟩ := Onto.exists_point A'.dense A.red fun _ _ _ _ f X => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    refine le_of_tendsto_of_tendsto (A.isReduction f X) (A'.isReduction f X) (eventually_nhdsWithin_of_forall fun h (p : 0 < h) => ?_)
    refine le_of_tendsto_of_tendsto (Remote.tendsto_limUnder_rkAt ..) (Remote.tendsto_limUnder_rkAt ..) ((le.and sound).mono fun i k => ?_)
    exact Remote.monotone_rkAt _ _ _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k.1 k.2.unit_pos.le) p.le)
  let y : A'.Spec A.toCoeff := ⟨z, Point.ext fun _ _ X => by simp [← A.comm, ← A'.comm, e]⟩
  obtain ⟨η', h⟩ := G.near.out (P.𝒰.map m) P.ξ A'.toCoeff (fun j => A'.red (ulim P.𝒰 fun i => G.near.y j (m i) (posn (P.σ i)))) tm
  replace h : G.𝒦.IsNear A'.spec G.φ η' := h P B m A' (Coeff.id _) a.near le_rfl rfl (good.mono fun _ => (·.near)) fun _ => rfl
  have c : A.spec.comp y = A'.spec := Coeff.Spec.ext (Onto.ext A'.dense fun _ _ X => by simp [y, e, A.spec_red, A'.spec_red])
  obtain ⟨η, near, k⟩ := G.𝒦.reduce y (c ▸ h)
  exact ⟨A, A', y, η', e, h, fun n => G.𝒦.unique near n ▸ k _ _ _⟩

end Data
end RankTwoForms.Hybrid.EigenvalueCorrelation
