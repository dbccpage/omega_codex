import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Twists.FunctionsOnPlaces
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Twists.TwistByFunctions
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Twists.ResidualPrimes
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Places.Main

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois Lin.Sub GaussianFoundations.Sheaf GaussianFoundations.Places Filter MeasureTheory Twists

theorem Twists.lenDist_prime {L : Lin} [World L] {V : L.Div} (one : ddeg V = 1) {t : ℝ} (p : 0 < t) (X Y : L.Sub Unit) :
    Probe.lenDist (t • V) X Y = 2 * lenAt (t • V) (.fst + .snd) (X.prod Y) - t * (rk X + rk Y) := by
  rw [Probe.lenDist, distAt, map_smul, one, smul_eq_mul]; field_simp; ring

theorem exists_twists {L K : Lin} [World L] [Sheaves L] [Places L] [World K] {M : SubField L} {j : PartialFieldEmb M K} {P : Type} [Countable P] [Infinite P]
    {V : P → L.Div} {J : P → L.Place → ℝ} (packs : (M ⊓ Integers.constants L).HasPackings) (swaps : (M ⊓ Integers.constants L).Swaps M)
    (swaps' : (Neutral : Class K).HasSwaps) (k : KeepsHeights j) (disjoint : Pairwise fun p q => ∀ᵐ v, J p v = 0 ∨ J q v = 0)
    (image : ∀ᶠ p in cofinite, IsImage M (V p) (J p)) :
    ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (φ : SitedFieldEmbedding K L') (D : PrimeDivisors L' (Option P)),
      KeepsHeights (φ.toPartialFieldEmb ⊤) ∧ ∀ᶠ p in cofinite, Carries (push j φ) (V p) (D.div (some p)) := by
  let G := {p // IsImage M (V p) (J p)}
  have : Infinite G := (frequently_cofinite_iff_infinite.1 image.frequently).to_subtype
  choose J' pos goes using fun p : G => exists_multiples k packs swaps p.2.nonneg p.2.signed
  have one (p : G) : Goes k (J p) (J' p) := by simpa using goes p 1
  obtain ⟨D, len⟩ := exists_primes (ι := Unit ⊕ Unit) (κ := Unit) (J := J') (fun p t => (goes p t).good.2) (fun p => .of_forall (pos p))
    (fun p => (one p).integral.trans p.2.integral) fun p q d => (one p).disjoint (one q) (pos p) (pos q) (disjoint (Subtype.val_injective.ne d))
  obtain ⟨K', _, φ, D', swaps'', len'⟩ := exists_spare ((Function.Embedding.subtype _).trans .some) D swaps'
  have ⟨L', _, ψ, _, large⟩ := Integers.largeExtensions.exists_large K' D' swaps''
  let χ := ψ.comp φ
  let e : SitedFieldEmbedding K L' := χ.toFieldEmbedding
  refine ⟨L', ‹_›, large, e, ψ.weak.primes D', fun _ _ X _ b => ⟨(χ.bdl_iff (X := X)).2 b, χ.ht_eq (X := X) b⟩,
    image.mono fun p h X Y m n x y t q => le_of_eq_of_le ?_ (h.le m n x y t q)⟩
  have b := (k (M.prod m n) (Bdl.prod x y)).1
  have key := (ψ.lenAt_eq ..).trans <| (len' ⟨p, h⟩ t (.fst + .snd) (j (X.prod Y))).trans <| (len ⟨p, h⟩ t q.le _ _ b).trans <|
    (goes ⟨p, h⟩ t).lenMod_eq (smul_nonneg q.le h.nonneg) (smul_nonneg q.le (pos _)) _ (M.prod m n) (Bdl.prod x y)
  rw [map_smul, sheaf_prod x y, ← Lin.Sub.sup_eq_map] at key
  rw [lenDist_prime (PrimeDivisors.divisorDegree_div ..) q, PartialRankEmbedding.rk_eq _ m, PartialRankEmbedding.rk_eq _ n, ← PHom.map_prod _ m n, ← key]; rfl

instance : HasTwists where
  out le swaps := exists_twists (fun ι _ _ => (World.exists_packing ι).imp fun _ h => ⟨h.1, le h.2, h.2⟩) (swaps.mono (le_inf le le_rfl) le_rfl)

end SteinbergRankThree.Constants
