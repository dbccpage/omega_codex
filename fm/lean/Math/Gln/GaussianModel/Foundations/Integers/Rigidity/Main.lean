import Gln.GaussianModel.Foundations.Integers.Rigidity.AngleCount
import Gln.GaussianModel.Foundations.Integers.Rigidity.EmbeddingExtension
import Gln.GaussianModel.Foundations.Integers.Theorems

namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Galois GaussianFoundations.Flow Filter Places Subgroup
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z}

theorem primePoints {b : Curve L' .line} [MovingDivisors b] [Graphs b] [GraphBoxes b] (h : b.Zeros) : PrimePoints b :=
  ⟨fun x x' _ k p e e' => have l := hasLength_zpowers p; let ⟨q, prime, r⟩ := h.prime x (e ▸ l); ⟨⟨⟨q, prime⟩, r⟩, h.meet x x' k (e ▸ l) (e' ▸ l)⟩⟩

variable [Theory] [PrimeNumbers] [ThetaIsCurve] [CurveTheory] [SameBoxes]

theorem exists_translation (R : Realisation N L') (lie : Z.Lie) (τ : PartialFieldEmb Θ.field L)
    (const : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) (mem : ∀ t, N.field (τ (Θ.A t))) : ∃ s, ∀ t, τ (Θ.A t) = Θ.A (t + s) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := CurveTheory.out R.curve
  obtain ⟨_, _, _, _, _, -, _⟩ := CurveTheory.out R.base
  have mem' t := N.le (Θ.mem t)
  obtain ⟨τ', e⟩ := exists_extension R τ const mem
  obtain ⟨i, e'⟩ := exists_extension R ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (by simp) mem'
  have periodic := R.likely_periodic lie (R.arithmetic lie).zeros
  have base : R.base.Arithmetic := ⟨R.base_box, by
    filter_upwards [eventually_prime (exists_of_likely (periodic.and (Θ.likely_period R.ext R.base_A)))] with p h prime
    obtain ⟨_, ⟨v, rfl, l⟩, m⟩ := h prime
    refine ⟨v.place, _, 1, ⟨v.pos, ⟨_, m, l.symm⟩, fun t m => ?_⟩, by simpa using l.symm⟩
    obtain ⟨u, m, e⟩ := R.exists_mem_stab (t := line.pos t) m
    exact e ▸ (hasLength_zpowers v.pos).dvd u (v.stab_eq ▸ m)⟩
  have moves (τ : Embedding R.base R.curve) {A : line → L.Sub Unit} (e : ∀ t, τ (R.base.A t) = R.ext (A t)) (m : ∀ t, N.field (A t)) :
      ∀ᶠ x in likely (R.ext.weak.primes Θ.primes), Moves (τ.pull (R.curve.place x.2)) := by
    refine ((R.tendsto_dist_val (m (line.real 1)) (m 1)).eventually_const_lt (u := 0) ?_).mono fun x h => ?_
    · rw [← R.ext.dist_eq, ← e, ← e, τ.dist_eq (R.base.alg_code _) (R.base.alg_code _)]; simpa [Curve.gap] using R.base.gap_pos
    · rw [← e, ← e] at h; exact dist_pos.1 h
  have places : PrimePlaces τ' i := (exists_of_likely (periodic.and ((moves τ' e mem).and (moves i e' mem')))).mono <| by
    rintro p ⟨_, ⟨v, rfl, l⟩, h⟩; exact ⟨v, l, h⟩
  have off t := R.ext.toFieldEmbedding.on_iff.1 (R.off t)
  have off' t : On R.curve.σ.sitesᶜ (τ (Θ.A t)) := let ⟨T, l, n, e⟩ := off t; ⟨T, l, n, fun g h => by rw [← τ.map_perm g (Θ.mem t), e g h]⟩
  obtain ⟨s, h⟩ := τ'.exists_translation i (primePoints base.zeros) places (fun z t => by rw [e', e']; exact R.tr_theta ..) fun u => by
    rw [e, e']; exact rarelyDrops R (mem _) (mem' _) (off' _) (off _)
  simp only [e, e', Emb.eq_iff] at h
  exact ⟨line.pos s, h⟩

instance [CoversAreCurves] : Rigidity where
  out {L _ _ Θ Z} N τ const mem := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
    obtain ⟨_, -, -, _, -, -, _⟩ := CurveTheory.out R.base
    obtain ⟨τ', e⟩ := exists_extension R τ const mem
    obtain ⟨Z', f, lie, small⟩ := exists_lie_hom τ'.exists_speed.2
    obtain ⟨M, field, -⟩ := N.exists_quotient f
    obtain ⟨_, _, _, _, ⟨R'⟩⟩ := CoversAreCurves.out M
    refine exists_translation R' lie τ const fun t => field.2 ⟨mem t, fun g h => ?_⟩
    have := small g h (by simp [← f.pos_map, h]) (line.real t)
    rwa [line.real_zero, mul_one, e, R.tr_ext (mem _), Emb.eq_iff] at this

end GaussianFoundations.Integers.Rigid
