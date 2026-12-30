import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.NormForm
import Gln.GaussianModel.Foundations.ArtinReciprocity.DirichletRayClassCharacters

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Quadratic
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology GaussianFoundations.Artin Ideal
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_one_iff Valued.toNormedField.norm_le_iff
variable {E : Type} [Field E] [NumberField E] {v : Place E}

theorem exists_prime_congr {r : ℕ} (l : 1 < r) {a : 𝓞 E} (away : Away r (span {a})) :
    ∃ (d : 𝓞 E) (u : Place E), u.asIdeal = span {d} ∧ GaussianFoundations.Artin.Pos (d : E) ∧ (r : 𝓞 E) ∣ d - a := by
  let M : Submonoid (𝓞 E) :=
    { carrier := {x | (r : 𝓞 E) ∣ x - 1 ∧ GaussianFoundations.Artin.Pos (x : E)}
      one_mem' := by simp [GaussianFoundations.Artin.Pos]
      mul_mem' {x y} p q := ⟨by convert (p.1.mul_right y).add q.1 using 1; ring, fun φ => by simpa using mul_pos (p.2 φ) (q.2 φ)⟩ }
  let R : Con (Ideal (𝓞 E)) :=
    { r I J := ∃ x ∈ M, ∃ y ∈ M, span {x} * I = span {y} * J
      iseqv := ⟨fun _ => ⟨1, M.one_mem, 1, M.one_mem, rfl⟩, fun ⟨x, p, y, q, e⟩ => ⟨y, q, x, p, e.symm⟩,
        fun ⟨x, p, y, q, e⟩ ⟨x', p', y', q', e'⟩ => ⟨_, M.mul_mem p' p, _, M.mul_mem q q', by
          simp only [← span_singleton_mul_span_singleton, mul_assoc]; rw [e, mul_left_comm, e']⟩⟩
      mul' := fun ⟨x, p, y, q, e⟩ ⟨x', p', y', q', e'⟩ => ⟨_, M.mul_mem p p', _, M.mul_mem q q', by
        simp only [← span_singleton_mul_span_singleton]; rw [mul_mul_mul_comm, e, e', mul_mul_mul_comm]⟩ }
  have ray : Ray r R.mk' := ⟨l, fun _ _ => map_mul .., fun {x} p q => R.eq.2 ⟨1, M.one_mem, x, ⟨p, q⟩, by simp⟩⟩
  obtain ⟨t, near, pos⟩ := exists_signs (one_pos.trans l) (fun φ : E →+* ℝ => φ a) fun φ => (map_ne_zero φ).2 (away.ne_zero l)
  obtain ⟨P, prime, -, out, e⟩ := ray.exists_prime ((away_span near).mul away) 0
  obtain ⟨x, p, y, q, e⟩ := R.eq.1 e
  simp only [span_singleton_mul_span_singleton] at e
  obtain ⟨d, -, h⟩ := mem_span_singleton_mul.1 (e ▸ mem_span_singleton_self _)
  rw [← h, ← span_singleton_mul_span_singleton, span_singleton_mul_right_inj fun z => (away_span p.1).ne_zero l (by simp [z])] at e
  refine ⟨d, ⟨P, isPrime_of_irreducible_absNorm prime, out.ne_bot l⟩, e, fun φ => pos_of_mul_pos_right ?_ (p.2 φ).le, ?_⟩
  · convert mul_pos (q.2 φ) (pos φ) using 1
    simpa using congrArg (fun z : 𝓞 E => φ z) h
  · convert ((q.1.mul_right (t * a)).add (near.mul_right a)).sub (p.1.mul_right d) using 1
    linear_combination h

variable (v) in
theorem exists_nonresidue : ∃ a : Loc v, ‖a‖ ≤ 1 ∧ ∀ c, ‖a - c‖ < 1 → ‖1 + 4 * c‖ = 1 ∧ ∀ r, r * r ≠ c + r := by
  obtain ⟨O, k, _, _, _, -, ι, π, onto, lift, zero⟩ := exists_residue v
  obtain ⟨a, no⟩ : ∃ a : k, ∀ x, x * x - x ≠ a := by
    simpa [Function.Surjective] using mt (Finite.injective_iff_surjective (f := fun x : k => x * x - x)).2 fun i => zero_ne_one (@i 0 1 (by simp))
  obtain ⟨a, rfl⟩ := onto a
  have le := (lift _).2 ⟨a, rfl⟩
  refine ⟨ι a, le, fun c near => ?_⟩
  have l : ‖c‖ ≤ 1 := by simpa using norm_sub_le_of le near.le
  obtain ⟨c, rfl⟩ := (lift c).1 l
  rw [← map_sub, ← zero, map_sub, sub_eq_zero] at near
  refine ⟨((lift _).2 ⟨1 + 4 * c, by simp [map_ofNat]⟩).eq_of_not_lt fun h => no (-2 * π c) ?_, fun r e => ?_⟩
  · have := (zero (1 + 4 * c)).2 (by simpa [map_ofNat] using h)
    simp only [map_add, map_mul, map_one, map_ofNat] at this
    linear_combination π c * this - near
  obtain ⟨r, rfl⟩ := (lift r).1 (norm_root_le l e)
  have := (zero (r * r - (c + r))).2 (by simp [e])
  simp only [map_sub, map_add, map_mul] at this
  exact no (π r) (by linear_combination this - near)

theorem exists_real_root {c : E} (pos : GaussianFoundations.Artin.Pos (1 + 4 * c)) : ∃ r, r * r = mixedEmbedding E c + r := by
  have real (w) : ∃ r, r * r = (mixedEmbedding E c).1 w + r := by
    obtain ⟨s, e⟩ := Real.isSquare_iff.2 (pos (InfinitePlace.embedding_of_isReal w.2)).le
    simp only [map_add, map_mul, map_one, map_ofNat] at e
    exact ⟨(1 + s) / 2, by rw [mixedEmbedding.mixedEmbedding_apply_isReal]; linear_combination -e / 4⟩
  have complex (z : ℂ) : ∃ r, r * r = z + r := (IsAlgClosed.exists_eq_mul_self (1 + 4 * z)).elim fun s e => ⟨(1 + s) / 2, by linear_combination -e / 4⟩
  choose r e using real
  choose s f using complex
  exact ⟨(r, fun w => s ((mixedEmbedding E c).2 w)), Prod.ext (funext e) (funext fun _ => f _)⟩

theorem exists_discriminant (v : Place E) (S : Finset (Place E)) : ∃ (c : 𝓞 E) (u : Place E), u ∉ S ∧ u ≠ v ∧ ‖(4 : Loc u)‖ = 1 ∧ 1 + 4 * (c : E) ≠ 0 ∧
    (∀ p, p ≠ u → ‖1 + 4 * algebraMap E (Loc p) c‖ = 1) ∧ (∃ r, r * r = mixedEmbedding E c + r) ∧
    (∀ p ∈ S, p ≠ v → ∃ r, r * r = algebraMap E (Loc p) c + r) ∧ ∀ r, r * r ≠ algebraMap E (Loc v) c + r := by
  classical
  obtain ⟨a, le, inert⟩ := exists_nonresidue v
  obtain ⟨N, ne, small⟩ := exists_nat_small (insert v S) fun _ => one_pos
  obtain ⟨tiny, small⟩ := Finset.forall_mem_insert .. |>.1 small
  let y : ∀ p : Place E, Loc p := Pi.single v a
  have four (p : Place E) : ‖(4 : Loc p)‖ ≤ 1 := mod_cast norm_nat_le p 4
  have unit {c : 𝓞 E} (h : ∀ p, ‖y p - algebraMap E _ c‖ ≤ ‖(N : Loc p)‖) (p : Place E) (m : 1 + 4 * c ∈ p.asIdeal) : 1 ≤ ‖(4 * N : Loc p)‖ := by
    refine not_lt.1 fun lt => ((norm_int_lt_iff p _).2 m).ne ?_
    simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_one, map_ofNat]
    rcases eq_or_ne p v with rfl | ne
    · exact (inert _ (by simpa [y] using (h p).trans_lt tiny)).1
    refine (norm_eq_of_near (y := 1) ?_).trans norm_one
    rw [add_sub_cancel_left, norm_one]
    exact lt.trans_le' (by rw [norm_mul, norm_mul]; gcongr; simpa [y, ne] using h p)
  obtain ⟨b, near⟩ := exists_int_congr (y := y) (fun p => by rcases eq_or_ne p v with rfl | ne <;> simp [y, *]) ne
  obtain ⟨d, u, e, pos, k, eq⟩ := exists_prime_congr (r := 4 * N) (a := 1 + 4 * b) (by omega) <| away_iff_isCoprime.2 <|
    coprime_of_no_prime_ge fun P m m' prime => by
      rw [span_singleton_le_iff_mem] at m m'
      let p : Place E := ⟨P, prime, by rintro rfl; simp [ne] at m'⟩
      exact (unit near p m).not_gt (by simpa [map_ofNat] using (norm_int_lt_iff p _).2 m')
  obtain ⟨c, rfl, near⟩ : ∃ c : 𝓞 E, d = 1 + 4 * c ∧ ∀ p, ‖y p - algebraMap E _ c‖ ≤ ‖(N : Loc p)‖ :=
    ⟨b + k * N, by push_cast at eq; linear_combination eq, fun p => by
      simpa [sub_sub] using norm_sub_le_of (near p) (norm_mul_le_of (norm_int_le p k) le_rfl)⟩
  have big := unit near u (e ▸ mem_span_singleton_self _)
  have big' := big.trans (norm_mul_le_of (four u) le_rfl)
  have cast : ((1 + 4 * c : 𝓞 E) : E) = 1 + 4 * c := rfl
  refine ⟨c, u, fun m => big'.not_gt (small u m), by rintro rfl; exact big'.not_gt tiny,
    (four u).antisymm (big.trans (mul_comm (N : Loc u) 4 ▸ norm_mul_le_of (norm_nat_le u N) le_rfl)),
    fun z => u.ne_bot (e.trans (span_singleton_eq_bot.2 (RingOfIntegers.coe_eq_zero_iff.1 z))), fun p ne => ?_, exists_real_root pos,
    fun p m ne => split_of_small (by simpa [y, ne] using (near p).trans_lt (small p m)), (inert _ (by simpa [y] using (near v).trans_lt tiny)).2⟩
  simpa only [cast, map_add, map_mul, map_one, map_ofNat] using (norm_int_le p (1 + 4 * c)).eq_of_not_lt fun lt =>
    ne (IsDedekindDomain.HeightOneSpectrum.ext (u.isMaximal.eq_of_le p.isPrime.ne_top (e ▸ (span_singleton_le_iff_mem _).2 ((norm_int_lt_iff p _).1 lt))).symm)

end RamanujanBound.Change.Quadratic
