import Gln.GaussianModel.LanglandsGroup.Group.Main
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Divisors

namespace LanglandsGroupTheory.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Sheaf GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set
open SteinbergRankThree (SmallField)

variable {L : Lin} [World L] [Integers.Large L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {p : Nat.Primes}

variable (N p) in
def IsPrime (F : SubField L) (J : L.Place → ℝ) : Prop :=
  ∃ C : Set Z, (∀ u ∈ C, Z.pos u = Real.log p → IsFrobenius N p u) ∧ IsEven F.toClass (Translates F.toClass (N.act · ·)) p C J

variable (N p) in
theorem exists_isPrime : ∃ J, IsPrime N p N.field J := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have := arith R
  obtain ⟨v, l⟩ := (Crossings.exists_length_iff R.curve).2 ⟨p, rfl⟩
  refine (exists_isEven R l).imp fun J h => ⟨_, fun u m e => ?_, h⟩
  obtain ⟨g, z, k, q, rfl⟩ := m e
  exact (isFrobenius_of_stab R l k q).conj g

open SteinbergRankThree.Constants.Small Images in
theorem isAut_turn {T : L.Sub (Unit ⊕ Unit)} (p : IsPacking T) (n : Neutral T) : IsAut (turnEmb p) := by
  refine ⟨fun b => ⟨Bdl.turn n.1 b, ht_turn p n b⟩, fun {X Y} x y v a => ?_⟩
  have b := Bdl.prod x y
  rw [excessAtDepth, excessAtDepth, Emb.rk_eq, ← Lax.map_prod, tailOf_eq _ b, turnEmb_apply, tailOf_eq _ (Bdl.turn n.1 b), sheaf_turn p n b,
    map_turn_comm (p.sheaf n) (sheaf_map_fst p n), tail_pack p n]

theorem IsPrime.eventually {J} : IsPrime N p N.field J → ∀ᶠ 𝔽 : SmallField N in atTop, IsPrime N p 𝔽.field J := fun ⟨C, c, h⟩ => by
  refine (h.eventually (O' := fun 𝔽 : SmallField N => Translates 𝔽.field.toClass (N.act · ·)) SteinbergRankThree.Constants.Small.Images.eventually_regular
    fun B m => ?_).mono fun _ h => ⟨C, c, h⟩
  obtain ⟨T, n, -, p, o⟩ := RankTwoForms.exists_merge (B · 1) countable_empty (notMem_empty (Classical.arbitrary _))
  exact ⟨_, isAut_turn p n, fun k => (SmallField.eventually_mem (N.act.turn_mem n (m k).1) (toFinite _) (o k)).mono fun _ x =>
    ⟨x, fun u => (N.act.apply_turn u n (m k).1).trans (congrArg _ ((m k).2 u))⟩⟩

end LanglandsGroupTheory.Primes
