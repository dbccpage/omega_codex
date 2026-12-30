import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Reciprocity.AllWeights.RigidGeometry.ClosedSubspaces.IdempotentQuotient

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Zariski

def complementIdempotents (c : PerfectTestObject p) (𝔞 : Ideal c.A) : Submonoid c.T where
  carrier := {f | IsIdempotentElem f ∧ ∃ j : ℕ, (p : c.A) ^ j * (1 - c.sh f) ∈ 𝔞}
  one_mem' := ⟨IsIdempotentElem.one, 0, by rw [map_one, sub_self, mul_zero]; exact 𝔞.zero_mem⟩
  mul_mem' := fun {f g} hf hg => by
    obtain ⟨hf, i, hi⟩ := hf
    obtain ⟨hg, j, hj⟩ := hg
    refine ⟨hf.mul hg, i + j, ?_⟩
    have := 𝔞.add_mem (𝔞.mul_mem_left ((p : c.A) ^ j) hi) (𝔞.mul_mem_left ((p : c.A) ^ i * c.sh f) hj)
    rw [map_mul]
    convert this using 1
    ring

theorem isAdicComplete_span {B : Pf p} (h : B.IsCompleteTotallyDisconnectedAIC) : IsAdicComplete (Ideal.span {B.t}) B.T := by
  have := h.cpl
  rwa [B.htI] at this

theorem exists_surjective_ker_iff_idempotent (B : Pf p) (h : B.IsCompleteTotallyDisconnectedAIC) (F : Submonoid B.T) (hF : ∀ f ∈ F, IsIdempotentElem f) :
    ∃ (C : Pf p) (π : B ⟶ C), C.IsCompleteTotallyDisconnectedAIC ∧ Function.Surjective π.f ∧
      ∀ x, π.f x = 0 ↔ ∀ m : ℕ, ∃ f ∈ F, B.t ^ m ∣ f * x := by
  have hπ : Function.Surjective (Ideal.Quotient.mk (closure B.t F)) := Ideal.Quotient.mk_surjective
  have hK : ∀ x, Ideal.Quotient.mk (closure B.t F) x = 0 ↔ ∀ m : ℕ, ∃ f ∈ F, B.t ^ m ∣ f * x :=
    fun x => Ideal.Quotient.eq_zero_iff_mem
  let C : Pf p :=
    { T := B.T ⧸ closure B.t F
      s := (Ideal.Quotient.mk _).comp B.s
      perf := perfect hπ hK hF (Fact.out : p.Prime).ne_zero (fun x y => map_sub B.frob x y) B.perf
      tI := Ideal.span {Ideal.Quotient.mk (closure B.t F) B.t}
      htI := rfl }
  have ht : IsTotallyDisconnectedPair (Ideal.Quotient.mk (closure B.t F) B.t) :=
    ⟨torsionFree hπ hK h.td.1, divisibility hπ hK hF (isAdicComplete_span h) h.td.2⟩
  exact ⟨C, ⟨Ideal.Quotient.mk _, rfl⟩, ⟨isAdicComplete hπ hK (isAdicComplete_span h), ht,
    root_of_surjective h.aic _ hπ⟩, hπ, hK⟩

theorem map_complementIdempotents {c d : PerfectTestObject p} {𝔞 : Ideal c.A} (b : c ⟶ d) (hb : 𝔞 ≤ RingHom.ker b.g) {f : c.T}
    (hf : f ∈ complementIdempotents c 𝔞) : b.f.f f = 1 := by
  obtain ⟨hf, j, hj⟩ := hf
  have h1 : b.g ((p : c.A) ^ j * (1 - c.sh f)) = 0 := hb hj
  rw [map_mul, map_pow, map_natCast, map_sub, map_one, (basic c).hom_sh] at h1
  have h2 : ∀ (j : ℕ) (y : d.A), (p : d.A) ^ j * y = 0 → y = 0 := fun j => by
    induction j with
    | zero => intro y hy; rwa [pow_zero, one_mul] at hy
    | succ j ih => intro y hy; exact ih y ((basic d).tz.td.1 _ (by rw [← hy]; ring))
  exact ((basic d).idem 1 IsIdempotentElem.one).unique
    ⟨hf.map _, (sub_eq_zero.1 (h2 j _ h1)).symm⟩ ⟨IsIdempotentElem.one, map_one _⟩

end Zariski

theorem exists_closed (c : PerfectTestObject p) (𝔞 : Ideal c.A) : ∃ (c' : PerfectTestObject p) (a : c ⟶ c'), Function.Surjective a.f.f ∧ 𝔞 ≤ RingHom.ker a.g ∧
    (∀ (d : PerfectTestObject p) (b : c ⟶ d), 𝔞 ≤ RingHom.ker b.g → ∃! b' : c' ⟶ d, a ≫ b' = b) ∧
    ∀ x, a.f.f x = 0 → ∀ m : ℕ, ∃ ε : c.T, IsIdempotentElem ε ∧ (∃ j : ℕ, (p : c.A) ^ j * c.sh ε ∈ 𝔞) ∧ c.t ^ m ∣ (1 - ε) * x := by
  have hF : ∀ f ∈ Zariski.complementIdempotents c 𝔞, IsIdempotentElem f := fun f hf => hf.1
  obtain ⟨C, π, hC, hπ, hK⟩ := Zariski.exists_surjective_ker_iff_idempotent c.toPf c.tp (Zariski.complementIdempotents c 𝔞) hF
  obtain ⟨c', rfl⟩ := untilt C hC
  obtain ⟨a, rfl, -⟩ := (basic c).full c' π
  refine ⟨c', a, hπ, fun y hy => ?_, fun d b hb => ?_, fun x hx m => ?_⟩
  · refine Zariski.eq_zero_of_dvd (basic c').tz.cpl fun m => ?_
    obtain ⟨e, he, h1, z, hz⟩ := (basic c).tz.td.2 y ((p : c.A) ^ m) m dvd_rfl
    obtain ⟨ε, ⟨hε, rfl⟩, -⟩ := (basic c).idem e he
    have h2 : ε ∈ Zariski.complementIdempotents c 𝔞 := ⟨hε, m, by rw [mul_comm, hz]; exact 𝔞.mul_mem_right z hy⟩
    have h3 := map_dvd a.g h1
    rwa [map_pow, map_natCast, map_mul, (basic c).hom_sh, Zariski.map_eq_one hK hF h2, map_one,
      one_mul] at h3
  · have hk : RingHom.ker a.f.f ≤ RingHom.ker b.f.f := fun x hx => by
      refine Zariski.eq_zero_of_dvd (Zariski.isAdicComplete_span d.tp) fun m => ?_
      obtain ⟨f, hf, h1⟩ := (hK x).1 hx m
      have h2 := map_dvd b.f.f h1
      rwa [map_pow, Pf.Hom.map_t, map_mul, Zariski.map_complementIdempotents b hb hf, one_mul] at h2
    have hl := RingHom.liftOfSurjective_comp a.f.f hπ ⟨b.f.f, hk⟩
    let f' : c'.toPf ⟶ d.toPf := ⟨a.f.f.liftOfSurjective hπ ⟨b.f.f, hk⟩, by
      rw [← a.f.hs, ← RingHom.comp_assoc, hl]; exact b.f.hs⟩
    obtain ⟨b', hb', hu⟩ := (basic c').full d f'
    refine ⟨b', ((basic c).full d b.f).unique ?_ rfl, fun b'' h => hu b'' ?_⟩
    · refine Pf.Hom.ext ?_
      change b'.f.f.comp a.f.f = b.f.f
      rw [hb']
      exact hl
    · refine Pf.Hom.ext ((RingHom.cancel_right hπ).1 (Eq.trans ?_ hl.symm))
      subst h
      rfl
  · obtain ⟨f, ⟨hf, j, hj⟩, h1⟩ := (hK x).1 hx m
    exact ⟨1 - f, hf.one_sub, ⟨j, by rwa [(basic c).sh_one_sub f hf]⟩, by rwa [sub_sub_cancel]⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
