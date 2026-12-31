import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.TwistWeight
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.KernelCokernelModules

noncomputable section

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

variable {j j' : ℤ} {M : ℕ → SemilinearOperatorModule.{u} S} {N : ℕ → SemilinearOperatorModule.{v} S} {L : ℕ → SemilinearOperatorModule.{w} S}

namespace Kernel

theorem small_zpow {γ : Γ} (h : S.Small γ) (j : ℤ) : (p : ℤ_[p]) ^ 2 ∣ ((S.χ γ ^ j : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  let q := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 2})
  have h1 : Units.map q.toMonoidHom (S.χ γ) = 1 :=
    Units.ext ((Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).trans (map_one q))
  have h2 : Units.map q.toMonoidHom (S.χ γ ^ j) = 1 := by rw [map_zpow, h1, one_zpow]
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ((congrArg Units.val h2).trans (map_one q).symm))

theorem kill (T : S.AxTate) (hM : HasTwist j M) (hN : HasTwist j' N) (hj : j ≠ j') (f : ∀ n, (M n).Hom (N n)) :
    ∃ k : ℕ, ∀ n x, (p : A) ^ k • (f n).f x = 0 := by
  obtain ⟨e, hM⟩ := hM
  obtain ⟨e', hN⟩ := hN.hasWeights T
  obtain ⟨γ, hγ, hne⟩ := T.ex
  set c : ℤ_[p] := ((S.χ γ ^ j : ℤ_[p]ˣ) : ℤ_[p]) - ((S.χ γ ^ j' : ℤ_[p]ˣ) : ℤ_[p]) with hcd
  have hc : c ≠ 0 := fun h => hne (j - j') (sub_ne_zero.2 hj) (by
    rw [zpow_sub, Units.ext (sub_eq_zero.1 h), mul_inv_cancel])
  refine ⟨c.valuation + e' + e, fun n y => ?_⟩
  obtain ⟨E, a, -, ha, hg⟩ := hM n
  have h0 : (p : A) ^ (c.valuation + e') • ((f n).f ∘ₗ a) = 0 := ext_one fun x => by
    have hx : ∀ g, (N n).act g ((f n).f (a (1 ⊗ₜ x))) = S.c g j • (f n).f (a (1 ⊗ₜ x)) := fun g => by
      rw [← (f n).comm, hg, map_smul]
    have h1 := hN n Unit γ (Matrix.of fun _ _ => ((S.χ γ ^ j : ℤ_[p]ˣ) : ℤ_[p])) (fun _ => (f n).f (a (1 ⊗ₜ x))) hγ
      (fun _ _ => small_zpow hγ j)
      ⟨fun h hh _ => by rw [hx, Setting.c, hh, one_zpow, Units.val_one, map_one, one_smul],
        fun _ => by rw [hx, mv, Fintype.sum_unique]; rfl⟩ ()
    rw [mv, Fintype.sum_unique, Setting.poly, Finset.prod_singleton, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      smul_comm] at h1
    have h2 := kill_unit hc h1
    rw [← mul_smul, ← pow_add] at h2
    exact h2
  obtain ⟨s, hs⟩ := ha.2 y
  rw [pow_add, mul_smul, ← map_smul _ _ y, ← hs]
  exact LinearMap.congr_fun h0 s

end Kernel

open Kernel

theorem HasTwist.ker (T : S.AxTate) (hM : HasTwist j M) (hN : HasTwist j' N) (i : ∀ n, (L n).Hom (M n)) (f : ∀ n, (M n).Hom (N n))
    (ex : ∃ e, ∀ n, InjUp p e (i n).f ∧ ExactUp p e (i n).f (f n).f) : HasTwist j L := by
  obtain ⟨e, ex⟩ := ex
  have inj : ∀ (k : ℕ) n x, (i n).f x = 0 → (p : A) ^ (e + k) • x = 0 := fun k n x h => by
    rw [add_comm, pow_add, mul_smul, (ex n).1 x h, smul_zero]
  by_cases hj : j = j'
  · subst hj
    obtain ⟨k, h, -⟩ := same T hM hN fun n => scale e (f n)
    refine h.comap (fun n => ⟨(i n).f.codRestrict (LinearMap.ker (scale k (scale e (f n))).f) fun x => ?_,
      fun g x => Subtype.ext ((i n).comm g x)⟩) ⟨e + (k + e), fun n => ⟨fun x hx => inj _ n x (congrArg Subtype.val hx), fun y => ?_⟩⟩
    · change (p : A) ^ k • (p : A) ^ e • (f n).f ((i n).f x) = 0
      rw [(ex n).2.1, smul_zero]
    · obtain ⟨y, hy⟩ := y
      obtain ⟨x, hx⟩ := (ex n).2.2 ((p : A) ^ (k + e) • y) (by rw [map_smul, pow_add, mul_smul]; exact hy)
      rw [← mul_smul, ← pow_add] at hx
      exact ⟨x, Subtype.ext hx⟩
  · obtain ⟨k, h⟩ := kill T hM hN hj f
    refine hM.comap i ⟨e + k, fun n => ⟨inj k n, fun y => ?_⟩⟩
    rw [pow_add, mul_smul]
    exact (ex n).2.2 _ (by rw [map_smul, h])

theorem HasTwist.coker (T : S.AxTate) (hM : HasTwist j M) (hN : HasTwist j' N) (f : ∀ n, (M n).Hom (N n)) (π : ∀ n, (N n).Hom (L n))
    (ex : ∃ e, ∀ n, SurjUp p e (π n).f ∧ ExactUp p e (f n).f (π n).f) : HasTwist j' L := by
  obtain ⟨e, ex⟩ := ex
  have sur : ∀ (k : ℕ) n y, ∃ x, (π n).f x = (p : A) ^ (k + e) • y := fun k n y => by
    rw [add_comm, pow_add, mul_smul]
    exact (ex n).1 _
  by_cases hj : j = j'
  · subst hj
    obtain ⟨k, -, h⟩ := same T hM hN fun n => scale e (f n)
    refine h.map (fun n => ⟨(LinearMap.range (scale k (scale e (f n))).f).liftQ (π n).f ?_, fun g x => ?_⟩)
      ⟨k + e + e, fun n => ⟨fun y hy => ?_, fun y => ?_⟩⟩
    · rintro _ ⟨x, rfl⟩
      change (π n).f ((p : A) ^ k • (p : A) ^ e • (f n).f x) = 0
      rw [map_smul, map_smul, (ex n).2.1, smul_zero]
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (π n).comm g x
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨x, hx⟩ := (ex n).2.2 y hy
      refine (Submodule.Quotient.mk_eq_zero _ (x := (p : A) ^ (k + e + e) • y)).2 ⟨x, ?_⟩
      change (p : A) ^ k • (p : A) ^ e • (f n).f x = _
      rw [hx, pow_add, pow_add, mul_smul, mul_smul]
    · obtain ⟨x, hx⟩ := sur (k + e) n y
      exact ⟨Submodule.Quotient.mk x, hx⟩
  · obtain ⟨k, h⟩ := kill T hM hN hj f
    refine hN.map π ⟨k + e, fun n => ⟨fun y hy => ?_, sur k n⟩⟩
    obtain ⟨x, hx⟩ := (ex n).2.2 y hy
    rw [pow_add, mul_smul, ← hx, h]

theorem HasTwist.retract (T : S.AxTate) (hM : HasTwist j M) (i : ∀ n, (L n).Hom (M n)) (r : ∀ n, (M n).Hom (L n))
    (h : ∃ e : ℕ, ∀ n x, (r n).f ((i n).f x) = (p : A) ^ e • x) : HasTwist j L := by
  obtain ⟨e, h⟩ := h
  refine hM.ker T hM i (fun n => ⟨(i n).f ∘ₗ (r n).f - (p : A) ^ e • LinearMap.id, fun g x => ?_⟩)
    ⟨e, fun n => ⟨fun x hx => ?_, fun x => ?_, fun y hy => ⟨(r n).f y, sub_eq_zero.1 hy⟩⟩⟩
  · change (i n).f ((r n).f _) - (p : A) ^ e • _ = (M n).act g ((i n).f ((r n).f x) - (p : A) ^ e • x)
    rw [map_sub, act_pow, (r n).comm, (i n).comm]
    rfl
  · rw [← h, hx, map_zero]
  · change (p : A) ^ e • ((i n).f ((r n).f ((i n).f x)) - (p : A) ^ e • (i n).f x) = 0
    rw [h, map_smul, sub_self, smul_zero]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
