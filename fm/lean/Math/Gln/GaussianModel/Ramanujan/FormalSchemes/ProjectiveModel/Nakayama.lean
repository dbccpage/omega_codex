import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Over
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

namespace RamanujanBound.Formal
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem le_of_forall_le_sup_smul {M : Type} [AddCommGroup M] [Module R M] {N P : Submodule R M} (fg : P.FG)
    (h : ∀ m : Ideal R, m.IsMaximal → P ≤ N ⊔ m • P) : P ≤ N := by
  suffices N.colon P = ⊤ from fun a m => by simpa using Submodule.mem_colon.1 (this.ge (x := 1) trivial) a m
  by_contra n
  obtain ⟨m, max, l⟩ := Ideal.exists_le_maximal _ n
  obtain ⟨r, a, b⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl (h m max)
  exact m.one_notMem ((m.sub_mem_iff_right (l (Submodule.mem_colon.2 fun x h => b ⟨x, h, rfl⟩))).1 a)

theorem exists_sub_mem_pow [IsNoetherianRing S] (J : Ideal S) [Module.Finite R (S ⧸ J)]
    (jets : ∀ m : Ideal S, m.IsMaximal → ∀ f, ∃ a, f - algebraMap R S a ∈ m ^ 2)
    (inj : ∀ m n : Ideal S, m.IsMaximal → n.IsMaximal → m.under R ≤ n.under R → m = n) (N : ℕ) (f : S) :
    ∃ a, f - algebraMap R S a ∈ J ^ (N + 1) := by
  have fibre (q : Ideal R) (max : q.IsMaximal) (f) : ∃ a, f - algebraMap R S a ∈ q.map (algebraMap R S) := by
    by_cases top : q.map (algebraMap R S) = ⊤
    · simp [top]
    have under (m : Ideal S) (h : m.IsMaximal) (l : q.map (algebraMap R S) ≤ m) : q = m.under R :=
      max.eq_of_le Ideal.IsPrime.ne_top' (Ideal.map_le_iff_le_comap.1 l)
    obtain ⟨m, hm, l⟩ := Ideal.exists_le_maximal _ top
    suffices m ≤ q.map (algebraMap R S) from (jets m hm f).imp fun _ h => this (Ideal.pow_le_self two_ne_zero h)
    refine le_of_forall_le_sup_smul (IsNoetherian.noetherian _) fun n hn f hf => ?_
    by_cases l' : q.map (algebraMap R S) ≤ n
    · obtain rfl := inj m n hm hn ((under m hm l).ge.trans (under n hn l').le)
      obtain ⟨a, h⟩ := jets m hm f
      exact Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem _ ((under m hm l).ge ((m.sub_mem_iff_right hf).1 (Ideal.pow_le_self two_ne_zero h))), _,
        (sq m).le h, add_sub_cancel ..⟩
    · obtain ⟨a, ha, na⟩ := Set.not_subset.1 l'
      obtain ⟨b, c, hc, e⟩ := hn.exists_inv na
      exact Submodule.mem_sup.2 ⟨f * b * a, Ideal.mul_mem_left _ _ ha, c * f, Ideal.mul_mem_mul hc hf, by linear_combination f * e⟩
  have : Module.Finite R (S ⧸ J ^ (N + 1)) := by
    have l : J ^ (N + 1) ≤ J := Ideal.pow_le_self N.succ_ne_zero
    refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ R l) (Ideal.Quotient.factor_surjective l) ?_
      (IsNoetherian.noetherian _)
    exact Ideal.Quotient.mk_surjective.forall.2 fun a h =>
      ⟨N + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.1 h) _)⟩
  suffices ⊤ ≤ (Algebra.linearMap R (S ⧸ J ^ (N + 1))).range from
    Exists.imp (fun _ e => Ideal.Quotient.eq.1 e.symm) (this (x := Ideal.Quotient.mk _ f) trivial)
  refine le_of_forall_le_sup_smul Module.Finite.fg_top fun q max f _ => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨a, h⟩ := fibre q max f
  replace h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (J ^ (N + 1))) h
  rw [Ideal.map_map, map_sub] at h
  rw [Ideal.smul_top_eq_map]
  exact Submodule.mem_sup.2 ⟨_, ⟨a, rfl⟩, _, h, add_sub_cancel ..⟩

end RamanujanBound.Formal
