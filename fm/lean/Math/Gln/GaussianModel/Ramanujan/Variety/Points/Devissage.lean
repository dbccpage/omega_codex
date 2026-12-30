import Gln.GaussianModel.Ramanujan.Variety.Points.AssociatedPoints
import Gln.GaussianModel.Ramanujan.Variety.GradedModules

noncomputable section
namespace RamanujanBound.Variety.Mod
open Function
variable {k : Type} [CommRing k] {X : Variety k} [IsNoetherianRing X.A] (M : X.Mod) [Module.Finite X.A M]

theorem exists_prime_filtration : ∃ (n : ℕ) (F : ℕ → Submodule X.A M), (∀ i, M.Homog (F i)) ∧ Monotone F ∧ F 0 = ⊥ ∧ F n = ⊤ ∧
    ∀ i < n, ∃ g, ∃ m ∈ M.deg g, F (i + 1) = F i ⊔ .span X.A {m} ∧
      ∃ p : Ideal X.A, p.IsPrime ∧ X.Homog p ∧ ∀ a, a • m ∈ F i ↔ a ∈ p := by
  suffices ∀ S, M.Homog S → ∃ (n : ℕ) (F : ℕ → Submodule X.A M), (∀ i, M.Homog (F i)) ∧ Monotone F ∧ F 0 = S ∧ F n = ⊤ ∧
      ∀ i < n, ∃ g, ∃ m ∈ M.deg g, F (i + 1) = F i ⊔ .span X.A {m} ∧
        ∃ p : Ideal X.A, p.IsPrime ∧ X.Homog p ∧ ∀ a, a • m ∈ F i ↔ a ∈ p from this ⊥ inferInstance
  intro S hS
  induction S using WellFoundedGT.induction with | _ S ih
  by_cases h : S = ⊤
  · exact ⟨0, fun _ => S, fun _ => hS, monotone_const, rfl, h, by simp⟩
  obtain ⟨g, m, hm, p, hp, hom, e⟩ := M.exists_prime_step S h
  have := M.homog_span (s := {m}) fun _ h => ⟨g, h ▸ hm⟩
  obtain ⟨n, F, hF, mono, z, top, step⟩ := ih (S ⊔ .span X.A {m}) (by simpa using (e 1).not.2 p.one_notMem) inferInstance
  refine ⟨n + 1, fun | 0 => S | i + 1 => F i, fun | 0 => hS | i + 1 => hF i,
    monotone_nat_of_le_succ fun | 0 => le_sup_left.trans z.ge | i + 1 => mono i.le_succ, rfl, top, ?_⟩
  rintro (_ | i) l
  exacts [⟨g, m, hm, z, p, hp, hom, e⟩, step i (by omega)]

theorem devissage_primes {P : X.Mod → Prop} (zero : ∀ N : X.Mod, Subsingleton N → P N)
    (prime : ∀ (p : Ideal X.A) [X.Homog p], p.IsPrime → Module.annihilator X.A M ≤ p → ∀ g, P ((X.O.quot p).twist g))
    (ext : ∀ (K N Q : X.Mod) [Module.Finite X.A K] [Module.Finite X.A N] [Module.Finite X.A Q] (f : K ⟶ N) (g : N ⟶ Q),
      Injective f → Surjective g → Exact f g → P K → P Q → P N) : P M := by
  suffices ∀ (S) (Q : X.Mod) (π : M →ₗ[X.A] Q), Surjective π → π.ker = S → P Q from this _ M .id surjective_id rfl
  intro S
  induction S using WellFoundedGT.induction with | _ S ih
  rintro Q π s rfl
  rcases subsingleton_or_nontrivial Q with h | h
  · exact zero Q h
  obtain ⟨g, m, hm, p, hp, _, e⟩ := Q.exists_prime_step ⊥ bot_ne_top
  have := Module.Finite.of_surjective π s
  let f : (X.O.quot p).twist (-g) ⟶ Q := ⟨p.liftQ (LinearMap.toSpanSingleton X.A Q m) fun a => (e a).2, by
    rintro l _ ⟨a, ha, rfl⟩; exact Q.smul_mem' ha hm⟩
  refine ext _ Q (coker f) f (Q.toQuot _) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ fun a => (e a).1))
    (Submodule.mkQ_surjective _) f.hom.exact_map_mkQ_range
    (prime p hp (fun a ha => (e a).1 (Module.mem_annihilator.1 (π.annihilator_le_of_surjective s ha) m)) _)
    (ih _ ?_ _ (f.hom.range.mkQ ∘ₗ π) ((Submodule.mkQ_surjective _).comp s) rfl)
  obtain ⟨v, rfl⟩ := s m
  exact SetLike.lt_iff_le_and_exists.2 ⟨LinearMap.ker_le_ker_comp .., v,
    (Submodule.Quotient.mk_eq_zero _).2 ⟨Submodule.Quotient.mk 1, one_smul X.A (π v)⟩, by simpa using (e 1).not.2 p.one_notMem⟩

theorem devissage {P : X.Mod → Prop} (null : ∀ (N : X.Mod) [Module.Finite X.A N], X.Null N → P N)
    (point : ∀ x ∈ X.supp M, ∀ g, P ((X.O.quot x.ideal).twist g))
    (ext : ∀ (K N Q : X.Mod) [Module.Finite X.A K] [Module.Finite X.A N] [Module.Finite X.A Q] (f : K ⟶ N) (g : N ⟶ Q),
      Injective f → Surjective g → Exact f g → P K → P Q → P N) : P M := by
  refine M.devissage_primes (fun N _ => null N .of_subsingleton) (fun p _ _ l g => ?_) ext
  by_cases h : X.irr ≤ p
  · exact null _ (.of_annihilator (h.trans (Ideal.annihilator_quotient.ge.trans Ideal.le_radical)))
  · exact point ⟨p, h⟩ (supp_eq_zeros.ge l) g

theorem devissage_strong {P : X.Mod → Prop} (null : ∀ (N : X.Mod) [Module.Finite X.A N], X.Null N → P N)
    (point : ∀ x ∈ X.supp M, (∀ (N : X.Mod) [Module.Finite X.A N], X.supp N ⊆ .Ioi x → P N) → ∀ g, P ((X.O.quot x.ideal).twist g))
    (ext : ∀ (K N Q : X.Mod) [Module.Finite X.A K] [Module.Finite X.A N] [Module.Finite X.A Q] (f : K ⟶ N) (g : N ⟶ Q),
      Injective f → Surjective g → Exact f g → P K → P Q → P N) : P M := by
  refine M.devissage null (fun x hx => ?_) ext
  induction x using WellFoundedGT.induction with | _ x ih
  exact point x hx fun N _ l => N.devissage null (fun y hy => ih y (l hy) (mem_supp_of_le hx (le_of_lt (l hy)))) ext

end RamanujanBound.Variety.Mod
