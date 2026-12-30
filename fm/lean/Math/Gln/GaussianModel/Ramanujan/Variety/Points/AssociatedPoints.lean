import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactness

noncomputable section
namespace RamanujanBound.Variety
open Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] {x y : X.Point} {S : Set X.Point}

theorem associatedPoints_subset_supp : X.ass M ⊆ X.supp M := fun x h => by
  obtain ⟨m, e⟩ := h.2
  exact mem_supp.2 ⟨m, fun a n z => n (e ▸ Ideal.le_radical (by simpa))⟩

theorem associatedPoints_subset_of_injective (f : M →ₗ[X.A] N) (hf : Injective f) : X.ass M ⊆ X.ass N := fun _ h => h.map_of_injective f hf

theorem associatedPoints_subset_of_exact {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P} (hf : Injective f) (e : Exact f g) : X.ass N ⊆ X.ass M ∪ X.ass P :=
  fun _ h => associatedPrimes.subset_union_of_exact hf e h

variable [IsNoetherianRing X.A]

private theorem isAssociatedPrime_iff' {p : Ideal X.A} : IsAssociatedPrime p M ↔ p.IsPrime ∧ ∃ m : M, ∀ a, a • m = 0 ↔ a ∈ p := by
  simp [isAssociatedPrime_iff, SetLike.ext_iff, Iff.comm]

theorem mem_associatedPoints_iff : x ∈ X.ass M ↔ ∃ m : M, ∀ a, a • m = 0 ↔ a ∈ x.ideal := isAssociatedPrime_iff'.trans (and_iff_right x.isPrime)

theorem associatedPoints_quotient_point (x : X.Point) : X.ass (X.A ⧸ x.ideal) = {x} := by
  ext y
  have := associatedPrimes.eq_singleton_of_isPrimary x.isPrime.isPrimary
  rw [x.isPrime.radical] at this
  exact (Set.ext_iff.1 this y.ideal).trans Point.ext_iff.symm

theorem InjOn.ass {f : M →ₗ[X.A] N} (h : X.InjOn S f) : S ∩ X.ass M ⊆ X.ass N := fun x ⟨hx, a⟩ => by
  obtain ⟨m, e⟩ := mem_associatedPoints_iff.1 a
  refine mem_associatedPoints_iff.2 ⟨f m, fun a => ⟨fun z => ?_, fun z => by rw [← map_smul, (e a).2 z, map_zero]⟩⟩
  obtain ⟨b, n, z⟩ := injOn_iff.1 h x hx (a • m) (by rwa [map_smul])
  exact (x.isPrime.mem_or_mem ((e (b * a)).1 (by rwa [mul_smul]))).resolve_left n

theorem Coherent.finite_associatedPoints_of_coherent (h : X.Coherent M) : (X.ass M).Finite := by
  obtain ⟨S, fg, h⟩ := h
  have := Module.Finite.iff_fg.2 fg
  refine ((associatedPrimes.finite X.A S).preimage (f := Point.ideal) fun _ _ _ _ => Point.ext).subset fun x hx => ?_
  exact (associatedPoints_subset_of_exact S.injective_subtype (LinearMap.exact_subtype_mkQ S) hx).resolve_right fun m => h.supp_eq.le (associatedPoints_subset_supp m)

variable (M) in
theorem finite_associatedPoints_of_finite [Module.Finite X.A M] : (X.ass M).Finite := Coherent.of_finite.finite_associatedPoints_of_coherent

namespace Mod
variable (M : X.Mod)

theorem exists_prime_step (S : Submodule X.A M) [M.Homog S] (h : S ≠ ⊤) :
    ∃ g, ∃ m ∈ M.deg g, ∃ p : Ideal X.A, p.IsPrime ∧ X.Homog p ∧ ∀ a, a • m ∈ S ↔ a ∈ p := by
  let I (m : M) : Ideal X.A := S.comap (LinearMap.toSpanSingleton X.A M m)
  obtain ⟨_, ⟨m, ⟨⟨g, hm⟩, n⟩, rfl⟩, max⟩ := set_has_maximal_iff_noetherian.2 inferInstance (I '' {m | (∃ g, m ∈ M.deg g) ∧ m ∉ S}) <| .image _ <|
    by_contra fun n => h (eq_top_iff.2 (M.le_of_homog fun g m hm _ => by_contra fun c => n ⟨m, ⟨g, hm⟩, c⟩))
  have : X.Homog (I m) := .of_mod (X.O.homog_of_proj fun l a ha => by simpa [I, M.proj_smul_right hm] using M.proj_mem_of_mem (S := S) ha (l + g))
  refine ⟨g, m, hm, I m, isPrime_of_forms (by simpa [Ideal.eq_top_iff_one, I]) fun s t h => or_iff_not_imp_right.2 fun n => ?_, this, fun _ => .rfl⟩
  have l : I m ≤ I (t.val • m) := fun a ha => by simpa [I, smul_comm a] using S.smul_mem t.val ha
  rw [l.eq_of_not_lt (max _ ⟨_, ⟨⟨_, M.smul_mem t.mem hm⟩, n⟩, rfl⟩)]
  simpa [I, mul_smul] using h

theorem homog_of_isAssociatedPrime {p : Ideal X.A} (h : IsAssociatedPrime p M) : X.Homog p := by
  obtain ⟨hp, m, e⟩ := isAssociatedPrime_iff'.1 h
  obtain ⟨S, -, ⟨_, hS⟩, max⟩ := zorn_le_nonempty₀ {S : Submodule X.A M | M.Homog S ∧ ∀ a, a • m ∈ S → a ∈ p} (fun c l ch S hS => by
    have mem {z} := Submodule.mem_sSup_of_directed (z := z) ⟨S, hS⟩ ch.directedOn
    exact ⟨sSup c, ⟨⟨fun g _ h => mem.2 ((mem.1 h).imp fun T h => ⟨h.1, (l h.1).1.out g h.2⟩)⟩,
      fun a h => (mem.1 h).elim fun T h => (l h.1).2 a h.2⟩, fun _ => le_sSup⟩) ⊥ ⟨inferInstance, fun a => (e a).1⟩
  obtain ⟨g, v, hv, q, hq, hom, e'⟩ := M.exists_prime_step S fun h => p.one_notMem (hS 1 (h ▸ trivial))
  have := M.homog_span (s := {v}) fun _ h => ⟨g, h ▸ hv⟩
  obtain ⟨a, h, n⟩ : ∃ a, a • m ∈ S ⊔ .span X.A {v} ∧ a ∉ p := by
    by_contra! n
    exact q.one_notMem ((e' 1).1 (S.smul_mem _ (max ⟨inferInstance, n⟩ le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))))
  obtain ⟨s, hs, _, h, eq⟩ := Submodule.mem_sup.1 h
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 h
  have key (c : X.A) : c ∈ p ↔ c * b ∈ q := by
    rw [← e', ← S.add_mem_iff_right (S.smul_mem c hs), mul_smul, ← smul_add, eq, ← mul_smul]
    exact ⟨fun h => (e _).2 (p.mul_mem_right a h) ▸ zero_mem _, fun h => (hp.mem_or_mem (hS _ h)).resolve_right n⟩
  have : b ∉ q := by simpa using (key 1).not.1 p.one_notMem
  convert hom
  ext c
  simp [key, hq.mul_mem_iff_mem_or_mem, this]

theorem exists_of_isAssociatedPrime {p : Ideal X.A} (h : IsAssociatedPrime p M) : ∃ g, ∃ m ∈ M.deg g, ∀ a, a • m = 0 ↔ a ∈ p := by
  have := M.homog_of_isAssociatedPrime h
  obtain ⟨hp, m, e⟩ := isAssociatedPrime_iff'.1 h
  obtain ⟨g, -, l⟩ := (hp.inf_le' (s := M.degrees m) (f := fun g => .torsionOf X.A M (M.proj g m))).1 fun a ha => (e a).1 <| by
    rw [← M.sum_proj m, Finset.smul_sum]
    exact Finset.sum_eq_zero (Submodule.mem_finsetInf.1 ha)
  refine ⟨g, _, M.proj_mem g m, SetLike.ext_iff.1 (l.antisymm (le_of_forms fun s hs => ?_))⟩
  rw [Ideal.mem_torsionOf_iff, ← M.proj_add_smul s.mem, (e _).2 hs, map_zero]

theorem mem_associatedPoints_iff_homogeneous : x ∈ X.ass M ↔ ∃ g, ∃ m ∈ M.deg g, ∀ a, a • m = 0 ↔ a ∈ x.ideal :=
  ⟨M.exists_of_isAssociatedPrime, fun ⟨_, m, _, h⟩ => Variety.mem_associatedPoints_iff.2 ⟨m, h⟩⟩

theorem exists_multiple {m : M} (h : m ∉ x.killed M) : ∃ y ≤ x, ∃ c : X.A, ∀ a, a • c • m = 0 ↔ a ∈ y.ideal := by
  let I (c : X.A) := Ideal.torsionOf X.A M (c • m)
  have mul (a b c : X.A) : a ∈ I (b * c) ↔ a * b ∈ I c := by simp [I, mul_smul]
  obtain ⟨_, ⟨c, l, rfl⟩, max⟩ := set_has_maximal_iff_noetherian.2 inferInstance (I '' {c | I c ≤ x.ideal})
    ⟨_, 1, fun a z => by_contra fun n => h ⟨a, n, by simpa [I] using z⟩, rfl⟩
  have key {b} (hb : I (b * c) ≤ x.ideal) : I c = I (b * c) :=
    eq_of_le_of_not_lt (fun a ha => (mul ..).2 (Ideal.mul_mem_right _ _ ha)) (max _ ⟨_, hb, rfl⟩)
  have p : (I c).IsPrime := by
    refine ⟨ne_top_of_le_ne_top x.isPrime.ne_top l, fun {a b} h => or_iff_not_imp_right.2 fun n => ?_⟩
    refine (key fun s hs => by_contra fun ns => n ?_).ge ((mul ..).2 h)
    exact (key (b := s) fun t ht => (x.isPrime.mem_or_mem (l ((mul ..).1 ht))).resolve_right ns).ge (by rwa [mul, mul_comm, ← mul])
  have := M.homog_of_isAssociatedPrime (isAssociatedPrime_iff'.2 ⟨p, c • m, fun _ => .rfl⟩)
  exact ⟨⟨I c, fun h => x.relevant (h.trans l)⟩, l, c, fun _ => .rfl⟩

theorem exists_associatedPoint_le (h : x ∈ X.supp M) : ∃ y ∈ X.ass M, y ≤ x := by
  obtain ⟨m, h⟩ := not_forall.1 (notMem_supp_iff_killed.not_right.1 h)
  obtain ⟨y, l, _, e⟩ := M.exists_multiple h
  exact ⟨y, Variety.mem_associatedPoints_iff.2 ⟨_, e⟩, l⟩

theorem mem_associatedPoints_of_minimal (h : Minimal (· ∈ X.supp M) x) : x ∈ X.ass M :=
  (M.exists_associatedPoint_le h.1).elim fun _ e => h.eq_of_le (associatedPoints_subset_supp e.1) e.2 ▸ e.1

theorem injOn_smul_iff {a : X.A} : X.InjOn S (LinearMap.lsmul X.A M a) ↔ ∀ x ∈ S, ∀ y ∈ X.ass M, y ≤ x → a ∉ y.ideal := by
  refine Variety.injOn_iff.trans (forall₂_congr fun x _ => ⟨fun h y hy l ha => ?_, fun h m z => by_contra fun n => ?_⟩)
  · obtain ⟨m, e⟩ := Variety.mem_associatedPoints_iff.1 hy
    obtain ⟨b, n, z⟩ := h m ((e a).2 ha)
    exact n (l ((e b).1 z))
  · obtain ⟨y, l, c, e⟩ := M.exists_multiple (x := x) (m := m) n
    exact h y (Variety.mem_associatedPoints_iff.2 ⟨_, e⟩) l ((e a).1 (by rw [smul_comm, show a • m = 0 from z, smul_zero]))

theorem mem_torsion_of_regular {a : X.A} (h : ∀ y ∈ X.ass M, a ∉ y.ideal) {m : M} (hm : a • m ∈ X.torsion M) : m ∈ X.torsion M := by
  refine mem_torsion_of_smul fun b hb => (hm b hb).imp fun i z => mem_torsion_iff_radical.2 ?_
  rw [← Ideal.sInf_minimalPrimes]
  refine le_sInf fun p hp => by_contra fun n => ?_
  have ass : IsAssociatedPrime p M := (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes X.A (Submodule.span X.A {b ^ i • m})
    (by convert hp; exact Submodule.annihilator_span_singleton _)).map_of_injective _ (Submodule.injective_subtype _)
  have := ass.1
  have := M.homog_of_isAssociatedPrime ass
  exact h ⟨p, n⟩ ass (hp.1.2 ((smul_comm ..).trans z))

theorem injOn_of_injOn_associatedPoints {N : X.Mod} (f : M ⟶ N) (h : X.InjOn (X.ass M) f.hom) : X.InjOn S f.hom :=
  Variety.injOn_iff.2 fun x _ m z => by_contra fun n => by
    obtain ⟨y, -, c, e⟩ := M.exists_multiple (x := x) (m := m) n
    obtain ⟨b, n, z⟩ := Variety.injOn_iff.1 h y (Variety.mem_associatedPoints_iff.2 ⟨_, e⟩) (c • m) (by simp [z])
    exact n ((e b).1 z)

end Mod
end RamanujanBound.Variety
