import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.DirectSums
import Gln.GaussianModel.Ramanujan.Variety.Points.Support

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function
variable {k : Type} [CommRing k] {X : Variety k} {M : Type} [AddCommGroup M] [Module X.A M] {a : X.A} {i : ℕ} {ι : Type} [Fintype ι]

variable (X) in
def Affine (a : X.A) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module X.A M], (Bijective fun m : M => a • m) → ∀ (i : ℕ) (c : X.H (i + 1) M), c = 0

theorem affine_of_mem (h : a ∈ X.irr.radical) : X.Affine a := fun _ _ _ b _ => H_eq_zero_of_chart h b

theorem exists_pow_smul_of_cover (s : ι → X.A) (hs : ∀ j, X.Affine (s j))
    (h : ∀ P ∈ Module.support X.A M, (∀ j, s j ∈ P.asIdeal) → a ∉ P.asIdeal → X.irr ≤ P.asIdeal) (hi : Fintype.card ι ≤ i) (c : X.H i M) :
    ∃ n : ℕ, a ^ n • c = 0 := by
  suffices ∀ (t : Finset ι) (M : Type) [AddCommGroup M] [Module X.A M],
      (∀ (m : M) (P : Ideal X.A), P.IsPrime → (∀ a : X.A, a • m = 0 → a ∈ P) → (∀ j ∈ t, s j ∈ P) → a ∉ P → X.irr ≤ P) →
      ∀ i, t.card ≤ i → ∀ c : X.H i M, ∃ n : ℕ, a ^ n • c = 0 from
    this .univ M (fun m P p e l => h ⟨P, p⟩ (Module.mem_support_iff'.2 ⟨m, fun a n z => n (e a z)⟩) (by simpa using l)) i hi c
  clear! M i
  intro t
  induction t using Finset.cons_induction with
  | empty =>
    refine fun M _ _ h i _ => exists_pow_smul_H fun m => ?_
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := X.irr * .span {a}) (J := Ideal.torsionOf X.A M m) (by
      rw [Ideal.radical_eq_sInf]
      exact le_sInf fun P p => p.2.mul_le.2 (or_iff_not_imp_right.2 fun n => h m P p.2 (fun _ z => p.1 z) (by simp) (by simpa using n)))
      (X.irr_fg.mul (J := .span {a}) (Submodule.fg_span_singleton a))
    rw [mul_pow, Ideal.span_singleton_pow] at hn
    exact ⟨n, mem_torsion_iff_pow.2 ⟨n, fun b hb => (mul_smul ..).symm.trans (hn (Ideal.mul_mem_mul hb (Ideal.mem_span_singleton_self _)))⟩⟩
  | cons j t n ih =>
    intro M _ _ h i hi c
    rw [Finset.card_cons] at hi
    obtain _ | i := i
    · omega
    let f := LocalizedModule.mkLinearMap (.powers (s j)) M
    have K := ih f.ker fun m P p e l => by
      obtain ⟨⟨_, r, rfl⟩, z⟩ := (IsLocalizedModule.eq_zero_iff (.powers (s j)) f).1 m.2
      exact h m P p (fun a z => e a (Subtype.ext z)) ((Finset.forall_mem_cons ..).2 ⟨p.mem_of_pow_mem r (e _ (Subtype.ext z)), l⟩)
    have Q := ih (_ ⧸ f.range) <| f.range.mkQ_surjective.forall.2 fun x P p e l => by
      obtain ⟨⟨m, _, r, rfl⟩, z : s j ^ r • x = f m⟩ := IsLocalizedModule.surj (.powers (s j)) f x
      refine h m P p (fun a ha => e a ?_) ((Finset.forall_mem_cons ..).2 ⟨p.mem_of_pow_mem r (e _ ((Submodule.Quotient.mk_eq_zero _).2 ⟨m, z.symm⟩)), l⟩)
      have : a • x = 0 := (pow_smul_bijective (smul_bijective_away M (s j)) r).1 (by simp only [smul_comm _ a, z, ← map_smul, ha, map_zero, smul_zero])
      rw [← map_smul, this, map_zero]
    obtain ⟨b, hb⟩ := ((ShortExact.sub f.range).exact₁ i (X.mapH _ f.rangeRestrict c)).1 (hs j _ (smul_bijective_away M _) i _)
    obtain ⟨q, hq⟩ := Q i (by omega) b
    obtain ⟨b, hb⟩ := ((ShortExact.image f).exact₂ _ (a ^ q • c)).1 (by rw [map_smul, ← hb, ← map_smul, hq, map_zero])
    obtain ⟨r, hr⟩ := K _ (by omega) b
    exact ⟨r + q, by rw [pow_add, mul_smul, ← hb, ← map_smul, hr, map_zero]⟩

theorem H_eq_zero_of_cover (s : ι → X.A) (hs : ∀ j, X.Affine (s j))
    (h : ∀ P ∈ Module.support X.A M, (∀ j, s j ∈ P.asIdeal) → X.irr ≤ P.asIdeal) (hi : Fintype.card ι ≤ i) (c : X.H i M) : c = 0 := by
  simpa using exists_pow_smul_of_cover (a := 1) s hs (fun P a b _ => h P a b) hi c

theorem Mod.exists_pow_smul_of_cover {M : X.Mod} (s : ι → X.Form) (hs : ∀ j, X.Affine (s j).val)
    (h : ∀ x ∈ X.supp M, a ∉ x.ideal → ∃ j, (s j).val ∉ x.ideal) (hi : Fintype.card ι ≤ i) (c : X.H i M) : ∃ n : ℕ, a ^ n • c = 0 := by
  refine Variety.exists_pow_smul_of_cover (fun j => (s j).val) hs (fun P hP l ha => by_contra fun n => ?_) hi c
  obtain ⟨m, hm⟩ := Module.mem_support_iff'.1 hP
  obtain ⟨j, hj⟩ := h (.of P.asIdeal n) (by_contra fun e =>
    let ⟨t, ht, z⟩ := M.notMem_supp.1 e m
    hm _ (fun l => ht ((mem_core t.mem).2 l)) z) fun l => ha (core_le l)
  exact hj ((mem_core (s j).mem).2 (l j))

theorem Mod.H_eq_zero_of_cover {M : X.Mod} (s : ι → X.Form) (hs : ∀ j, X.Affine (s j).val)
    (h : ∀ x ∈ X.supp M, ∃ j, (s j).val ∉ x.ideal) (hi : Fintype.card ι ≤ i) (c : X.H i M) : c = 0 := by
  simpa using exists_pow_smul_of_cover (a := 1) s hs (fun x a _ => h x a) hi c

theorem Mod.exists_pow_smul_of_supp (M : X.Mod) (h : ∀ x ∈ X.supp M, a ∈ x.ideal) (c : X.H i M) : ∃ n : ℕ, a ^ n • c = 0 :=
  exists_pow_smul_of_cover Empty.elim (by simp) (fun x l n => (n (h x l)).elim) (by simp) c

variable (X) in
theorem exists_H_eq_zero : ∃ r, ∀ (M : Type) [AddCommGroup M] [Module X.A M], ∀ i ≥ r, ∀ c : X.H i M, c = 0 := by
  obtain ⟨t, ht⟩ := X.irr_fg
  exact ⟨Fintype.card t, fun M _ _ i => H_eq_zero_of_cover (fun a : t => a.1) (fun a => affine_of_mem (Ideal.le_radical (ht.le (Ideal.subset_span a.2))))
    fun P _ h => ht.ge.trans (Ideal.span_le.2 fun a ha => h ⟨a, ha⟩)⟩

variable (X) in
@[elab_as_elim] theorem descend {P : ℕ → Prop} (top : ∀ i, (∀ (M : Type) [AddCommGroup M] [Module X.A M], ∀ j ≥ i, ∀ c : X.H j M, c = 0) → P i)
    (step : ∀ i, P (i + 1) → P i) (i : ℕ) : P i := by
  obtain ⟨r, hr⟩ := X.exists_H_eq_zero
  exact Nat.decreasingInduction (n := i + r) (motive := fun i _ => P i) (fun j _ => step j) (top _ fun M _ _ j _ => hr M j (by omega)) (Nat.le_add_right ..)

end RamanujanBound.Variety
